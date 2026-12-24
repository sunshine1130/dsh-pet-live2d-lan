/**
 * 局域网联机 / 远程房间（piggy-room/1 兼容）宿主半区。
 *
 * 设计目标（与 piggy 的房间协议保持一致，便于和 piggy 客户端互相串门）：
 *   - TCP + NDJSON，协议名 `piggy-room/1`；帧上限 8192 字节
 *   - 创建/加入房间（create/join/state/leave/ping/chat/interact/pose）
 *   - UDP 47826 发现：查询 piggy-room-discovery-query，广告 piggy-room-discovery
 *   - 房间码 6 位（去掉 0/O/1/I），座位 token 32 字节随机 hex（服务端只存 hash）
 *   - 断线后保留座位 60 秒，凭 token 重连；房主离开或超时关房
 *
 * 浏览器始终只与本机宿主通信（/api/live2d-pet/lan/*），所有对外 UDP/TCP 都在
 * 宿主半区完成，因此页面侧不暴露额外端口，也不会被其他网页直接调用。
 */
import dgram from 'node:dgram'
import net from 'node:net'
import os from 'node:os'
import { createHash, randomBytes, randomInt } from 'node:crypto'

export const LAN_API = '/api/live2d-pet/lan'
export const PROTO = 'piggy-room/1'
export const DISCOVERY_FORMAT = 'piggy-room-discovery'
export const DISCOVERY_QUERY_FORMAT = 'piggy-room-discovery-query'
export const DISCOVERY_VERSION = 1
export const DEFAULT_DISCOVERY_PORT = 47826
export const DEFAULT_TCP_PORT = 47824
export const ROOM_CODE_ALPHABET = '23456789ABCDEFGHJKLMNPQRSTUVWXYZ'
export const DEFAULT_MAX_PLAYERS = 4
export const RECONNECT_GRACE_MS = 60000
export const MAX_FRAME_BYTES = 8192
const MAX_TEXT = 80
const MAX_EMOTE = 16
const MAX_NAME = 24
const MAX_PASSWORD = 32
const MAX_EVENT_LOG = 120

const ERROR_IDS = {
  MALFORMED_FRAME: 1,
  FRAME_TOO_LARGE: 2,
  UNSUPPORTED_PROTOCOL: 3,
  NOT_HELLO: 4,
  ALREADY_HELLO: 5,
  UNKNOWN_COMMAND: 6,
  BAD_REQUEST: 7,
  RATE_LIMITED: 8,
  UNKNOWN_ROOM: 9,
  ROOM_FULL: 10,
  BAD_ROOM_CODE: 11,
  UNAUTHORIZED: 12,
  TOKEN_ROOM_MISMATCH: 13,
  TOKEN_CONSUMED: 14,
  TOKEN_IN_USE: 15,
  ALREADY_IN_ROOM: 16,
  NOT_IN_ROOM: 17,
  NAME_TAKEN: 18,
  REPLAY: 19,
  ROOM_LIMIT: 20,
  CONNECTION_LIMIT: 21,
  ROOM_CLOSED: 22,
  INTERNAL: 23,
  KICKED: 24,
  BANNED: 25,
  WHITELIST_DENIED: 26,
  BAD_PASSWORD: 27,
}

const ERROR_MESSAGES = {
  MALFORMED_FRAME: 'malformed frame',
  FRAME_TOO_LARGE: 'frame too large',
  UNSUPPORTED_PROTOCOL: 'unsupported protocol',
  NOT_HELLO: 'hello is required first',
  ALREADY_HELLO: 'already said hello',
  UNKNOWN_COMMAND: 'unknown command',
  BAD_REQUEST: 'invalid request payload',
  UNKNOWN_ROOM: 'room does not exist',
  ROOM_FULL: 'room is full',
  BAD_ROOM_CODE: 'bad room code',
  UNAUTHORIZED: 'unauthorized',
  TOKEN_ROOM_MISMATCH: 'token belongs to another room',
  TOKEN_CONSUMED: 'token already consumed',
  TOKEN_IN_USE: 'token is already in use',
  ALREADY_IN_ROOM: 'already in a room',
  NOT_IN_ROOM: 'not in a room',
  NAME_TAKEN: 'name is already taken',
  INTERNAL: 'internal error',
  BAD_PASSWORD: 'room password is incorrect',
}

const KIND_ALIASES = {
  wave: 'wave',
  pet: 'pet',
  pat: 'pet',
  touch: 'pet',
  feed: 'feed',
  gift: 'gift',
  flower: 'gift',
  cheer: 'cheer',
}

// 猜拳是本地扩展玩法（piggy 服务器的 game/room_game 是另一种出拳协议，不混用）：
// 一人向另一人发起并秘密出招，对方应战后由服务端判定，全程不暴露发起者的选择直到揭晓。
const RPS_CHOICES = new Set(['rock', 'paper', 'scissors'])
function normalizeRpsChoice(value) {
  return typeof value === 'string' && RPS_CHOICES.has(value) ? value : null
}
function rpsWinner(fromChoice, targetChoice) {
  if (fromChoice === targetChoice) return 'tie'
  if ((fromChoice === 'rock' && targetChoice === 'scissors')
    || (fromChoice === 'scissors' && targetChoice === 'paper')
    || (fromChoice === 'paper' && targetChoice === 'rock')) return 'from'
  return 'target'
}

// 宠物对战（本地扩展玩法）：两人同时选招、由房间服务端结算。
// 阶段：invited（等应战）→ choosing（选招，双方都选完才结算）→ resolved（一回合结果，finished 为 true 时结束）。
// 招式：tackle 拍打 / charge 蓄力（可能落空）/ guard 防御（本回合减伤）/ heal 卖萌（回血）。
const BATTLE_MOVES = new Set(['tackle', 'charge', 'guard', 'heal'])
const BATTLE_MAX_HP = 100
const BATTLE_MAX_ROUNDS = 12
const BATTLE_INVITE_TTL_MS = 60000
const BATTLE_TURN_TTL_MS = 90000
function normalizeBattleMove(value) {
  return typeof value === 'string' && BATTLE_MOVES.has(value) ? value : null
}
function battleAttack(move) {
  if (move === 'tackle') return randomInt(10, 16)
  if (move === 'charge') return randomInt(0, 100) < 60 ? randomInt(18, 27) : 0
  return 0
}
function battleHeal(move) {
  return move === 'heal' ? randomInt(8, 15) : 0
}

// 卡牌对战（本地扩展玩法）：炉石式回合制，但双方在同一回合里同时出牌、同时准备，
// 双方都准备好后一起结算：所有可攻击的随从按各自指定的目标同时出手，伤害同时生效。
// 两人各 20 点生命，每回合最大法力 = 回合数（上限 10）、补满法力并抽 1 张牌；
// 随从落地当回合不能攻击（冲锋例外）。手牌只发给本人，对手和观战者只能看到手牌数量。
// 随从可以带：战吼（入场）、亡语（阵亡）、回合结束效果，以及嘲讽/圣盾/吸血/冲锋关键词。
const CARD_MAX_HP = 20
const CARD_MAX_MANA = 10
const CARD_MAX_HAND = 10
const CARD_MAX_BOARD = 5
const CARD_TURN_TTL_MS = 600000
const CARD_TOKENS = {
  droplet: { cardId: 'droplet', name: '小水珠', icon: '💧', attack: 1, health: 1, keywords: [], text: '' },
}
const CARD_DEFS = {
  dolphin: { cardId: 'dolphin', name: '小海豚', icon: '🐬', cost: 1, kind: 'minion', attack: 1, health: 2, keywords: [], text: '' },
  starfish: { cardId: 'starfish', name: '海星', icon: '⭐', cost: 2, kind: 'minion', attack: 2, health: 2, keywords: [], text: '' },
  whale: { cardId: 'whale', name: '小鲸鱼', icon: '🐋', cost: 2, kind: 'minion', attack: 2, health: 2, keywords: [], battlecry: { type: 'draw', value: 1 }, text: '战吼：抽 1 张牌' },
  hermitcrab: { cardId: 'hermitcrab', name: '寄居蟹', icon: '🐚', cost: 2, kind: 'minion', attack: 1, health: 2, keywords: ['shield'], text: '圣盾' },
  coral: { cardId: 'coral', name: '珊瑚', icon: '🪸', cost: 1, kind: 'minion', attack: 0, health: 3, keywords: ['taunt'], text: '嘲讽' },
  flyingfish: { cardId: 'flyingfish', name: '飞鱼', icon: '🐟', cost: 2, kind: 'minion', attack: 2, health: 1, keywords: ['charge'], text: '冲锋' },
  crab: { cardId: 'crab', name: '小螃蟹', icon: '🦀', cost: 3, kind: 'minion', attack: 3, health: 2, keywords: [], deathrattle: { type: 'damageHero', value: 2 }, text: '亡语：对敌方英雄造成 2 点伤害' },
  jelly: { cardId: 'jelly', name: '水母', icon: '🪼', cost: 3, kind: 'minion', attack: 2, health: 4, keywords: ['taunt'], deathrattle: { type: 'summon', token: 'droplet', count: 1 }, text: '嘲讽。亡语：召唤一个 1/1 的小水珠' },
  octopus: { cardId: 'octopus', name: '章鱼', icon: '🐙', cost: 4, kind: 'minion', attack: 4, health: 3, keywords: [], battlecry: { type: 'aoeEnemy', value: 1 }, text: '战吼：对所有敌方随从造成 1 点伤害' },
  turtle: { cardId: 'turtle', name: '海龟', icon: '🐢', cost: 4, kind: 'minion', attack: 3, health: 5, keywords: ['taunt'], text: '嘲讽' },
  tideelement: { cardId: 'tideelement', name: '潮汐元素', icon: '🌊', cost: 4, kind: 'minion', attack: 3, health: 5, keywords: [], endRound: { type: 'damageHero', value: 1 }, text: '回合结束时：对敌方英雄造成 1 点伤害' },
  shark: { cardId: 'shark', name: '鲨鱼', icon: '🦈', cost: 5, kind: 'minion', attack: 5, health: 4, keywords: ['lifesteal'], text: '吸血' },
  captain: { cardId: 'captain', name: '鲸鱼船长', icon: '⚓', cost: 6, kind: 'minion', attack: 6, health: 6, keywords: [], battlecry: { type: 'buffAllFriendly', attack: 1, health: 1, excludeSelf: true }, text: '战吼：使你的其他随从获得 +1/+1' },
  abyss: { cardId: 'abyss', name: '深海巨鲸', icon: '🐳', cost: 8, kind: 'minion', attack: 7, health: 7, keywords: ['taunt'], battlecry: { type: 'damageHero', value: 3 }, text: '嘲讽。战吼：对敌方英雄造成 3 点伤害' },
  bubble: { cardId: 'bubble', name: '治愈泡泡', icon: '💧', cost: 1, kind: 'spell', effect: { type: 'healHero', value: 3 }, text: '恢复 3 点生命' },
  wave: { cardId: 'wave', name: '翻身浪', icon: '🌊', cost: 2, kind: 'spell', effect: { type: 'damageHero', value: 2 }, text: '对敌方英雄造成 2 点伤害' },
  inspiration: { cardId: 'inspiration', name: '灵感迸发', icon: '✨', cost: 2, kind: 'spell', effect: { type: 'draw', value: 2 }, text: '抽 2 张牌' },
  summonwave: { cardId: 'summonwave', name: '潮涌', icon: '🌀', cost: 2, kind: 'spell', effect: { type: 'summon', token: 'droplet', count: 2 }, text: '召唤两个 1/1 的小水珠' },
  frost: { cardId: 'frost', name: '冰封', icon: '🌨️', cost: 3, kind: 'spell', effect: { type: 'aoeEnemy', value: 2 }, text: '对所有敌方随从造成 2 点伤害' },
  storm: { cardId: 'storm', name: '风暴之潮', icon: '🌩️', cost: 3, kind: 'spell', effect: { type: 'buffAllFriendly', attack: 1, health: 1 }, text: '使你的所有随从获得 +1/+1' },
  tide: { cardId: 'tide', name: '巨浪', icon: '🌪️', cost: 4, kind: 'spell', effect: { type: 'damageHero', value: 4 }, text: '对敌方英雄造成 4 点伤害' },
}
const CARD_DECK = [
  'dolphin', 'dolphin', 'starfish', 'whale', 'whale', 'hermitcrab', 'coral', 'flyingfish', 'flyingfish',
  'crab', 'crab', 'jelly', 'jelly', 'octopus', 'octopus', 'turtle', 'tideelement', 'tideelement',
  'shark', 'captain', 'abyss', 'bubble', 'bubble', 'wave', 'wave', 'inspiration', 'inspiration',
  'summonwave', 'frost', 'storm', 'tide',
]
function shuffleCards(list) {
  const copy = [...list]
  for (let i = copy.length - 1; i > 0; i -= 1) {
    const j = randomInt(0, i + 1)
    const swap = copy[i]
    copy[i] = copy[j]
    copy[j] = swap
  }
  return copy
}
function cardDefOf(cardId) {
  if (typeof cardId !== 'string') return undefined
  return CARD_DEFS[cardId] || CARD_TOKENS[cardId]
}
export class LanError extends Error {
  constructor(code, message) {
    super(message || ERROR_MESSAGES[code] || code)
    this.name = 'LanError'
    this.code = code
  }
  toJSON() {
    return { id: ERROR_IDS[this.code] || 7, code: this.code, message: this.message }
  }
}

function fail(code, message) {
  return new LanError(code, message)
}

export function normalizeRoomCode(raw) {
  if (typeof raw !== 'string') return null
  const code = raw.trim().replace(/-/g, '').toUpperCase()
  if (code.length !== 6) return null
  for (const ch of code) {
    if (!ROOM_CODE_ALPHABET.includes(ch)) return null
  }
  return code
}

export function generateRoomCode() {
  let code = ''
  for (let i = 0; i < 6; i += 1) code += ROOM_CODE_ALPHABET[randomInt(0, ROOM_CODE_ALPHABET.length)]
  return code
}

function newToken() {
  return randomBytes(32).toString('hex')
}

function tokenHash(token) {
  return createHash('sha256').update(String(token)).digest('hex')
}

function passwordHash(raw) {
  const trimmed = typeof raw === 'string' ? raw.trim() : ''
  if (trimmed === '') return null
  if (trimmed.length > MAX_PASSWORD) throw fail('BAD_REQUEST', 'password is too long')
  return tokenHash(trimmed)
}

export function validateName(raw) {
  if (typeof raw !== 'string') throw fail('BAD_REQUEST', 'player.name is required')
  const name = raw.trim()
  if (name.length < 1 || name.length > MAX_NAME) throw fail('BAD_REQUEST', 'player name must be 1..24 characters')
  for (const ch of name) {
    const code = ch.codePointAt(0)
    if (code < 0x20 || code === 0x7f) throw fail('BAD_REQUEST', 'player name contains control characters')
  }
  return name
}

function boundedText(raw, max) {
  if (raw === undefined || raw === null) return null
  if (typeof raw !== 'string') throw fail('BAD_REQUEST', 'text must be a string')
  const value = raw.trim()
  if (value === '') return null
  if (value.length > max) throw fail('BAD_REQUEST', 'text is too long')
  for (const ch of value) {
    const code = ch.codePointAt(0)
    if (code < 0x20 || code === 0x7f) throw fail('BAD_REQUEST', 'text contains control characters')
  }
  return value
}

function lanIPv4() {
  let fallback = '127.0.0.1'
  let preferred = null
  try {
    const ifaces = os.networkInterfaces()
    for (const list of Object.values(ifaces)) {
      for (const item of list || []) {
        if (item.family !== 'IPv4' || item.internal) continue
        fallback = item.address
        if (/^10\./.test(item.address) || /^192\.168\./.test(item.address) || /^172\.(1[6-9]|2\d|3[01])\./.test(item.address)) {
          if (preferred === null) preferred = item.address
        }
      }
    }
  } catch {
    /* ignore */
  }
  return preferred || fallback
}

function now() {
  return Date.now()
}

function publicPlayer(player) {
  const view = {
    player_id: player.player_id,
    name: player.name,
    seat: player.seat,
    role: player.role,
    connected: player.connected,
    joined_at_ms: player.joined_at_ms,
  }
  if (player.pig !== undefined && player.pig !== null) view.pig = player.pig
  if (typeof player.status === 'string' && player.status !== '') view.status = player.status
  return view
}

function roomView(room) {
  return {
    code: room.code,
    created_at_ms: room.created_at_ms,
    seq: room.seq,
    status: 'open',
    host: room.host,
    players: room.players.map(publicPlayer),
    max_players: room.max_players,
    has_password: room.password_hash !== null,
    ...(room.room_name ? { room_name: room.room_name } : {}),
  }
}

function sendFrame(socket, frame) {
  try {
    if (!socket.destroyed) socket.write(JSON.stringify(frame) + '\n')
  } catch {
    /* peer gone */
  }
}

function okFrame(re, data) {
  return { op: 'ok', ...(re === undefined ? {} : { re }), data: data === undefined ? {} : data }
}

function errorFrame(re, err) {
  return { op: 'error', ...(re === undefined ? {} : { re }), data: err.toJSON() }
}

function eventFrame(data) {
  return { op: 'event', data }
}

/**
 * 内嵌的房间服务。只监听 0.0.0.0 上的 TCP（优先 47824，被占用时随机端口），
 * 同时在指定 UDP 端口上做 piggy 兼容的发现应答/广播。
 */
export class PiggyRoomServer {
  constructor(options = {}) {
    this.advertiseAddress = typeof options.advertiseAddress === 'string' && options.advertiseAddress !== ''
      ? options.advertiseAddress
      : lanIPv4()
    this.discoveryPort = Number.isInteger(options.discoveryPort) ? options.discoveryPort : DEFAULT_DISCOVERY_PORT
    this.preferredPort = Number.isInteger(options.preferredPort) ? options.preferredPort : DEFAULT_TCP_PORT
    this.instance = randomBytes(4).toString('hex')
    this.rooms = new Map()
    this.tokens = new Map()
    this.connections = new Set()
    this.nextPlayer = 0
    this.nextConn = 0
    this.server = null
    this.udp = null
    this.adTimer = null
    this.sweepTimer = null
    this.port = 0
    this.closed = false
  }

  async start() {
    this.server = net.createServer((socket) => this.accept(socket))
    this.server.on('error', () => { /* handled by listen rejection */ })
    const listen = (port) => new Promise((resolve, reject) => {
      const onError = (err) => { this.server.off('listening', onListening); reject(err) }
      const onListening = () => { this.server.off('error', onError); resolve() }
      this.server.once('error', onError)
      this.server.once('listening', onListening)
      this.server.listen(port, '0.0.0.0')
    })
    try {
      await listen(this.preferredPort)
    } catch (error) {
      if (error && error.code === 'EADDRINUSE' && this.preferredPort !== 0) {
        await listen(0)
      } else {
        throw error
      }
    }
    const address = this.server.address()
    this.port = typeof address === 'object' && address !== null ? address.port : this.preferredPort
    this.startDiscovery()
    this.sweepTimer = setInterval(() => this.sweep(), 1000)
    this.sweepTimer.unref?.()
    return { port: this.port, address: this.advertiseAddress }
  }

  startDiscovery() {
    if (this.discoveryPort <= 0 || this.discoveryPort > 65535) return
    try {
      const udp = dgram.createSocket({ type: 'udp4', reuseAddr: true })
      this.udp = udp
      udp.on('error', () => { /* discovery is best-effort */ })
      udp.on('message', (buffer, rinfo) => {
        let message
        try { message = JSON.parse(buffer.toString('utf8')) } catch { return }
        if (!message || message.format !== DISCOVERY_QUERY_FORMAT || message.version !== DISCOVERY_VERSION) return
        const ad = this.advertisement()
        try { udp.send(JSON.stringify(ad), rinfo.port, rinfo.address) } catch { /* ignore */ }
      })
      udp.bind(this.discoveryPort, '0.0.0.0')
      const broadcast = () => {
        const ad = this.advertisement()
        const payload = Buffer.from(JSON.stringify(ad), 'utf8')
        for (const target of ['255.255.255.255', '127.0.0.1']) {
          try { udp.send(payload, this.discoveryPort, target) } catch { /* ignore */ }
        }
      }
      this.adTimer = setInterval(broadcast, 2000)
      this.adTimer.unref?.()
      broadcast()
    } catch {
      this.udp = null
    }
  }

  advertisement() {
    const rooms = []
    for (const room of this.rooms.values()) {
      rooms.push({
        code: room.code,
        room_name: room.room_name || '',
        host_name: room.players.find((p) => p.role === 'host')?.name || '',
        has_password: room.password_hash !== null,
        players: room.players.filter((p) => p.connected).length,
        max_players: room.max_players,
      })
    }
    return {
      format: DISCOVERY_FORMAT,
      version: DISCOVERY_VERSION,
      service: 'piggy-room',
      server_version: 'dsh-pet-live2d-lan/3.7.0-lan.4',
      instance: this.instance,
      addr: this.advertiseAddress,
      port: this.port,
      tls: false,
      rooms,
      sent_at_ms: now(),
    }
  }

  accept(socket) {
    if (this.closed) { socket.destroy(); return }
    const conn = {
      id: ++this.nextConn,
      socket,
      buffer: '',
      phase: 'new',
      member: null,
      helloAt: now(),
      helloTimer: null,
    }
    this.connections.add(conn)
    const helloTimer = setTimeout(() => {
      if (conn.phase === 'new') socket.destroy()
    }, 10000)
    helloTimer.unref?.()
    conn.helloTimer = helloTimer
    socket.setEncoding('utf8')
    socket.setKeepAlive(true, 30000)
    socket.on('data', (chunk) => { this.onData(conn, chunk) })
    socket.on('error', () => { /* close handler cleans up */ })
    socket.on('close', () => { this.onClose(conn) })
  }

  onData(conn, chunk) {
    try {
      conn.buffer += chunk
      if (Buffer.byteLength(conn.buffer, 'utf8') > MAX_FRAME_BYTES * 4) {
        sendFrame(conn.socket, errorFrame(undefined, fail('FRAME_TOO_LARGE')))
        conn.socket.destroy()
        return
      }
      let index
      while ((index = conn.buffer.indexOf('\n')) !== -1) {
        const line = conn.buffer.slice(0, index)
        conn.buffer = conn.buffer.slice(index + 1)
        if (Buffer.byteLength(line, 'utf8') > MAX_FRAME_BYTES) {
          sendFrame(conn.socket, errorFrame(undefined, fail('FRAME_TOO_LARGE')))
          conn.socket.destroy()
          return
        }
        if (line.trim() === '') continue
        this.handleLine(conn, line)
        if (conn.socket.destroyed) return
      }
    } catch (error) {
      sendFrame(conn.socket, errorFrame(undefined, fail('INTERNAL', String(error && error.message ? error.message : error))))
    }
  }

  handleLine(conn, line) {
    let frame
    try { frame = JSON.parse(line) } catch {
      sendFrame(conn.socket, errorFrame(undefined, fail('MALFORMED_FRAME')))
      conn.socket.destroy()
      return
    }
    if (!frame || typeof frame !== 'object' || typeof frame.op !== 'string') {
      sendFrame(conn.socket, errorFrame(undefined, fail('MALFORMED_FRAME')))
      conn.socket.destroy()
      return
    }
    const re = Number.isInteger(frame.id) ? frame.id : undefined
      const data = frame.data && typeof frame.data === 'object' ? frame.data : {}
    try {
      if (frame.op === 'hello') {
        if (conn.phase !== 'new') throw fail('ALREADY_HELLO')
        if (data.proto !== PROTO) {
          sendFrame(conn.socket, errorFrame(re, fail('UNSUPPORTED_PROTOCOL')))
          conn.socket.destroy()
          return
        }
        conn.phase = 'idle'
        clearTimeout(conn.helloTimer)
        sendFrame(conn.socket, {
          op: 'welcome',
          data: {
            proto: PROTO,
            server: { name: 'piggy-room', version: '0.1.0' },
            session: randomBytes(4).toString('hex'),
            limits: {
              max_players: DEFAULT_MAX_PLAYERS,
              frame_bytes: MAX_FRAME_BYTES,
              idle_timeout_ms: 90000,
              rate: { capacity: 20, refill_per_sec: 10 },
            },
          },
        })
        return
      }
      if (conn.phase === 'new') {
        sendFrame(conn.socket, errorFrame(re, fail('NOT_HELLO')))
        conn.socket.destroy()
        return
      }
      if (frame.op === 'ping') {
        sendFrame(conn.socket, okFrame(re, { pong: true, now_ms: now() }))
        return
      }
      this.sweep()
      let result
      switch (frame.op) {
        case 'create': result = this.handleCreate(conn, data); break
        case 'join': result = this.handleJoin(conn, data); break
        case 'state': result = this.handleState(conn, data); break
        case 'leave': result = this.handleLeave(conn, data); break
        case 'pose': result = this.handlePose(conn, data); break
        case 'status': result = this.handleStatus(conn, data); break
        case 'rps': result = this.handleRps(conn, data); break
        case 'battle': result = this.handleBattle(conn, data); break
        case 'card': result = this.handleCard(conn, data); break
        case 'chat': result = this.handleChat(conn, data); break
        case 'interact': result = this.handleInteract(conn, data); break
        default: throw fail('UNKNOWN_COMMAND')
      }
      sendFrame(conn.socket, okFrame(re, result))
    } catch (error) {
      if (error instanceof LanError) {
        sendFrame(conn.socket, errorFrame(re, error))
      } else {
        sendFrame(conn.socket, errorFrame(re, fail('INTERNAL')))
      }
    }
  }

  memberOf(conn) {
    if (conn.member === null) return null
    const room = this.rooms.get(conn.member.code)
    if (room === undefined) return null
    const player = room.players.find((p) => p.player_id === conn.member.playerId)
    if (player === undefined) return null
    return { room, player }
  }

  authorizeActive(data, conn) {
    const code = normalizeRoomCode(data.code)
    if (code === null) throw fail('BAD_ROOM_CODE')
    const token = typeof data.token === 'string' ? data.token : ''
    const record = token ? this.tokens.get(tokenHash(token)) : undefined
    if (record === undefined) throw fail('UNAUTHORIZED')
    if (record.consumed) throw fail('TOKEN_CONSUMED')
    if (record.code !== code) throw fail('TOKEN_ROOM_MISMATCH')
    const room = this.rooms.get(code)
    if (room === undefined) throw fail('UNKNOWN_ROOM')
    const player = room.players.find((p) => p.seat === record.seat)
    if (player === undefined) throw fail('NOT_IN_ROOM')
    if (player.connId !== conn.id) throw fail('TOKEN_IN_USE')
    return { room, player }
  }

  handleCreate(conn, data) {
    if (this.memberOf(conn) !== null) throw fail('ALREADY_IN_ROOM')
    if (this.rooms.size >= 256) throw fail('ROOM_LIMIT')
    const name = validateName(data.player && data.player.name)
    const maxPlayers = Number.isInteger(data.max_players) ? data.max_players : DEFAULT_MAX_PLAYERS
    if (maxPlayers < 2 || maxPlayers > 4) throw fail('BAD_REQUEST', 'max_players must be 2..4')
    let code = generateRoomCode()
    for (let i = 0; i < 16 && this.rooms.has(code); i += 1) code = generateRoomCode()
    const token = newToken()
    const hash = passwordHash(data.password)
    const player = {
      player_id: String(++this.nextPlayer).padStart(8, '0'),
      name,
      seat: 0,
      role: 'host',
      connected: true,
      joined_at_ms: now(),
      token_hash: tokenHash(token),
      connId: conn.id,
      disconnected_at_ms: null,
      pig: null,
      status: '',
    }
    const room = {
      code,
      created_at_ms: now(),
      seq: 1,
      host: player.player_id,
      players: [player],
      max_players: maxPlayers,
      password_hash: hash,
      room_name: typeof data.room_name === 'string' ? data.room_name.trim().slice(0, 24) : '',
    }
    this.rooms.set(code, room)
    this.tokens.set(tokenHash(token), { code, seat: 0, consumed: false, player_id: player.player_id, name })
    conn.member = { code, playerId: player.player_id, tokenHash: tokenHash(token) }
    conn.phase = 'room'
    return { room: roomView(room), you: { player_id: player.player_id, seat: 0, role: 'host', token } }
  }

  handleJoin(conn, data) {
    if (this.memberOf(conn) !== null) throw fail('ALREADY_IN_ROOM')
    const code = normalizeRoomCode(data.code)
    if (code === null) throw fail('BAD_ROOM_CODE')
    const room = this.rooms.get(code)
    if (room === undefined) throw fail('UNKNOWN_ROOM')
    const providedToken = typeof data.token === 'string' && data.token !== '' ? data.token : null
    if (providedToken !== null) {
      const record = this.tokens.get(tokenHash(providedToken))
      if (record === undefined) throw fail('UNAUTHORIZED')
      if (record.consumed) throw fail('TOKEN_CONSUMED')
      if (record.code !== code) throw fail('TOKEN_ROOM_MISMATCH')
      const player = room.players.find((p) => p.seat === record.seat)
      if (player === undefined) throw fail('NOT_IN_ROOM')
      if (player.connected && player.connId !== conn.id) throw fail('TOKEN_IN_USE')
      player.connected = true
      player.connId = conn.id
      player.disconnected_at_ms = null
      room.seq += 1
      conn.member = { code, playerId: player.player_id, tokenHash: tokenHash(providedToken) }
      conn.phase = 'room'
      return {
        room: roomView(room),
        you: { player_id: player.player_id, seat: player.seat, role: player.role },
        ...(room.card ? { card: this.cardView(room.card, player.player_id) } : {}),
      }
    }
    if (room.password_hash !== null) {
      const given = typeof data.password === 'string' ? data.password.trim() : ''
      if (given === '' || tokenHash(given) !== room.password_hash) throw fail('BAD_PASSWORD')
    }
    const name = validateName(data.player && data.player.name)
    if (room.players.some((p) => p.name === name)) throw fail('NAME_TAKEN')
    if (room.players.length >= room.max_players) throw fail('ROOM_FULL')
    let seat = 0
    while (room.players.some((p) => p.seat === seat)) seat += 1
    if (seat >= room.max_players) throw fail('ROOM_FULL')
    const token = newToken()
    const player = {
      player_id: String(++this.nextPlayer).padStart(8, '0'),
      name,
      seat,
      role: 'guest',
      connected: true,
      joined_at_ms: now(),
      token_hash: tokenHash(token),
      connId: conn.id,
      disconnected_at_ms: null,
      pig: null,
      status: '',
    }
    room.players.push(player)
    room.seq += 1
    this.tokens.set(tokenHash(token), { code, seat, consumed: false, player_id: player.player_id, name })
    conn.member = { code, playerId: player.player_id, tokenHash: tokenHash(token) }
    conn.phase = 'room'
    // 给房间里的其他连接推 player_joined（含更新后的房间快照）
    const event = { type: 'player_joined', room: roomView(room), player: publicPlayer(player) }
    for (const other of this.connections) {
      if (other === conn || other.member === null || other.member.code !== room.code) continue
      sendFrame(other.socket, eventFrame(event))
    }
    return {
      room: roomView(room),
      you: { player_id: player.player_id, seat, role: 'guest', token },
      ...(room.card ? { card: this.cardView(room.card, player.player_id) } : {}),
    }
  }

  handleState(conn, data) {
    const code = normalizeRoomCode(data.code)
    if (code === null) throw fail('BAD_ROOM_CODE')
    const token = typeof data.token === 'string' ? data.token : ''
    const record = token ? this.tokens.get(tokenHash(token)) : undefined
    if (record === undefined) throw fail('UNAUTHORIZED')
    if (record.consumed) throw fail('TOKEN_CONSUMED')
    if (record.code !== code) throw fail('TOKEN_ROOM_MISMATCH')
    if (conn.member !== null && conn.member.code !== code) throw fail('ALREADY_IN_ROOM')
    const room = this.rooms.get(code)
    if (room === undefined) throw fail('UNKNOWN_ROOM')
    const player = room.players.find((p) => p.seat === record.seat)
    if (player === undefined) throw fail('NOT_IN_ROOM')
    if (player.connected && player.connId !== conn.id) throw fail('TOKEN_IN_USE')
    if (!player.connected) {
      player.connected = true
      player.connId = conn.id
      player.disconnected_at_ms = null
      room.seq += 1
    }
    conn.member = { code, playerId: player.player_id, tokenHash: tokenHash(token) }
    conn.phase = 'room'
    return {
      room: roomView(room),
      you: { player_id: player.player_id, seat: player.seat, role: player.role },
      ...(room.card ? { card: this.cardView(room.card, player.player_id) } : {}),
    }
  }

  handleLeave(conn, data) {
    const code = normalizeRoomCode(data.code)
    if (code === null) throw fail('BAD_ROOM_CODE')
    const token = typeof data.token === 'string' ? data.token : ''
    const record = token ? this.tokens.get(tokenHash(token)) : undefined
    if (record === undefined) throw fail('UNAUTHORIZED')
    if (record.consumed) throw fail('TOKEN_CONSUMED')
    if (record.code !== code) throw fail('TOKEN_ROOM_MISMATCH')
    if (conn.member !== null && conn.member.code !== code) throw fail('ALREADY_IN_ROOM')
    const room = this.rooms.get(code)
    if (room === undefined) throw fail('UNKNOWN_ROOM')
    const index = room.players.findIndex((p) => p.seat === record.seat)
    if (index === -1) throw fail('NOT_IN_ROOM')
    const removed = room.players.splice(index, 1)[0]
    record.consumed = true
    room.seq += 1
    conn.member = null
    conn.phase = 'idle'
    if (removed.role === 'host') {
      this.closeRoom(code, 'host_left')
      return { code, left: true, room_closed: true }
    }
    if (room.players.length === 0) {
      this.rooms.delete(code)
      return { code, left: true, room_closed: false }
    }
    const view = roomView(room)
    const event = { type: 'player_left', room: view, player: publicPlayer(removed) }
    this.cancelRpsFor(room, removed.player_id)
    this.cancelBattleFor(room, removed.player_id, 'left')
    this.cancelCardFor(room, removed.player_id, 'left')
    for (const other of this.connections) {
      if (other.member === null || other.member.code !== code) continue
      sendFrame(other.socket, eventFrame(event))
    }
    return { code, left: true, room_closed: false }
  }

  handlePose(conn, data) {
    const { room, player } = this.authorizeActive(data, conn)
    if (!data.pig || typeof data.pig !== 'object') throw fail('BAD_REQUEST', 'pig pose is invalid')
    player.pig = data.pig
    room.seq += 1
    return roomView(room)
  }

  // 自定义扩展（piggy 服务器不认识这个 op，会回 UNKNOWN_COMMAND，客户端静默忽略）：
  // 让房间里的同事看到“思考中/在跑工具/等批准/出错/完成”这类粗粒度状态。
  handleStatus(conn, data) {
    const { room, player } = this.authorizeActive(data, conn)
    const status = typeof data.status === 'string' ? data.status.trim() : ''
    if (status.length > 24) throw fail('BAD_REQUEST', 'status is too long')
    for (const ch of status) {
      const code = ch.codePointAt(0)
      if (code < 0x20 || code === 0x7f) throw fail('BAD_REQUEST', 'status contains control characters')
    }
    if (player.status === status) return {}
    player.status = status
    room.seq += 1
    this.broadcastEvent(room, {
      type: 'player_status',
      room: room.code,
      seq: room.seq,
      player_id: player.player_id,
      name: player.name,
      status,
    })
    return {}
  }

  handleRps(conn, data) {
    const { room, player } = this.authorizeActive(data, conn)
    const action = data.action
    if (action === 'invite') {
      const target = room.players.find((p) => p.player_id === data.target_player_id)
      if (target === undefined || target.player_id === player.player_id) throw fail('BAD_REQUEST', 'invalid rock-paper-scissors target')
      if (!target.connected) throw fail('BAD_REQUEST', 'target is offline')
      const choice = normalizeRpsChoice(data.choice)
      if (choice === null) throw fail('BAD_REQUEST', 'invalid rock-paper-scissors choice')
      if (room.rps !== undefined && room.rps !== null) throw fail('BAD_REQUEST', 'a rock-paper-scissors game is already running')
      const id = randomBytes(4).toString('hex')
      room.rps = {
        id,
        from_player_id: player.player_id,
        from_name: player.name,
        target_player_id: target.player_id,
        target_name: target.name,
        from_choice: choice,
        target_choice: null,
        phase: 'pending',
        created_at_ms: now(),
      }
      room.seq += 1
      this.broadcastEvent(room, {
        type: 'room_rps',
        room: room.code,
        seq: room.seq,
        id,
        phase: 'invited',
        from_player_id: player.player_id,
        from_name: player.name,
        target_player_id: target.player_id,
        target_name: target.name,
        at_ms: now(),
      })
      return {}
    }
    if (action === 'answer') {
      const game = room.rps
      if (game === undefined || game === null || game.phase !== 'pending') throw fail('BAD_REQUEST', 'no pending rock-paper-scissors game')
      if (game.target_player_id !== player.player_id) throw fail('BAD_REQUEST', 'not your challenge')
      const choice = normalizeRpsChoice(data.choice)
      if (choice === null) throw fail('BAD_REQUEST', 'invalid rock-paper-scissors choice')
      const winner = rpsWinner(game.from_choice, choice)
      game.target_choice = choice
      game.phase = 'done'
      room.seq += 1
      const result = {
        type: 'room_rps',
        room: room.code,
        seq: room.seq,
        id: game.id,
        phase: 'result',
        from_player_id: game.from_player_id,
        from_name: game.from_name,
        target_player_id: game.target_player_id,
        target_name: game.target_name,
        from_choice: game.from_choice,
        target_choice: game.target_choice,
        winner,
        at_ms: now(),
      }
      delete room.rps
      this.broadcastEvent(room, result)
      return {}
    }
    if (action === 'cancel') {
      const game = room.rps
      if (game === undefined || game === null || game.phase !== 'pending') throw fail('BAD_REQUEST', 'no pending rock-paper-scissors game')
      if (player.player_id !== game.from_player_id && player.player_id !== game.target_player_id) throw fail('BAD_REQUEST', 'cannot cancel this game')
      delete room.rps
      room.seq += 1
      this.broadcastEvent(room, {
        type: 'room_rps',
        room: room.code,
        seq: room.seq,
        id: game.id,
        phase: 'cancelled',
        from_player_id: game.from_player_id,
        from_name: game.from_name,
        target_player_id: game.target_player_id,
        target_name: game.target_name,
        at_ms: now(),
      })
      return {}
    }
    throw fail('BAD_REQUEST', 'unknown rock-paper-scissors action')
  }

  handleBattle(conn, data) {
    const { room, player } = this.authorizeActive(data, conn)
    const action = data.action
    if (action === 'invite') {
      const target = room.players.find((p) => p.player_id === data.target_player_id)
      if (target === undefined || target.player_id === player.player_id) throw fail('BAD_REQUEST', 'invalid battle target')
      if (!target.connected) throw fail('BAD_REQUEST', 'target is offline')
      if (room.battle !== undefined && room.battle !== null) throw fail('BAD_REQUEST', 'a pet battle is already running')
      if (room.card !== undefined && room.card !== null) throw fail('BAD_REQUEST', 'a card game is already running')
      const battle = {
        id: randomBytes(4).toString('hex'),
        from_player_id: player.player_id,
        from_name: player.name,
        target_player_id: target.player_id,
        target_name: target.name,
        phase: 'invited',
        round: 0,
        hp: {},
        moves: {},
        chosen: [],
        created_at_ms: now(),
        updated_at_ms: now(),
      }
      room.battle = battle
      room.seq += 1
      this.broadcastEvent(room, this.battleEvent(room, battle, { phase: 'invited' }))
      return {}
    }
    if (action === 'answer') {
      const battle = room.battle
      if (battle === undefined || battle === null || battle.phase !== 'invited') throw fail('BAD_REQUEST', 'no pending pet battle')
      if (battle.target_player_id !== player.player_id) throw fail('BAD_REQUEST', 'not your challenge')
      if (data.accept !== true) {
        room.battle = null
        room.seq += 1
        this.broadcastEvent(room, this.battleEvent(room, battle, { phase: 'cancelled', reason: 'declined' }))
        return {}
      }
      battle.phase = 'choosing'
      battle.round = 1
      battle.hp = { [battle.from_player_id]: BATTLE_MAX_HP, [battle.target_player_id]: BATTLE_MAX_HP }
      battle.moves = {}
      battle.chosen = []
      battle.updated_at_ms = now()
      room.seq += 1
      this.broadcastEvent(room, this.battleEvent(room, battle, { phase: 'choosing' }))
      return {}
    }
    if (action === 'choose') {
      const battle = room.battle
      if (battle === undefined || battle === null || battle.phase !== 'choosing') throw fail('BAD_REQUEST', 'no pet battle in progress')
      if (player.player_id !== battle.from_player_id && player.player_id !== battle.target_player_id) throw fail('BAD_REQUEST', 'not a battle player')
      if (battle.moves[player.player_id] !== undefined) throw fail('BAD_REQUEST', 'move already chosen')
      const move = normalizeBattleMove(data.move)
      if (move === null) throw fail('BAD_REQUEST', 'invalid battle move')
      battle.moves[player.player_id] = move
      battle.chosen = Object.keys(battle.moves)
      battle.updated_at_ms = now()
      if (battle.chosen.length < 2) {
        room.seq += 1
        this.broadcastEvent(room, this.battleEvent(room, battle, { phase: 'choosing' }))
        return {}
      }
      const a = battle.from_player_id
      const b = battle.target_player_id
      const moveA = battle.moves[a]
      const moveB = battle.moves[b]
      const dmgToA = Math.round(battleAttack(moveB) * (moveA === 'guard' ? 0.3 : 1))
      const dmgToB = Math.round(battleAttack(moveA) * (moveB === 'guard' ? 0.3 : 1))
      const healA = battleHeal(moveA)
      const healB = battleHeal(moveB)
      battle.hp[a] = Math.min(BATTLE_MAX_HP, Math.max(0, battle.hp[a] - dmgToA + healA))
      battle.hp[b] = Math.min(BATTLE_MAX_HP, Math.max(0, battle.hp[b] - dmgToB + healB))
      const completedRound = battle.round
      let winner = null
      let finished = false
      if (battle.hp[a] <= 0 || battle.hp[b] <= 0 || completedRound >= BATTLE_MAX_ROUNDS) {
        finished = true
        winner = battle.hp[a] === battle.hp[b] ? 'tie' : (battle.hp[a] > battle.hp[b] ? 'from' : 'target')
        battle.phase = 'done'
      } else {
        battle.round = completedRound + 1
        battle.moves = {}
        battle.chosen = []
      }
      room.seq += 1
      this.broadcastEvent(room, this.battleEvent(room, battle, {
        phase: 'resolved',
        round: completedRound,
        moves: { [a]: moveA, [b]: moveB },
        damage: { [a]: dmgToA, [b]: dmgToB },
        heal: { [a]: healA, [b]: healB },
        finished,
        ...(finished ? { winner } : { next_round: battle.round }),
      }))
      if (finished) room.battle = null
      return {}
    }
    if (action === 'flee') {
      const battle = room.battle
      if (battle === undefined || battle === null || (battle.phase !== 'invited' && battle.phase !== 'choosing')) {
        throw fail('BAD_REQUEST', 'no pet battle to leave')
      }
      if (player.player_id !== battle.from_player_id && player.player_id !== battle.target_player_id) {
        throw fail('BAD_REQUEST', 'not a battle player')
      }
      room.battle = null
      if (battle.phase === 'invited') {
        room.seq += 1
        this.broadcastEvent(room, this.battleEvent(room, battle, { phase: 'cancelled', reason: 'cancelled' }))
        return {}
      }
      const winner = player.player_id === battle.from_player_id ? 'target' : 'from'
      room.seq += 1
      this.broadcastEvent(room, this.battleEvent(room, battle, {
        phase: 'resolved',
        round: battle.round,
        finished: true,
        winner,
        reason: 'fled',
        fled_by_player_id: player.player_id,
      }))
      return {}
    }
    throw fail('BAD_REQUEST', 'unknown pet battle action')
  }

  battleEvent(room, battle, extra = {}) {
    return {
      type: 'room_battle',
      room: room.code,
      seq: room.seq,
      id: battle.id,
      from_player_id: battle.from_player_id,
      from_name: battle.from_name,
      target_player_id: battle.target_player_id,
      target_name: battle.target_name,
      round: battle.round,
      hp: { ...battle.hp },
      chosen: [...battle.chosen],
      at_ms: now(),
      ...extra,
    }
  }

  cancelBattleFor(room, playerId, reason) {
    const battle = room.battle
    if (battle === undefined || battle === null) return
    if (playerId !== undefined && battle.from_player_id !== playerId && battle.target_player_id !== playerId) return
    room.battle = null
    room.seq += 1
    if (battle.phase === 'choosing') {
      const winner = playerId === undefined ? 'tie' : (playerId === battle.from_player_id ? 'target' : 'from')
      this.broadcastEvent(room, this.battleEvent(room, battle, {
        phase: 'resolved',
        round: battle.round,
        finished: true,
        winner,
        reason: reason || 'left',
        ...(playerId === undefined ? {} : { fled_by_player_id: playerId }),
      }))
      return
    }
    this.broadcastEvent(room, this.battleEvent(room, battle, { phase: 'cancelled', reason: reason || 'left' }))
  }

  handleCard(conn, data) {
    const { room, player } = this.authorizeActive(data, conn)
    const action = data.action
    if (action === 'invite') {
      const target = room.players.find((p) => p.player_id === data.target_player_id)
      if (target === undefined || target.player_id === player.player_id) throw fail('BAD_REQUEST', 'invalid card game target')
      if (!target.connected) throw fail('BAD_REQUEST', 'target is offline')
      if ((room.card !== undefined && room.card !== null) || (room.battle !== undefined && room.battle !== null)) {
        throw fail('BAD_REQUEST', 'a room game is already running')
      }
      room.card = {
        id: randomBytes(4).toString('hex'),
        from_player_id: player.player_id,
        from_name: player.name,
        target_player_id: target.player_id,
        target_name: target.name,
        names: { [player.player_id]: player.name, [target.player_id]: target.name },
        phase: 'invited',
        round: 0,
        hp: {},
        maxMana: {},
        mana: {},
        deck: {},
        hand: {},
        board: {},
        fatigue: {},
        ready: {},
        pending: {},
        pendingEffects: [],
        log: [],
        winner: null,
        reason: null,
        nextUid: 1,
        created_at_ms: now(),
        updated_at_ms: now(),
      }
      this.sendCardState(room)
      return {}
    }
    const game = room.card
    if (game === undefined || game === null) throw fail('BAD_REQUEST', 'no card game is running')
    if (player.player_id !== game.from_player_id && player.player_id !== game.target_player_id) {
      throw fail('BAD_REQUEST', 'only card game players may act')
    }
    if (action === 'answer') {
      if (game.phase !== 'invited') throw fail('BAD_REQUEST', 'no pending card game')
      if (game.target_player_id !== player.player_id) throw fail('BAD_REQUEST', 'not your challenge')
      if (data.accept !== true) {
        this.cancelCardFor(room, undefined, 'declined')
        return {}
      }
      this.startCardGame(game)
      game.updated_at_ms = now()
      this.sendCardState(room)
      return {}
    }
    if (action === 'flee') {
      if (player.player_id !== game.from_player_id && player.player_id !== game.target_player_id) {
        throw fail('BAD_REQUEST', 'not a card game player')
      }
      if (game.phase === 'invited') {
        this.cancelCardFor(room, undefined, 'cancelled')
        return {}
      }
      if (game.phase !== 'playing') throw fail('BAD_REQUEST', 'no card game in progress')
      const winner = player.player_id === game.from_player_id ? 'target' : 'from'
      this.finishCardGame(room, winner, 'fled')
      return {}
    }
    if (game.phase !== 'playing') throw fail('BAD_REQUEST', 'no card game in progress')
    const opponentId = player.player_id === game.from_player_id ? game.target_player_id : game.from_player_id
    if (action === 'ready') {
      if (game.ready[player.player_id] === true) throw fail('BAD_REQUEST', 'you are already ready')
      game.ready[player.player_id] = true
      game.updated_at_ms = now()
      if (game.ready[game.from_player_id] === true && game.ready[game.target_player_id] === true) {
        this.resolvePendingPlays(room, game)
        this.resolveCardRound(room, game)
      } else {
        this.sendCardState(room)
      }
      return {}
    }
    if (action === 'unready') {
      if (game.ready[player.player_id] !== true) throw fail('BAD_REQUEST', 'you are not ready')
      game.ready[player.player_id] = false
      game.updated_at_ms = now()
      this.sendCardState(room)
      return {}
    }
    if (game.ready[player.player_id] === true) throw fail('BAD_REQUEST', 'you are already ready')
    if (action === 'play') {
      const hand = game.hand[player.player_id]
      const index = hand.findIndex((card) => card.uid === data.card_uid)
      if (index === -1) throw fail('BAD_REQUEST', 'card is not in your hand')
      const card = hand[index]
      const def = CARD_DEFS[card.cardId]
      if (def === undefined) throw fail('BAD_REQUEST', 'unknown card')
      if (def.cost > game.mana[player.player_id]) throw fail('BAD_REQUEST', 'not enough mana')
      if (def.kind === 'minion' && game.board[player.player_id].length + game.pending[player.player_id].filter((p) => p.kind === 'minion').length >= CARD_MAX_BOARD) {
        throw fail('BAD_REQUEST', 'board is full')
      }
      hand.splice(index, 1)
      game.mana[player.player_id] -= def.cost
      game.pending[player.player_id].push({ cardId: def.cardId, kind: def.kind, uid: card.uid, cost: def.cost, target: 'hero', target_uid: null })
      game.log.push(game.names[player.player_id] + ' 准备使用 ' + def.icon + ' ' + def.name)
      game.updated_at_ms = now()
      game.log = game.log.slice(-12)
      this.sendCardState(room)
      return {}
    }
    if (action === 'target') {
      const attacker = game.board[player.player_id].find((m) => m.uid === data.attacker_uid)
      const pendingCard = game.pending[player.player_id].find((p) => p.uid === data.attacker_uid)
      if (attacker === undefined && pendingCard === undefined) throw fail('BAD_REQUEST', 'attacker is not on your board')
      const attackerDef = pendingCard === undefined ? cardDefOf(attacker.cardId) : cardDefOf(pendingCard.cardId)
      const canPendingCharge = pendingCard !== undefined && attackerDef !== undefined && Array.isArray(attackerDef.keywords) && attackerDef.keywords.includes('charge')
      if (attacker === undefined && !canPendingCharge) throw fail('BAD_REQUEST', 'this card cannot attack before resolution')
      if (attacker !== undefined && !attacker.canAttack) throw fail('BAD_REQUEST', 'attacker cannot attack')
      const taunts = game.board[opponentId].filter((m) => Array.isArray(m.keywords) && m.keywords.includes('taunt'))
      if (data.target === 'hero') {
        if (taunts.length > 0) throw fail('BAD_REQUEST', 'a taunt minion blocks the hero')
        if (pendingCard !== undefined) {
          pendingCard.target = 'hero'
          pendingCard.target_uid = null
        } else {
          attacker.target = 'hero'
          attacker.target_uid = null
        }
      } else if (data.target === 'minion') {
        const defender = game.board[opponentId].find((m) => m.uid === data.target_uid)
        if (defender === undefined) throw fail('BAD_REQUEST', 'target is not on the enemy board')
        if (taunts.length > 0 && !(Array.isArray(defender.keywords) && defender.keywords.includes('taunt'))) {
          throw fail('BAD_REQUEST', 'you must attack a taunt minion')
        }
        if (pendingCard !== undefined) {
          pendingCard.target = 'minion'
          pendingCard.target_uid = defender.uid
        } else {
          attacker.target = 'minion'
          attacker.target_uid = defender.uid
        }
      } else {
        throw fail('BAD_REQUEST', 'invalid attack target')
      }
      game.updated_at_ms = now()
      this.sendCardState(room)
      return {}
    }
    throw fail('BAD_REQUEST', 'unknown card game action')
  }

  startCardGame(game) {
    const a = game.from_player_id
    const b = game.target_player_id
    game.phase = 'playing'
    game.round = 0
    game.hp = { [a]: CARD_MAX_HP, [b]: CARD_MAX_HP }
    game.maxMana = { [a]: 0, [b]: 0 }
    game.mana = { [a]: 0, [b]: 0 }
    game.deck = { [a]: shuffleCards(CARD_DECK), [b]: shuffleCards(CARD_DECK) }
    game.hand = { [a]: [], [b]: [] }
    game.board = { [a]: [], [b]: [] }
    game.fatigue = { [a]: 0, [b]: 0 }
    game.ready = { [a]: false, [b]: false }
    game.pending = { [a]: [], [b]: [] }
    game.log = []
    game.started_at_ms = now()
    for (let i = 0; i < 3; i += 1) {
      this.drawCard(game, a)
      this.drawCard(game, b)
    }
    this.startCardRound(game)
  }

  resolvePendingPlays(room, game) {
    const effects = []
    for (const playerId of [game.from_player_id, game.target_player_id]) {
      const pending = Array.isArray(game.pending[playerId]) ? game.pending[playerId] : []
      game.pending[playerId] = []
      for (const play of pending) {
        const def = cardDefOf(play.cardId)
        if (def === undefined) continue
        if (def.kind === 'minion') {
          if (game.board[playerId].length >= CARD_MAX_BOARD) {
            game.log.push(def.icon + ' ' + def.name + ' 无法入场：场上已满')
            continue
          }
          const minion = this.createCardMinion(game, def.cardId)
          minion.uid = play.uid
          minion.target = play.target === 'minion' ? 'minion' : 'hero'
          minion.target_uid = play.target_uid ?? null
          game.board[playerId].push(minion)
          game.log.push(game.names[playerId] + ' 召唤了 ' + def.icon + ' ' + def.name)
          if (def.battlecry !== undefined) this.applyCardEffect(game, playerId, def.battlecry, { name: def.name, icon: def.icon }, effects, minion.uid)
        } else {
          game.log.push(game.names[playerId] + ' 使用了 ' + def.icon + ' ' + def.name)
          if (def.effect !== undefined) this.applyCardEffect(game, playerId, def.effect, { name: def.name, icon: def.icon }, effects, null)
        }
      }
    }
    game.log = game.log.slice(-12)
    game.pendingEffects = effects
    return effects
  }

  startCardRound(game) {
    const a = game.from_player_id
    const b = game.target_player_id
    game.round += 1
    for (const id of [a, b]) {
      game.maxMana[id] = Math.min(CARD_MAX_MANA, game.round)
      game.mana[id] = game.maxMana[id]
      for (const minion of game.board[id]) {
        minion.canAttack = true
        minion.target = 'hero'
        minion.target_uid = null
      }
      game.ready[id] = false
    }
    for (const id of [a, b]) {
      this.drawCard(game, id)
      if (game.hp[id] <= 0) break
    }
    if (game.hp[a] <= 0 || game.hp[b] <= 0) {
      game.phase = 'finished'
      if (game.hp[a] <= 0 && game.hp[b] <= 0) game.winner = 'tie'
      else game.winner = game.hp[a] <= 0 ? 'target' : 'from'
      game.reason = 'fatigue'
    }
  }

  createCardMinion(game, cardId) {
    const def = cardDefOf(cardId)
    const keywords = def !== undefined && Array.isArray(def.keywords) ? [...def.keywords] : []
    return {
      uid: 'm' + (game.nextUid += 1),
      cardId: def !== undefined ? def.cardId : cardId,
      name: def !== undefined ? def.name : cardId,
      icon: def !== undefined ? def.icon : '🐾',
      attack: def !== undefined ? def.attack : 1,
      health: def !== undefined ? def.health : 1,
      canAttack: keywords.includes('charge'),
      target: 'hero',
      target_uid: null,
      keywords,
      shield: keywords.includes('shield'),
    }
  }

  cardHpWinner(game) {
    const a = game.from_player_id
    const b = game.target_player_id
    const deadA = game.hp[a] <= 0
    const deadB = game.hp[b] <= 0
    if (!deadA && !deadB) return null
    if (deadA && deadB) return 'tie'
    return deadA ? 'target' : 'from'
  }

  damageMinion(game, minion, amount) {
    if (minion.shield === true) {
      minion.shield = false
      return 0
    }
    const before = minion.health
    minion.health = before - amount
    return Math.min(amount, Math.max(0, before))
  }

  applyCardEffect(game, playerId, effect, source, events, sourceUid) {
    if (effect === undefined || effect === null || typeof effect !== 'object') return
    const opponentId = playerId === game.from_player_id ? game.target_player_id : game.from_player_id
    const name = source && source.name ? source.name : '效果'
    const icon = source && source.icon ? source.icon : '✨'
    const pushEvent = (text) => {
      if (Array.isArray(events)) events.push({ type: 'effect', icon, name, text })
      game.log.push(icon + ' ' + name + '：' + text)
    }
    if (effect.type === 'damageHero') {
      const before = game.hp[opponentId]
      game.hp[opponentId] = Math.max(0, before - effect.value)
      pushEvent('对 ' + game.names[opponentId] + ' 造成 ' + (before - game.hp[opponentId]) + ' 点伤害')
    } else if (effect.type === 'healHero') {
      const before = game.hp[playerId]
      game.hp[playerId] = Math.min(CARD_MAX_HP, before + effect.value)
      pushEvent('恢复 ' + (game.hp[playerId] - before) + ' 点生命')
    } else if (effect.type === 'draw') {
      for (let i = 0; i < (effect.value || 1); i += 1) {
        this.drawCard(game, playerId)
        if (game.hp[playerId] <= 0) break
      }
      pushEvent('抽 ' + (effect.value || 1) + ' 张牌')
    } else if (effect.type === 'buffAllFriendly') {
      const targets = game.board[playerId].filter((m) => effect.excludeSelf !== true || m.uid !== sourceUid)
      if (targets.length === 0) {
        pushEvent('没有可强化的随从')
        return
      }
      for (const minion of targets) {
        minion.attack += effect.attack || 0
        minion.health += effect.health || 0
      }
      pushEvent('使 ' + targets.length + ' 个友方随从获得 +' + (effect.attack || 0) + '/+' + (effect.health || 0))
    } else if (effect.type === 'buffSelf') {
      const minion = game.board[playerId].find((m) => m.uid === sourceUid)
      if (minion === undefined) return
      minion.attack += effect.attack || 0
      minion.health += effect.health || 0
      pushEvent('获得 +' + (effect.attack || 0) + '/+' + (effect.health || 0))
    } else if (effect.type === 'aoeEnemy') {
      const amount = effect.value || 1
      for (const minion of game.board[opponentId]) this.damageMinion(game, minion, amount)
      pushEvent('对所有敌方随从造成 ' + amount + ' 点伤害')
      this.resolveDeaths(game, events)
    } else if (effect.type === 'summon') {
      const def = cardDefOf(effect.token)
      if (def === undefined) return
      let count = 0
      for (let i = 0; i < (effect.count || 1); i += 1) {
        if (game.board[playerId].length >= CARD_MAX_BOARD) break
        game.board[playerId].push(this.createCardMinion(game, effect.token))
        count += 1
      }
      pushEvent(count > 0 ? '召唤了 ' + count + ' 个 ' + (def.icon || '') + ' ' + def.name : '场上已满，无法召唤')
    }
  }

  resolveDeaths(game, events) {
    const deaths = []
    for (let guard = 0; guard < 30; guard += 1) {
      const dead = []
      for (const side of [game.from_player_id, game.target_player_id]) {
        const kept = []
        for (const minion of game.board[side]) {
          if (minion.health <= 0) dead.push({ side, minion })
          else kept.push(minion)
        }
        game.board[side] = kept
      }
      if (dead.length === 0) return deaths
      for (const entry of dead) {
        const def = cardDefOf(entry.minion.cardId)
        deaths.push({ uid: entry.minion.uid, cardId: entry.minion.cardId, side: entry.side === game.from_player_id ? 'from' : 'target', name: entry.minion.name, icon: entry.minion.icon })
        game.log.push(entry.minion.icon + ' ' + entry.minion.name + ' 阵亡')
        if (def !== undefined && def.deathrattle !== undefined) {
          this.applyCardEffect(game, entry.side, def.deathrattle, { name: def.name, icon: def.icon }, events, entry.minion.uid)
        }
      }
    }
    return deaths
  }

  resolveCardRound(room, game) {
    const a = game.from_player_id
    const b = game.target_player_id
    const completedRound = game.round
    const hpBefore = { [a]: game.hp[a], [b]: game.hp[b] }
    const events = Array.isArray(game.pendingEffects) ? game.pendingEffects.splice(0) : []
    const deaths = []
    const attacks = []
    for (const side of [a, b]) {
      const other = side === a ? b : a
      for (const attacker of game.board[side]) {
        if (attacker.canAttack !== true) continue
        const enemyBoard = game.board[other]
        const taunts = enemyBoard.filter((m) => Array.isArray(m.keywords) && m.keywords.includes('taunt'))
        let target = attacker.target === 'minion' ? enemyBoard.find((m) => m.uid === attacker.target_uid) || null : null
        if (taunts.length > 0 && (target === null || !taunts.includes(target))) target = taunts[0]
        attacks.push({
          side,
          other,
          attacker,
          damage: attacker.attack,
          lifesteal: Array.isArray(attacker.keywords) && attacker.keywords.includes('lifesteal'),
          targetType: target === null || target === undefined ? 'hero' : 'minion',
          targetUid: target === null || target === undefined ? null : target.uid,
          targetName: target === null || target === undefined ? game.names[other] : target.name,
          targetIcon: target === null || target === undefined ? '❤️' : target.icon,
        })
      }
    }
    for (const item of attacks) {
      const attacker = item.attacker
      const other = item.other
      attacker.canAttack = false
      const event = {
        type: 'attack',
        attacker_uid: attacker.uid,
        attacker_name: attacker.name,
        attacker_icon: attacker.icon,
        side: item.side === a ? 'from' : 'target',
        target: item.targetType,
        target_uid: item.targetUid,
        target_name: item.targetName,
        target_icon: item.targetIcon,
        damage: item.damage,
        killed: false,
        shielded: false,
      }
      if (item.targetType === 'minion') {
        const defender = game.board[other].find((m) => m.uid === item.targetUid)
        if (defender !== undefined) {
          const hadShield = defender.shield === true
          const applied = this.damageMinion(game, defender, item.damage)
          event.shielded = hadShield
          if (hadShield) event.damage = 0
          if (item.lifesteal && applied > 0) {
            const beforeHp = game.hp[item.side]
            game.hp[item.side] = Math.min(CARD_MAX_HP, beforeHp + applied)
            event.lifesteal = game.hp[item.side] - beforeHp
          }
          if (defender.health <= 0) event.killed = true
          if (defender.health > 0 && attacker.health > 0) {
            const counterHadShield = attacker.shield === true
            const counterApplied = this.damageMinion(game, attacker, defender.attack)
            events.push({
              type: 'attack',
              attacker_uid: defender.uid,
              attacker_name: defender.name,
              attacker_icon: defender.icon,
              side: item.side === a ? 'target' : 'from',
              target: 'minion',
              target_uid: attacker.uid,
              target_name: attacker.name,
              target_icon: attacker.icon,
              damage: counterHadShield ? 0 : defender.attack,
              shielded: counterHadShield,
              killed: attacker.health <= 0,
              counter: true,
              lifesteal: 0,
            })
            if (counterApplied === 0 && counterHadShield) attacker.shield = false
          }
        }
      } else {
        const beforeHp = game.hp[other]
        game.hp[other] = Math.max(0, beforeHp - item.damage)
        if (item.lifesteal && beforeHp > game.hp[other]) {
          const beforeHpSelf = game.hp[item.side]
          game.hp[item.side] = Math.min(CARD_MAX_HP, beforeHpSelf + (beforeHp - game.hp[other]))
          event.lifesteal = game.hp[item.side] - beforeHpSelf
        }
      }
      events.push(event)
    }
    deaths.push(...this.resolveDeaths(game, events))
    for (const side of [a, b]) {
      for (const minion of [...game.board[side]]) {
        if (minion.health <= 0) continue
        const def = cardDefOf(minion.cardId)
        if (def !== undefined && def.endRound !== undefined) {
          this.applyCardEffect(game, side, def.endRound, { name: def.name, icon: def.icon }, events, minion.uid)
        }
      }
    }
    deaths.push(...this.resolveDeaths(game, events))
    const summary = []
    for (const event of events) {
      if (event.type === 'attack') {
        summary.push(event.attacker_name + ' 攻击 ' + event.target_name + '，造成 ' + event.damage + ' 点伤害')
      } else if (event.type === 'effect') {
        summary.push(event.name + '：' + event.text)
      }
    }
    if (summary.length === 0) summary.push('双方都没有随从出手')
    game.log.push('第 ' + completedRound + ' 回合结算：' + summary.join('；'))
    game.log = game.log.slice(-12)
    game.ready[a] = false
    game.ready[b] = false
    let finished = false
    let winner = null
    const hpWinner = this.cardHpWinner(game)
    if (hpWinner !== null) {
      finished = true
      winner = hpWinner
      game.phase = 'finished'
      game.winner = winner
      game.reason = 'hp'
    } else {
      this.startCardRound(game)
      if (game.phase === 'finished') {
        finished = true
        winner = game.winner
        game.reason = 'fatigue'
      }
    }
    const resolution = {
      round: completedRound,
      at: now(),
      hp_before: hpBefore,
      hp_after: { [a]: game.hp[a], [b]: game.hp[b] },
      events,
      deaths,
      finished,
      winner: winner === undefined ? null : winner,
    }
    game.updated_at_ms = now()
    this.sendCardState(room, resolution)
    if (finished) room.card = null
  }

  drawCard(game, playerId) {
    const hand = game.hand[playerId]
    if (game.deck[playerId].length === 0) {
      game.fatigue[playerId] = (game.fatigue[playerId] || 0) + 1
      const damage = game.fatigue[playerId]
      game.hp[playerId] = Math.max(0, game.hp[playerId] - damage)
      game.log.push(game.names[playerId] + ' 的牌库空了，受到 ' + damage + ' 点疲劳伤害')
      return
    }
    const cardId = game.deck[playerId].pop()
    if (hand.length >= CARD_MAX_HAND) {
      game.log.push(game.names[playerId] + ' 的手牌已满，一张牌被挤掉了')
      return
    }
    hand.push({ uid: 'c' + (game.nextUid += 1), cardId })
  }

  cardView(game, viewerId, resolution) {
    const a = game.from_player_id
    const b = game.target_player_id
    const handCount = {}
    const deckCount = {}
    for (const id of [a, b]) {
      handCount[id] = game.hand && game.hand[id] ? game.hand[id].length : 0
      deckCount[id] = game.deck && game.deck[id] ? game.deck[id].length : 0
    }
    const boardOf = (id) => (game.board && game.board[id] ? game.board[id] : []).map((m) => {
      const def = cardDefOf(m.cardId)
      return {
        uid: m.uid, cardId: m.cardId, name: m.name, icon: m.icon,
        attack: m.attack, health: m.health, canAttack: m.canAttack === true,
        target: id === viewerId && m.target === 'minion' ? 'minion' : (id === viewerId ? 'hero' : null),
        target_uid: id === viewerId ? (m.target_uid ?? null) : null,
        keywords: Array.isArray(m.keywords) ? [...m.keywords] : [],
        shield: m.shield === true,
        text: def !== undefined && typeof def.text === 'string' ? def.text : '',
        hasBattlecry: def !== undefined && def.battlecry !== undefined,
        hasDeathrattle: def !== undefined && def.deathrattle !== undefined,
        hasEndRound: def !== undefined && def.endRound !== undefined,
      }
    })
    const pendingOf = (id) => (game.pending && Array.isArray(game.pending[id]) ? game.pending[id] : []).map((p) => {
      const def = cardDefOf(p.cardId)
      const keywords = def !== undefined && Array.isArray(def.keywords) ? [...def.keywords] : []
      return {
        uid: p.uid, cardId: p.cardId, name: def?.name || p.cardId, icon: def?.icon || '🃏',
        cost: p.cost, kind: p.kind, attack: def?.attack ?? null, health: def?.health ?? null,
        keywords, canAttack: keywords.includes('charge'),
        target: id === viewerId ? (p.target === 'minion' ? 'minion' : 'hero') : null,
        target_uid: id === viewerId ? (p.target_uid ?? null) : null,
        text: typeof def?.text === 'string' ? def.text : '',
      }
    })
    const view = {
      type: 'room_card',
      id: game.id,
      from_player_id: a,
      from_name: game.from_name,
      target_player_id: b,
      target_name: game.target_name,
      phase: game.phase,
      round: game.round,
      hp: { ...(game.hp || {}) },
      maxMana: { ...(game.maxMana || {}) },
      mana: { ...(game.mana || {}) },
      ready: { ...(game.ready || {}) },
      pendingCount: {
        [a]: game.pending && Array.isArray(game.pending[a]) ? game.pending[a].length : 0,
        [b]: game.pending && Array.isArray(game.pending[b]) ? game.pending[b].length : 0,
      },
      handCount,
      deckCount,
      board: { [a]: boardOf(a), [b]: boardOf(b) },
      pending: { [a]: pendingOf(a), [b]: pendingOf(b) },
      log: Array.isArray(game.log) ? game.log.slice(-8) : [],
      resolution: resolution || null,
      winner: game.winner === undefined ? null : game.winner,
      reason: game.reason === undefined ? null : game.reason,
      hand: null,
    }
    if ((viewerId === a || viewerId === b) && game.hand && game.hand[viewerId]) {
      view.hand = game.hand[viewerId].map((card) => {
        const def = CARD_DEFS[card.cardId]
        return def ? { uid: card.uid, ...def } : { uid: card.uid, cardId: card.cardId, name: card.cardId, icon: '❔', cost: 0, kind: 'spell', text: '' }
      })
    }
    return view
  }

  sendCardState(room, resolution) {
    const game = room.card
    if (game === undefined || game === null) return
    room.seq += 1
    const at = now()
    for (const conn of this.connections) {
      if (conn.member === null || conn.member.code !== room.code) continue
      const view = this.cardView(game, conn.member.playerId, resolution)
      sendFrame(conn.socket, eventFrame({ ...view, room: room.code, seq: room.seq, at_ms: at }))
    }
  }

  finishCardGame(room, winner, reason) {
    const game = room.card
    if (game === undefined || game === null) return
    game.phase = 'finished'
    game.winner = winner
    game.reason = reason || null
    game.updated_at_ms = now()
    this.sendCardState(room)
    room.card = null
  }

  cancelCardFor(room, playerId, reason) {
    const game = room.card
    if (game === undefined || game === null) return
    if (playerId !== undefined && game.from_player_id !== playerId && game.target_player_id !== playerId) return
    if (game.phase === 'playing') {
      const a = game.from_player_id
      const b = game.target_player_id
      let winner
      if (playerId === undefined) {
        if (game.hp[a] === game.hp[b]) winner = 'tie'
        else winner = game.hp[a] > game.hp[b] ? 'from' : 'target'
      } else {
        winner = playerId === a ? 'target' : 'from'
      }
      this.finishCardGame(room, winner, reason || 'left')
      return
    }
    room.card = null
    room.seq += 1
    const at = now()
    for (const conn of this.connections) {
      if (conn.member === null || conn.member.code !== room.code) continue
      sendFrame(conn.socket, eventFrame({
        type: 'room_card', room: room.code, seq: room.seq, id: game.id,
        phase: 'cancelled', reason: reason || 'left', at_ms: at,
      }))
    }
  }

  cancelRpsFor(room, playerId) {
    const game = room.rps
    if (game === undefined || game === null || game.phase !== 'pending') return
    if (playerId !== undefined && game.from_player_id !== playerId && game.target_player_id !== playerId) return
    delete room.rps
    room.seq += 1
    this.broadcastEvent(room, {
      type: 'room_rps',
      room: room.code,
      seq: room.seq,
      id: game.id,
      phase: 'cancelled',
      from_player_id: game.from_player_id,
      from_name: game.from_name,
      target_player_id: game.target_player_id,
      target_name: game.target_name,
      at_ms: now(),
    })
  }

  handleChat(conn, data) {
    const { room, player } = this.authorizeActive(data, conn)
    const text = boundedText(data.text, MAX_TEXT)
    const emote = boundedText(data.emote, MAX_EMOTE)
    if (text === null && emote === null) throw fail('BAD_REQUEST', 'chat requires text or an emote')
    room.seq += 1
    const event = {
      type: 'room_chat',
      room: room.code,
      seq: room.seq,
      from_player_id: player.player_id,
      from_name: player.name,
      text,
      emote,
      at_ms: now(),
    }
    this.broadcastEvent(room, event)
    return {}
  }

  handleInteract(conn, data) {
    const { room, player } = this.authorizeActive(data, conn)
    const kind = KIND_ALIASES[data.kind]
    if (kind === undefined) throw fail('BAD_REQUEST', 'unknown interaction kind')
    const target = room.players.find((p) => p.player_id === data.target_player_id)
    if (target === undefined) throw fail('BAD_REQUEST', 'target is not in the room')
    if (target.player_id === player.player_id && kind !== 'wave') throw fail('BAD_REQUEST', 'interaction requires another player')
    const itemId = data.item_id === undefined || data.item_id === null ? null : boundedText(data.item_id, 32)
    const itemName = data.item_name === undefined || data.item_name === null ? null : boundedText(data.item_name, 24)
    room.seq += 1
    const event = {
      type: 'room_interact',
      room: room.code,
      seq: room.seq,
      from_player_id: player.player_id,
      from_name: player.name,
      target_player_id: target.player_id,
      target_name: target.name,
      kind,
      item_id: itemId,
      item_name: itemName,
      at_ms: now(),
    }
    this.broadcastEvent(room, event)
    return {}
  }

  broadcastEvent(room, event) {
    for (const conn of this.connections) {
      if (conn.member === null || conn.member.code !== room.code) continue
      sendFrame(conn.socket, eventFrame(event))
    }
  }

  closeRoom(code, reason) {
    const room = this.rooms.get(code)
    if (room === undefined) return
    for (const p of room.players) {
      const record = this.tokens.get(p.token_hash)
      if (record !== undefined) record.consumed = true
    }
    const event = { type: 'room_closed', code, reason }
    for (const conn of this.connections) {
      if (conn.member === null || conn.member.code !== code) continue
      sendFrame(conn.socket, eventFrame(event))
    }
    this.rooms.delete(code)
  }

  onClose(conn) {
    clearTimeout(conn.helloTimer)
    this.connections.delete(conn)
    const member = this.memberOf(conn)
    if (member === null) return
    const { room, player } = member
    player.connected = false
    player.connId = null
    player.disconnected_at_ms = now()
    conn.member = null
    this.cancelRpsFor(room, player.player_id)
    this.cancelBattleFor(room, player.player_id, 'disconnected')
    room.seq += 1
    const event = { type: 'player_left', room: roomView(room), player: publicPlayer(player) }
    for (const other of this.connections) {
      if (other.member === null || other.member.code !== room.code) continue
      sendFrame(other.socket, eventFrame(event))
    }
    const timer = setTimeout(() => this.expireDisconnected(room.code, player.player_id), RECONNECT_GRACE_MS)
    timer.unref?.()
  }

  expireDisconnected(code, playerId) {
    const room = this.rooms.get(code)
    if (room === undefined) return
    const index = room.players.findIndex((p) => p.player_id === playerId && p.connected === false)
    if (index === -1) return
    const removed = room.players.splice(index, 1)[0]
    recordConsume(this.tokens, removed)
    if (removed.role === 'host') {
      this.closeRoom(code, 'host_timeout')
      return
    }
    if (room.players.length === 0) {
      this.rooms.delete(code)
      return
    }
    this.cancelRpsFor(room, removed.player_id)
    this.cancelBattleFor(room, removed.player_id, 'timeout')
    this.cancelCardFor(room, removed.player_id, 'timeout')
    room.seq += 1
    const event = { type: 'player_left', room: roomView(room), player: publicPlayer(removed) }
    for (const conn of this.connections) {
      if (conn.member === null || conn.member.code !== code) continue
      sendFrame(conn.socket, eventFrame(event))
    }
  }

  sweep() {
    const cutoff = now() - RECONNECT_GRACE_MS
    for (const room of [...this.rooms.values()]) {
      if (room.rps && room.rps.phase === 'pending' && now() - room.rps.created_at_ms > 60000) {
        this.cancelRpsFor(room, room.rps.from_player_id)
      }
      if (room.battle) {
        const battle = room.battle
        if (battle.phase === 'invited' && now() - battle.created_at_ms > BATTLE_INVITE_TTL_MS) {
          this.cancelBattleFor(room, undefined, 'timeout')
        } else if (battle.phase === 'choosing' && now() - battle.updated_at_ms > BATTLE_TURN_TTL_MS) {
          this.cancelBattleFor(room, undefined, 'timeout')
        }
      }
      if (room.card) {
        const cardGame = room.card
        if (cardGame.phase === 'invited' && now() - cardGame.created_at_ms > 60000) {
          this.cancelCardFor(room, undefined, 'timeout')
        } else if (cardGame.phase === 'playing' && now() - cardGame.updated_at_ms > CARD_TURN_TTL_MS) {
          this.cancelCardFor(room, undefined, 'timeout')
        }
      }
      const expired = room.players.filter((p) => p.connected === false && p.disconnected_at_ms !== null && p.disconnected_at_ms < cutoff)
      for (const p of expired) {
        this.expireDisconnected(room.code, p.player_id)
      }
    }
  }

  async stop() {
    if (this.closed) return
    this.closed = true
    if (this.sweepTimer !== null) {
      clearInterval(this.sweepTimer)
      this.sweepTimer = null
    }
    if (this.adTimer !== null) {
      clearInterval(this.adTimer)
      this.adTimer = null
    }
    try { this.udp?.close() } catch { /* ignore */ }
    this.udp = null
    try { this.server?.close() } catch { /* ignore */ }
    for (const conn of [...this.connections]) {
      try { conn.socket.destroy() } catch { /* ignore */ }
    }
    this.connections.clear()
    this.rooms.clear()
    this.tokens.clear()
  }
}

function recordConsume(tokens, player) {
  const record = tokens.get(player.token_hash)
  if (record !== undefined) record.consumed = true
}

/** NDJSON 客户端：hello → 请求/响应 + 服务端事件。 */
class RoomConnection {
  constructor({ onEvent, onClose, clientVersion }) {
    this.onEvent = onEvent
    this.onClose = onClose
    this.clientVersion = clientVersion || '3.7.0-lan.4'
    this.socket = null
    this.buffer = ''
    this.pending = new Map()
    this.nextId = 1
    this.welcome = null
    this.closed = false
    this.welcomeWaiter = null
  }

  connect(host, port, timeoutMs = 8000) {
    return new Promise((resolve, reject) => {
      if (this.socket !== null) { reject(new Error('already connected')); return }
      let settled = false
      const done = (error) => {
        if (settled) return
        settled = true
        clearTimeout(timer)
        if (error) reject(error)
        else resolve()
      }
      const timer = setTimeout(() => {
        try { this.socket?.destroy() } catch { /* ignore */ }
        done(new Error('连接超时'))
      }, timeoutMs)
      const socket = net.createConnection({ host, port })
      this.socket = socket
      socket.setEncoding('utf8')
      socket.setNoDelay(true)
      socket.on('connect', () => {
        this.welcomeWaiter = done
        this.send({ op: 'hello', data: { proto: PROTO, client: { name: 'dsh-pet-live2d', version: this.clientVersion, instance: randomBytes(4).toString('hex') } } })
      })
      socket.on('data', (chunk) => this.onData(chunk))
      socket.on('error', (error) => {
        if (this.welcomeWaiter !== null) {
          this.welcomeWaiter(new Error('连接失败：' + (error.code || error.message)))
          this.welcomeWaiter = null
        }
      })
      socket.on('close', () => {
        this.closed = true
        try { socket.destroy() } catch { /* ignore */ }
        if (this.socket === socket) this.socket = null
        if (this.welcomeWaiter !== null) {
          this.welcomeWaiter(new Error('连接已关闭'))
          this.welcomeWaiter = null
        }
        for (const { reject: rejectPending, timer: pendingTimer } of this.pending.values()) {
          clearTimeout(pendingTimer)
          rejectPending(new Error('连接已关闭'))
        }
        this.pending.clear()
        if (!settled) done(new Error('连接已关闭'))
        this.onClose?.()
      })
    })
  }

  onData(chunk) {
    this.buffer += chunk
    let index
    while ((index = this.buffer.indexOf('\n')) !== -1) {
      const line = this.buffer.slice(0, index)
      this.buffer = this.buffer.slice(index + 1)
      if (line.trim() === '') continue
      let frame
      try { frame = JSON.parse(line) } catch { continue }
      if (!frame || typeof frame !== 'object') continue
      if (frame.op === 'welcome') {
        this.welcome = frame.data || {}
        if (this.welcomeWaiter !== null) {
          const waiter = this.welcomeWaiter
          this.welcomeWaiter = null
          waiter(null)
        }
        continue
      }
      if (frame.op === 'event') {
        try { this.onEvent?.(frame.data) } catch { /* ignore */ }
        continue
      }
      if ((frame.op === 'ok' || frame.op === 'error') && Number.isInteger(frame.re)) {
        const item = this.pending.get(frame.re)
        if (item === undefined) continue
        this.pending.delete(frame.re)
        clearTimeout(item.timer)
        if (frame.op === 'ok') item.resolve(frame.data || {})
        else {
          const data = frame.data || {}
          const err = new Error(data.message || data.code || 'request failed')
          err.code = data.code
          item.reject(err)
        }
      }
    }
  }

  send(frame) {
    if (this.socket === null || this.socket.destroyed) return false
    try { this.socket.write(JSON.stringify(frame) + '\n'); return true } catch { return false }
  }

  request(op, data, timeoutMs = 8000) {
    return new Promise((resolve, reject) => {
      if (this.socket === null || this.socket.destroyed) {
        const err = new Error('未连接房间')
        err.code = 'NOT_CONNECTED'
        reject(err)
        return
      }
      const id = this.nextId++
      const timer = setTimeout(() => {
        this.pending.delete(id)
        const err = new Error('请求超时')
        err.code = 'TIMEOUT'
        reject(err)
      }, timeoutMs)
      this.pending.set(id, { resolve, reject, timer })
      if (!this.send({ id, op, data: data || {} })) {
        clearTimeout(timer)
        this.pending.delete(id)
        const err = new Error('发送失败')
        err.code = 'SEND_FAILED'
        reject(err)
      }
    })
  }

  close() {
    this.closed = true
    const socket = this.socket
    this.socket = null
    try { socket?.destroy() } catch { /* ignore */ }
  }
}

export function errorToChinese(code, fallback) {
  const map = {
    MALFORMED_FRAME: '联机数据格式错误',
    FRAME_TOO_LARGE: '联机数据太大',
    NOT_HELLO: '联机握手尚未完成',
    ALREADY_HELLO: '联机握手已完成',
    RATE_LIMITED: '操作太频繁，请稍后再试',
    BAD_REQUEST: '请求参数不合法',
    UNKNOWN_ROOM: '房间不存在或已关闭',
    ROOM_FULL: '房间已满',
    BAD_ROOM_CODE: '房间码格式不正确（6 位字母数字）',
    UNAUTHORIZED: '房间凭证无效',
    TOKEN_ROOM_MISMATCH: '房间凭证不属于这个房间',
    TOKEN_CONSUMED: '房间凭证已失效',
    TOKEN_IN_USE: '该座位已在别处在线',
    ALREADY_IN_ROOM: '你已经在房间里了',
    NOT_IN_ROOM: '你还没加入房间',
    NAME_TAKEN: '房间里已有同名的人',
    BAD_PASSWORD: '房间密码不正确',
    UNSUPPORTED_PROTOCOL: '房间协议不兼容',
    ROOM_LIMIT: '房间数量已达上限',
    INTERNAL: '房间服务内部错误',
    NOT_CONNECTED: '尚未连接房间',
    TIMEOUT: '连接房间超时',
    SEND_FAILED: '发送失败',
    UNKNOWN_COMMAND: '房间服务不支持该操作',
  }
  return map[code] || fallback || '操作失败'
}

function parseAddress(text) {
  const value = String(text || '').trim()
  let host = ''
  let port = DEFAULT_TCP_PORT
  let rest = ''
  if (value.startsWith('[')) {
    const end = value.indexOf(']')
    if (end === -1) return null
    host = value.slice(1, end)
    rest = value.slice(end + 1)
  } else {
    const colon = value.indexOf(':')
    if (colon === -1) return null
    host = value.slice(0, colon)
    rest = value.slice(colon)
  }
  let match = /^(?::(\d+))?(?:\/(.*))?$/.exec(rest)
  if (match === null) return null
  if (match[1] !== undefined) {
    port = Number(match[1])
    if (!Number.isInteger(port) || port < 1 || port > 65535) return null
  }
  if (match[2] !== undefined) rest = match[2]
  return { host, port, code: match[2] !== undefined ? normalizeRoomCode(match[2]) : null }
}

/** 解析邀请串：piggy-room://host:port/CODE?token=...、host:port/CODE、host:port、6 位房间码。 */
export function parseInvite(raw) {
  const text = String(raw || '').trim()
  if (text === '') return null
  if (text.startsWith('piggy-room://')) {
    try {
      const url = new URL(text)
      const code = normalizeRoomCode(url.pathname.replace(/^\/+/, ''))
      const port = url.port ? Number(url.port) : DEFAULT_TCP_PORT
      if (!url.hostname || !Number.isInteger(port) || port < 1 || port > 65535) return null
      return { host: url.hostname, port, code, token: url.searchParams.get('token') || undefined }
    } catch {
      return null
    }
  }
  const codeOnly = normalizeRoomCode(text)
  if (codeOnly !== null) return { host: null, port: null, code: codeOnly, token: undefined }
  const parsed = parseAddress(text)
  if (parsed === null) return null
  if (parsed.host === '') return null
  return { host: parsed.host, port: parsed.port, code: parsed.code, token: undefined }
}

function discoverServers({ port = DEFAULT_DISCOVERY_PORT, timeoutMs = 900 } = {}) {
  return new Promise((resolve) => {
    let socket
    try {
      socket = dgram.createSocket({ type: 'udp4', reuseAddr: true })
    } catch {
      resolve([])
      return
    }
    const found = new Map()
    let finished = false
    const finish = () => {
      if (finished) return
      finished = true
      clearTimeout(timer)
      try { socket.close() } catch { /* ignore */ }
      resolve([...found.values()].sort((a, b) => String(a.addr + ':' + a.port).localeCompare(String(b.addr + ':' + b.port))))
    }
    const timer = setTimeout(finish, Math.max(100, Math.min(3000, timeoutMs)))
    socket.on('error', () => finish())
    socket.on('message', (buffer, rinfo) => {
      let packet
      try { packet = JSON.parse(buffer.toString('utf8')) } catch { return }
      if (!packet || packet.format !== DISCOVERY_FORMAT || packet.version !== DISCOVERY_VERSION) return
      if (packet.service !== 'piggy-room' || !packet.instance || !packet.addr || !Number.isInteger(packet.port) || packet.port < 1) return
      const existing = found.get(packet.instance)
      if (existing === undefined || Number(packet.sent_at_ms || 0) > Number(existing.sent_at_ms || 0)) {
        packet.rooms = Array.isArray(packet.rooms) ? packet.rooms : []
        packet.source = rinfo.address
        found.set(packet.instance, packet)
      }
    })
    try {
      socket.bind(0, '0.0.0.0', () => {
        try { socket.setBroadcast(true) } catch { /* ignore */ }
        const query = Buffer.from(JSON.stringify({ format: DISCOVERY_QUERY_FORMAT, version: DISCOVERY_VERSION }), 'utf8')
        for (const target of ['255.255.255.255', '127.0.0.1']) {
          try { socket.send(query, port, target) } catch { /* ignore */ }
        }
      })
    } catch {
      finish()
    }
  })
}

/**
 * 联机服务：把宿主侧的房间服务/房间客户端包装成供 /api/live2d-pet/lan/* 使用的对象。
 */
export function createLanService(options = {}) {
  const service = {
    mode: 'idle',
    server: null,
    room: null,
    you: null,
    rps: null,
    battle: null,
    card: null,
    connection: { state: 'offline', error: null },
    events: [],
    cursor: 0,
    lastError: null,
  }
  const listeners = new Set()
  let client = null
  let hostServer = null
  let token = null
  let lastStatus = ''
  let rpsClearTimer = null
  let battleClearTimer = null
  let cardClearTimer = null
  let currentInvite = null
  let intentionalClose = false
  let reconnectTimer = null
  let reconnectAttempt = 0
  let disposed = false

  const notify = () => {
    for (const listener of [...listeners]) {
      try { listener() } catch { /* ignore */ }
    }
  }

  function stateView() {
    return {
      mode: service.mode,
      connection: service.connection.state,
      error: service.connection.error || service.lastError,
      server: service.server ? { address: service.server.address, port: service.server.port } : null,
      room: service.room,
      you: service.you,
      invite: currentInvite,
      rps: service.rps,
      battle: service.battle,
      card: service.card,
    }
  }

  function pushEvent(event) {
    service.cursor += 1
    service.events.push({ seq: service.cursor, event })
    if (service.events.length > MAX_EVENT_LOG) service.events.splice(0, service.events.length - MAX_EVENT_LOG)
  }

  function handleServerEvent(event) {
    if (!event || typeof event !== 'object') return
    if (event.type === 'room_rps' && service.room !== null && event.room === service.room.code) {
      if (event.phase === 'invited') {
        service.rps = {
          phase: 'invited',
          id: event.id,
          from_player_id: event.from_player_id,
          from_name: event.from_name,
          target_player_id: event.target_player_id,
          target_name: event.target_name,
          at_ms: event.at_ms,
        }
      } else if (event.phase === 'result') {
        service.rps = { ...event }
        if (rpsClearTimer !== null) clearTimeout(rpsClearTimer)
        const id = event.id
        rpsClearTimer = setTimeout(() => {
          rpsClearTimer = null
          if (service.rps !== null && service.rps.id === id) {
            service.rps = null
            notify()
          }
        }, 8000)
        rpsClearTimer.unref?.()
      } else if (event.phase === 'cancelled') {
        service.rps = null
        if (rpsClearTimer !== null) { clearTimeout(rpsClearTimer); rpsClearTimer = null }
      }
      pushEvent(event)
      notify()
      return
    }
    if (event.type === 'room_battle' && service.room !== null && event.room === service.room.code) {
      if (battleClearTimer !== null) { clearTimeout(battleClearTimer); battleClearTimer = null }
      if (event.phase === 'cancelled') {
        service.battle = null
      } else {
        service.battle = { ...event }
        if (event.phase === 'resolved' && event.finished === true) {
          const id = event.id
          battleClearTimer = setTimeout(() => {
            battleClearTimer = null
            if (service.battle !== null && service.battle.id === id) {
              service.battle = null
              notify()
            }
          }, 15000)
          battleClearTimer.unref?.()
        }
      }
      pushEvent(event)
      notify()
      return
    }
    if (event.type === 'room_card' && service.room !== null && event.room === service.room.code) {
      if (cardClearTimer !== null) { clearTimeout(cardClearTimer); cardClearTimer = null }
      if (event.phase === 'cancelled') {
        service.card = null
      } else {
        service.card = { ...event }
        if (event.phase === 'finished') {
          const id = event.id
          cardClearTimer = setTimeout(() => {
            cardClearTimer = null
            if (service.card !== null && service.card.id === id) {
              service.card = null
              notify()
            }
          }, 20000)
          cardClearTimer.unref?.()
        }
      }
      pushEvent(event)
      notify()
      return
    }
    if (event.type === 'player_status' && service.room !== null && event.room === service.room.code) {
      service.room = {
        ...service.room,
        players: service.room.players.map((p) => (p.player_id === event.player_id ? { ...p, status: event.status } : p)),
      }
      pushEvent(event)
      notify()
      return
    }
    if (event.type === 'room_closed') {
      service.rps = null
      if (rpsClearTimer !== null) { clearTimeout(rpsClearTimer); rpsClearTimer = null }
      service.battle = null
      if (battleClearTimer !== null) { clearTimeout(battleClearTimer); battleClearTimer = null }
      service.card = null
      if (cardClearTimer !== null) { clearTimeout(cardClearTimer); cardClearTimer = null }
      pushEvent(event)
      service.room = null
      service.you = null
      service.server = null
      service.mode = 'idle'
      currentInvite = null
      service.connection = { state: 'offline', error: null }
      if (reconnectTimer !== null) { clearTimeout(reconnectTimer); reconnectTimer = null }
      cleanupConnection(false)
      if (hostServer !== null) {
        const server = hostServer
        hostServer = null
        void server.stop()
      }
      notify()
      return
    }
    if (event.room && typeof event.room === 'object' && service.room !== null) {
      if (event.room.code === service.room.code) service.room = event.room
    }
    pushEvent(event)
    notify()
  }

  function cleanupConnection(closeHost) {
    intentionalClose = true
    if (client !== null) {
      const conn = client
      client = null
      conn.close()
    }
    if (closeHost && hostServer !== null) {
      const server = hostServer
      hostServer = null
      void server.stop()
    }
  }

  function makeClient() {
    const conn = new RoomConnection({
      clientVersion: '3.7.0-lan.4',
      onEvent: (event) => {
        if (client === conn) handleServerEvent(event)
      },
      onClose: () => {
        if (client !== conn) return
        client = null
        if (intentionalClose || disposed) return
        if (service.mode === 'idle') return
        beginReconnect()
      },
    })
    return conn
  }

  function beginReconnect() {
    if (disposed || service.mode === 'idle') return
    if (service.mode === 'hosting') {
      // 本机房间服务已经断开，通常意味着宿主正在退出或本地端口关闭，直接收尾
      service.connection = { state: 'offline', error: '本机房间服务已断开' }
      service.mode = 'idle'
      service.room = null
      service.you = null
      service.server = null
      currentInvite = null
      pushEvent({ type: 'room_closed', code: '', reason: 'local_closed' })
      notify()
      return
    }
    service.connection = { state: 'reconnecting', error: null }
    notify()
    reconnectAttempt = 0
    const tryAgain = async () => {
      if (disposed || service.mode !== 'joined' || currentInvite === null || token === null) return
      reconnectAttempt += 1
      const invite = currentInvite
      const conn = makeClient()
      client = conn
      try {
        await conn.connect(invite.host, invite.port, 5000)
        if (client !== conn) return
        const joined = await conn.request('join', { code: invite.code, token })
        if (client !== conn) return
        service.room = joined.room
        service.card = joined.card || null
        service.you = { player_id: joined.you.player_id, seat: joined.you.seat, role: joined.you.role }
        service.connection = { state: 'online', error: null }
        reconnectAttempt = 0
        syncStatus(conn)
        notify()
      } catch (error) {
        if (client === conn) {
          conn.close()
          client = null
        }
        if (disposed) return
        const code = error && error.code
        if (code === 'UNKNOWN_ROOM' || code === 'TOKEN_CONSUMED' || code === 'UNAUTHORIZED' || code === 'TOKEN_ROOM_MISMATCH' || reconnectAttempt >= 20) {
          service.connection = { state: 'offline', error: errorToChinese(code, error.message) }
          service.mode = 'idle'
          service.room = null
          service.you = null
          service.server = null
          currentInvite = null
          token = null
          notify()
          return
        }
        service.connection = { state: 'reconnecting', error: null }
        notify()
        reconnectTimer = setTimeout(() => { reconnectTimer = null; void tryAgain() }, 2000)
        reconnectTimer.unref?.()
      }
    }
    reconnectTimer = setTimeout(() => { reconnectTimer = null; void tryAgain() }, 1500)
    reconnectTimer.unref?.()
  }

  function resetToIdle() {
    service.mode = 'idle'
    service.room = null
    service.you = null
    service.rps = null
    service.battle = null
    service.card = null
    service.server = null
    service.connection = { state: 'offline', error: null }
    token = null
    currentInvite = null
    reconnectAttempt = 0
    if (reconnectTimer !== null) { clearTimeout(reconnectTimer); reconnectTimer = null }
    if (rpsClearTimer !== null) { clearTimeout(rpsClearTimer); rpsClearTimer = null }
    if (battleClearTimer !== null) { clearTimeout(battleClearTimer); battleClearTimer = null }
    if (cardClearTimer !== null) { clearTimeout(cardClearTimer); cardClearTimer = null }
    notify()
  }

  function lanError(error) {
    const code = error && error.code
    const message = errorToChinese(code, error && error.message ? error.message : undefined)
    const err = new Error(message)
    err.code = code || 'INTERNAL'
    return err
  }

  function syncStatus(conn) {
    if (conn === null || token === null || service.room === null) return
    void conn.request('status', { code: service.room.code, token, status: lastStatus }).catch(() => {})
  }

  const api = {
    snapshot(since = 0) {
      const from = Number.isFinite(since) && since > 0 ? since : 0
      return {
        ok: true,
        state: stateView(),
        cursor: service.cursor,
        events: service.events.filter((item) => item.seq > from),
      }
    },

    subscribe(listener) {
      listeners.add(listener)
      return () => listeners.delete(listener)
    },

    async discover(opts = {}) {
      const port = Number.isInteger(opts.port) && opts.port > 0 && opts.port <= 65535 ? opts.port : DEFAULT_DISCOVERY_PORT
      const timeoutMs = Number.isFinite(opts.timeoutMs) ? opts.timeoutMs : 900
      return discoverServers({ port, timeoutMs })
    },

    async create(input = {}) {
      if (service.mode !== 'idle') throw lanError(fail('ALREADY_IN_ROOM'))
      const name = validateName(input.name)
      try {
        const server = new PiggyRoomServer({
          advertiseAddress: input.advertiseAddress,
          discoveryPort: Number.isInteger(input.discoveryPort) ? input.discoveryPort : DEFAULT_DISCOVERY_PORT,
          preferredPort: Number.isInteger(input.preferredPort) ? input.preferredPort : DEFAULT_TCP_PORT,
        })
        await server.start()
        hostServer = server
        intentionalClose = false
        service.connection = { state: 'connecting', error: null }
        service.lastError = null
        service.mode = 'hosting'
        service.server = { address: server.advertiseAddress, port: server.port }
        service.room = null
        service.you = null
        token = null
        currentInvite = null
        notify()
        const conn = makeClient()
        client = conn
        await conn.connect('127.0.0.1', server.port, 8000)
        const created = await conn.request('create', {
          player: { name },
          max_players: Number.isInteger(input.maxPlayers) ? input.maxPlayers : DEFAULT_MAX_PLAYERS,
          ...(typeof input.password === 'string' && input.password.trim() !== '' ? { password: input.password } : {}),
          ...(typeof input.roomName === 'string' && input.roomName.trim() !== '' ? { room_name: input.roomName.trim() } : {}),
        })
        token = created.you.token
        service.room = created.room
        service.card = created.card || null
        service.you = { player_id: created.you.player_id, seat: created.you.seat, role: created.you.role }
        service.connection = { state: 'online', error: null }
        service.mode = 'hosting'
        currentInvite = { host: server.advertiseAddress, port: server.port, code: created.room.code }
        service.lastError = null
        syncStatus(conn)
        pushEvent({ type: 'local_created', room: created.room })
        notify()
        return stateView()
      } catch (error) {
        cleanupConnection(true)
        resetToIdle()
        throw lanError(error)
      }
    },

    async join(input = {}) {
      if (service.mode !== 'idle') throw lanError(fail('ALREADY_IN_ROOM'))
      let invite = parseInvite(input.input)
      const password = typeof input.password === 'string' && input.password.trim() !== '' ? input.password : undefined
      if (invite === null) throw new Error('邀请码或地址格式不正确')
      if (invite.host === null) {
        // 只给了房间码：去附近房间里找
        if (invite.code === null) throw new Error('邀请码或地址格式不正确')
        const found = await discoverServers({ port: DEFAULT_DISCOVERY_PORT, timeoutMs: 900 })
        let match = null
        for (const packet of found) {
          const room = (packet.rooms || []).find((r) => String(r.code).toUpperCase() === invite.code)
          if (room !== undefined) { match = packet; break }
        }
        if (match === null) throw new Error('附近没有找到该房间')
        invite = { host: match.addr, port: match.port, code: invite.code, token: undefined }
      }
      if (invite.code === null) throw new Error('请同时提供房间号，例如 192.168.1.10:47824/ABC234')
      try {
        intentionalClose = false
        service.connection = { state: 'connecting', error: null }
        service.lastError = null
        service.mode = 'joined'
        notify()
        const conn = makeClient()
        client = conn
        await conn.connect(invite.host, invite.port, 8000)
        const data = {
          code: invite.code,
          ...(invite.token ? { token: invite.token } : {}),
          ...(password ? { password } : {}),
        }
        if (invite.token === undefined) {
          if (input.name === undefined || String(input.name).trim() === '') throw new Error('请输入昵称')
          data.player = { name: validateName(input.name) }
        }
        const joined = await conn.request('join', data)
        token = joined.you.token || invite.token || null
        service.room = joined.room
        service.card = joined.card || null
        service.you = { player_id: joined.you.player_id, seat: joined.you.seat, role: joined.you.role }
        service.server = { address: invite.host, port: invite.port }
        service.connection = { state: 'online', error: null }
        service.mode = 'joined'
        currentInvite = { host: invite.host, port: invite.port, code: joined.room.code }
        service.lastError = null
        syncStatus(conn)
        notify()
        return stateView()
      } catch (error) {
        cleanupConnection(false)
        resetToIdle()
        throw lanError(error)
      }
    },

    async leave() {
      if (service.mode === 'idle') return stateView()
      const conn = client
      const room = service.room
      const wasHost = service.mode === 'hosting'
      if (conn !== null && room !== null && token !== null) {
        try { await conn.request('leave', { code: room.code, token }, 3000) } catch { /* best effort */ }
      }
      cleanupConnection(wasHost)
      resetToIdle()
      return stateView()
    },

    async chat(input = {}) {
      const conn = client
      if (conn === null || token === null || service.room === null) throw lanError(fail('NOT_IN_ROOM'))
      const text = boundedText(input.text, MAX_TEXT)
      const emote = boundedText(input.emote, MAX_EMOTE)
      if (text === null && emote === null) throw new Error('说点什么吧')
      try {
        await conn.request('chat', { code: service.room.code, token, text, emote })
        return stateView()
      } catch (error) {
        throw lanError(error)
      }
    },

    async interact(input = {}) {
      const conn = client
      if (conn === null || token === null || service.room === null) throw lanError(fail('NOT_IN_ROOM'))
      const kind = KIND_ALIASES[input.kind]
      if (kind === undefined) throw new Error('未知互动类型')
      const target = input.targetPlayerId || input.target_player_id
      if (typeof target !== 'string' || target === '') throw new Error('缺少互动对象')
      try {
        await conn.request('interact', {
          code: service.room.code,
          token,
          target_player_id: target,
          kind,
          item_id: input.itemId ?? input.item_id ?? null,
          item_name: input.itemName ?? input.item_name ?? null,
        })
        return stateView()
      } catch (error) {
        throw lanError(error)
      }
    },

    setStatus(status) {
      if (typeof status !== 'string') return
      const value = status.trim().slice(0, 24)
      if (value === lastStatus) return
      lastStatus = value
      if (client !== null && service.room !== null && token !== null && service.connection.state === 'online') {
        syncStatus(client)
      }
    },

    async rps(input = {}) {
      const conn = client
      if (conn === null || token === null || service.room === null) throw lanError(fail('NOT_IN_ROOM'))
      const action = input.action
      if (action !== 'invite' && action !== 'answer' && action !== 'cancel') throw new Error('未知猜拳操作')
      const data = { code: service.room.code, token, action }
      if (action === 'invite') {
        data.target_player_id = input.targetPlayerId || input.target_player_id
        data.choice = input.choice
      } else if (action === 'answer') {
        data.choice = input.choice
      }
      try {
        await conn.request('rps', data)
        return stateView()
      } catch (error) {
        throw lanError(error)
      }
    },

    async battle(input = {}) {
      const conn = client
      if (conn === null || token === null || service.room === null) throw lanError(fail('NOT_IN_ROOM'))
      const action = input.action
      if (action !== 'invite' && action !== 'answer' && action !== 'choose' && action !== 'flee') {
        throw new Error('未知宠物对战操作')
      }
      const data = { code: service.room.code, token, action }
      if (action === 'invite') {
        data.target_player_id = input.targetPlayerId || input.target_player_id
      } else if (action === 'answer') {
        data.accept = input.accept === true
      } else if (action === 'choose') {
        data.move = input.move
      }
      try {
        await conn.request('battle', data)
        return stateView()
      } catch (error) {
        throw lanError(error)
      }
    },

    async card(input = {}) {
      const conn = client
      if (conn === null || token === null || service.room === null) throw lanError(fail('NOT_IN_ROOM'))
      const action = input.action
      if (action !== 'invite' && action !== 'answer' && action !== 'play' && action !== 'target' && action !== 'ready' && action !== 'unready' && action !== 'flee') {
        throw new Error('未知卡牌对战操作')
      }
      const data = { code: service.room.code, token, action }
      if (action === 'invite') {
        data.target_player_id = input.targetPlayerId || input.target_player_id
      } else if (action === 'answer') {
        data.accept = input.accept === true
      } else if (action === 'play') {
        data.card_uid = input.cardUid || input.card_uid
      } else if (action === 'target') {
        data.attacker_uid = input.attackerUid || input.attacker_uid
        data.target = input.target
        data.target_uid = input.targetUid ?? input.target_uid ?? null
      }
      try {
        await conn.request('card', data)
        return stateView()
      } catch (error) {
        throw lanError(error)
      }
    },

    dispose() {
      disposed = true
      intentionalClose = true
      if (reconnectTimer !== null) { clearTimeout(reconnectTimer); reconnectTimer = null }
      if (rpsClearTimer !== null) { clearTimeout(rpsClearTimer); rpsClearTimer = null }
      if (battleClearTimer !== null) { clearTimeout(battleClearTimer); battleClearTimer = null }
      if (cardClearTimer !== null) { clearTimeout(cardClearTimer); cardClearTimer = null }
      cleanupConnection(true)
      listeners.clear()
    },
  }

  return api
}
