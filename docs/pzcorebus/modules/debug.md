# pzcorebus_debug

pzcorebus のハンドシェイクを監視して数えるデバッグ用カウンタ群です。バスには `monitor` modport で接続し、バスの信号は駆動しません。カウント値は `o_count` に常時出力されます。

| モジュール／パッケージ | 概要 |
|---|---|
| `pzcorebus_debug_pkg` | 対象コマンド・対象レスポンスを指定する one-hot の列挙型と判定関数 |
| `pzcorebus_debug_mcmd_counter` | 指定したコマンドの MCMD ハンドシェイクの回数を数える |
| `pzcorebus_debug_mlengh_counter` | 指定したコマンドの長さ（ユニット数／ビート数）の合計を数える（モジュール名の綴りはコードのまま） |
| `pzcorebus_debug_sresp_counter` | 指定したレスポンスの SRESP ハンドシェイクの回数を数える |

## 共通の動作

- 3 つのカウンタとも次の優先順で更新します：リセットで 0 → `i_clear = 1` で 0 → `i_enable = 1` かつ対象のハンドシェイクが成立したら加算。
- カウンタは `COUNT_WIDTH` ビットで、飽和せずに折り返します（オーバーフロー検出はありません）。
- 加算はハンドシェイクの次のサイクルに `o_count` に現れます。

## pzcorebus_debug_pkg

### 定義

| 名前 | 種類 | 内容 |
|---|---|---|
| `pzcorebus_debug_target_mcmd` | enum（one-hot） | `READ`、`WRITE`、`WRITE_NP`、`BROADCAST`、`ATOMIC`、`ATOMIC_NP`、`MESSAGE`、`MESSAGE_NP`（この順にビット 0 から 7） |
| `pzcorebus_debug_target_sresp` | enum（one-hot） | `RESPONSE`、`RESPONSE_WITH_DATA`（この順にビット 0、1） |

- 複数のコマンドを対象にするときは列挙値の OR を指定します（例：`pzcorebus_debug_target_mcmd::WRITE | pzcorebus_debug_target_mcmd::WRITE_NP`）。

## pzcorebus_debug_mcmd_counter

`TARGET_MCMD` で指定したコマンドの MCMD ハンドシェイク（`mcmd_valid && scmd_accept`）を 1 回ごとに 1 加算します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `BUS_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | 監視するバスの構成 |
| `COUNT_WIDTH` | param | `u32` | `16` | カウンタのビット幅 |
| `TARGET_MCMD` | param | `bit<8>` | `'0` | 数えるコマンド（`pzcorebus_debug_target_mcmd` の OR）。既定値では何も数えない |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `i_enable` | input | `logic` | 1 の間だけ数える |
| `i_clear` | input | `logic` | 1 でカウンタを 0 にする |
| `corebus_if` | modport `pzcorebus_if::<BUS_PKG>::monitor` | － | 監視するバス |
| `o_count` | output | `logic<COUNT_WIDTH>` | カウント値 |

## pzcorebus_debug_mlengh_counter

`TARGET_MCMD` で指定したコマンドの MCMD ハンドシェイクごとに、そのコマンドの長さを加算します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `BUS_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | 監視するバスの構成 |
| `COUNT_WIDTH` | param | `u32` | `16` | カウンタのビット幅 |
| `TARGET_MCMD` | param | `bit<8>` | `'0` | 数えるコマンド。既定値では何も数えない |
| `BURST_COUNT` | param | `bbool` | `false` | `false`：コマンドの長さを加算。`true`：バースト長を加算 |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `i_enable` | input | `logic` | 1 の間だけ数える |
| `i_clear` | input | `logic` | 1 でカウンタを 0 にする |
| `corebus_if` | modport `pzcorebus_if::<BUS_PKG>::monitor` | － | 監視するバス |
| `o_count` | output | `logic<COUNT_WIDTH>` | カウント値 |

### 動作

- `BURST_COUNT = false`：コマンドの長さ（[protocol.md 5.1](../protocol.md#51-転送の範囲)）を加算します。MEMORY_H ではユニット数、MEMORY_L ではビート数、CSR では 1 です。MESSAGE / MESSAGE_NP では 0 を加算します。
- `BURST_COUNT = true`：バースト長（[protocol.md 5.2](../protocol.md#52-バースト長)）を加算します。CSR では 1 です。MESSAGE / MESSAGE_NP では 0 を加算します。
- 値は MCMD の情報だけから求めます。実際に転送された MDATA のビートは数えません。

## pzcorebus_debug_sresp_counter

`TARGET_SRESP` で指定したレスポンスの SRESP ハンドシェイク（`sresp_valid && mresp_accept`）を 1 回ごとに 1 加算します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `BUS_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | 監視するバスの構成 |
| `COUNT_WIDTH` | param | `u32` | `16` | カウンタのビット幅 |
| `TARGET_SRESP` | param | `bit<2>` | `'1` | 数えるレスポンスの種類（`pzcorebus_debug_target_sresp` の OR）。既定値は両方 |
| `ERROR_ONLY` | param | `bbool` | `false` | `true` で `serror = 1` のビートだけ数える |
| `LAST_ONLY` | param | `bbool` | `false` | `true` で `sresp_last[0] = 1` のビートだけ数える。CSR では `false` にする |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `i_enable` | input | `logic` | 1 の間だけ数える |
| `i_clear` | input | `logic` | 1 でカウンタを 0 にする |
| `corebus_if` | modport `pzcorebus_if::<BUS_PKG>::monitor` | － | 監視するバス |
| `o_count` | output | `logic<COUNT_WIDTH>` | カウント値 |

### 前提条件

- CSR プロファイルでは、`LAST_ONLY` を `false` にしてください。

### 動作

- `LAST_ONLY = false` ではレスポンスのビート数を、`LAST_ONLY = true` ではレスポンス（`sresp_last[0]` が 1 の最終ビート）の数を数えます。
- `ERROR_ONLY` と `LAST_ONLY` を両方 `true` にすると、`serror = 1` の最終ビートだけを数えます。
