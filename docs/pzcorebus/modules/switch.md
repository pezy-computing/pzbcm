# pzcorebus_switch

1 対多（1-to-m）と多対 1（m-to-1）のバススイッチです。1-to-m はアドレス（または外部デコード結果）でコマンドの送り先を決め、レスポンスをアービトレーションして返します。m-to-1 はコマンドをアービトレーションし、レスポンスを ID のビット（または外部デコード結果）で返し先に振り分けます。

| モジュール | 概要 |
|---|---|
| `pzcorebus_1_to_m_switch` | 1 本の `slave_if` を `MASTERS` 本の `master_if` に振り分ける（全チャネル） |
| `pzcorebus_m_to_1_switch` | `SLAVES` 本の `slave_if` をアービトレーションして 1 本の `master_if` にまとめる（全チャネル） |
| `pzcorebus_mreq_1_to_m_switch` | 1-to-m の MCMD・MDATA 部分 |
| `pzcorebus_sresp_1_to_m_switch` | 1-to-m の SRESP 部分（レスポンスのアービトレーション） |
| `pzcorebus_mreq_m_to_1_switch` | m-to-1 の MCMD・MDATA 部分（コマンドのアービトレーション） |
| `pzcorebus_sresp_m_to_1_switch` | m-to-1 の SRESP 部分（レスポンスの振り分け） |

用語：`slave_if` は上流のマスターを接続する側、`master_if` は下流のスレーブを接続する側です。

## 共通事項

**アービトレーション**

- リクエストがあるサイクルにそのまま 1 つを選びます（レイテンシ 0）。
- 一度選んだポートは、転送の区切りまで選び続けます。その間は新しいアービトレーションを行いません。区切りの転送が済んだ次のサイクルから再びアービトレーションします。区切りは各モジュールの「動作」を参照してください。
- 1 ビートで区切りになる転送なら、毎サイクル別のポートを選べます。
- アービトレーション関連の param／ポートは次のとおりです。

| 名前 | 説明 |
|---|---|
| `ARBITER_KIND` | `arbiter_kind::ROUND_ROBIN`（既定）または `arbiter_kind::FIXED_PRIORITY`。ラウンドロビンは最後に選んだポートの次の番号を最優先とします。固定優先は番号の小さいポートを優先します |
| `PRIORITY_ENABLE` | 優先度を有効にします。優先度の値が大きいポートを優先し、同じ優先度の中で `ARBITER_KIND` の方式を適用します（ラウンドロビンの順番は優先度ごとに独立です） |
| `PRIORITY_WIDTH` | 優先度の幅 |
| `FIXED_PRIORITY` | 真のとき param `PRIORITY` の優先度を使い、偽のときポート `i_arbiter_priority` の優先度を使います |
| `PRIORITY` | 固定の優先度（ポートごと） |
| `WEIGHT_ENABLE` | 重みを有効にします（ラウンドロビンのみ）。各ポートは 1 巡の間に重みの回数だけ選ばれます |
| `WEIGHT_WIDTH` | 重みの幅 |
| `INITIAL_WEIGHT` | 重みの初期値（ポートごと） |
| `i_arbiter_init` | ラウンドロビンの状態と重みを初期化します（ラウンドロビンのみ） |
| `i_arbiter_priority` | 優先度（`PRIORITY_ENABLE` かつ `!FIXED_PRIORITY` のとき使用） |
| `i_arbiter_weight_valid` / `i_arbiter_weight` | 重みの再設定時に `i_arbiter_weight_valid` が 1 なら `i_arbiter_weight` を、0 なら `INITIAL_WEIGHT` を新しい重みにします（ラウンドロビンのみ） |

**FIFO**

- `SLAVE_FIFO`／`MASTER_FIFO` を真にすると、`slave_if` 側／`master_if` 側に FIFO（[fifo.md](fifo.md)）が入ります。段数は `*_MCMD_DEPTH`・`*_MDATA_DEPTH`・`*_SRESP_DEPTH` で指定します。FIFO を入れた場合のレイテンシは FIFO に依存します。
- FIFO を入れない場合、スイッチを通る経路は組み合わせ回路です（ただし、下記のコマンドとライトデータの整列などで止まることがあります）。

**コマンドとライトデータの整列（メモリプロファイル）**

メモリプロファイル（`PKG::IS_MEM`）では、コマンドとライトデータの順序を次のように揃えます。

- ライトデータは、対応するデータ付きコマンドが valid になるまで通しません（コマンドより先にライトデータを出しません）。
- データ付きコマンドが受け付けられた後、そのライトデータの最終ビート（`mdata_last`）が転送されるまでは、次のデータ付きコマンドを通しません。
  - データ無しコマンド（READ など）をこの間も先に通すかどうかは、`WAIT_FOR_MDATA_LAST` で選びます。既定値の `false` では先に通します。
- `WAIT_FOR_MDATA` が真なら、データ付きコマンドはライトデータの先頭ビートが valid になるまで通しません。

**ID とアドレス**

- どのスイッチもコマンドやレスポンスの内容（`mid`・`sid`・`maddr` など）を書き換えません。

## 共通の前提条件

- `SELECTOR_KIND` を持つモジュールでは、`SELECTOR_KIND` を `BINARY` か `ONEHOT` にしてください。

## 1-to-m スイッチ

`pzcorebus_1_to_m_switch`、`pzcorebus_mreq_1_to_m_switch`、`pzcorebus_sresp_1_to_m_switch` の 3 モジュールです。`pzcorebus_1_to_m_switch` の MCMD・MDATA の動作は `pzcorebus_mreq_1_to_m_switch`、SRESP の動作は `pzcorebus_sresp_1_to_m_switch` と同じです。

### ジェネリクス・パラメータ

「持つモジュール」の列では、`pzcorebus_1_to_m_switch` を `1_to_m`、`pzcorebus_mreq_1_to_m_switch` を `mreq`、`pzcorebus_sresp_1_to_m_switch` を `sresp` と略します。

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 | 持つモジュール |
|---|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスパッケージ | すべて |
| `MASTERS` | param | `u32` | `2` | `master_if` の本数 | すべて |
| `ENABLE_BROADCAST` | param | `bbool` | `false` | ブロードキャストコマンドを全 `master_if` に送る（CSR のみ有効） | `1_to_m`、`mreq` |
| `WAIT_FOR_MDATA` | param | `bbool` | `false` | データ付きコマンドを、ライトデータの先頭ビートが来るまで送らない（メモリのみ） | `1_to_m`、`mreq` |
| `WAIT_FOR_MDATA_LAST` | param | `bbool` | `false` | データ付きコマンドの受付後、ライトデータの最終ビートまでデータ無しコマンドも止める（メモリのみ） | `1_to_m`、`mreq` |
| `EXTERNAL_DECODE` | param | `bbool` | `false` | 真：送り先を `i_mcmd_select` で与える。偽：`maddr` から決める | `1_to_m`、`mreq` |
| `SELECTOR_KIND` | param | `selector_kind` | `selector_kind::BINARY` | 送り先選択信号の形式 | `1_to_m`、`mreq` |
| `SELECT_WIDTH` | param | `u32` | `calc_select_width(MASTERS, SELECTOR_KIND)` | 送り先選択信号の幅 | `1_to_m`、`mreq` |
| `SELECT_LSB` | param | `u32` | `PKG::BUS_CONFIG.address_width - SELECT_WIDTH` | 内部デコード時に `maddr` から取り出すビットの LSB（既定ではアドレスの上位ビット）。現在の RTL の既定値は `id_width - SELECT_WIDTH` です（[既知の不具合 2](../known_issues.md#2-pzcorebus_1_to_m_switchselect_lsb-の既定値が誤っている)） | `1_to_m`、`mreq` |
| `ARBITER_KIND` | param | `arbiter_kind` | `arbiter_kind::ROUND_ROBIN` | レスポンスのアービトレーション方式 | `1_to_m`、`sresp` |
| `PRIORITY_ENABLE` | param | `bbool` | `false` | 共通事項を参照 | `1_to_m`、`sresp` |
| `PRIORITY_WIDTH` | param | `u32` | `1` | 共通事項を参照 | `1_to_m`、`sresp` |
| `FIXED_PRIORITY` | param | `bbool` | `false` | 共通事項を参照 | `1_to_m`、`sresp` |
| `PRIORITY` | param | `bit<MASTERS, PRIORITY_WIDTH>` | `'0` | 共通事項を参照 | `1_to_m`、`sresp` |
| `WEIGHT_ENABLE` | param | `bbool` | `false` | 共通事項を参照 | `1_to_m`、`sresp` |
| `WEIGHT_WIDTH` | param | `u32` | `1` | 共通事項を参照 | `1_to_m`、`sresp` |
| `INITIAL_WEIGHT` | param | `bit<MASTERS, WEIGHT_WIDTH>` | `'1` | 共通事項を参照 | `1_to_m`、`sresp` |
| `SLAVE_FIFO` | param | `bbool` | `false` | `slave_if` 側 FIFO を有効にする | すべて |
| `SLAVE_FIFO_MCMD_DEPTH` | param | `u32` | `2` | `slave_if` 側 MCMD FIFO の段数 | `1_to_m`、`mreq` |
| `SLAVE_FIFO_MDATA_DEPTH` | param | `u32` | `2` | `slave_if` 側 MDATA FIFO の段数 | `1_to_m`、`mreq` |
| `SLAVE_FIFO_SRESP_DEPTH` | param | `u32` | `2` | `slave_if` 側 SRESP FIFO の段数 | `1_to_m`、`sresp` |
| `MASTER_FIFO` | param | `bbool` | `false` | `master_if` 側 FIFO を有効にする | すべて |
| `MASTER_FIFO_MCMD_DEPTH` | param | `u32` | `2` | `master_if` 側 MCMD FIFO の段数 | `1_to_m`、`mreq` |
| `MASTER_FIFO_MDATA_DEPTH` | param | `u32` | `2` | `master_if` 側 MDATA FIFO の段数 | `1_to_m`、`mreq` |
| `MASTER_FIFO_SRESP_DEPTH` | param | `u32` | `2` | `master_if` 側 SRESP FIFO の段数 | `1_to_m`、`sresp` |
| `ALIGH_OUT` | param | `bbool` | `false` | 各 `master_if` 側でもコマンドとライトデータを整列する（メモリのみ。名前の綴りはコードのまま） | `1_to_m`、`mreq` |

### ポート

| 名前 | 方向・modport | 型 | 説明 | 持つモジュール |
|---|---|---|---|---|
| `i_clk` | input | `clock` | クロック | すべて |
| `i_rst` | input | `reset` | リセット | すべて |
| `i_arbiter_init` | input | `logic` | 既定値 `false`。共通事項を参照 | `1_to_m`、`sresp` |
| `i_arbiter_priority` | input | `logic<MASTERS, PRIORITY_WIDTH>` | 既定値 `'0`。共通事項を参照 | `1_to_m`、`sresp` |
| `i_arbiter_weight_valid` | input | `logic` | 既定値 `false`。共通事項を参照 | `1_to_m`、`sresp` |
| `i_arbiter_weight` | input | `logic<MASTERS, WEIGHT_WIDTH>` | 既定値 `'0`。共通事項を参照 | `1_to_m`、`sresp` |
| `o_mcmd` | output | `PKG::pzcorebus_bundled_mcmd` | `EXTERNAL_DECODE` のとき、振り分け対象の現在のコマンド（`slave_if` 側 FIFO を入れた場合はその通過後）。それ以外は 0。未接続可 | `1_to_m`、`mreq` |
| `i_mcmd_select` | input | `logic<SELECT_WIDTH>` | `EXTERNAL_DECODE` のときの送り先。既定値 `'0` | `1_to_m`、`mreq` |
| `slave_if` | modport | - | 上流のマスターを接続する | すべて |
| `master_if` | modport | - | 下流のスレーブを接続する | すべて |

| モジュール | `slave_if` | `master_if` |
|---|---|---|
| `pzcorebus_1_to_m_switch` | `pzcorebus_if::<PKG>::slave` | `pzcorebus_if::<PKG>::master[MASTERS]` |
| `pzcorebus_mreq_1_to_m_switch` | `pzcorebus_mreq_if::<PKG>::slave_mreq` | `pzcorebus_mreq_if::<PKG>::master_mreq[MASTERS]` |
| `pzcorebus_sresp_1_to_m_switch` | `pzcorebus_sresp_if::<PKG>::slave_sresp` | `pzcorebus_sresp_if::<PKG>::master_sresp[MASTERS]` |

### 前提条件

- 選択値は、いずれかのポートに一致する値にしてください。一致しない場合の動作は保証されません。
- `EXTERNAL_DECODE` が偽のときは、`SELECTOR_KIND` を設定しないでください（既定値の `BINARY` のままにしてください）。
- `i_mcmd_select` は、コマンドが受け付けられるまで変えないでください。変えると、`master_if` 側でプロトコル違反が発生します。

### 動作

**送り先の選択**

- `EXTERNAL_DECODE` が偽：`maddr[SELECT_LSB +: SELECT_WIDTH]` を、送り先のポート番号（2 進数）とします。
- `EXTERNAL_DECODE` が真：外部のデコーダで送り先を決めます。
  - `o_mcmd` に現在のコマンドを出します。外部でこれをデコードし、同じサイクルでデコード結果を `i_mcmd_select` に返してください。
  - `i_mcmd_select` の形式は `SELECTOR_KIND` で決まります。

**MCMD**

- 選んだ `master_if` にコマンドを出し、その `scmd_accept` を `slave_if` に返します。

**ブロードキャスト**

- `PKG::IS_CSR && ENABLE_BROADCAST` のときだけ有効です。メモリプロファイルでは `ENABLE_BROADCAST` は無視されます。
- `mcmd == pzcorebus_mcmd::BROADCAST` のコマンドは、選択値によらず全 `master_if` に送ります。全 `master_if` に送り終えたときに、`slave_if` 側の転送が完了します。

**MDATA（メモリプロファイルのみ）**

- ライトデータは、対応するデータ付きコマンドの送り先と同じ `master_if` に送ります。コマンドの受付後の残りのビートも同じ `master_if` に送ります。
- `ALIGH_OUT` が真のとき、各 `master_if` 側でもコマンドとライトデータを整列します（共通事項を参照）。`WAIT_FOR_MDATA` と `WAIT_FOR_MDATA_LAST` は `master_if` 側にも適用されます。

**SRESP**

- `sresp_valid` が 1 の `master_if` の中からアービトレーションで 1 つを選び、そのレスポンスを `slave_if` に出します。
- 選んだ `master_if` は、次の区切りのビートが `slave_if` 側で転送されるまで選び続けます。
  - CSR：レスポンス 1 ビートごと。
  - MEMORY_L：`sresp_last`（1 ビット）が 1 のビート、すなわちレスポンスの最終ビートまで。
  - MEMORY_H：`sresp_last[1]` が 1 のビート、すなわちサブレスポンスの最終ビートまで。そのため、あるレスポンスのサブレスポンスとサブレスポンスの間に別のポートのレスポンスが入ることがあります。
- 返す順序はアービトレーションで決まり、コマンドを送った順序とは関係ありません。

**順序・性能**

- FIFO 無しでは組み合わせ経路で、レイテンシ 0 です。
  - 下流が受け付ければ、毎サイクル 1 コマンド転送できます。
  - 1 ビートのレスポンス（サブレスポンス）なら、毎サイクル別のポートのレスポンスを返せます。
- コマンドは `slave_if` に来た順に送ります。異なる `master_if` 間で、下流での処理順は保証しません。
- 未完了リクエスト数の制限はありません。

## m-to-1 スイッチ

`pzcorebus_m_to_1_switch`、`pzcorebus_mreq_m_to_1_switch`、`pzcorebus_sresp_m_to_1_switch` の 3 モジュールです。`pzcorebus_m_to_1_switch` の MCMD・MDATA の動作は `pzcorebus_mreq_m_to_1_switch`、SRESP の動作は `pzcorebus_sresp_m_to_1_switch` と同じです（`WAIT_FOR_SRESP` が真のときを除く）。

### ジェネリクス・パラメータ

「持つモジュール」の列では、`pzcorebus_m_to_1_switch` を `m_to_1`、`pzcorebus_mreq_m_to_1_switch` を `mreq`、`pzcorebus_sresp_m_to_1_switch` を `sresp` と略します。

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 | 持つモジュール |
|---|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスパッケージ | すべて |
| `SLAVES` | param | `u32` | `2` | `slave_if` の本数 | すべて |
| `WAIT_FOR_MDATA` | param | `bbool` | `false` | データ付きコマンドを、ライトデータの先頭ビートが来るまで通さない（メモリのみ） | `m_to_1`、`mreq` |
| `WAIT_FOR_MDATA_LAST` | param | `bbool` | `false` | データ付きコマンドの受付後、ライトデータの最終ビートまでデータ無しコマンドも止める（メモリのみ） | `m_to_1`、`mreq` |
| `WAIT_FOR_SRESP` | param | `bbool` | `false` | ノンポステッドコマンドを 1 つ送るごとに、そのレスポンスの最終ビートまで次のコマンドを止める | `m_to_1`、`mreq` |
| `ARBITER_KIND` | param | `arbiter_kind` | `arbiter_kind::ROUND_ROBIN` | コマンドのアービトレーション方式 | `m_to_1`、`mreq` |
| `PRIORITY_ENABLE` | param | `bbool` | `false` | 共通事項を参照 | `m_to_1`、`mreq` |
| `PRIORITY_WIDTH` | param | `u32` | `1` | 共通事項を参照 | `m_to_1`、`mreq` |
| `FIXED_PRIORITY` | param | `bbool` | `false` | 共通事項を参照 | `m_to_1`、`mreq` |
| `PRIORITY` | param | `bit<SLAVES, PRIORITY_WIDTH>` | `'0` | 共通事項を参照 | `m_to_1`、`mreq` |
| `WEIGHT_ENABLE` | param | `bbool` | `false` | 共通事項を参照 | `m_to_1`、`mreq` |
| `WEIGHT_WIDTH` | param | `u32` | `1` | 共通事項を参照 | `m_to_1`、`mreq` |
| `INITIAL_WEIGHT` | param | `bit<SLAVES, WEIGHT_WIDTH>` | `'1` | 共通事項を参照 | `m_to_1`、`mreq` |
| `EXTERNAL_DECODE` | param | `bbool` | `false` | 真：レスポンスの返し先を `i_sresp_select` で与える。偽：`sid` から決める | `m_to_1`、`sresp` |
| `SELECTOR_KIND` | param | `selector_kind` | `selector_kind::BINARY` | 返し先選択信号の形式 | `m_to_1`、`sresp` |
| `SELECT_WIDTH` | param | `u32` | `calc_select_width(SLAVES, SELECTOR_KIND)` | 返し先選択信号の幅 | `m_to_1`、`sresp` |
| `SELECT_LSB` | param | `u32` | `PKG::BUS_CONFIG.id_width - SELECT_WIDTH` | 内部デコード時に `sid` から取り出すビットの LSB（既定では ID の上位ビット） | `m_to_1`、`sresp` |
| `SLAVE_FIFO` | param | `bbool` | `false` | `slave_if` 側 FIFO を有効にする | すべて |
| `SLAVE_FIFO_MCMD_DEPTH` | param | `u32` | `2` | `slave_if` 側 MCMD FIFO の段数 | `m_to_1`、`mreq` |
| `SLAVE_FIFO_MDATA_DEPTH` | param | `u32` | `2` | `slave_if` 側 MDATA FIFO の段数 | `m_to_1`、`mreq` |
| `SLAVE_FIFO_SRESP_DEPTH` | param | `u32` | `2` | `slave_if` 側 SRESP FIFO の段数 | `m_to_1`、`sresp` |
| `MASTER_FIFO` | param | `bbool` | `false` | `master_if` 側 FIFO を有効にする | すべて |
| `MASTER_FIFO_MCMD_DEPTH` | param | `u32` | `2` | `master_if` 側 MCMD FIFO の段数 | `m_to_1`、`mreq` |
| `MASTER_FIFO_MDATA_DEPTH` | param | `u32` | `2` | `master_if` 側 MDATA FIFO の段数 | `m_to_1`、`mreq` |
| `MASTER_FIFO_SRESP_DEPTH` | param | `u32` | `2` | `master_if` 側 SRESP FIFO の段数 | `m_to_1`、`sresp` |
| `MASTER_ALIGNER` | param | `bbool` | `false` | `master_if` 側でもコマンドとライトデータを整列する（メモリのみ）。`m_to_1` では `MASETR_ALIGNER`（名前の綴りはコードのまま） | `m_to_1`、`mreq` |

### ポート

| 名前 | 方向・modport | 型 | 説明 | 持つモジュール |
|---|---|---|---|---|
| `i_clk` | input | `clock` | クロック | すべて |
| `i_rst` | input | `reset` | リセット | すべて |
| `i_arbiter_init` | input | `logic` | 既定値 `false`。共通事項を参照 | `m_to_1`、`mreq` |
| `i_arbiter_priority` | input | `logic<SLAVES, PRIORITY_WIDTH>` | 既定値 `'0`。共通事項を参照 | `m_to_1`、`mreq` |
| `i_arbiter_weight_valid` | input | `logic` | 既定値 `false`。共通事項を参照 | `m_to_1`、`mreq` |
| `i_arbiter_weight` | input | `logic<SLAVES, WEIGHT_WIDTH>` | 既定値 `'0`。共通事項を参照 | `m_to_1`、`mreq` |
| `o_sresp` | output | `PKG::pzcorebus_bundled_sresp` | `EXTERNAL_DECODE` のとき、振り分け対象の現在のレスポンス（`master_if` 側 FIFO を入れた場合はその通過後）。`m_to_1` では `WAIT_FOR_SRESP` のときも出す。それ以外は 0。未接続可 | `m_to_1`、`sresp` |
| `i_sresp_select` | input | `logic<SELECT_WIDTH>` | `EXTERNAL_DECODE` のときの返し先（`m_to_1` では `WAIT_FOR_SRESP` が偽のときだけ使う）。既定値 `'0` | `m_to_1`、`sresp` |
| `o_sresp_select` | output | `logic<SLAVES>` | `WAIT_FOR_SRESP` のとき、最後に送ったノンポステッドコマンドの送信元（ワンホット）。それ以外は 0 | `mreq` |
| `i_sresp_last_ack` | input | `logic` | `WAIT_FOR_SRESP` のとき、レスポンスの最終ビートの転送を通知する。既定値 `false` | `mreq` |
| `o_sresp_last_ack` | output | `logic` | レスポンスの最終ビートが転送されたサイクルに 1（CSR は全ビート、メモリは `sresp_last[0]` が 1 のビート） | `sresp` |
| `slave_if` | modport | - | 上流のマスターを接続する | すべて |
| `master_if` | modport | - | 下流のスレーブを接続する | すべて |

| モジュール | `slave_if` | `master_if` |
|---|---|---|
| `pzcorebus_m_to_1_switch` | `pzcorebus_if::<PKG>::slave[SLAVES]` | `pzcorebus_if::<PKG>::master` |
| `pzcorebus_mreq_m_to_1_switch` | `pzcorebus_mreq_if::<PKG>::slave_mreq[SLAVES]` | `pzcorebus_mreq_if::<PKG>::master_mreq` |
| `pzcorebus_sresp_m_to_1_switch` | `pzcorebus_sresp_if::<PKG>::slave_sresp[SLAVES]` | `pzcorebus_sresp_if::<PKG>::master_sresp` |

### 前提条件

- 選択値は、いずれかのポートに一致する値にしてください。一致しない場合の動作は保証されません。
- `EXTERNAL_DECODE` が偽のときは、`SELECTOR_KIND` を設定しないでください（既定値の `BINARY` のままにしてください）。
- `pzcorebus_mreq_m_to_1_switch` で `WAIT_FOR_SRESP` が真のときは、`i_sresp_last_ack` を接続してください。接続しないと、最初のノンポステッドコマンドの後、コマンドが止まったままになります。

### 動作

**コマンドのアービトレーション**

- 各 `slave_if` に来たコマンドの中から、アービトレーションで 1 つを選び、`master_if` に出します。
- 1 回のアービトレーションで 1 コマンドを通します。コマンドが受け付けられると、次のサイクルから再びアービトレーションします。

**MDATA（メモリプロファイルのみ）**

- ライトデータは、データ付きコマンドを選んだ `slave_if` から送ります。コマンドの受付後も、最終ビートまで同じ `slave_if` から送ります。
- データ付きコマンドの受付とそのライトデータの最終ビート（`mdata_last`）の転送が両方済むまで、全ポートの次のコマンドを止めます。
  - データ付きコマンドは、常に止めます。
  - データ無しコマンドは、`WAIT_FOR_MDATA_LAST` が偽なら止めません。この間もアービトレーションして送ります。
- `MASTER_ALIGNER` が真のとき、`master_if` 側でもコマンドとライトデータを整列します（共通事項を参照）。`WAIT_FOR_MDATA` と `WAIT_FOR_MDATA_LAST` は `master_if` 側にも適用されます。

**SRESP**

- 返し先：
  - `EXTERNAL_DECODE` が偽：`sid[SELECT_LSB +: SELECT_WIDTH]` を、返し先のポート番号（2 進数）とします。`SELECT_LSB` の既定値では、`sid` の上位ビットです。
  - `EXTERNAL_DECODE` が真：外部のデコーダで返し先を決めます。
    - `o_sresp` に現在のレスポンスを出します。外部でこれをデコードし、同じサイクルでデコード結果を `i_sresp_select` に返してください。
    - `i_sresp_select` の形式は `SELECTOR_KIND` で決まります。
- 選んだ `slave_if` にレスポンスを出し、その `mresp_accept` を `master_if` に返します。

**WAIT_FOR_SRESP**

- 真のとき、ノンポステッドコマンドが受け付けられると、レスポンスの最終ビートが返るまで全ポートのコマンド（ポステッドを含む）を止めます。
  - `pzcorebus_mreq_m_to_1_switch` では、`i_sresp_last_ack` が 1 になった翌サイクルから再開します。そのコマンドの送信元は、ワンホットで `o_sresp_select` に出します。
- `pzcorebus_m_to_1_switch` では、レスポンスを、最後に送ったノンポステッドコマンドの送信元の `slave_if` に返します。`sid`・`i_sresp_select`・`SELECTOR_KIND`・`SELECT_WIDTH`・`SELECT_LSB` は使いません。
- 結果として、未完了のノンポステッドコマンドは常に高々 1 つです。ポステッドコマンドは止められていない間は続けて送れます。

**順序・性能**

- FIFO 無しでは組み合わせ経路で、レイテンシ 0 です。
  - 下流が受け付ければ、毎サイクル 1 コマンド転送できます。
  - レスポンスも、毎サイクル転送できます。
- 同じ `slave_if` からのコマンドの順序は保たれます。異なる `slave_if` 間の順序はアービトレーションで決まります。
- `WAIT_FOR_SRESP` が偽のとき、未完了リクエスト数の制限はありません。
