# pzcorebus_selector

外部から与える選択信号に従って、複数のバスのうち 1 つを接続する組み合わせ回路のマルチプレクサ／デマルチプレクサです。アービトレーションやアドレスデコードは行わず、チャネルごとの選択信号はすべて使用者が与えます。

| モジュール | 概要 |
|---|---|
| `pzcorebus_mux` | `SLAVES` 本の `slave_if` から 1 本を選んで `master_if` に接続する（全チャネル） |
| `pzcorebus_demux` | 1 本の `slave_if` を `MASTERS` 本の `master_if` のうち 1 本に接続する（全チャネル） |
| `pzcorebus_mreq_mux` | `pzcorebus_mux` のコマンドチャネル（MCMD）・ライトデータチャネル（MDATA）のみ版 |
| `pzcorebus_sresp_mux` | `pzcorebus_mux` のレスポンスチャネル（SRESP）のみ版 |
| `pzcorebus_sresp_demux` | `pzcorebus_demux` のレスポンスチャネル（SRESP）のみ版 |

用語：`slave_if` は上流のマスターを接続する側、`master_if` は下流のスレーブを接続する側です。

## 共通の動作

- クロック・リセットは無く、全経路が組み合わせ回路です（レイテンシ 0、毎サイクル転送可能）。
- アービトレーションやアドレスデコードは行いません。必要な場合は `pzcorebus_m_to_1_switch`・`pzcorebus_1_to_m_switch`（[switch.md](switch.md)）を使います。
- 選択信号の形式は `KIND`（`$std::selector_pkg::selector_kind`）で決まります。`N` は、mux 系では `SLAVES`、demux 系では `MASTERS` です。
  - `BINARY`：ポート番号を 2 進数で与えます。幅は `$clog2(N)`（`N < 2` のときは 1）。
  - `ONEHOT`：ポートごとに 1 ビット（幅 `N`）。
  - `ONEHOT` で全ビット 0 の場合は、どのポートも選択されません。
- 選択信号はチャネルごとに独立です（`i_mcmd_select`・`i_mdata_select`・`i_sresp_select`）。
- 選択されていないポートには、valid／accept として 0 を出力します。

## ジェネリクス・パラメータ

5 モジュールで共通です。

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 | 持つモジュール |
|---|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスパッケージ | すべて |
| `SLAVES` | param | `u32` | `2` | `slave_if` の本数 | `mux`、`mreq_mux`、`sresp_mux` |
| `MASTERS` | param | `u32` | `2` | `master_if` の本数 | `demux`、`sresp_demux` |
| `KIND` | param | `selector_kind` | `selector_kind::ONEHOT` | 選択信号の形式（`BINARY`／`ONEHOT`） | すべて |
| `SELECT_WIDTH` | param | `u32` | `calc_select_width(N, KIND)` | 選択信号の幅 | すべて |

## ポート

5 モジュールで共通です。選択信号の有無と、`slave_if`・`master_if` の modport がモジュールごとに異なります。

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_mcmd_select` | input | `logic<SELECT_WIDTH>` | MCMD を接続するポートの選択 |
| `i_mdata_select` | input | `logic<SELECT_WIDTH>` | MDATA を接続するポートの選択（CSR では未使用） |
| `i_sresp_select` | input | `logic<SELECT_WIDTH>` | SRESP を接続するポートの選択 |
| `slave_if` | modport | - | 上流のマスターを接続する |
| `master_if` | modport | - | 下流のスレーブを接続する |

| モジュール | 選択信号 | `slave_if` | `master_if` |
|---|---|---|---|
| `pzcorebus_mux` | MCMD・MDATA・SRESP | `pzcorebus_if::<PKG>::slave[SLAVES]` | `pzcorebus_if::<PKG>::master` |
| `pzcorebus_demux` | MCMD・MDATA・SRESP | `pzcorebus_if::<PKG>::slave` | `pzcorebus_if::<PKG>::master[MASTERS]` |
| `pzcorebus_mreq_mux` | MCMD・MDATA | `pzcorebus_mreq_if::<PKG>::slave_mreq[SLAVES]` | `pzcorebus_mreq_if::<PKG>::master_mreq` |
| `pzcorebus_sresp_mux` | SRESP | `pzcorebus_sresp_if::<PKG>::slave_sresp[SLAVES]` | `pzcorebus_sresp_if::<PKG>::master_sresp` |
| `pzcorebus_sresp_demux` | SRESP | `pzcorebus_sresp_if::<PKG>::slave_sresp` | `pzcorebus_sresp_if::<PKG>::master_sresp[MASTERS]` |

## 前提条件

- `KIND` は `BINARY` か `ONEHOT` にしてください。
- コマンドとライトデータ、レスポンスの対応付けは、選択信号で保証してください。
- 選択信号は、転送中（valid が 1 で accept 待ちの間）は変えないでください。valid を出したまま選択を変えると、プロトコル上の valid の保持ができなくなります。

## 動作

**mux 系（`pzcorebus_mux`、`pzcorebus_mreq_mux`、`pzcorebus_sresp_mux`）**

- MCMD・MDATA：選択信号で選んだ `slave_if` のリクエストを `master_if` に出力し、`master_if` の accept をその `slave_if` に返します。
- SRESP：`master_if` のレスポンスを、`i_sresp_select` で選んだ `slave_if` に出力し、その `slave_if` の `mresp_accept` を `master_if` に返します。

**demux 系（`pzcorebus_demux`、`pzcorebus_sresp_demux`）**

- MCMD・MDATA：`slave_if` のリクエストを、選択信号で選んだ `master_if` に出力し、その `master_if` の accept を `slave_if` に返します。
- SRESP：`i_sresp_select` で選んだ `master_if` のレスポンスを `slave_if` に出力し、`slave_if.mresp_accept` をその `master_if` にだけ返します。
