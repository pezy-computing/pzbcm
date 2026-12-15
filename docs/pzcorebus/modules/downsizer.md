# pzcorebus_downsizer

データ幅の広いメモリバス（スレーブ側）を、データ幅の狭いメモリバス（マスター側）に変換するモジュール群です。

| モジュール | 概要 |
|---|---|
| `pzcorebus_downsizer` | メモリバスのデータ幅を縮小する。ライトデータを狭いビートに分解し、レスポンスを広いビートにまとめる |

## pzcorebus_downsizer

スレーブ側バス `SLAVE_PKG` を受け、データ幅が `1 / CONVERSION_RATIO`（`CONVERSION_RATIO = SLAVE data_width / MASTER data_width`）のマスター側バス `MASTER_PKG` に出力します。
コマンドはそのまま転送し、ライトデータチャネル（MDATA）の 1 ビートを複数ビートに分解し、レスポンスチャネル（SRESP）の複数ビートを 1 ビートにまとめて返します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `SLAVE_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | スレーブ側（広い側）のバスパッケージ |
| `MASTER_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | マスター側（狭い側）のバスパッケージ |
| `SLAVE_FIFO` | param | `bbool` | `false` | スレーブ側 FIFO を有効にする |
| `SLAVE_FIFO_MCMD_DEPTH` | param | `u32` | `2` | スレーブ側 MCMD FIFO の段数 |
| `SLAVE_FIFO_MDATA_DEPTH` | param | `u32` | `2` | スレーブ側 MDATA FIFO の段数 |
| `SLAVE_FIFO_SRESP_DEPTH` | param | `u32` | `2` | スレーブ側 SRESP FIFO の段数 |
| `MASTER_FIFO` | param | `bbool` | `false` | マスター側 FIFO（全チャネル）を有効にする |
| `MASTER_FIFO_MCMD_DEPTH` | param | `u32` | `2` | マスター側 MCMD FIFO の段数 |
| `MASTER_FIFO_MDATA_DEPTH` | param | `u32` | `2` | マスター側 MDATA FIFO の段数 |
| `MASTER_FIFO_SRESP_DEPTH` | param | `u32` | `2` | マスター側 SRESP FIFO の段数 |
| `ALLIGNED_ACCESS_ONLY` | param | `bbool` | `false` | `true` のとき、`maddr` がスレーブ側の `data_width` に揃っている前提で変換する（前提条件を参照） |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `slave_if` | `pzcorebus_if::<SLAVE_PKG>::slave` | - | 広い側。上流のマスターを接続する |
| `master_if` | `pzcorebus_if::<MASTER_PKG>::master` | - | 狭い側。下流のスレーブを接続する |

### 前提条件

- 両側とも MEMORY_H プロファイルにしてください（[protocol.md](../protocol.md#9-幅の変換)）。
- `data_width` 以外のパラメータは、両側で一致させてください。
- `ALLIGNED_ACCESS_ONLY = true` の場合、`maddr` はスレーブ側の `data_width` に揃えてください。

### 動作

**コマンド（MCMD）**

- 全フィールドをそのまま転送します。

**ライトデータ（MDATA）**

- スレーブ側の 1 ビートを、マスター側のデータ幅ごとのレーンに分け、1 レーンずつマスター側の 1 ビートとして出力します（`mdata`・`mdata_byteen` とも）。
- 最初のビートのレーンは、`maddr` が示すスレーブ側ワード内のマスター側ワードの位置です。アトミックとメッセージではレーン 0 から始めます。
- 以降はビートごとに次のレーンに進みます。現在の RTL は、コマンドと最初のビートを同じサイクルに受け付けると、2 ビート目以降のレーンが前のバーストの値から続きます（[既知の不具合 3](../known_issues.md#3-pzcorebus_downsizerレーン番号の更新に古い値を使う)）。
- マスター側のビート数は、`mlength` にマスター側ワード内のユニットオフセットを加えた値から決まります。現在の RTL はスレーブ側ワード内のオフセットを加えるため、ビート数が多くなることがあります（[既知の不具合 1](../known_issues.md#1-pzcorebus_downsizerライトデータのビート数が多くなる)）。
- スレーブ側の 1 ビートの転送は、バーストの最後のビート、または最上位レーンのビートを出力したときに完了します。

**レスポンス（SRESP）**

- マスター側の複数ビートを 1 つのスレーブ側ビートにまとめます。
  - マスター側の `sresp_uniten` が立っているユニットのデータを、スレーブ側 `sdata` の対応する位置に入れます。
  - 次のいずれかのマスター側ビートを受けたときに、スレーブ側に 1 ビートを出します。
    - データなしのレスポンス
    - `sresp_last != 0`
    - スレーブ側ワードの最後のユニットが有効
  - それ以外のマスター側ビートは、受け取って保持します。
- スレーブ側の各フィールド：
  - `serror`：まとめたマスター側ビートの `serror` の OR
  - `sinfo`：まとめた最初のマスター側ビートの値（`response_info_width > 0` のとき）
  - `sresp`・`sid`・`sresp_last`：マスター側の値をそのまま出します

**レイテンシ・バッファ**

- 変換部ではサイクルの遅れはありません。レスポンスは、スレーブ側の 1 ビートがそろうまで保持してから出力します。
