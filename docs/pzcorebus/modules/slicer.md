# pzcorebus_slicer

pzcorebus の各チャネルにレジスタスライス（パイプラインレジスタ）を挿入するモジュール群です。valid / データと accept の両方のタイミングパスを切ります。

| モジュール | 概要 |
|---|---|
| `pzcorebus_slicer` | コマンドチャネル（MCMD）、ライトデータチャネル（MDATA）、レスポンスチャネル（SRESP）の 3 チャネルにスライスを挿入する |
| `pzcorebus_mreq_slicer` | リクエスト側（MCMD と MDATA）だけにスライスを挿入する |
| `pzcorebus_mreq_array_slicer` | `pzcorebus_mreq_slicer` と同じ処理を `N` 本のリクエストインターフェースの配列に対して行う |
| `pzcorebus_sresp_slicer` | レスポンスチャネル（SRESP）だけにスライスを挿入する |
| `pzcorebus_sresp_array_slicer` | `pzcorebus_sresp_slicer` と同じ処理を `N` 本のレスポンスインターフェースの配列に対して行う |
| `pzcorebus_bundled_slicer` | `pzcorebus_bundled_if`（[interface.md](../interface.md#7-複数のバスを束ねる)）で束ねたバスにスライスを挿入する |

## 共通の動作

チャネルごとに独立したスライスを `<CH>_STAGES` 段挿入します。

- レイテンシ：1 段につき 1 サイクルです。`<CH>_STAGES` 段のチャネルは `<CH>_STAGES` サイクルの遅延になります。
- `FULL_BANDWIDTH = true`：各段が 2 ビートを保持できます。毎サイクル 1 ビートを転送できます。
- `FULL_BANDWIDTH = false`：各段が 1 ビートだけを保持します。データを保持している間は次のビートを受け付けないため、スループットは 1 ビート／2 サイクルが上限です。回路は小さくなります。
- `USE_RESET`：valid は常にリセットされます。`USE_RESET = true` のときは、出力側の段のデータもリセットされます。それ以外の段のデータはリセットされません。
- `ASCENDING_ORDER`：機能には影響しません。スライス段のインスタンスの番号の付け方だけが変わります。`true` では入力側の段が `g[0]`、`false` では出力側の段が `g[0]` になります。リクエストとレスポンスで同じ位置にある段に、同じ番号を割り当てるために使います（たとえば、リクエスト用のスライサを `true`、レスポンス用のスライサを `false` にすると、どちらもスレーブ側の段が `g[0]` になります）。
- `DISABLE_MBFF`：`true` のとき、データレジスタが MBFF（マルチビットフリップフロップ）にまとめられないようにします。
- 各チャネル内のビートの順序は保たれます。チャネルごとに独立したスライスなので、チャネル間の相対的なタイミングは保たれません。
- `<CH>_VALID = false` または `<CH>_STAGES = 0` のチャネルはスライスを置かず、valid・accept・データを直結します（レイテンシ 0）。

## ジェネリクス・パラメータ

6 モジュールで共通です。各モジュールは、自分が扱うチャネルのパラメータだけを持ちます。`ASCENDING_ORDER`、`FULL_BANDWIDTH`、`DISABLE_MBFF`、`USE_RESET` は全チャネル共通です。

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 | 持つモジュール |
|---|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成を与えるパッケージ | すべて |
| `N_MREQ` | ジェネリクス | `u32` | なし | リクエストインターフェースの本数 | `bundled_slicer` |
| `N_SRESP` | ジェネリクス | `u32` | なし | レスポンスインターフェースの本数 | `bundled_slicer` |
| `N` | param | `u32` | `2` | インターフェースの本数 | `mreq_array_slicer`、`sresp_array_slicer` |
| `STAGES` | param | `u32` | `1` | 段数の既定値。各チャネルの `<CH>_STAGES` の既定値になる | すべて |
| `ASCENDING_ORDER` | param | `bbool` | `true` | スライス段のインスタンス番号の順序 | すべて |
| `FULL_BANDWIDTH` | param | `bbool` | `true` | `true`：毎サイクル 1 ビート転送できる、`false`：1 ビート／2 サイクル（回路は小さい） | すべて |
| `DISABLE_MBFF` | param | `bbool` | `false` | `true` でデータレジスタを MBFF にまとめさせない | すべて |
| `USE_RESET` | param | `bbool` | `true` | 出力側の段のデータをリセットする | すべて |
| `MCMD_VALID` | param | `bbool` | `true` | `false` で MCMD にスライスを置かない（素通し） | `slicer`、`mreq_slicer`、`mreq_array_slicer`、`bundled_slicer` |
| `MCMD_STAGES` | param | `u32` | `STAGES` | MCMD の段数。0 で素通し | `slicer`、`mreq_slicer`、`mreq_array_slicer`、`bundled_slicer` |
| `MDATA_VALID` | param | `bbool` | `true` | `false` で MDATA にスライスを置かない（素通し） | `slicer`、`mreq_slicer`、`mreq_array_slicer`、`bundled_slicer` |
| `MDATA_STAGES` | param | `u32` | `STAGES` | MDATA の段数。0 で素通し | `slicer`、`mreq_slicer`、`mreq_array_slicer`、`bundled_slicer` |
| `SRESP_VALID` | param | `bbool` | `true` | `false` で SRESP にスライスを置かない（素通し） | `slicer`、`sresp_slicer`、`sresp_array_slicer`、`bundled_slicer` |
| `SRESP_STAGES` | param | `u32` | `STAGES` | SRESP の段数。0 で素通し | `slicer`、`sresp_slicer`、`sresp_array_slicer`、`bundled_slicer` |

## ポート

6 モジュールで共通です。`slave_if` と `master_if` の modport だけがモジュールごとに異なります。

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `slave_if` | modport | － | 上流のマスタを接続する側 |
| `master_if` | modport | － | 下流のスレーブを接続する側 |

| モジュール | `slave_if` | `master_if` |
|---|---|---|
| `pzcorebus_slicer` | `pzcorebus_if::<PKG>::slave` | `pzcorebus_if::<PKG>::master` |
| `pzcorebus_mreq_slicer` | `pzcorebus_mreq_if::<PKG>::slave_mreq` | `pzcorebus_mreq_if::<PKG>::master_mreq` |
| `pzcorebus_mreq_array_slicer` | `pzcorebus_mreq_if::<PKG>::slave_mreq[N]` | `pzcorebus_mreq_if::<PKG>::master_mreq[N]` |
| `pzcorebus_sresp_slicer` | `pzcorebus_sresp_if::<PKG>::slave_sresp` | `pzcorebus_sresp_if::<PKG>::master_sresp` |
| `pzcorebus_sresp_array_slicer` | `pzcorebus_sresp_if::<PKG>::slave_sresp[N]` | `pzcorebus_sresp_if::<PKG>::master_sresp[N]` |
| `pzcorebus_bundled_slicer` | `pzcorebus_bundled_if::<PKG, N_MREQ, N_SRESP>::slave` | `pzcorebus_bundled_if::<PKG, N_MREQ, N_SRESP>::master` |

## 動作

- SRESP は `master_if` 側から `slave_if` 側へ流れます。
- リクエストとレスポンスの両方を扱うモジュール（`pzcorebus_slicer`、`pzcorebus_bundled_slicer`）では、`ASCENDING_ORDER` を SRESP には反転して適用し、リクエスト（MCMD・MDATA）と同じ位置の段が同じ番号になるようにします。現在の RTL は SRESP にも反転せずに適用しています（[既知の不具合 11](../known_issues.md#11-pzcorebus_slicerリクエストとレスポンスの段の番号がそろわない)）。
- 配列版（`pzcorebus_mreq_array_slicer`、`pzcorebus_sresp_array_slicer`）と `pzcorebus_bundled_slicer` は、インターフェースごとに独立したスライスを置きます。パラメータは全インターフェースで共通です。
