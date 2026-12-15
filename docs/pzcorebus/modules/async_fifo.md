# pzcorebus_async_fifo

クロックドメインが異なるマスタとスレーブの間を、非同期 FIFO でつなぐモジュール群です。

| モジュール | 概要 |
|---|---|
| `pzcorebus_async_fifo` | コマンドチャネル（MCMD）、ライトデータチャネル（MDATA）、レスポンスチャネル（SRESP）の 3 チャネルをクロック乗せ換えする |
| `pzcorebus_mreq_async_fifo` | リクエスト側（MCMD と MDATA）だけをクロック乗せ換えする |
| `pzcorebus_sresp_async_fifo` | レスポンスチャネル（SRESP）だけをクロック乗せ換えする |

## 共通の動作

- クロックドメインは 2 つです。`slave_if` 側（`i_slave_clk` / `i_slave_rst`、ドメイン `'s`）と `master_if` 側（`i_master_clk` / `i_master_rst`、ドメイン `'m`）です。MCMD と MDATA は `'s` から `'m` へ、SRESP は `'m` から `'s` へ乗せ換えます。
- チャネルごとに独立した非同期 FIFO を置きます。
- クロックの乗せ換えには、ジェネリクス `S` で与えるシンクロナイザを使います。`STAGES` はその段数です。
- レイテンシ：書き込んだデータが読み出し側で見えるまでに、書き込み側 2 サイクルと読み出し側 `STAGES + 1` サイクルかかります。クロックの位相によって、乗せ換えごとに 1 サイクル増えることがあります。読み出しで空いたエントリが書き込み側で使えるようになるまでも、逆向きに同じだけかかります。
- スループット：深さの既定値 `calc_default_depth(STAGES)` は `2 ** $clog2(2 * (STAGES + 4))` です（`STAGES = 2` で 16）。この深さでは、2 つのクロックの周波数比によらず全速で転送を続けられます。
- 各チャネル内のビートの順序は保たれます。チャネルごとに独立した FIFO なので、チャネル間の相対的なタイミングは保たれません。
- 出力データはリセットされません。
- リセット：`MERGE_RESET = true` のとき、`i_slave_rst` と `i_master_rst` のどちらかがアクティブになると両方のドメインをリセットします。解除はそれぞれのクロックに `RESET_SYNC_STAGES` 段のシンクロナイザ（`S`）で同期化します。`MERGE_RESET = false` のときは各ドメインのリセットをそのまま使います。

## ジェネリクス・パラメータ

3 モジュールで共通です。各モジュールは、自分が扱うチャネルの深さだけを持ちます。

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 | 持つモジュール |
|---|---|---|---|---|---|
| `PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | バスの構成を与えるパッケージ | すべて |
| `S` | ジェネリクス | `$std::synchronizer` | なし | シンクロナイザのモジュール（例：`$std::synchronizer_basic`） | すべて |
| `STAGES` | param | `u32` | `2` | クロック乗せ換えのシンクロナイザ段数 | すべて |
| `MCMD_DEPTH` | param | `u32` | `calc_default_depth(STAGES)` | MCMD FIFO の深さ（2 のべき乗） | `async_fifo`、`mreq_async_fifo` |
| `MDATA_DEPTH` | param | `u32` | `calc_default_depth(STAGES)` | MDATA FIFO の深さ（2 のべき乗） | `async_fifo`、`mreq_async_fifo` |
| `SRESP_DEPTH` | param | `u32` | `calc_default_depth(STAGES)` | SRESP FIFO の深さ（2 のべき乗） | `async_fifo`、`sresp_async_fifo` |
| `MERGE_RESET` | param | `bbool` | `false` | 両ドメインのリセットをまとめる | すべて |
| `RESET_SYNC_STAGES` | param | `u32` | `2` | `MERGE_RESET = true` のときのリセット同期化の段数 | すべて |

## ポート

3 モジュールで共通です。`slave_if` と `master_if` の modport だけがモジュールごとに異なります。

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_slave_clk` | input（`'s`） | `clock` | `slave_if` 側のクロック |
| `i_slave_rst` | input（`'s`） | `reset` | `slave_if` 側のリセット |
| `slave_if` | modport（`'s`） | － | 上流のマスタを接続する側 |
| `i_master_clk` | input（`'m`） | `clock` | `master_if` 側のクロック |
| `i_master_rst` | input（`'m`） | `reset` | `master_if` 側のリセット |
| `master_if` | modport（`'m`） | － | 下流のスレーブを接続する側 |

| モジュール | `slave_if` | `master_if` |
|---|---|---|
| `pzcorebus_async_fifo` | `pzcorebus_if::<PKG>::slave` | `pzcorebus_if::<PKG>::master` |
| `pzcorebus_mreq_async_fifo` | `pzcorebus_mreq_if::<PKG>::slave_mreq` | `pzcorebus_mreq_if::<PKG>::master_mreq` |
| `pzcorebus_sresp_async_fifo` | `pzcorebus_sresp_if::<PKG>::slave_sresp` | `pzcorebus_sresp_if::<PKG>::master_sresp` |

## 前提条件

3 モジュールで共通です。

- 深さ（`MCMD_DEPTH`、`MDATA_DEPTH`、`SRESP_DEPTH`）は 2 のべき乗にしてください。2 のべき乗以外ではデータが壊れます。既定値（`calc_default_depth(STAGES)`）は 2 のべき乗です。

## 動作

- MDATA FIFO（`pzcorebus_async_fifo`、`pzcorebus_mreq_async_fifo`）は、メモリプロファイルのときだけインスタンスされます。
- リセットは、モジュール内のすべての FIFO に共通に効きます。
