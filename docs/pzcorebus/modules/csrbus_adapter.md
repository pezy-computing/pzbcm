# pzcorebus_csrbus_adapter

メモリプロファイルの pzcorebus を CSR プロファイルの pzcorebus に変換するアダプタです。メモリバスの 1 リクエストを、ユニット単位の複数の CSR アクセスに分割して発行し、CSR 側のレスポンスをまとめてメモリバスのレスポンスとして返します。

| モジュール | 概要 |
|---|---|
| `pzcorebus_csrbus_adapter` | メモリバス（スレーブ側）から CSR バス（マスタ側）へのアダプタ本体 |

## pzcorebus_csrbus_adapter

`membus_slave_if` で受けたメモリバスのリクエストを、`unit_data_width` 単位の CSR アクセスに分割して `csrbus_master_if` に出力します。CSR 側から返ったレスポンスは、メモリバスのリクエスト単位にまとめて（リードはデータ幅ごとのビートに組み立てて）`membus_slave_if` に返します。

### ジェネリクス・パラメータ

| 名前 | 種類（ジェネリクス／param） | 型 | 既定値 | 説明 |
|---|---|---|---|---|
| `MEMBUS_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | メモリバス側（スレーブ側）のバス構成 |
| `CSRBUS_PKG` | ジェネリクス | `pzcorebus_proto_pkg` | なし | CSR バス側（マスタ側）のバス構成 |
| `MAX_NP_REUQESTS` | param | `u32` | `2` | CSR 側に同時に発行できる未完了の non-posted CSR アクセスの数。2 以上を指定する（名前の綴りはコードのまま） |
| `SRESP_INFO_DEPTH` | param | `u32` | `MAX_NP_REUQESTS` | レスポンス待ちにできるメモリバスの non-posted リクエストの数 |
| `CSRBUS_ADDRESS_WIDTH` | param | `u32` | `CSRBUS_PKG::BUS_CONFIG.address_width` | CSR アドレスとして使うビット数。メモリバスのアドレスの下位 `CSRBUS_ADDRESS_WIDTH` ビットを使う |
| `SLAVE_SLICER_MCMD` | param | `bbool` | `true` | メモリバス側スライサ（[slicer.md](slicer.md)）の MCMD 段を有効にする |
| `SLAVE_SLICER_MDATA` | param | `bbool` | `true` | メモリバス側スライサの MDATA 段を有効にする |
| `SLAVE_SLICER_SRESP` | param | `bbool` | `true` | メモリバス側スライサの SRESP 段を有効にする |
| `MASTER_SLICER_MCMD` | param | `bbool` | `true` | CSR バス側スライサの MCMD 段を有効にする |
| `MASTER_SLICER_SRESP` | param | `bbool` | `true` | CSR バス側スライサの SRESP 段を有効にする |

### ポート

| 名前 | 方向・modport | 型 | 説明 |
|---|---|---|---|
| `i_clk` | input | `clock` | クロック |
| `i_rst` | input | `reset` | リセット |
| `i_base_id` | input | `CSRBUS_PKG::pzcorebus_id` | CSR 側に出力する `mid` のベース値（後述） |
| `i_force_np_write` | input | `logic` | 1 のとき、メモリバスの WRITE（posted）を CSR 側では WRITE_NP として発行する |
| `i_wait_for_all_sresp` | input | `logic` | 1 のとき、CSR 側の non-posted アクセスを、未完了の non-posted アクセスがすべて完了してから発行する |
| `membus_slave_if` | modport `pzcorebus_if::<MEMBUS_PKG>::slave` | － | メモリバスのマスタを接続する側 |
| `csrbus_master_if` | modport `pzcorebus_if::<CSRBUS_PKG>::master` | － | CSR バスのスレーブを接続する側 |

### 前提条件

- `MEMBUS_PKG` は MEMORY_H プロファイル、`CSRBUS_PKG` は CSR プロファイルに設定してください。MEMORY_L には対応しません。
- CSR バスのデータ幅は、メモリバスの `unit_data_width` と同じにしてください。
- `MAX_NP_REUQESTS` は 2 以上にしてください。
- `i_base_id` の下位 `$clog2(MAX_NP_REUQESTS)` ビットは 0 にしてください。
- MESSAGE / MESSAGE_NP、ATOMIC / ATOMIC_NP は入力しないでください（非対応です）。今後、非対応のコマンドにはエラーレスポンス（`serror = 1`）を返せるようにすることを検討しています。

### 動作

#### リクエストの分割

- `i_force_np_write` / `i_wait_for_all_sresp` は、メモリバスの MCMD を受け付けたときの値が、そのリクエストに対して使われます。
- メモリバスの MCMD は、次の条件をすべて満たすときに受け付けます。
  - 前に受け付けた MCMD の CSR アクセスを、すべて発行し終わっている。
  - non-posted コマンドの場合は、レスポンス待ちのリクエストが `SRESP_INFO_DEPTH` 個未満である。
- リクエストの範囲（[protocol.md 5.1](../protocol.md#51-転送の範囲)）のユニットごとに、CSR アクセスを 1 回発行します（バイトイネーブルが 0 のユニットは除く。後述）。
- CSR 側の出力：
  - `mcmd`：メモリバスの `mcmd`。`i_force_np_write = 1` のときは WRITE を WRITE_NP に置き換える。
  - `mid`：後述。
  - `maddr`：そのユニットのアドレスの下位 `CSRBUS_ADDRESS_WIDTH` ビット。
  - `minfo`：メモリバスの `minfo` をそのまま出力。
  - `mdata` / `mdata_byteen`：MDATA の現在ビートから現在のユニットの部分を切り出したもの。メモリバス側が byte enable を使わない場合は `'1`。
- メモリバスが byte enable を使う場合、現在のユニットの byte enable がすべて 0 なら、そのユニットの CSR アクセスは発行せずに読み飛ばします。ユニットの一部だけ有効な場合は発行し、CSR 側が byte enable を使わないときは部分書き込みの情報は失われます。

#### レスポンスの結合

- メモリバスへのレスポンスは、メモリバスのリクエスト順に返ります。
- `sinfo` は 0 です。
- READ：CSR のレスポンスの `sdata` をユニットの位置に並べ、ビートの最後のユニットを受けたとき、またはリクエストの最後の CSR レスポンスを受けたときに、メモリバスに 1 ビートのレスポンスを出力します。
  - `response_boundary` での分割は行いません。
- データなしの non-posted コマンド（WRITE_NP など）：最後の CSR レスポンスを受けたときにレスポンスを返します。末尾のユニットを読み飛ばした場合も、レスポンスを返します。現在の RTL は、この場合に受け付けを待たずにレスポンスを取り下げます（[既知の不具合 5](../known_issues.md#5-pzcorebus_csrbus_adaptermresp_accept-を待たずにレスポンスを取り下げる)）。
- `serror`：途中の CSR レスポンスの `serror` は、次にメモリバスに出力するビートの `serror` に OR されます。
- `i_force_np_write` によって WRITE_NP に置き換えた WRITE では、CSR 側のレスポンスは受け取って破棄し、メモリバスにはレスポンスを返しません。`serror` も通知されません。現在の RTL は、レスポンスを捨てるかどうかを 1 つ前のリクエストの値から決めています（[既知の不具合 6](../known_issues.md#6-pzcorebus_csrbus_adapterignore_response-を-1-つ前のコマンドの-i_force_np_write-から作る)）。
- non-posted のライトで全ユニットの byte enable が 0 の場合も、レスポンスを返します。現在の RTL はこの場合にレスポンスを返しません（[既知の不具合 4](../known_issues.md#4-pzcorebus_csrbus_adapterバイトイネーブルがすべて-0-の-write_np-にレスポンスが返らない)）。

#### CSR アクセスの発行条件

- CSR 側の non-posted アクセスは、次の条件をすべて満たすときに発行します。posted アクセスは待たずに発行します。
  - 未完了の non-posted アクセスが `MAX_NP_REUQESTS` 個未満である。
  - `i_wait_for_all_sresp = 1` の場合は、未完了の non-posted アクセスがない。

#### `i_base_id` と CSR 側の ID

- CSR 側の `mid` は `i_base_id | 番号` です。番号は 0 から `MAX_NP_REUQESTS - 1` を循環します（non-posted アクセスごとに 1 進む）。posted アクセスにも同じ式で `mid` が付きますが、番号は進みません。
- CSR のレスポンスは `sid` の下位 `$clog2(MAX_NP_REUQESTS)` ビットで対応するアクセスを特定します。

#### 順序の保証

- CSR のレスポンスは、発行順に並べ替えて結合します。
