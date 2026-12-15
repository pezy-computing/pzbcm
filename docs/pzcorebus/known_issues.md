# pzcorebus の既知の不具合

Veryl 版の pzcorebus（`veryl/rtl/` 以下）の RTL で見つかった不具合です。各モジュールの資料（[modules/](modules/)）には本来の動作を書き、現在の RTL との違いはここにまとめます。

| No. | モジュール | 内容 | 状態 |
|---|---|---|---|
| 1 | `pzcorebus_downsizer` | ライトデータのビート数が多くなる | 未修正 |
| 2 | `pzcorebus_1_to_m_switch` | `SELECT_LSB` の既定値が誤っている | 未修正 |
| 3 | `pzcorebus_downsizer` | レーン番号の更新に古い値を使う | 未修正 |
| 4 | `pzcorebus_csrbus_adapter` | バイトイネーブルがすべて 0 の `WRITE_NP` にレスポンスが返らない | 未修正 |
| 5 | `pzcorebus_csrbus_adapter` | `mresp_accept` を待たずにレスポンスを取り下げる | 未修正 |
| 6 | `pzcorebus_csrbus_adapter` | `ignore_response` を 1 つ前のコマンドの `i_force_np_write` から作る | 未修正 |
| 7 | `pzcorebus_dummy_slave` | `MESSAGE_NP` を受けると止まる | 未修正 |
| 8 | `pzcorebus_dummy_slave` | `ATOMIC_NP` にライトデータを受け取る前に応答する | 未修正 |
| 9 | `pzcorebus_mreq_packer` | そろったバーストの数のカウンタがあふれる | 未修正 |
| 10 | `pzcorebus_upsizer` | 使われない CSR 用の分岐が残っている | 未修正 |
| 11 | `pzcorebus_slicer` | リクエストとレスポンスの段の番号がそろわない | 未修正 |

## 1. pzcorebus_downsizer：ライトデータのビート数が多くなる

**箇所**：`veryl/rtl/pzcorebus_downsizer/pzcorebus_downsizer_request_path.veryl` の `get_initial_mlength_count`（58〜66 行目）

```veryl
return pzcorebus_utils_pkg::<SLAVE_PKG>::get_mlength_aligned(mcmd.mcmd, mcmd.maddr, mcmd.mlength);
```

**内容**

- 残りの長さ `mlength_count` の初期値に、スレーブ側（広い側）のワード内のユニットオフセットを加えています。
- マスター側の最初のビートは、アドレスが指すレーン k から送るため、レーン 0〜k−1 の分（k × `DATA_SIZE` ユニット）が残りの長さから引かれません。
- その結果、最後のビートの判定（95 行目、`mlength_count[0] <= DATA_SIZE`）が遅れます。

**起きる条件**：データの始まりが広いワードの 2 番目以降のレーン（k > 0）にあり、終わりがそれより後の広いワードの最後のレーン以外にあるとき。

**例**：変換比 1:2、マスター側の `data_size` が 4。アドレスがユニット 5（レーン 1）、長さ 4 のライト。

| マスター側のビート | レーン | `mlength_count[0]` | 判定 |
|---|---|---|---|
| 1 | 1 | 9（= 4 + 5） | レーンが最後なので、スレーブ側のビート 1 を受け付ける |
| 2 | 0 | 5 | 5 > 4 なので最後と判定しない |
| 3 | 1 | 1 | 最後と判定する |

本来は 2 ビートで終わるところが 3 ビートになります。1:N の変換では、最大 N − 1 ビート多くなります。

**影響**：マスター側のライトデータのビート数が、コマンドから決まるバースト長より多くなり、プロトコル違反になります。

**修正案**：初期値をマスター側（狭い側）のワード内のオフセットで計算します。

```veryl
return pzcorebus_utils_pkg::<MASTER_PKG>::get_mlength_aligned(mcmd.mcmd, mcmd.maddr, mcmd.mlength);
```

引数の型は `SLAVE_PKG` 側の型なので、必要なら `as` で揃えます。SV 版（`pzcorebus_downsizer/pzcorebus_downsizer_request_path.sv`）は、マスター側のワード内のオフセットで数えています。

## 2. pzcorebus_1_to_m_switch：SELECT_LSB の既定値が誤っている

**箇所**：`veryl/rtl/pzcorebus_switch/pzcorebus_1_to_m_switch.veryl`（9 行目）、`pzcorebus_mreq_1_to_m_switch.veryl` の `SELECT_LSB`

```veryl
param SELECT_LSB: u32 = PKG::BUS_CONFIG.id_width - SELECT_WIDTH,
```

**内容**：1-to-m スイッチは、内部デコード（`EXTERNAL_DECODE = false`）のとき、`maddr[SELECT_LSB +: SELECT_WIDTH]` で送り先を選びます。既定値は、アドレスの上位ビットを指す `address_width - SELECT_WIDTH` であるべきですが、`id_width` を基準にしています。m-to-1 スイッチ（`sid` で戻し先を選ぶ）の既定値を写した誤りと考えられます。

**影響**：`SELECT_LSB` を指定せずに内部デコードを使うと、アドレスの意図しないビットで送り先が決まります。

**修正案**：既定値を `PKG::BUS_CONFIG.address_width - SELECT_WIDTH` にします（SV 版と同じ）。

## 3. pzcorebus_downsizer：レーン番号の更新に古い値を使う

**箇所**：`veryl/rtl/pzcorebus_downsizer/pzcorebus_downsizer_request_path.veryl` の `always_ff`（45〜56 行目）

```veryl
} else if master_if.mdata_ack() {
  mlength_count[1] = mlength_count[0] - DATA_SIZE;
  mdata_count[1]   = mdata_count[1] + 1;   // 保持していた値 + 1
} else if slave_if.mcmd_with_data_ack() {
  mdata_count[1]   = mdata_count[0];
}
```

**内容**：新しいバーストの最初のビートで送るレーンは、`mdata_count[0]`（新しいコマンドの初期値）です。次のレーンを `mdata_count[1] + 1` で計算しているため、コマンドと最初のビートを同じサイクルに受け付けると（`mdata_ack` の分岐が優先される）、初期値が保持されず、2 ビート目以降のレーンが前のバーストの値から続きます。前段の `pzcorebus_mreq_aligner` により、コマンドと最初のデータを同じサイクルに受け付けることはよく起こります。

**例**：変換比 1:4。前のバーストがレーン 3 で終わり（`mdata_count[1] = 3`）、新しいコマンドの初期レーンが 1。

| ビート | 送るレーン | 本来のレーン |
|---|---|---|
| 1 | 1 | 1 |
| 2 | 0 | 2 |

**影響**：2 ビート目以降、誤ったレーンのデータとバイトイネーブルを送ります。

**修正案**：`mdata_count[1] = mdata_count[0] + 1;` にします（SV 版と同じ）。

## 4. pzcorebus_csrbus_adapter：バイトイネーブルがすべて 0 の WRITE_NP にレスポンスが返らない

**箇所**：`veryl/rtl/pzcorebus_csrbus_adapter/pzcorebus_csrbus_adapter.veryl`

- 191〜199 行目：バイトイネーブルが 0 のユニットは、CSR アクセスを出さずに読み飛ばす（`write_data_inactive`）
- 225〜231 行目：出した CSR アクセスの数を `sresp_count` として記録する
- 372〜375 行目、420〜430 行目、480〜486 行目：数が 0 のとき、`sresp_done[2]` でレスポンス情報を捨て、`is_length_count_last` は常に偽なので、メモリバスにレスポンスを出さない

```veryl
sresp_done[2] = (!sresp_count_empty) && (sresp_count[1] == 0);
...
return (!empty) && (sresp_count >: 0) && (length_count == sresp_count);
```

**内容**：`WRITE_NP` のすべてのユニットのバイトイネーブルが 0 だと、CSR アクセスを 1 回も出さず、メモリバスにレスポンスを返さないまま、レスポンス情報を捨てます。

**影響**：non-posted のコマンドに必ずレスポンスを返す規則に反し、マスターがレスポンスを待ち続けます。同じ ID の後続のレスポンスとの対応も崩れます。プロトコルでは、バイトイネーブルがすべて 0 のライトは許されます（[protocol.md 6](protocol.md#6-ライトデータ)）。

**修正案**：出した CSR アクセスの数が 0 のときも、データなしのレスポンスを 1 つ返します。`sresp_done[2]` の条件で `slicer_if.sresp_valid` を 1 にし、`mresp_accept` を受けてからレスポンス情報を捨てます。

## 5. pzcorebus_csrbus_adapter：mresp_accept を待たずにレスポンスを取り下げる

**箇所**：`veryl/rtl/pzcorebus_csrbus_adapter/pzcorebus_csrbus_adapter.veryl`

```veryl
// 224〜231 行目：CSR アクセスの数は、最後のユニットを処理したとき（読み飛ばしを含む）に push
sresp_count_push = (update != '0) && length_count_last && csrbus_if.is_mcmd_non_posted();

// 372〜375 行目
sresp_done[1] = sresp_valid[2];            // mresp_accept を見ていない
info_fifo_pop = sresp_done != '0;

// 421〜431 行目
sresp_valid[2] = is_length_count_last(length_count[0], sresp_count_empty, sresp_count[1]);
...
slicer_if.sresp_valid = csrbus_if.sresp_valid || sresp_valid[2];
```

**内容**：non-posted のライトでは、途中の CSR レスポンスを吸収し、メモリバスにはレスポンスを 1 回だけ返します。最後に出した CSR アクセスより後ろに、バイトイネーブルが 0 で読み飛ばすユニットがあると、最後の CSR レスポンスが返った後で CSR アクセスの数が push されることがあります（読み飛ばしも 1 サイクルに 1 ユニットずつ処理するため、データが遅れなくても起こりえます）。このとき、それまでの CSR レスポンスはすべて吸収済みで、アダプタは `sresp_valid[2]` で自らレスポンスを出しますが、同じサイクルに `sresp_done[1]` でレスポンス情報を捨てるため、次のサイクルには valid が下がります。

**影響**：メモリバス側（`slicer_if`）がそのサイクルに受け付けないと、レスポンスが失われ、accept まで valid を保持する規則にも反します。

**修正案**：`sresp_done[1] = sresp_valid[2] && slicer_if.mresp_accept;` にします。`sresp_valid[2]` は保持値から決まるので、受け付けられるまで真のまま保たれます。`busy` の解除と `serror` の消去も `sresp_done` に従うので、同じ条件になります。

## 6. pzcorebus_csrbus_adapter：ignore_response を 1 つ前のコマンドの i_force_np_write から作る

**箇所**：`veryl/rtl/pzcorebus_csrbus_adapter/pzcorebus_csrbus_adapter.veryl`

```veryl
// 147〜149 行目：WRITE → WRITE_NP の置き換えは、受け付けるコマンドの値
mcmd[0] = get_mcmd(slicer_if.mcmd, slicer_if.minfo as pzcorebus_sideband_info);

// 151〜159 行目：sideband_info は受け付けたときにレジスタへ取り込む
} else if slicer_if.mcmd_ack() {
  sideband_info = slicer_if.minfo as pzcorebus_sideband_info;
}

// 217〜220 行目：レスポンス情報は受け付けたサイクルに push する
sresp_info[0] = get_sresp_info(slicer_if.get_mcmd(), sideband_info);   // 1 つ前のコマンドの値

// 305〜308 行目
WRITE: { info.ignore_response = sideband_info.force_np_write; }
```

**内容**：`i_force_np_write` はコマンドごとに `minfo` に詰めて運ばれます（81〜84 行目）。受け付けたサイクルの `sideband_info` には、まだ 1 つ前のコマンドの値が入っているため、`WRITE_NP` への置き換え（今のコマンドの値）と `ignore_response`（1 つ前のコマンドの値）で、違うコマンドの値を見ています。1 つ前の値が 0 で今の値が 1 のとき（リセット直後の最初のコマンドを含む）、posted の `WRITE` を `WRITE_NP` に置き換えたうえで、`ignore_response = 0` としてレスポンス情報を push します。

**影響**：posted の `WRITE` にメモリバスのレスポンスが返り、プロトコル違反になります。

**修正案**：`sresp_info[0] = get_sresp_info(slicer_if.get_mcmd(), slicer_if.minfo as pzcorebus_sideband_info);` にして、今のコマンドの値を使います。

## 7. pzcorebus_dummy_slave：MESSAGE_NP を受けると止まる

**箇所**：`veryl/rtl/pzcorebus_dummy/pzcorebus_dummy_slave.veryl`（メモリバスの場合）

```veryl
// 92〜102 行目
} else if bus_if.mcmd_ack() {
  scmd_accept = bus_if.mcmd == pzcorebus_mcmd::MESSAGE;   // MESSAGE 以外は 0 にする
}

// 114〜128 行目（レスポンスを出すのは sresp_valid[0] && sresp_valid[1]）
} else if bus_if.mcmd_non_posted_ack() {
  sresp_valid[0] = true;
  sresp_valid[1] = bus_if.is_mcmd_with_response_data();   // MESSAGE_NP は 0
} else if bus_if.mdata_last_ack() {
  sresp_valid[1] = sresp_valid[0];                        // ライトデータの最後で 1 にする
}
```

**内容**：データなしのレスポンスを返すコマンドでは、ライトデータの最後のビートで `sresp_valid[1]` を 1 にします。`MESSAGE_NP` にはライトデータがないため、レスポンスを出さず、`scmd_accept` も 0 のまま戻りません。SV 版も同じ構造です。

**影響**：`MESSAGE_NP` を受けた後、コマンドを一切受け付けなくなり、バスが止まります。

**修正案**：`sresp_valid[1]` の初期値を、ライトデータを伴わないコマンドで 1 にします。

```veryl
sresp_valid[1] = bus_if.is_mcmd_no_data();   // READ と MESSAGE_NP はすぐ、WRITE_NP と ATOMIC_NP はライトデータの最後の後
```

この形にすると、不具合 8（`ATOMIC_NP` にライトデータを受け取る前に応答する）も同時に直ります。

## 8. pzcorebus_dummy_slave：ATOMIC_NP にライトデータを受け取る前に応答する

**箇所**：`veryl/rtl/pzcorebus_dummy/pzcorebus_dummy_slave.veryl`（114〜128 行目）

```veryl
} else if bus_if.mcmd_non_posted_ack() {
  sresp_valid[0] = true;
  sresp_valid[1] = bus_if.is_mcmd_with_response_data();   // ATOMIC_NP は 1
```

**内容**：`ATOMIC_NP` はデータ付きのレスポンスを返すため、コマンドを受け付けた直後からレスポンスの valid が 1 になり、ライトデータを受け取ったかどうかを見ません。

**影響**：ライトデータを伴う non-posted のコマンドは、ライトデータをすべて受け取ってから応答する規則（[protocol.md 7.2](protocol.md#72-コマンドとレスポンスの対応)）に反します。

**修正案**：不具合 7 と同じく、`sresp_valid[1] = bus_if.is_mcmd_no_data();` にします。`ATOMIC_NP` の `sresp_valid[1]` は、ライトデータの最後のビートで 1 になります。

## 9. pzcorebus_mreq_packer：そろったバーストの数のカウンタがあふれる

**箇所**：`veryl/rtl/pzcorebus_mreq_packer/pzcorebus_mreq_packer.veryl`（72〜100 行目、128〜131 行目）

```veryl
const WRITE_REQ_COUNT_WIDTH: u16 = $clog2(MCMD_DEPTH + 1);
...
write_req_count_up   = bus_if[0].mdata_last_ack();   // 入力側でバーストの最後を受け取ったら +1
write_req_count_down = write_done;                   // 下流にコマンドとデータを送り終えたら -1
...
write_ready = (write_command_done || bus_if[1].mcmd_with_data_valid())
           && (write_req_count != 0);
```

**内容**：`write_req_count` は、最後のビートまで受け取ったが下流に送り終えていないバーストの数で、上限は `2^$clog2(MCMD_DEPTH + 1) − 1` です。ライトデータの受け付けはこの数を見ていないため、次の場合に上限を超えて 0 に戻ります。

- ライトデータが先行しない場合でも、コマンド FIFO の `MCMD_DEPTH` 個と、コマンドを送り終えてデータを送っている途中の 1 個で、最大 `MCMD_DEPTH + 1` になります。`MCMD_DEPTH + 1` が 2 のべき乗（`MCMD_DEPTH` が 1、3、7、…）のとき、あふれます。
- ライトデータが先行する場合は、まだコマンド FIFO に入っていないコマンドの分も数えるため、`MCMD_DEPTH` によらずあふれる可能性があります。

**例**：`MCMD_DEPTH = 1`（幅 1）。コマンド 1 を下流が受け付けてデータが詰まっている間（数 1）に、コマンド 2 とそのデータを受け取ると、数が 2 になり 0 に戻ります。

**影響**：数が実際より少なくなり、データがそろっているライトコマンドを送り出さずに止まることがあります。

**修正案**：

1. カウンタの幅をパラメータにし、既定値を MDATA FIFO の深さから決めます（`$clog2(MDATA の深さ + 1)`）。MDATA FIFO にそろうバーストの数は、その深さを超えません。
2. それとは別に、`write_req_count` が上限に達している間は、入力側の `sdata_accept` を下げます。上限に達しているときは数が 0 でないので、先頭のライトコマンドは送り出せ、止まることはありません。入力側のライトデータは `bus_if[0]` から直接 `u_mdata_fifo` につながっているため、その間で valid と accept を止める処理（または MDATA FIFO の許可信号）を足し、カウンタを増やす条件もその後の accept で数えます。

## 10. pzcorebus_upsizer：使われない CSR 用の分岐が残っている

**箇所**：`veryl/rtl/pzcorebus_upsizer/pzcorebus_upsizer.veryl`（27〜52 行目）

```veryl
if SLAVE_PKG::IS_MEM :g_aligner {
  inst u_aligner: pzcorebus_mreq_aligner::<SLAVE_PKG> ...
} else {
  inst u_slave_fifo: pzcorebus_fifo::<SLAVE_PKG> ...   // CSR 用
}
```

**内容**：`pzcorebus_upsizer` は MEMORY_H 専用ですが、CSR のときに aligner の代わりに FIFO を使う分岐が残っています。変換部は CSR に対応していません。

- `pzcorebus_upsizer_request_path.veryl`：ライトデータをライトデータチャネル（`mdata_ack()`）から振り分けるため、コマンドチャネルにライトデータを載せる CSR では働きません。
- `pzcorebus_upsizer_response_path.veryl`：レーンを `sresp_uniten` から決めるため、`sresp_uniten` のない CSR では、リードデータを常にレーン 0 から取り出します。

**影響**：CSR の `SLAVE_PKG` を指定してもエラーにならず、正しく変換しない回路ができます。

**修正案**：CSR 用の分岐を削除します（aligner を常に使う）。あわせて、MEMORY_H 以外の `SLAVE_PKG`・`MASTER_PKG` を指定したときに、エラーにする仕組みがあれば入れます。CSR のデータ幅の変換には `pzcorebus_csrbus_upsizer` を使います。

## 11. pzcorebus_slicer：リクエストとレスポンスの段の番号がそろわない

**箇所**：`veryl/rtl/pzcorebus_slicer/pzcorebus_slicer.veryl`（48〜60 行目、103〜118 行目）、`veryl/rtl/pzcorebus_slicer/pzcorebus_bundled_slicer.veryl`（41 行目、59 行目）。SV 版の `pzcorebus_slicer.sv`・`pzcorebus_bundled_slicer.sv` も同じです。

```veryl
// MCMD（入力がスレーブ側）
inst u_slicer: $std::slicer #( ASCENDING_ORDER: ASCENDING_ORDER, ... )( i_valid: slave_if.mcmd_valid, ... );
// SRESP（入力がマスター側）
inst u_slicer: $std::slicer #( ASCENDING_ORDER: ASCENDING_ORDER, ... )( i_valid: master_if.sresp_valid, ... );
```

**内容**：`ASCENDING_ORDER` は、リクエストとレスポンスで同じ位置の段に同じ番号のインスタンスを割り当てるためのパラメータです。`$std::slicer` は `true` で入力側の段を `g[0]` にしますが、MCMD・MDATA と SRESP に同じ値を渡しているため、MCMD・MDATA の `g[0]` はスレーブ側、SRESP の `g[0]` はマスター側になり、番号が逆になります。

**影響**：段を階層名で指定する場合に、リクエストとレスポンスで同じ位置の段を同じ番号で指定できません。回路の機能には影響しません。

**修正案**：リクエストとレスポンスの両方を含むモジュールでは、SRESP のスライサに `!ASCENDING_ORDER` を渡します。`pzcorebus_mreq_slicer`・`pzcorebus_sresp_slicer` 単体は片方向なので、そのままです。
