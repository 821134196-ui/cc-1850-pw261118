# 页索引的候选根发布：Coq 规格与可执行检查器

本目录从零实现了一个**分页索引**（B+ 树形状、页不可变、写时复制），
发布策略选用**候选根切换**（candidate-root switch），**不使用写前日志**：

1. 一次更新先构造新的候选树，只分配新页；
2. 新页逐页写入页存储（先子后父），页 id 单调递增且永不复用；
3. 全部新页持久化之后，才单步、原子地切换根指针。

因此任意崩溃点恢复出的根要么是旧根、要么是已完整持久化的新根；持有旧根的
读端只访问旧页，而旧页从不被改写。Coq 规格把这一论证形式化到
“每个合法崩溃点”，可执行检查器在内存页和项目自建的临时页文件上逐页注入
断电，验证恢复出的键序与来源和一次性建索引一致。

## 目录结构

```
coq/                 Coq 规格（无 Admitted / 无公理）
  Lib.v              通用列表与有序对引理
  Tree.v             页、森林、查找、结构不变量（叶容量/扇出）
  Decode.v           恢复加载器 decode / 稠密性 dense / 燃料单调性
  Publish.v          候选根发布模型、崩溃模型、主要定理
  ExtCheck.v         具体小页存储的抽取冒烟测试
  Extract.v          抽取入口（OCaml）
  _CoqProject        coq_makefile 使用的文件列表（可选）
ocaml/              可执行检查器
  btree.ml           不可变 COW B+ 树，扁平 int 数组页，分裂/重排计数
  store.ml           页存储、持久化/发布分离、恢复加载器、点查
  durability.ml      PIDX 临时页文件格式、写页/写根记录、截断恢复
  checker.ml         崩溃注入套件、发布边界读者、目标崩溃点、基准
  file_suite.ml      多批更新 + 真实文件截断重放
  vercheck.ml        负向对照（缺页/篡改/提前发布必须被检出）
  extract_check.ml   抽取代码与手写加载器的差分测试
scripts/
  build.sh           一次性构建（POSIX sh；Linux/macOS/git-bash）
  run-checks.sh      运行全部检查与基准
samples/
  sample.pidx        真实的页文件（含根记录，276 字节）
  sample-output.txt  生成该文件的输出与崩溃点偏移
  replay-output.txt  完整恢复与截断到 260 字节（根记录之前）的恢复结果
  README.md          样例说明
```

## 规格覆盖与关键定理

| 要求 | 位置 | 内容 |
| --- | --- | --- |
| 页构建 | `Tree.v` | `tree`/`forest`、`pbody` 持久页体、`leaf_cap`、`fanout`、`lookup`、`struct_ok`、`wf` |
| 恢复加载 | `Decode.v` | `decode` 按页 id 重建树，缺页返回 `None`；`dense` 与解码器逐步一致；燃料单调 |
| 根版本发布 | `Publish.v` | `update`、`well_formed_update`（新页 id 与旧页不相交）；`published_dense`、`published_recover` |
| 旧根可查询 | `Publish.v` | `old_root_after_cut`、`reader_old_snapshot`：页只追加、从不改写，旧根的展开序列稳定 |
| 崩溃恢复 | `Publish.v` | `legal_crash`（根切换必须发生在全部页写之后）；`crash_recovery_sound` |
| 读端快照 | `Publish.v` | `decode_extends`：存储扩展不改变任何已可解码的根；旧根读端不会混用新旧页 |

主要定理（均可 `Print Assumptions` 检查，结果均为
`Closed under the global context`，即无公理、无 `Admitted`）：

```coq
Theorem published_recover :
  forall u, well_formed_update u ->
  exists t, decode (new_fuel u) (st0 u ++ writes u) (new_root u) = Some t.

Corollary reader_old_snapshot :
  forall u (r1 r2 : nat) t1,
    well_formed_update u ->
    decode (old_fuel u) (st0 u) (old_root u) = Some t1 ->
    (forall t2, decode (old_fuel u) (store_at u r1) (old_root u) = Some t2 ->
                t2 = t1) /\
    (decode (old_fuel u) (store_at u r2) (old_root u) = Some t1).

Theorem crash_recovery_sound :
  forall u c,
    well_formed_update u ->
    legal_crash u c ->
    (crossed c = false ->
       exists t, decode (old_fuel u) (recover_store u c) (old_root u) = Some t) /\
    (crossed c = true ->
       exists t, decode (new_fuel u) (recover_store u c) (new_root u) = Some t).
```

`crash_recovery_sound` 的第二个分支直接给出“新根一旦可见，其引用的页全部
完整且持久化”：`legal_crash` 强制 `cut = length writes`，`published_recover`
再给出可解码性。可执行侧另有 `check_durable_root` 逐页确认已发布根引用的
每个页都在存储中，`run_update` 还要求提前发布（页未落盘就切根）必须被检出。

## 环境要求

* Coq **8.16.1**（本机验证版本）。规格只用标准库，不依赖额外库。
* OCaml 原生编译器 **4.13.1**（本机验证版本），只用标准库：
  不需要 opam 包，不需要 `str`/`unix` 库。
* 不需要 dune、make、Docker 或 WSL。Windows 上直接使用 Coq 与 OCaml 的
  官方安装包即可；原生编译需要安装包自带的 C 工具链（MinGW 或 MSVC），
  `ocamlopt` 可执行文件也可能名为 `ocamlopt.exe`。

下文的命令在仓库根目录执行。Windows `cmd` 与 PowerShell 各给一版；
Linux/macOS 用末尾的两个脚本即可。

## Windows：复核 Coq 证明

`cmd`（逐行执行，必须在 `coq` 目录内，抽取文件会写到该目录）：

```bat
cd coq
coqc Lib.v
coqc Tree.v
coqc Decode.v
coqc Publish.v
coqc ExtCheck.v
coqc Extract.v
```

PowerShell 等价：

```powershell
cd coq
coqc Lib.v
coqc Tree.v
coqc Decode.v
coqc Publish.v
coqc ExtCheck.v
coqc Extract.v
```

每行都应静默成功（退出码 0）。编译顺序不可打乱：`Decode.v` 依赖
`Tree.v` 与 `Lib.v`，`Publish.v` 依赖 `Decode.v`。`Extract.v` 与
`ExtCheck.v` 会在当前目录生成 `decode_ext.ml/.mli`、`demo_ext.ml/.mli`。

可选：确认没有未完成的证明。在 `coq` 目录新建 `Audit.v`：

```coq
Require Import Lib Tree Decode Publish.
Print Assumptions published_recover.
Print Assumptions reader_old_snapshot.
Print Assumptions crash_recovery_sound.
Print Assumptions dense_decode.
Print Assumptions decode_extends.
```

然后执行 `coqc Audit.v`；五个 `Print Assumptions` 都应输出
`Closed under the global context`（无公理、无 `Admitted`）。也可直接用
文本搜索确认 `*.v` 中没有 `Admitted`、`Abort`、`Axiom`：

```bat
findstr /S /C:"Admitted" /C:"Abort" /C:"Axiom" *.v
```

（`findstr` 无输出即通过。）

## Windows：构建并运行检查器

先把抽取出的加载器复制到 `ocaml` 目录，再编译。`cmd`：

```bat
copy coq\decode_ext.ml  ocaml\decode_ext.ml
copy coq\decode_ext.mli ocaml\decode_ext.mli
cd ocaml
ocamlopt -c decode_ext.mli
ocamlopt -c decode_ext.ml
ocamlopt btree.ml store.ml durability.ml checker.ml -o checker.exe
ocamlopt btree.ml store.ml durability.ml checker.ml vercheck.ml -o vercheck.exe
ocamlopt btree.ml store.ml durability.ml file_suite.ml -o file_suite.exe
ocamlopt btree.ml store.ml decode_ext.ml extract_check.ml -o extract_check.exe
```

PowerShell 等价：

```powershell
Copy-Item coq\decode_ext.ml  ocaml\decode_ext.ml
Copy-Item coq\decode_ext.mli ocaml\decode_ext.mli
cd ocaml
ocamlopt -c decode_ext.mli
ocamlopt -c decode_ext.ml
ocamlopt btree.ml store.ml durability.ml checker.ml -o checker.exe
ocamlopt btree.ml store.ml durability.ml checker.ml vercheck.ml -o vercheck.exe
ocamlopt btree.ml store.ml durability.ml file_suite.ml -o file_suite.exe
ocamlopt btree.ml store.ml decode_ext.ml extract_check.ml -o extract_check.exe
```

运行（`cmd`）：

```bat
checker.exe check
checker.exe bench 500000
extract_check.exe
vercheck.exe
file_suite.exe
```

PowerShell 中把 `checker.exe` 写成 `.\checker.exe`，其余同理。
如果栈足够大，无需设置 `OCAMLRUNPARAM`；若使用很深的树并遇到
`Stack_overflow`，可在 `cmd` 中先 `set OCAMLRUNPARAM=l=400M`
（PowerShell：`$env:OCAMLRUNPARAM = "l=400M"`）。本机 500k 基准在默认栈下
通过。

### 通过标准

* `checker check` 最后打印 `ALL CHECKS PASSED`。其中包含：
  - 5 批更新，每批在**更新前**、**每写完一个页之后**、以及**根发布之后**各取
    一个快照，共 46 个崩溃点（8+9+8+6+15）；每个快照都要求旧根仍可读且与旧快照逐键相等，
    新根可见时与参考表逐键相等（值即操作号，因此“来源”也一致），
    并且“页未落盘就发布”必须无法得到完整索引；
  - `reader_boundary`：更新前开始的读者在发布后继续读旧根，32 个键全部
    不变；新读者能看到新键；
  - `targeted_crash_points`：分别用叶容量 3、扇出 3、扇出 2 强制触发
    **叶分裂、内部页分裂/重排、根分裂**；
  - 最终索引与同键集的**一次性 bulk build** 逐键逐值相等；
  - 把最终索引写入临时页文件（20 个记录），在 19 个中间字节边界截断重放；
  - 分裂计数非零。
* `checker bench 500000` 最后打印 `BENCHMARK PASSED`，并输出页数、
  分裂次数与峰值 RSS。本机（Linux，OCaml 4.13.1）实测
  `pages=83329 leaf_splits=62500 node_splits=20820 root_splits=8`、
  **峰值 RSS 约 47.6–47.8 MiB ≤ 128 MiB**。数值与平台相关，但判定阈值写死为
  `128 * 1024 KiB`。
* `extract_check.exe` 打印 `extract: PASS`（Coq 抽取的 `decode` 与手写
  加载器在同一小存储上结果一致）。
* `vercheck.exe` 会先打印三行 `FAIL:`，那是三个负向对照的**预期检出**，
  随后打印 `vercheck: PASS`；若某项没被检出，它会以非零码退出。
* `file_suite.exe` 打印 `file suite: PASS`：5 次更新追加到同一个临时页
  文件，每次更新在其每个记录边界截断，根记录未出现时恢复旧快照，根记录
  出现后恢复新快照，绝不出现混合。

### Windows 上读峰值内存

检查器在 Linux 上从 `/proc/self/status` 读 `VmHWM`。Windows 没有该文件，
此时基准会打印 `peak RSS: not available on this platform` 并继续（此时
不执行 128 MiB 断言）。Windows 上可用 PowerShell 事后读取峰值工作集：

```powershell
$p = Start-Process .\checker.exe -ArgumentList "bench","500000" -NoNewWindow -Wait -PassThru
"{0:N1} MiB" -f ($p.PeakWorkingSet64 / 1MB)
```

## Linux / macOS

```sh
sh scripts/build.sh          # Coq → 抽取 → OCaml
sh scripts/run-checks.sh     # 全部检查 + 500k 基准
sh scripts/run-checks.sh 200000   # 可选：较小的基准
```

脚本使用 `ocamlopt`，可用 `OCAMLOPT=ocamlopt.opt sh scripts/build.sh` 覆盖。

## 样例

`samples/sample.pidx` 是 `pidx` 页文件格式的实例：magic `PIDX`，随后是
小端 64 位记录，页记录在前、根记录最后；根记录即原子发布点，尾部残缺
记录在恢复时被忽略。文件由以下命令从零生成（不使用任何已有索引/数据库
镜像）：

```bat
cd ocaml
checker.exe sample ..\samples\sample.pidx
checker.exe replay ..\samples\sample.pidx
checker.exe replay ..\samples\sample.pidx 260
```

* 第一次 `replay` 恢复根 2，打印键 0,2,…,14 及其值；
* 第二次只保留前 260 字节（根记录尚未写入），打印
  `replay: no root record survived the crash`，即旧索引仍在、更新未可见。

`samples/README.md` 给出记录格式与各文件说明。样例输出中的崩溃点偏移
`68 164 260 276` 对应三个页记录和根记录之后的位置。

## 已在本机验证 / 未在本机验证

在本机（Linux，Coq 8.16.1，OCaml 4.13.1）实际执行并全部通过：

* 6 个 Coq 源文件按依赖顺序编译成功；`Print Assumptions` 对主要定理
  输出 `Closed under the global context`；源码中无 `Admitted`/`Abort`/
  `Axiom`。
* 抽取生成 `decode_ext.ml/.mli` 并被检查器链接。
* `checker check`：`ALL CHECKS PASSED`（含 46 个崩溃点、发布边界读者、
  三类目标崩溃点、与一次性建索引的对比、19 个文件截断边界重放）。
* `checker bench 500000`：`BENCHMARK PASSED`，峰值 RSS 约 47.6–47.8 MiB
  ≤ 128 MiB。
* `extract_check`、`vercheck`、`file_suite`：均 `PASS`。
* `scripts/build.sh` 与 `scripts/run-checks.sh` 全流程通过；
  `checker sample/replay` 已用于生成 `samples/` 下的文件。

**未在本机验证（如实列出）：**

* **未在原生 Windows 上执行上述命令。** 本机是 Linux 环境，没有 Windows
  侧工具链，因此 Windows 的 `copy`/`Copy-Item`、`.exe` 后缀、
  `Start-Process` 读峰值工作集等细节按标准行为写出，未实际跑过。
  已验证的等价 Linux 命令与 Windows 命令是同一组编译/运行步骤。
* **峰值 RSS 的 Windows 读法未执行**；Linux 上的 `/proc/self/status`
  读法已执行。Windows 上如果 `PeakWorkingSet64` 不可用，128 MiB 预算
  需要另用性能监视器核对。
* **Coq 规格不证明 OCaml 插入算法本身保持结构不变量。** 规格证明的是
  发布/恢复协议：只要候选根的闭包完整（`well_formed_update`），发布与
  任意合法崩溃都得到完整索引。OCaml 侧的插入、分裂与重排由运行时
  `Btree.check_tree`（容量、严格键序、分隔键、id 一致、等深、全局序）
  在每一个崩溃点快照、最终树和 500k 基准树上校验，而不是 Coq 证明。
* **抽取差分测试只覆盖极小存储**：抽取出的 `nat` 是一元自然数，只用于
  `extract_check` 的小例子；生产路径使用机器整数。测试证明两个加载器
  在小输入上一致，不覆盖大输入性能。
* **`coq_makefile` + `make` 路线未验证**：本机没有 `make`，因此
  `Makefile.coq` 虽能生成但未用于构建；README 给出的逐条 `coqc`
  命令已实际验证。
* 基准数值（页数、分裂次数、RSS）随机器与 OCaml 版本变化，只有
  “≤ 128 MiB”是硬断言；本机数值仅作参考。
