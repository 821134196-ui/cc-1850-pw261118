# 本地样例

本目录的内容全部由检查器从零生成，未使用任何已有索引或数据库镜像。

| 文件 | 说明 |
| --- | --- |
| `sample.pidx` | 一个完整的页文件：3 个页记录 + 1 个根记录，共 276 字节 |
| `sample-output.txt` | 生成该文件时的输出，以及逐记录之后的字节偏移（可注入断电的位置） |
| `replay-output.txt` | 完整文件的恢复结果，以及截断到 260 字节（根记录之前）的恢复结果 |

## 页文件格式（PIDX）

全部整数为小端 64 位；`magic` 是 4 个 ASCII 字节 `PIDX`。

```
PIDX
0x02 <id> <gen> <n> <k0> <v0> ... <k(n-1)> <v(n-1)>     叶页
0x03 <id> <gen> <n> <s0> <c0> ... <s(n-1)> <c(n-1)>     内部页
0x01 <root id>                                          根记录（最后写入）
```

发布协议：页记录先写，根记录最后写。根记录即原子发布点；恢复时忽略
尾部残缺记录，因此截断在任意位置都不会得到“根可见但其引用的页缺失”的
索引。

## 复现

Windows（在 `ocaml` 目录，构建见仓库根目录 `README.md`）：

```bat
checker.exe sample ..\samples\sample.pidx
checker.exe replay ..\samples\sample.pidx
checker.exe replay ..\samples\sample.pidx 260
```

Linux/macOS：

```sh
cd ocaml
./checker sample ../samples/sample.pidx
./checker replay ../samples/sample.pidx
./checker replay ../samples/sample.pidx 260
```

第一条 `replay` 输出：

```
replay: recovered root 2 from sample.pidx
  0 -> 0
  2 -> 1
  4 -> 4
  6 -> 9
  8 -> 16
  10 -> 25
  12 -> 36
  14 -> 49
```

第二条只保留前 260 字节，根记录尚未出现（最后一个页记录之后是 260，
根记录之后是 276），因此：

```
replay: no root record survived the crash
```

即旧索引仍然完整、这次更新从未可见。同一协议在多批更新上的逐记录边界
重放由 `file_suite` 自动完成（5 次更新、共 41 个截断点），并额外检查完整
镜像恢复出的键序与来源和一次性建索引一致。
