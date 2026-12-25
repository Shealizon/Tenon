# 三维挂谷 · 补充定理与 Lean 源码预设

[下载 Lean 源码工程](../Kakeya.lean.zip)　[下游用例](Examples.lean)　[声明核验记录](audit.json)　[分组依据](roots.json)　[版本与文件校验](bundle.json)

## 数学补充

- [同参数单侧估计](Main/StickyShared.lean) 对应原文 `frostmanOrKTAtEveryScale`。固定既有可比常数 A ≥ 1 及 ε > 0，只选一次正参数 η 和 δ₀。给定同一可测着色和尺度族，分别由 Frostman 条件推出体积下界，由 Katz–Tao 条件推出重数上界。两条蕴含独立，可分别投影。Frostman 侧用项目的 Borel 化定理保留着色密度与并体积。η 取两侧的较小值，δ₀ 取两个阈值与 1 的最小值。因为 0 < δ ≤ 1，实幂随指数递减，着色密度下界和两种误差上界均能向原定理传递。
- [联合维数定理](Main/KakeyaDimensions.lean) 只要求原定义的三维 Besicovitch 集。结论包括 Hausdorff 维数等于 3、上下 Minkowski 维数等于 3，以及覆盖数的对数比在半径趋于零时实际收敛于 3。[下游测试](Downstream.lean) 直接从紧性和每个单位方向存在单位线段构造所需前提。

在独立副本上，Lean 4.35.0 严格编译通过。两项 `#print axioms` 均只列出 `propext`、`Classical.choice`、`Quot.sound`。Tenon 的 `kernel_gate.inspect` 与 `assess` 均通过，两条声明状态为 `fully_verified`，分别实际使用 3 个和 4 个原结论，检查了未用参数或被丢弃的引用。[实测编译及下游](check.log)用时 4.30、4.53、4.18 秒，使用已有依赖产物。另一次[业务内核审计](audit.log)含 Lake 构建 84.864 秒和审计 18.031 秒，当时同机也有其他核验，不能用于速度对照。未对原项目重新派工，未改动原有目标或交付状态。这里保留了项目既有的均匀管族及各尺度显式覆盖定义，未另行证明这些约定与任何其他版本严格等价。

## 源码预设

源码归档 SHA-256 为 `96495ed4f2d5109962e7887ec6a1e9144178e44e44b5c9cc590867df6a93fd74`。解压后在工程目录运行 `lake build`。首次使用需能获取锁定的 Lean 4.35.0 和 9 项 Git 依赖，其中 Mathlib 提交为 `56a005855ea17e0b0958f73ec801ae140b0a1679`。源码包不含构建缓存、运行记录、本机路径或模型凭据。

| 独立入口 | 典型声明 | 原工程实际引用闭包 | 按表序去重新增 |
|---|---|---:|---:|
| `import Main.WangZahl` | `Kakeya.wz_rescaled_shaded_volume` | 1,735 | 1,735 |
| `import Main.TubeGeometry` | `Kakeya.sticky_shared_parameters`、`Kakeya.thmkak` | 2,913 | 1,178 |
| `import Main.Covering` | `Kakeya.IsBesicovitch.ball_cover_cost` | 2,882 | 23 |
| `import Main.Dimensions` | `Kakeya.IsBesicovitch.dimensions_eq_three` | 2,895 | 13 |

四组原始结论的直接引用递归并集与原七个目标恰好一致，覆盖 2,949 个声明、2,900 份源码。遵守源文件原有的 import 和同文件声明边界，实际打包 2,901 份原模块、2,952 个原声明。再加入 2 个新定理模块、4 个入口及 3 个工具链和构建配置，共 2,910 份文件。压缩包按模块导入关系递归生成，保留原文件名与内容以确保原声明可追溯。通过 Tenon 现有 ZIP 安全解析接口，解出的每一项与打包输入逐字节一致。四类入口共用一份工程。多出的 3 个原声明为 `vnsThickBlock`、`vnsPairKktEstimate` 和 `vnsModelTubeTransfer`，分别因模块导入和同一文件中的相邻声明保留。[原源码校验](roots.log)按 3,150 条原声明重算源码与绑定指纹，与全部最新 Lean 核验记录一致。

## 入口验收

[入口与下游验收记录](check-bundle.log)显示，归档每个文件均与副本或补充模块逐字节相符。将主工程的 `LEAN_PATH` 切换为临时目录，仅映射压缩包内各模块在副本中已有的编译产物，重新编译 4 个入口并运行 [4 个下游样例](Examples.lean)。扭曲投影取具体指数 1/2，覆盖代价取指数 2；另外两例分别独立应用同参单侧结论及联合维数定理。全部严格编译通过。该轮总用时 57.59 秒，单线程，用户态与内核态合计 26.31 CPU 秒，记录的最大 RSS 为 5.49 GiB。测试复用了副本上的既有依赖编译产物，未在空缓存下重编全套工程。

## 独立预设库

通过 Tenon 的 ZIP 导入入口，在隔离库中登记为外部预设「三维挂谷 · 管族、覆盖与维数」v1。列表、详情和按 `sticky_shared_parameters` 检索均通过，共索引 2,954 个声明。回读后逐一比对了 2,910 个文件，并将锁文件中的 9 组 Git 来源与提交和副本中的各仓库核对，全部一致。[导入与回读结果](external.json)保留版本、指纹与锁定提交。[计时日志](external.log)记录纯导入 4.737 秒，含回读检查共 6.03 秒，最大 RSS 885 MiB。

外部预设的完整审计状态为 `idle`，尚未从源码重新编译全部依赖。上面的 Lean 核验覆盖补充声明、导入入口和下游用例。预设仅保存在隔离库，未写入日常使用的预设库。

另从同一归档创建了 [本机独立工程](/Users/syzon/.local/state/tenon-kakeya-lab-20261222/Kakeya)。[构建脚本](../prepare_local.py) 先逐个比对源码和 2,901 个已有模块的构建键，用 `lake --no-build build` 检查复用条件。随后实际运行 `lake build` 完成 6 个新模块，再以警告视作错误的配置检查 4 个下游样例。最后对照归档重读全部文件，结果一致。见 [构建记录](local-build.log) 与 [工程校验](../local.json)。该构建独立于预设库的审计状态。

## 复核

从仓库根目录依次执行下列操作，参数指向独立的、已构建的挂谷 Lean 工程副本，副本中应有原始核验数据。原始项目不作为脚本参数。

```sh
DIR=output/diagnostics/20261222-kakeya-upgrade/math
export PYTHONPATH="$PWD"
export LEAN_NUM_THREADS=1
"$DIR/check.sh" "$CLONE"
python3 -B "$DIR/audit.py" "$CLONE"
python3 -B "$DIR/roots.py" "$CLONE"
python3 -B "$DIR/bundle.py" "$CLONE"
python3 -B "$DIR/check_bundle.py" "$CLONE"
```

`check.sh` 按 macOS 的计时与文件状态命令编写。[预设库回读脚本](import_external.py)限定在本次隔离库执行，首次导入后再运行只回读同名版本。
