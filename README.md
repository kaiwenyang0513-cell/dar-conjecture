# Dar 猜想简化稿的 Lean 形式化

本项目证明了 24 页英文简化稿 `Dar_concise_direct_EN.tex` 的定理 A、B、C，稳定性推论及偶数维最优性。适用维数为任意正整数。根目录的 [Paper.lean](Paper.lean) 直接写出了 Dar 不等式，包括最大重叠量的正性和最大值的取得。看它的陈述只需要 Mathlib 的标准记号。

## 从哪里读起

[数学陈述](Paper/Statement.lean) 只导入 Mathlib，独立定义凸体、质心对齐、四个指数积分的下确界、等号模型及稳定性常数。下表列出实际证明这些命题的定理，均已消去中间归约的假设。

| 结论 | Lean 定理 | 证明位置 |
| --- | --- | --- |
| Dar 原不等式 | `Paper.dar_conjecture` | [Paper.lean](Paper.lean) |
| A，质心对齐给出的加强不等式及等价条件 | `Paper.dar_A` | [MainTheorems](Paper/MainTheorems.lean) 和 [Implication](Paper/Implication.lean) |
| B，四次独立优化 | `Paper.dar_B` | [WeightedInequality](Paper/WeightedInequality.lean) 和 [Minimum](Paper/Minimum.lean) |
| C，加权等号与两个普通体积等号的充要条件 | `Paper.dar_C` | [MainTheorems](Paper/MainTheorems.lean) 和 [Classification](Paper/Classification.lean) |
| 稳定性、严格性、逆界及插值 | `Paper.dar_stability` | [MainTheorems](Paper/MainTheorems.lean) 和 [Stability](Paper/Stability.lean) |
| 偶数维全范围取等例子及二次常数最优性 | `Paper.dar_even_sharp` | [Boxes](Paper/Boxes.lean) |

在已有项目的 Lean 文件中，可用下面几行检查入口。

```lean
import Paper

#check Paper.dar_conjecture
#print Paper.TheoremB
#print axioms Paper.dar_B
#print axioms Paper.dar_C
```

## 证明范围

B 的反证从固定指数、素数阶循环对称极小对出发，经过投影比较、接触域的非零约化周期、支撑面多项式密度和法向能量的严格增长。在光滑体上证明极小能量单调不增，再从弱极限得到同一个法向形式并恢复初始类，推出矛盾。A 由 B 和质心对齐得到。C 采用简化稿第 9 节的支撑函数族、幂律延拓和独立法向计数。项目没有引入五函数不等式路线。

[逐节对照与证明依赖](ProofGuide.md) 说明各条定理在证明中的位置，也区分了直接使用的引理和为对应原稿单独核对的命题。几处技术处理值得先看。

- 第 4 节在不变有限覆盖的神经复形上做欧拉示性数计数，构造紧支撑的周期测试。
- 第 7 节保留极小化、Bochner 公式和变分。正次数时使用弱极小元与加权正则化证明**能量下确界**的单调性。第 8 节用任意精度的光滑近似极小元。项目没有另证一般的带边界 Hodge 定理或光滑极小元的边界正则性。
- 第 8 节在时空图上用进入时间作高度坐标，按紧集上的周期测试恢复初始类。文献中的一般背景定理只处理本证明需要的结论。

机器核验针对上述形式化陈述和证明项。英文稿的逐行论证与文献引用仍需分别做数学审读。

## 如何复核

项目有 1,015 个 Lean 模块。含注释与空行共 92,516 行，另有 1,041 行审计清单。源码中共有 4,705 条 `theorem` 声明。复核时选取主定理、分节结论和关键构造作为入口，同时检查它们用到的证明。

项目锁定 Lean 4.35.0 和 Mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。安装好 elan 后，在解压出的 `Dar-lean` 目录运行以下命令。首次构建需要获取锁定的依赖和对应缓存。

```sh
sh verify.sh --cache
```

已有依赖缓存时可以直接执行 `sh verify.sh`。它会构建全部项目模块，并核对 [Audit.lean](Audit.lean) 所列 1,039 个条目的公理依赖。每个条目都只用到 `propext`、`Classical.choice`、`Quot.sound`。若想分别执行构建与查询，可运行下列命令。

```sh
lake build Paper
lake env lean Audit.lean
```

`sh verify.sh --full` 还会重放项目模块，并导出审计条目及其传递依赖。该步骤需在 `lake env` 中提供 `leanexport`、支持导入该格式的 `leanchecker`、`leanchecker-paranoid`、`lean4lean`、`nanoda_bin`、`con-ron` 与 `con-leche`。各检查器对辅助声明的计数规则有所不同。日志和完整导出文件保留在新建的 `verification-*` 目录。

[Verification.txt](Verification.txt) 记录了工具链、退出状态、公理清单及模块重放结果。除指定条目外，还从本项目全部 11,878 个声明（含自动生成的辅助声明）出发，递归追踪了 86,762 个声明。直接遍历与 Lean 提供的公理清单一致。报告末尾附有这项检查和原稿公式复查的独立 Lean 代码。可用 `shasum -a 256 -c SHA256SUMS` 核对随包文件。源码包不含编译缓存、检查器二进制或大型证明项导出文件。

紧集的 Brunn–Minkowski 不等式、支撑函数和径向坐标等基础引理沿用并整理了此前本地项目中的源码，全部随附，在本项目中从 Mathlib 重新构建。
