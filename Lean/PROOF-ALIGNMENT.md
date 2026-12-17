> **发布状态更新（2026-12-17）**：用户已报告全新目录串行验证 `C53 serial verification: PASS`。下文为此前的声明级对齐报告，关于尚待独立构建的措辞反映报告撰写时的状态。原始数学对齐结论及范围限制不变；Lake 常规批量构建仍存在栈溢出问题。参见 `VERIFICATION.md`。

# C53 — 论文与形式化证明对齐审计

## 依据与边界

- 数学基准：用户文件库中的 `C53(1).pdf`（16 页，自足证明稿），以及当前可访问的原章节 `cross(1).tex`、`coverage(1).tex`、`p5(1).tex`、`fork(1).tex`、`triangle(1).tex`、`bull(1).tex`。不使用较早的条件性验证稿作为主定理基准。
- 实现基准：用户上传 `C53-Verified-Source.zip` 的 70 个 Lean 文件及三份本地编译日志。不是根据候选补丁推断最终源码。
- 本次是声明、定义和关键证明连接的对齐审查，非对 19,818 行证明逐表达式重新手工证明；也不是新的 Lean 编译。日志与源码来自同一上传归档，但新的独立构建仍是复现验收条件。

## 1. 问题定义与最终规格

| 原稿 | 形式化定义 | 对齐判断 |
|---|---|---|
| 五个 R³ 向量，允许退化 | `C53Reduction.Tuple`, `C53Existence.E3` | `Fin 5 → EuclideanSpace ℝ (Fin 3)`，无退化排除前提 |
| 总长度 Φ(v)=1 | `C53Reduction.lengthSum`, `C53Target.normalizedMinimizer` | 五个范数之和；归一化条件明确 |
| P(v) 为全部 32 个子集的最大和范数 | `C53Reduction.subsetSum`, `C53Target.P` | `Finset.univ : Finset (Finset (Fin 5))` 的非空有限 supremum；不预设零和 |
| K 上零和、五个单点及十个两点约束 | `C53Reduction.zeroBody`, `exact_zero_body` | 有序的不同下标约束与无序两点约束等价 |
| X：任意 2+3 分割的六条单位交叉边 | `C53GraphLift.CrossLocus` | 通过全排列表达所有分割 |
| Y：另加 v3 单位及 34 单位边 | `C53OrbitReconstruction.fixedY`, `Y` | 平方范数为 1 与范数为 1 等价 |
| 方程 (2) 的五个 U_i(r) | `C53Target.U` | 五个坐标逐项对应：前两项第二坐标互为相反数，第三、四、五项第二坐标为零；同一 r、1-r、3+r 根式比例 |
| f(r), Ψ(r) | `C53Scalar.f`, `psi` | 公式逐项相同 |
| r† 唯一且 2/5 < r† < 1/2 | `C53Calculus.unique_scalar_maximum` | 全区间最大及唯一性，不是数值近似或预设 |
| 精确值 1/Ψ(r†)，可取得 | `C53Target.exactValue` | 存在取得该值的归一化五元组，且所有归一化五元组满足下界 |
| 完整等号轨道 | `C53Target.FullSharpSpec` | `∀ v, normalizedMinimizer v ↔ ∃ Q π, ...`；共同实线性等距同构，任意排列；无额外独立变号 |

`C53Final.theorem2` 的类型就是原有 `C53Target.FullSharpSpec`，没有以条件性规格替换主结论。`C53Final.theorem1` 同时陈述 X 上取得极值、上界、最大元属于 Y、完整轨道的双向刻画。

## 2. 引理对应索引

此表区分具体数学模块与最终定理依赖，不宣称每条原论文的最一般量词都有一个一一同名的 Lean 定理。五个排除和两条主定理的公理审计有上传日志直接支持；其他中间声明的用途通过源码检查。

| 论文 | Lean 主要入口 |
|---|---|
| Lemma 1 | `C53Reduction.full_maximum_zero`, `exact_zero_body`, `full_maximum_in_zero_body`, `zero_maximum_full`; `C53Existence.exists_zero_maximum_R3`; `C53Normalize.exactValue_of_maximum`, `minimizer_to_maximum`, `maximum_to_minimizer` |
| Lemma 2 | `C53OrbitReconstruction.reconstruct_Y`（包括闭区间端点） |
| Lemma 3 | `C53OrbitReconstruction.U_fixedY`; `C53Normalize.U_feasible`, `U_length`, `U_P_one`; `C53Lemma5.cross_threshold` |
| Lemma 4 | `C53Calculus.unique_scalar_maximum` |
| Lemma 5 | `C53Lemma5.forward`, `converse`; `C53OrderedCurve.full_denominator` |
| Lemma 6 | `C53RadialClosure.scalar_saturation`；实际最大性到标量最大性的连接在 `C53Final.cross_maximum_data` |
| Lemma 7 | `C53Diagonal.comparison_from_scalar`, `diagonal_maximum` |
| Theorem 1 | `C53Final.saturated_substitution`, `cross_maximum_data`, `cross_orbit`, `theorem1` |
| Lemma 8 | `C53FeasibleFamily.actual_threshold`, `positive_at_maximum`; `C53PlaneRank.span_at_maximum`; `C53Nondegenerate.independent_pair`; `C53UnitSingletons.at_maximum` |
| Lemma 9 | `C53Slack.slack_identities`, `no_zero_degree`, `no_common_vertex`; `C53SlackStrict.actual_strict_slack`; `C53KernelClosure.strict_slack_at_maximum`; `C53Scalar.slack_sum_upper` |
| Lemma 10 | `C53KKT.c53_first_order`, `c53_second_order`; `C53StressInputs.actual_signed_stress`; `C53KernelClosure.stress_at_maximum`; `C53SingletonStress.actual_singleton_stress`（见下方量词限定） |
| Lemma 11 | `C53KernelClosure.gram_test_at_maximum` |
| Lemma 12 | `C53GraphLift.classify_maximum`（含实际布尔图有限分类及重标号） |
| Lemma 13 | `C53Lemma13End.exclude_path` |
| Lemma 14 | `C53ForkExclusion.exclude_fork` |
| Lemma 15 | `C53Lemma15End.exclude_leaves` |
| Lemma 16 | `C53Lemma16End.exclude_tail` |
| Lemma 17 | `C53Lemma17End.exclude_bull` |
| Lemma 18 | `C53Lemma18.global_coverage`（已消除全部五个排除前提） |
| Theorem 2 | `C53Final.global_orbit`, `theorem2`；`C53FinalBridge.full_spec_of_global_orbit` 的假设由实际证明消除 |

## 3. 与纸面证明的技术和范围差异

1. Lemma 2 使用 Gram 等式和等距延拓，而不依赖完全相同的坐标消元顺序。Lemma 7 的 `comparison_from_scalar` 按 71/100 分区并使用严格界；原文按 1/√2 分区并通过导数比较。两者的最终陈述一致，证明方法不逐字相同。
2. 几何变分使用有理圆周及精确二阶差商等可核验代数形式；有限图分类使用显式布尔枚举证书。以上不引入额外几何假设。
3. `C53Final.theorem1` 的实现利用 Lemma 18 与全局最大元存在性证明 X 上取得极值。论文先独立证明 X 上优化，再证明全局覆盖。实际本地导入图无循环；当前形式化主定理有效，但不是原文 Theorem 1 独立于 Lemma 18 的证明依赖顺序。
4. 论文 Lemma 10 的陈述覆盖满足非退化条件的**局部**最大元；`C53KKT.c53_first_order`、`c53_second_order` 及 `C53SecondOrder.second_order_multipliers` 的现行声明以**全局**最大性为假设。实际应力分解另有代数输入版本。这足够用于全局主定理，不能声称已把更一般的局部版本原样形式化。若要求所有论文引理逐字同强度，应独立扩充局部版本并重新审计。
5. Lemma 9 的 `actual_strict_slack` 接受中心化核数据；`strict_slack_at_maximum` 从全局最大性构造它。纸面 Lemma 9 的一般正长度元版本在此报告中不视作已经找到完全同量词的单一声明。主定理使用的是已闭合的最大元版本。
6. 论文 Theorem 2 末尾另列最小元零和、五个非零分量和张成 R³。`FullSharpSpec` 未把这三项单独写成合取项；它给出完整轨道，这些性质是其数学推论，也与 `minimizer_to_maximum`、`positive_at_maximum`、`span_at_maximum` 相容。本次不加入未经本地验证的额外 Lean 推论。如需原稿每个结论都有独立声明，可在不改变既有证明的情况下另增 corollaries 模块。
7. 文献关系、优先权和数值展示不属于本次内核证明；不能用形式化正确性证明文献新颖性。此前候选模块中的部分历史注释仍描述旧状态；为保留已核验源码的字节，本次未改写这些注释，以最终无条件声明和实际日志为准。

## 4. 验收结论

- 主定理的核心数学语义（原始域、精确值、可取得、唯一参数和完整等号轨道）通过声明级对齐；上传的日志表明两条主定理内核检查通过，依赖仅为 `propext`, `Classical.choice`, `Quot.sound`。
- 归档静态检查通过：70 个原 Lean 文件不变；新增一个无数学定理的审计入口；补登记 16 个原有模块；保留固定工具链和依赖清单；本地 import 无缺失与循环。三份历史日志有 32 条审计记录、29 个不同声明。
- 尚未完成：独立干净环境构建；原稿所有辅助引理的最一般量词及每个附带结论的独立 Lean 声明审计。不应把本报告表述为已经逐行认证完整自然语言论文。
