# 简化稿与 Lean 证明的对应

## 先看结论和实际依赖

从 [Paper.lean](Paper.lean) 可以读到 Dar 原不等式的全部假设和结论。以下定理名省略共同前缀 `Paper.`。箭头指向证明中直接引用的声明。

[`dar_conjecture`](Paper.lean#L22) → [`dar_A`](Paper/MainTheorems.lean#L18) → [`dar_B`](Paper/WeightedInequality.lean#L28) → [`B_of_closed_forms`](Paper/ContactLemma.lean#L45) → [`B_of_normal_bounds`](Paper/AngularReduction.lean#L63) → [`B_of_limits`](Paper/FinalReduction.lean#L27) → [`proposition_2_1`](Paper/Attainment.lean#L116)

[`dar_B`](Paper/WeightedInequality.lean#L28) → [`NormalChart.Approx.descends`](Paper/CommonDescent.lean#L54) → [`NormalChart.Approx.initial_class`](Paper/ReturnClass.lean#L58) → [`NormalChart.Track.pull_limit`](Paper/InitialPullLimit.lean#L58)

[`dar_C`](Paper/MainTheorems.lean#L21) → [`C_of_B`](Paper/Classification.lean#L39) → [`weighted_of_B`](Paper/Classification.lean#L21) → [`Equality.weighted_necessary`](Paper/WeightedNecessity.lean#L61) → [`Equality.Pair.model`](Paper/WeightedNecessity.lean#L40) → [`Equality.Pencil.full_power`](Paper/ExtendPencil.lean#L83)

第一行的最后一个命题以 B 不成立为前提，提供循环对称极小对。[`B_of_limits`](Paper/FinalReduction.lean#L27) 用反证法引入该前提，再用终点矛盾消去它。第二行是同一证明中验证初始类的分支。第三行是等号分类中把支撑函数族延拓到整个正半轴的分支。

统计时用 Lean 的 `ConstantInfo.getUsedConstantsAsSet` 读取每条声明引用的常量，再沿项目内部依赖递归追踪。下表只计算声明本身及其依赖所在的项目模块，各行之间有重叠。

| 已证定理 | 引用到的项目模块数 | 同表中使用的其他定理 |
| --- | --- | --- |
| [`dar_A`](Paper/MainTheorems.lean#L18) | 940 | [`dar_B`](Paper/WeightedInequality.lean#L28) |
| [`dar_B`](Paper/WeightedInequality.lean#L28) | 939 | 无 |
| [`dar_C`](Paper/MainTheorems.lean#L21) | 1000 | [`dar_B`](Paper/WeightedInequality.lean#L28) |
| [`dar_stability`](Paper/MainTheorems.lean#L24) | 940 | [`dar_B`](Paper/WeightedInequality.lean#L28) |
| [`dar_even_sharp`](Paper/Boxes.lean#L192) | 8 | 无 |
| [`dar_conjecture`](Paper.lean#L22) | 941 | [`dar_A`](Paper/MainTheorems.lean#L18)、[`dar_B`](Paper/WeightedInequality.lean#L28) |

前五项共涉及 1,000 个模块。第六项在入口处将 A 的两步不等式合并，得到通常的 Dar 不等式。另有 14 个模块服务于稿中单独陈述的结论，包含线性协变性、端点与最高阶公式、主曲率表示、锥概率相等和文末推论等。[审计清单](Audit.lean) 共 1,039 项，含 1,037 条定理和两个坐标构造（接触域同胚和球极坐标图）。全部 1,015 个项目模块均出现在这些条目的传递依赖中。

## 定理 B 的证明

下列每个声明都在 [`dar_B`](Paper/WeightedInequality.lean#L28) 的传递依赖中。表中按原稿叙述顺序排列。

| 位置 | 所做工作 | 可跳转的证明 |
| --- | --- | --- |
| 第 2 节 | 将反例传到零和截面，在素数阶循环对称类中取得极小值。 | [`SectionSpace.rate`](Paper/Rate.lean#L66)、[`invariant_counterexample`](Paper/Transfer.lean#L102)、[`attain`](Paper/Attainment.lean#L78)、[`proposition_2_1`](Paper/Attainment.lean#L116) |
| 第 3 节 | 把变分不等式传给较低维投影，得到被加数关系。 | [`Frame.Normal.descend`](Paper/Descent.lean#L74)、[`ProjectionInequality.all`](Paper/Projection.lean#L65)、[`corollary_3_2`](Paper/Summand.lean#L114) |
| 第 4 节 | 选横截扰动，由自由作用下的欧拉计数找到非零约化周期。 | [`Extremal.perturbations`](Paper/ContactFamily.lean#L57)、[`Nerve.Complex.euler`](Paper/EulerNerve.lean#L70)、[`Collar.cohomology`](Paper/ContactCohomology.lean#L91)、[`Admissible.period`](Paper/ContactLemma.lean#L25) |
| 第 4 节 | 逐次加入线段并传到极限，对几乎每个法向比较标签积分。 | [`Label.by_segments`](Paper/BySegments.lean#L46)、[`proposition_4_2`](Paper/Comparison.lean#L38)、[`Label.Compare.integrals`](Paper/Comparison.lean#L79) |
| 第 5 节 | 构造生成体和多项式密度，把法向积分分成截面能量。 | [`Sections.generators`](Paper/Generators.lean#L60)、[`Sections.Upper.polynomial`](Paper/SectionPolynomial.lean#L40)、[`Sections.Coordinate.Band.Series.represent`](Paper/GraphGrowth.lean#L77)、[`Sections.Coordinate.normal_representation`](Paper/SphericalGrowth.lean#L42) |
| 第 6 节 | 匹配质量，作三角输运，抵消导数项并在法向上积分。 | [`Cells.match_masses`](Paper/MatchLabels.lean#L79)、[`Triangle.knothe`](Paper/Knothe.lean#L37)、[`Growth.mean_rate`](Paper/MeanRate.lean#L48)、[`FaceGrowth.sum_growth`](Paper/NormalSum.lean#L61) |
| 第 7 节 | 正次数用加权 Bochner 估计和极小化，去权得到下确界单调性。 | [`Bochner.Jet.weighted_bochner`](Paper/PointwiseIdentity.lean#L55)、[`Bochner.Field.weak_bound`](Paper/WeakBochner.lean#L60)、[`Bochner.Minimum.Family.regular_decrease`](Paper/BoundaryLimit.lean#L78)、[`NormalChart.Pair.positive_degree`](Paper/PositiveDegree.lean#L35) |
| 第 7 节 | 零次按分支改变支撑高度，正次数和零次情形共同给出试探形式的能量上界。 | [`NormalChart.Pair.zero_degree`](Paper/ZeroDegree.lean#L41)、[`NormalChart.Pair.upper_zero`](Paper/NormalUpper.lean#L66)、[`NormalChart.Pair.upper_positive`](Paper/NormalUpper.lean#L53)、[`NormalChart.Journey.upper`](Paper/CommonTrial.lean#L75) |
| 第 8.1 节 | 固定能检测非零类的周期，证明初始值严格正且有限，构造恢复序列。 | [`NormalChart.Initial.prepare`](Paper/InitialInfimum.lean#L67)、[`NormalChart.Initial.recovery`](Paper/InitialRecovery.lean#L54)、[`NormalChart.Prepared.smooth_sequence`](Paper/InitialInfimum.lean#L77) |
| 第 8.2 节 | 证明时空弱极限是弱闭形式，并保留时间能量上界。 | [`Sweep.Converges.tensor_limit`](Paper/TensorLimit.lean#L45)、[`Quadratic.integrated_cost`](Paper/CostSelection.lean#L65)、[`NormalChart.Approx.joint_limit`](Paper/JointSolution.lean#L88) |
| 第 8.3 节 | 沿可延长线段证明纤维恒定性，通过可测选择得到几乎处处与空间切片相容的同一个法向形式。 | [`Sweep.Closed.cartan`](Paper/SmoothedCartan.lean#L50)、[`Chords.Fiber.constant`](Paper/FiberConstancy.lean#L46)、[`NormalChart.Track.factor`](Paper/JointFactor.lean#L45)、[`NormalChart.Track.common_form`](Paper/CommonForm.lean#L47) |
| 第 8.4 节 | 周期测试先传给空间部分，再由面积控制和截断传回零时刻。 | [`NormalChart.Approx.period_times`](Paper/PeriodTimes.lean#L58)、[`NormalChart.area_dominates`](Paper/BlendArea.lean#L54)、[`NormalChart.dominated_pull`](Paper/DominatedPull.lean#L73)、[`NormalChart.Track.pull_limit`](Paper/InitialPullLimit.lean#L58)、[`NormalChart.Approx.initial_class`](Paper/ReturnClass.lean#L58) |
| 第 8 节末 | 固定同一形式传递两个能量估计。在终点同时得到增长因子严格大于 1 和不超过 1。 | [`NormalChart.Approx.descends`](Paper/CommonDescent.lean#L54)、[`NormalChart.Prepared.conclude`](Paper/DescentTarget.lean#L69)、[`FaceGrowth.endpoint`](Paper/EndpointLimit.lean#L49)、[`Growth.strict_for_degree`](Paper/GrowthFactor.lean#L52)、[`FaceGrowth.exclude_limits`](Paper/EndpointLimit.lean#L71) |

## 定理 C 的证明

下列每个声明都在 [`dar_C`](Paper/MainTheorems.lean#L21) 的传递依赖中。定理 B 在这里作为已证明的输入使用。

| 位置 | 所做工作 | 可跳转的证明 |
| --- | --- | --- |
| 引理 9.1 | 在笛卡尔幂上变分，取指数矩与单侧导数得到凸序。 | [`Equality.Pair.weak_order`](Paper/ThinVariation.lean#L82)、[`Equality.Pair.exp_order`](Paper/ConvexOrder.lean#L65)、[`Equality.Pair.order_left`](Paper/ConvexOrder.lean#L90) |
| 命题 9.2 | 比较活跃约束的面积测度，由相等端点推出交集为中间体的伸缩。 | [`Equality.Pair.lower_test`](Paper/WeightedLayer.lean#L85)、[`Equality.Pair.compare`](Paper/LawBounds.lean#L74)、[`Equality.coincide`](Paper/EqualEndpoints.lean#L77)、[`Equality.Pair.central_inter`](Paper/Balanced.lean#L47) |
| 支撑函数族 | 两组法向决定凸体，求和与交的几何平均公式。 | [`Equality.Pair.pencil`](Paper/TwoNormals.lean#L29)、[`Equality.Pencil.geometric_sum`](Paper/GeometricMean.lean#L41)、[`Equality.Pencil.geometric_inter`](Paper/GeometricMean.lean#L52) |
| 幂律与延拓 | 用联合解析性证明幂律，由互为被加数越过任意有限正端点。 | [`Equality.Pencil.analytic`](Paper/PowerLaw.lean#L45)、[`Equality.Pencil.power_law`](Paper/PowerLaw.lean#L70)、[`Equality.Pair.summands`](Paper/EqualitySummands.lean#L89)、[`Equality.Pencil.full_power`](Paper/ExtendPencil.lean#L83) |
| 加权分类 | 在零和无穷两个端点比较幂次，计算独立法向的个数，得到互补子空间。 | [`Equality.Pencil.normal_count`](Paper/CountNormals.lean#L65)、[`Equality.Pencil.dimensions`](Paper/Complementary.lean#L39)、[`Equality.Pencil.product_body`](Paper/PencilProduct.lean#L54)、[`Equality.weighted_necessary`](Paper/WeightedNecessity.lean#L61) |
| 普通体积分类 | 验证两个因子的内在质心，证明两类重叠的等号条件。 | [`Equality.ordinary_necessary`](Paper/OrdinaryEquality.lean#L30)、[`Equality.ordinary_sufficient`](Paper/OrdinaryEquality.lean#L65)、[`ordinary_of_B`](Paper/Classification.lean#L30)、[`C_of_B`](Paper/Classification.lean#L39) |

## 单独检查的合并命题与推论

原稿常将若干结论放在同一个命题里。Lean 中的后续证明有时直接调用其中一部分。例如，等号分类使用 [`Equality.Pair.order_left`](Paper/ConvexOrder.lean#L90) 和 [`Equality.Pair.central_inter`](Paper/Balanced.lean#L47)。双边凸序见 [`Equality.lemma_9_1`](Paper/ConvexOrder.lean#L98)，交集和三组锥概率的完整结论见 [`Equality.proposition_9_2`](Paper/NormalEquality.lean#L84)。这两个合并命题保留参数 `b : TheoremB`，可直接代入已经证明的 [`dar_B`](Paper/WeightedInequality.lean#L28)。

类似的独立入口包括 [`proposition_3_1`](Paper/Projection.lean#L114)、[`lemma_4_1`](Paper/ContactLemma.lean#L34)、[`Sections.Coordinate.proposition_5_2`](Paper/PolynomialFaces.lean#L66)、[`Sections.Coordinate.proposition_6_1`](Paper/NormalEnergy.lean#L48)、[`Bochner.Jet.bochner`](Paper/PointwiseIdentity.lean#L22)、[`Bochner.Jet.neumann`](Paper/PointwiseIdentity.lean#L37)。文末的严格凸情形和公共边界凸包结论分别见 [`Model.strict_dilation`](Paper/BoundarySegments.lean#L53) 和 [`common_boundary_hull`](Paper/ProductBoundary.lean#L72)。

## 第 1 至第 3 节　不等式、极小化与投影

| 原稿内容 | 已检查的结论 | 主要文件 |
| --- | --- | --- |
| 第 1 节的倾斜积分 | 极小方向存在唯一、正性、质心判据、严格单调性及线性变换 | [`Minimum.lean`](Paper/Minimum.lean)、[`Covariance.lean`](Paper/Covariance.lean) |
| 第 1 节的不等式链 | B 推出 A，A 推出稳定性。偶数维最优常数及所有非线性等号例子独立成立 | [`Implication.lean`](Paper/Implication.lean)、[`Stability.lean`](Paper/Stability.lean)、[`Boxes.lean`](Paper/Boxes.lean) |
| 第 2 节的固定指数与截面 | AM–GM、等价的固定指数族、零和截面、倾斜密度、两个 Jensen 估计、卷积上界及截面极限 | [`Exponent.lean`](Paper/Exponent.lean)、[`Entropy.lean`](Paper/Entropy.lean)、[`Convolution.lean`](Paper/Convolution.lean)、[`Rate.lean`](Paper/Rate.lean) |
| 第 2 节的对称化 | 反例传到素数阶截面，三种不等式在全维度下等价 | [`SectionLimit.lean`](Paper/SectionLimit.lean)、[`Transfer.lean`](Paper/Transfer.lean) |
| 命题 2.1 | 卷积能量、体积下界、John 椭球与群对易、Blaschke 选子列、交集体积收敛、全局极小对及其参数 | [`Energy.lean`](Paper/Energy.lean)、[`JohnInvariant.lean`](Paper/JohnInvariant.lean)、[`Round.lean`](Paper/Round.lean)、[`Continuity.lean`](Paper/Continuity.lean)、[`Attainment.lean`](Paper/Attainment.lean)、[`Parameters.lean`](Paper/Parameters.lean) |
| 第 3 节的径向变分 | 活跃约束、径向极限、体积和倾斜积分的一阶变分、薄层极限与相对开集下界 | [`RayFormula.lean`](Paper/RayFormula.lean)、[`ShapeVariation.lean`](Paper/ShapeVariation.lean)、[`OptimizedVariation.lean`](Paper/OptimizedVariation.lean)、[`OpenLayer.lean`](Paper/OpenLayer.lean) |
| 命题 3.1 | 双组约束在交集上的一阶估计、循环平均、第一步变分、上图面积积分、逐次正交投影和开集标记 | [`Loss.lean`](Paper/Loss.lean)、[`BaseVariation.lean`](Paper/BaseVariation.lean)、[`UpperGraph.lean`](Paper/UpperGraph.lean)、[`Descent.lean`](Paper/Descent.lean)、[`Projection.lean`](Paper/Projection.lean) |
| 推论 3.2 | 二维投影面积比较、角向支撑函数的弱公式、圆周光滑化与曲率、齐次延拓的凸性、从二维次可加性得到整体 Minkowski 分解 | [`Domination.lean`](Paper/Domination.lean)、[`SineKernel.lean`](Paper/SineKernel.lean)、[`Curvature.lean`](Paper/Curvature.lean)、[`Transverse.lean`](Paper/Transverse.lean)、[`Summand.lean`](Paper/Summand.lean) |

边界积分按原稿的锥坐标公式定义，见 `CutFamily.boundary`。它使用沿射线的端点及几乎处处唯一的外法向。这里没有另行给出该表示与一般 Hausdorff 测度定义的等价定理。原稿相对开集处的 Fatou 步骤用下方连续截断和支配收敛落实。角向公式按证明所需的正弦形测试函数验证。横向二阶导数在单位距离直线上写成 `(b'' + b) / R³`，其中后两个 `1/R` 来自方向投影。

## 第 4 节　接触域和法向比较

| 原稿内容 | 已检查的结论 | 主要文件 |
| --- | --- | --- |
| 引理 4.1 的扰动体 | 稳定符号的有限覆盖、素数阶有理分圆多项式与可逆性、径向卷积光滑化、线段和的 Hausdorff 逼近、局部支撑面移动 | [`Patches.lean`](Paper/Patches.lean)、[`Cyclic.lean`](Paper/Cyclic.lean)、[`SmoothBar.lean`](Paper/SmoothBar.lean)、[`Zonotope.lean`](Paper/Zonotope.lean)、[`Adjust.lean`](Paper/Adjust.lean) |
| 引理 4.1 的横截性 | 同法向支撑点之差的零测估计、参数截面及 Fubini、法向的 Lipschitz 估计、规范函数微分、接触正则性、选择膨胀和扰动参数 | [`CommonFaces.lean`](Paper/CommonFaces.lean)、[`Perturb.lean`](Paper/Perturb.lean)、[`BallPart.lean`](Paper/BallPart.lean)、[`GaugeDiff.lean`](Paper/GaugeDiff.lean)、[`ContactFamily.lean`](Paper/ContactFamily.lean) |
| 引理 4.1 的欧拉示性数 | 约化链复形、奇偶维数、素数阶自由作用、有限不变覆盖及其神经复形 | [`IncidencePair.lean`](Paper/IncidencePair.lean)、[`ParityKernel.lean`](Paper/ParityKernel.lean)、[`EulerNerve.lean`](Paper/EulerNerve.lean)、[`FreeCover.lean`](Paper/FreeCover.lean) |
| 引理 4.1 的闭形式 | 光滑同伦公式、凸集上的链填充、Čech 下降、闭形式与紧支集循环之间的正配对、球面顶次排除 | [`FormHomotopy.lean`](Paper/FormHomotopy.lean)、[`ConvexFilling.lean`](Paper/ConvexFilling.lean)、[`CechDescent.lean`](Paper/CechDescent.lean)、[`MissingDirection.lean`](Paper/MissingDirection.lean) |
| 引理 4.1 的接触域 | 一阶余项、向内移动球心、承载配对的紧集、径向同胚、切向约化周期与上同调非零性 | [`ShelteredCenters.lean`](Paper/ShelteredCenters.lean)、[`ContactNerve.lean`](Paper/ContactNerve.lean)、[`SpherePeriods.lean`](Paper/SpherePeriods.lean)、[`ContactCohomology.lean`](Paper/ContactCohomology.lean)、[`ContactLemma.lean`](Paper/ContactLemma.lean) |
| 第 4 节的提升 | 几乎处处的直线方向、正交投影下边界点的唯一提升、逐级合成、支撑面方向空间上的线性逆 | [`LiftDirections.lean`](Paper/LiftDirections.lean)、[`Lifts.lean`](Paper/Lifts.lean) |
| 命题 4.2 的标签与法向分解 | 同一标签下的根式比较、面积联合分布与条件测度、法向局部化、支撑面上的线性逆和截距调整 | [`Labels.lean`](Paper/Labels.lean)、[`Relabel.lean`](Paper/Relabel.lean)、[`Area.lean`](Paper/Area.lean)、[`Disintegrate.lean`](Paper/Disintegrate.lean)、[`Weighted.lean`](Paper/Weighted.lean) |
| 命题 4.2 的线段归纳 | 边界位置的可测记录、加线段后的面积分解、一维端点、递降到正交补、对三体同时进行的线段归纳 | [`Records.lean`](Paper/Records.lean)、[`SegmentArea.lean`](Paper/SegmentArea.lean)、[`Generic.lean`](Paper/Generic.lean)、[`MeasuredStep.lean`](Paper/MeasuredStep.lean)、[`BySegments.lean`](Paper/BySegments.lean) |
| 命题 4.2 的极限与结论 | 生成向量的任意小微扰、射线与法向收敛、支撑点极限、开集项下界、恢复实际位置、对几乎每个法向同时成立的积分不等式 | [`Approximation.lean`](Paper/Approximation.lean)、[`MovingRays.lean`](Paper/MovingRays.lean)、[`RecordLimit.lean`](Paper/RecordLimit.lean)、[`OpenMark.lean`](Paper/OpenMark.lean)、[`Comparison.lean`](Paper/Comparison.lean) |

原稿引用 Ewald、Larman、Rogers 的方向定理。这里对需要的零测结论给出内部证明。把同一法向的两个支撑点之和略微缩向原点，在和体的边界薄层中选取互不相交的中心对称小区域。相交时，相应差向量落入平移后放大八倍的区域。令薄层体积趋于零，得到 `DirectionsLemma.null`。取两个相同的凸体并用可数次伸缩便得到坏直线方向零测。这里没有主张证明文献中更强的 Hausdorff 维数结论。

引理 4.1 用径向坐标中的实 de Rham 上同调表述。径向参数化见 `Collar.contactEquiv`。在单位球面开域上，闭形式由邻域中的光滑形式限制得到，等价关系只比较球面切向。正次数允许原形式定义在这个开域的任意开邻域，零次模掉全域常数。通过 `DeRham.Period.not_exact` 排除具有原形式的情形。`Collar.cohomology` 只用几何前提，无须反例极小性。`Paper.lemma_4_1` 把它与选体和间隙正性合在一起。

原文用商空间的有限三角剖分计算欧拉示性数。Lean 用不变有限球覆盖的神经复形实现这个计数。非空单形的轨道长度都是群的阶，约化奇偶维数因此不同。用单位分解和凸集上的同伦算子把非零配对逐级送到微分形式。闭形式定义在闭径向域的邻域，测试循环由内部紧集承载。归一化得到球面切向的循环，缺失方向的球极投影排除顶次及更高次数。这里直接证明了存在非零约化周期，没有形式化一般的三角剖分定理或奇异上同调与 de Rham 上同调间的比较定理。

`Paper.proposition_4_2` 在 `Extremal` 和 `Admissible` 的前提下成立。公共控制测度选为三者法向边缘测度之和，是有限测度。每个法向上的积分式见 `Label.Compare.integrals`。非空有限标签列表用长度 `m+1` 编码。稠密的可数列表确保例外集与标签的个数及参数无关。

线段采用半向量，文中的 `v` 对应源码里的 `2 • v`。把逐步随机选择写成了可检验的几何条件 `Frame.Generic`。给定旧线段，下一向量几乎处处同时满足三个条件，且这些条件可随投影下降。由此直接得到原稿极限步骤所需的任意小微扰。这里没有单独建立正交群上的 Haar 随机旗标模型。原稿的乘积面积用外平行薄层分割及 Fubini 证明。对开集项，只保留极限位置满足指定标记的射线，在这些射线上应用支配收敛，给出 Fatou 步骤所需方向的下界。

## 第 5 节　支撑面的多项式密度

| 原稿内容 | 已检查的结论 | 主要文件 |
| --- | --- | --- |
| 第 5 节的矩阵计算 | 按子式定义外幂、柯西–比内公式、混合外幂的秩一分解及其正性、奇异矩阵的逆二次型、公共像空间和逆矩阵凹性 | [`Compound.lean`](Paper/Compound.lean)、[`LiftOrder.lean`](Paper/LiftOrder.lean)、[`InverseForm.lean`](Paper/InverseForm.lean)、[`HessianMix.lean`](Paper/HessianMix.lean)、[`Compression.lean`](Paper/Compression.lean) |
| 第 5 节的光滑密度矩阵 | 有序子集上的 Hodge 星算子、最高次外幂、正交对角化、互补外幂恒等式、混合秩一展开、按指数合并系数 | [`Hodge.lean`](Paper/Hodge.lean)、[`TopExterior.lean`](Paper/TopExterior.lean)、[`Cofactors.lean`](Paper/Cofactors.lean)、[`DensityWords.lean`](Paper/DensityWords.lean)、[`Homogeneous.lean`](Paper/Homogeneous.lean)、[`MixedDensity.lean`](Paper/MixedDensity.lean) |
| 第 5 节的插值与带符号参数 | 正参数上的有限插值、系数极限及半正定性、系数上界、常数项比较、射线的非负系数 | [`PositiveGrid.lean`](Paper/PositiveGrid.lean)、[`CoefficientLimits.lean`](Paper/CoefficientLimits.lean)、[`SignedParameters.lean`](Paper/SignedParameters.lean)、[`PositiveWeights.lean`](Paper/PositiveWeights.lean) |
| 第 5 节从稠密参数到开锥 | 由根式超可加性得凹性，归一化后得严格正性。恢复一阶矩阵，延拓稠密测试和外幂恒等式 | [`RootConcavity.lean`](Paper/RootConcavity.lean)、[`SectionFamily.lean`](Paper/SectionFamily.lean)、[`FirstDensity.lean`](Paper/FirstDensity.lean)、[`SectionRays.lean`](Paper/SectionRays.lean)、[`DenseProducts.lean`](Paper/DenseProducts.lean)、[`SectionTests.lean`](Paper/SectionTests.lean)、[`HessianExtension.lean`](Paper/HessianExtension.lean) |
| 第 5 节的二阶比较 | 二阶余项极限、上图比较、延拓混合不等式、由多项式和样本处上图导数推出第 6 节所用数据 | [`SecondRemainder.lean`](Paper/SecondRemainder.lean)、[`GraphJets.lean`](Paper/GraphJets.lean)、[`DenseMix.lean`](Paper/DenseMix.lean)、[`SampleGraphs.lean`](Paper/SampleGraphs.lean)、[`FromPolynomials.lean`](Paper/FromPolynomials.lean) |
| 第 5 节的参数几何 | 对扰动体在两侧作小量减法，构造带球被加数的生成体。证明公共面方向空间、闭面上的线性提升、投影面内部的和及参数开凸锥 | [`RemoveSmall.lean`](Paper/RemoveSmall.lean)、[`Generators.lean`](Paper/Generators.lean)、[`OpenSector.lean`](Paper/OpenSector.lean)、[`CommonTangent.lean`](Paper/CommonTangent.lean)、[`FaceSections.lean`](Paper/FaceSections.lean)、[`ConeGeometry.lean`](Paper/ConeGeometry.lean) |
| 第 5 节的 Borel 分片 | 由非奇异子式选取面坐标，补全正交坐标，有限个上图坐标覆盖球面。满秩和单射的可测判定、在开锥内选有理基、可数不交分片 | [`NonzeroMinor.lean`](Paper/NonzeroMinor.lean)、[`SelectFace.lean`](Paper/SelectFace.lean)、[`SplitFrame.lean`](Paper/SplitFrame.lean)、[`FiniteCharts.lean`](Paper/FiniteCharts.lean)、[`FaceGraphBorel.lean`](Paper/FaceGraphBorel.lean)、[`RankTests.lean`](Paper/RankTests.lean)、[`RationalBasis.lean`](Paper/RationalBasis.lean)、[`NormalPartition.lean`](Paper/NormalPartition.lean) |
| 第 5 节的面积表示与第 6 节的衔接 | 从矩形上的联合面积等式推出共同换算因子和几乎处处的条件测度等式，构造单法向截面坐标，验证标记与能量的积分变换 | [`MeasureTests.lean`](Paper/MeasureTests.lean)、[`ProjectedLaw.lean`](Paper/ProjectedLaw.lean)、[`CommonReference.lean`](Paper/CommonReference.lean)、[`ChartOfSections.lean`](Paper/ChartOfSections.lean)、[`ChartLaws.lean`](Paper/ChartLaws.lean)、[`MarkedSection.lean`](Paper/MarkedSection.lean)、[`SliceConversion.lean`](Paper/SliceConversion.lean)、[`SectionSlots.lean`](Paper/SectionSlots.lean) |
| 第 5 节的截面与标号 | 竖直截面与支撑面的对应、相切球的截面半径、一致正下界、中心集合、球被加数、斜率的单射性和可测逆、闭面上的支撑点和可测提升 | [`VerticalSlice.lean`](Paper/VerticalSlice.lean)、[`SectionSlope.lean`](Paper/SectionSlope.lean)、[`TangentCenters.lean`](Paper/TangentCenters.lean)、[`DiskSection.lean`](Paper/DiskSection.lean)、[`UniformDisks.lean`](Paper/UniformDisks.lean)、[`SlicePadding.lean`](Paper/SlicePadding.lean)、[`SlopeLabel.lean`](Paper/SlopeLabel.lean)、[`ShiftedSlices.lean`](Paper/ShiftedSlices.lean)、[`MeasuredLift.lean`](Paper/MeasuredLift.lean) |
| 第 5 节的面积测度不等式 | 多面体的面面积比较、公共球面分割、离散矩校正、Minkowski 存在性和唯一性、Hausdorff 极限与面积测度的弱收敛 | [`AreaAtom.lean`](Paper/AreaAtom.lean)、[`AtomicComparison.lean`](Paper/AtomicComparison.lean)、[`PrescribedMass.lean`](Paper/PrescribedMass.lean)、[`MinkowskiRigidity.lean`](Paper/MinkowskiRigidity.lean)、[`SurfaceLimit.lean`](Paper/SurfaceLimit.lean)、[`InverseContinuity.lean`](Paper/InverseContinuity.lean)、[`MinkowskiPolytopes.lean`](Paper/MinkowskiPolytopes.lean)、[`AreaBrunn.lean`](Paper/AreaBrunn.lean) |
| 引理 5.1 的零阶和切片推理 | 余弦加权、斜率变换、平移、公共控制测度下的密度不等式、由逐切片比较推到联合测度 | [`SlopeCosine.lean`](Paper/SlopeCosine.lean)、[`RootDensities.lean`](Paper/RootDensities.lean)、[`TestedSlopes.lean`](Paper/TestedSlopes.lean)、[`SliceOrder.lean`](Paper/SliceOrder.lean)、[`JointRoots.lean`](Paper/JointRoots.lean) |
| 引理 5.1 的局部性 | 上图导数、梯度纤维、局部 Lipschitz 常数、几乎处处二次可微、Hessian 对称半正定、密度点上的导数相等、外幂矩阵测度的局部性和局部有界性 | [`GraphSlope.lean`](Paper/GraphSlope.lean)、[`SlopeFiber.lean`](Paper/SlopeFiber.lean)、[`GraphHessian.lean`](Paper/GraphHessian.lean)、[`SymmetricGraph.lean`](Paper/SymmetricGraph.lean)、[`DensityLocality.lean`](Paper/DensityLocality.lean)、[`SectionMeasures.lean`](Paper/SectionMeasures.lean)、[`BoundedSlopes.lean`](Paper/BoundedSlopes.lean) |
| 引理 5.1 的微分子式 | Stokes 恒等式、卷积平滑、子式阶数归纳、紧集上的延拓及对变化测试函数的弱收敛 | [`MinorCancellation.lean`](Paper/MinorCancellation.lean)、[`StokesMinor.lean`](Paper/StokesMinor.lean)、[`LipschitzStokes.lean`](Paper/LipschitzStokes.lean)、[`WeakMinors.lean`](Paper/WeakMinors.lean)、[`LocalExtensions.lean`](Paper/LocalExtensions.lean)、[`DifferentialCoordinates.lean`](Paper/DifferentialCoordinates.lean) |
| 引理 5.1 的逼近 | 有界斜率的共同内部紧集、上图及梯度一致收敛、一致 Lipschitz 界、所有阶矩阵测度的局部弱收敛、由紧集推广到有界 Borel 集 | [`PullLimits.lean`](Paper/PullLimits.lean)、[`GraphConvergence.lean`](Paper/GraphConvergence.lean)、[`UniformGradients.lean`](Paper/UniformGradients.lean)、[`MatrixConvergence.lean`](Paper/MatrixConvergence.lean)、[`CompactNet.lean`](Paper/CompactNet.lean)、[`PolynomialTransfer.lean`](Paper/PolynomialTransfer.lean) |
| 引理 5.1 的旋转光滑化 | 特殊正交群上的近似恒等核、随点光滑变化的局部旋转、保留统一球加项并加入趋零小球的逼近 | [`RotationGroup.lean`](Paper/RotationGroup.lean)、[`LocalRotations.lean`](Paper/LocalRotations.lean)、[`SmoothRotation.lean`](Paper/SmoothRotation.lean)、[`KernelConcentration.lean`](Paper/KernelConcentration.lean)、[`DenseSmooth.lean`](Paper/DenseSmooth.lean) |
| 引理 5.1 的多项式性和顶次 | 斜率与水平坐标互逆、正定半径矩阵、外幂换元、系数半正定、顶次等于斜率的 Lebesgue 测度 | [`DualSlope.lean`](Paper/DualSlope.lean)、[`RadiiMatrix.lean`](Paper/RadiiMatrix.lean)、[`SmoothJacobian.lean`](Paper/SmoothJacobian.lean)、[`IntegratedPolynomial.lean`](Paper/IntegratedPolynomial.lean)、[`SmoothPolynomial.lean`](Paper/SmoothPolynomial.lean)、[`SectionPolynomial.lean`](Paper/SectionPolynomial.lean) |
| 引理 5.1 的一般根式不等式 | 倾斜投影、球加项、支撑面、顶高导数、几乎处处单射的换元、切片与联合测度、可分解形式的雅可比 | [`ProjectedBalls.lean`](Paper/ProjectedBalls.lean)、[`TiltSupports.lean`](Paper/TiltSupports.lean)、[`TiltVariations.lean`](Paper/TiltVariations.lean)、[`AlmostJacobian.lean`](Paper/AlmostJacobian.lean)、[`TiltFubini.lean`](Paper/TiltFubini.lean)、[`ExteriorJacobian.lean`](Paper/ExteriorJacobian.lean)、[`ExteriorRoots.lean`](Paper/ExteriorRoots.lean) |
| 第 5 节的有符号参数 | 矩阵元的有符号推前、系数的 Radon–Nikodym 密度、同时成立的半正定性。用引理 5.1 已证明的多项式性，证明公共控制、系数提取和大参数平移后的常数项比较 | [`SignedSlopes.lean`](Paper/SignedSlopes.lean)、[`PositiveFields.lean`](Paper/PositiveFields.lean)、[`CoefficientFields.lean`](Paper/CoefficientFields.lean)、[`SimultaneousRays.lean`](Paper/SimultaneousRays.lean)、[`SectionReference.lean`](Paper/SectionReference.lean)、[`SignedLocality.lean`](Paper/SignedLocality.lean) |
| 命题 5.2 的多项式和样本 | 构造可测多项式族，验证归一化、全部射线测试、密度根式测试和截面支撑点处的实际二阶比较 | [`BandFamily.lean`](Paper/BandFamily.lean)、[`BandNormalized.lean`](Paper/BandNormalized.lean)、[`BandTests.lean`](Paper/BandTests.lean)、[`BandWeight.lean`](Paper/BandWeight.lean)、[`MongeDensity.lean`](Paper/MongeDensity.lean)、[`SectionJet.lean`](Paper/SectionJet.lean)、[`BandHessian.lean`](Paper/BandHessian.lean)、[`BandSamples.lean`](Paper/BandSamples.lean) |
| 命题 5.2 的面积 | 余弦加权法向面积的水平投影、联合坐标的 Borel 性、闭面切片、Fubini 和去除相对边界、恢复图面积因子 | [`CosineProjection.lean`](Paper/CosineProjection.lean)、[`HorizontalRows.lean`](Paper/HorizontalRows.lean)、[`RowsArea.lean`](Paper/RowsArea.lean)、[`RowFibers.lean`](Paper/RowFibers.lean)、[`RowsIntegral.lean`](Paper/RowsIntegral.lean)、[`FaceReference.lean`](Paper/FaceReference.lean)、[`FacePresentation.lean`](Paper/FacePresentation.lean) |
| 命题 5.2 的 Hessian | 全图梯度的右下分块、沿面方向导数为零、二次型分解、联合可测性和几乎处处的量词顺序，零维截面的计数测度 | [`RightHessian.lean`](Paper/RightHessian.lean)、[`GradientKernel.lean`](Paper/GradientKernel.lean)、[`SpatialBlock.lean`](Paper/SpatialBlock.lean)、[`SpatialFormula.lean`](Paper/SpatialFormula.lean)、[`FacetMeasure.lean`](Paper/FacetMeasure.lean)、[`Facets.lean`](Paper/Facets.lean)、[`PolynomialFaces.lean`](Paper/PolynomialFaces.lean) |

面积测度记作 `Area.marginal`。`Area.area_bm` 先处理原点在内部的凸体。用支撑高度的一阶变分证明 Minkowski 第一不等式和给定面积测度的体积极值刻画。沿平行切面比较同体积分位点得到常差，以质心差确定平移，推出极值的唯一性。公共球面网格产生的离散测度用固定单形的法向校正一阶矩。把校正项吸收到两个多面体中，应用逐个面的不等式，再传到极限。`Upper.zero_bm` 用平移把原点限制去掉。

根式比较写成 `Area.RootOrder`。在同一控制测度下，满足全部线性支撑上界的最大密度为 `(a^(1/m)+b^(1/m))^m`。`Area.RootOrder.densities` 给出论文所用的逐点表述。`Area.Slices.root` 在有可测切片公式的前提下对有限测度适用。先用两测度之和对比较测度取 Radon–Nikodym 导数，利用可数生成集和稠密参数得到几乎所有切片上的全部支撑上界。这样零测例外集无需依赖任意实参数。

第 5 节用逆二次型的上界集合处理无穷值。`Compound.finite_iff` 证明存在有限上界等价于向量属于像空间。`Compound.Mixing.compress` 给出公共像空间的固定坐标，允许维数为零。第 6 节的 `SectionData.lemma_6_2` 对应原稿矩阵引理。它明确以 `SectionData.Regular` 为条件，该结构列出第 5 节所需的几何数据和性质。证明包括对数凸性、一般外形式和原式系数。从稠密参数处的多项式、测试不等式及上图数据出发，`Sections.Family.Samples.data` 推出第 6 节所需的 `FaceGrowth.Data`。这里有两个显式条件。`Tests` 要求截面锥、归一化、稠密参数上的系数正性和稠密外积上的根式不等式。`Samples` 要求样本处实际二阶导数及外幂恒等式、上图点的凸组合比较。`Series.tests` 和 `Series.sample_graphs` 已从几何构造证明这两个条件。

齐次多项式按指数向量编码。由单项式在正参数上的线性无关性，求出只依赖于次数和变量数的有限插值节点，得到逐个系数的收敛。沿仿射直线限制为一元多项式，在充分大参数上相等便能比较常数项。二阶比较只在导数可微的一点作展开，沿每个方向取极限，没有附加邻域内二阶连续可微的假设。

对原文中的两个扰动体，`Sections.generators` 从推论 3.2 构造带球被加数的生成体。`Sections.Coordinate.partition` 给出单位球面的可数 Borel 分片。竖直方向与外法向内积大于 1/2，投影坐标来自相应水平正交基的子集。参数的有理性指相对选定的固定基具有有理坐标。每个分片上的有理基由同一个可数集合中选出。

截面上采用负的上边界高度。固定斜率集，把各阶子式在其梯度原像上逐项积分。`Sections.Upper.locality` 只要求两体支撑面的水平投影在该 Borel 集上相同。所需的导数局部性由 Lebesgue 密度定理和沿任意方向逼近得到。系数插值允许正负权重。相对于总截面的零阶测度，先用有符号测度的 Radon–Nikodym 定理求值，再逐项插值。`Upper.polynomial` 已证明一般截面体的 `Upper.Polynomial`。`Upper.signed_field` 用此性质以及充分大平移下的面相等。`Upper.top_measure` 给出顶次公式。根式不等式在同一参考测度下逐点表述，不对任意集合的总质量取根。

光滑化使用特殊正交群的 Haar 测度。以旋转的迹加上维数和 1，取其整数次幂再按总质量归一化。所得密度向恒等旋转集中。两次反射把变化的单位方向转到固定方向，随后把核展开成有限和，验证平均所得支撑函数在原点外光滑。逼近时保留一半球加项，再加入半径趋零的球。紧集上的弱收敛先用于连续紧支测试函数，再用紧集上的连续截断和 Borel 集上所有紧子集构成的有向网取极限。这样避免了给不可数个权重选共同的例外集。

倾斜投影把 (v,q,z) 送到 (q,z+⟪τ,v⟫)。对于带半径 a 的球加项的凸体，利用等距右逆直接验证投影的球加项，半径可取 a/(1+‖F*‖)。固定 q 后对 v 换元，顶高在 τ 处可微时，所有最大点的 v 都等于梯度。局部 Lipschitz 界处理源端零测集，目标端零测集的原像上则用可数个线性逼近区域证明非零雅可比部分为零测。Fubini 给出 `Tilted.Planes.slices`。一般可分解形式包含坐标矩阵的行列式平方因子，允许为零。`Upper.roots` 适用于任意给定的正交基，包含零阶。顶次由单独的 Lebesgue 测度公式处理。

在 `Sections.Coordinate.proposition_5_2` 中，对每个非空分片构造同一个多项式族。对每个固定参数对得到面积表示和 Hessian 公式。先在斜率坐标上用单点纤维恢复截面上图的二阶导数，再由完整上图沿面方向的梯度恒定性得到二次型分解。联合可测性使得可以交换几乎处处量词。该结论没有要求对不可数个参数对取共同的例外集。分片中空的项被略过，允许只有有限个非空分片。

`Band.raw` 是原稿斜率测度搬到法向坐标后的参考测度。`Band.normalMeasure` 将图面积因子放入参考测度，这使它可以同时用于三个面积公式。对于零维斜率空间，单独证明每个非空分片的原始参考测度是单位点质量，标量密度恒为一，Hessian 为零。

`Sections.Presents` 表示三体中一个的联合面积公式，`Sections.Piece` 明列三个这样的等式、维数和几乎处处所需的数据。由这些前提，`Piece.represent` 在整个时间区间内构造同一个截面测试，证明对可测能量的积分变换。其证明从联合分布出发，处理法向分片的参考测度与原稿第 4 节共同法向测度之间的 Radon–Nikodym 导数。

## 第 6 节　能量严格增长

| 原稿内容 | 已检查的结论 | 主要文件 |
| --- | --- | --- |
| 第 6 节的积分 | 从矩形推广到非负可测被积函数，代入 Hessian 分块，逐法向验证标记上的可积性，得到每一图上的能量和所有时间共用的截面表示 | [`JointArea.lean`](Paper/JointArea.lean)、[`GraphMatrix.lean`](Paper/GraphMatrix.lean)、[`ContactEnergy.lean`](Paper/ContactEnergy.lean)、[`EnergyOnRows.lean`](Paper/EnergyOnRows.lean)、[`GraphGrowth.lean`](Paper/GraphGrowth.lean)、[`NormalEnergy.lean`](Paper/NormalEnergy.lean) |
| 第 6 节的坐标变换 | 单位球面坐标微分、径向投影和 Gauss 映射导数、形算子、奇异情形下的主曲率乘积和、余弦及支撑函数幂次 | [`SphereDifferential.lean`](Paper/SphereDifferential.lean)、[`RadialDerivative.lean`](Paper/RadialDerivative.lean)、[`GaussMap.lean`](Paper/GaussMap.lean)、[`SphericalMatrix.lean`](Paper/SphericalMatrix.lean)、[`MetricChange.lean`](Paper/MetricChange.lean)、[`PrincipalCurvature.lean`](Paper/PrincipalCurvature.lean) |
| 命题 6.1 | 法向球面可测形式的增长，包括无穷积分。从极小对及扰动体的几何条件出发 | [`AngularPartition.lean`](Paper/AngularPartition.lean)、[`AmbientForms.lean`](Paper/AmbientForms.lean)、[`SphericalGrowth.lean`](Paper/SphericalGrowth.lean)、[`AngularReduction.lean`](Paper/AngularReduction.lean) |
| 引理 6.2 | 同时对角化、Hölder 估计、对数凸性、齐次函数的两个最小值界、上切线、子式的方向导数、分解形式的加权平均、矩阵微分不等式 | [`Simultaneous.lean`](Paper/Simultaneous.lean)、[`InverseConvex.lean`](Paper/InverseConvex.lean)、[`LogEnergy.lean`](Paper/LogEnergy.lean)、[`AverageMinors.lean`](Paper/AverageMinors.lean)、[`SimpleReduction.lean`](Paper/SimpleReduction.lean)、[`SectionData.lean`](Paper/SectionData.lean)、[`MatrixLemma.lean`](Paper/MatrixLemma.lean) |
| 第 6 节的严格余量和端点 | 截距缩放、最优参数、指数严格余量、投影到直线、排除带标记的零维面、小时间增长因子和终点极限 | [`SharpScale.lean`](Paper/SharpScale.lean)、[`StrictMargin.lean`](Paper/StrictMargin.lean)、[`EndpointArea.lean`](Paper/EndpointArea.lean)、[`MarkedLine.lean`](Paper/MarkedLine.lean)、[`GrowthFactor.lean`](Paper/GrowthFactor.lean) |
| 第 6 节的区域及质量匹配 | 严格极大值区域、重合超平面零测、紧集上的二阶余项、切线网、舍去空区域、约束极小化和选定截距 | [`StrictCells.lean`](Paper/StrictCells.lean)、[`SlopeControl.lean`](Paper/SlopeControl.lean)、[`TangentPartition.lean`](Paper/TangentPartition.lean)、[`InterceptMin.lean`](Paper/InterceptMin.lean)、[`MatchLabels.lean`](Paper/MatchLabels.lean)、[`CellTargets.lean`](Paper/CellTargets.lean) |
| 第 6 节的两条三角映射 | 正且连续的边缘密度、条件分布与分位数、条件导数、乘积消去、沿坐标逐次换元以及 Tonelli 定理 | [`ConditionalMarginal.lean`](Paper/ConditionalMarginal.lean)、[`ConditionalCDF.lean`](Paper/ConditionalCDF.lean)、[`Quantile.lean`](Paper/Quantile.lean)、[`NextCoordinate.lean`](Paper/NextCoordinate.lean)、[`TriangularStep.lean`](Paper/TriangularStep.lean)、[`Knothe.lean`](Paper/Knothe.lean) |
| 第 6 节的抵消和有限时间估计 | 四个密度的逐点不等式、平均导数、正系数多项式及雅可比乘积的一阶下界 | [`PointBalance.lean`](Paper/PointBalance.lean)、[`MeanRate.lean`](Paper/MeanRate.lean)、[`PositivePolynomial.lean`](Paper/PositivePolynomial.lean)、[`RayExpansion.lean`](Paper/RayExpansion.lean) |
| 第 6 节的截面估计 | 各区域的换元、两个目标积分、误差趋零、开标记的耗尽、标记随时间移动和初始缩放 | [`MatchedPull.lean`](Paper/MatchedPull.lean)、[`FaceMean.lean`](Paper/FaceMean.lean)、[`WholeMark.lean`](Paper/WholeMark.lean)、[`FaceBounds.lean`](Paper/FaceBounds.lean)、[`TimeScaling.lean`](Paper/TimeScaling.lean)、[`MovingFace.lean`](Paper/MovingFace.lean) |
| 第 6 节的法向积分 | 在给定截面表示下，把命题 4.2 投影到面坐标，证明几乎每个法向的增长，积分并对可数分片求和 | [`PushLabels.lean`](Paper/PushLabels.lean)、[`ChartComparison.lean`](Paper/ChartComparison.lean)、[`NormalSum.lean`](Paper/NormalSum.lean) |
| 第 5 和 8 节的矩阵变换 | 沿纤维导数为零得到 Hessian 的分块分解、插值时刻间的密度矩阵比较、满射拉回与空间限制、正则化的逆二次型上界 | [`FiberHessian.lean`](Paper/FiberHessian.lean)、[`DensityOrder.lean`](Paper/DensityOrder.lean)、[`InversePull.lean`](Paper/InversePull.lean)、[`JointEnergy.lean`](Paper/JointEnergy.lean) |

在第 6 节的输运中，`Cells.Patch` 要求区域有界、开、凸、非空，密度在区域内连续、正且有上界。没有要求密度在边缘仍为正。通过正的指数积分和它的对数具有相同极小点，`Cells.match_masses` 直接对积分求极小。两个映射在同一坐标顺序下由分位数归纳构造，`Triangle.knothe` 适用于任意有限维实赋范空间及加法 Haar 测度。证明得到的分位数联合连续，因而满足所需的可测性。换元结论 `Triangle.Substitute` 给出映射像上的积分不超过整个目标的积分，正是文中使用的方向。

在抵消步骤，先乘回源概率密度，避免分别积分可能无界的对数。平均导数的可积性在 `Growth.mean_rate` 中由两个可积函数夹住得到，分别使用逐点抵消和正时间下界。这个写法保留文中的两个积分估计和常数。

第 6 节的 `FaceGrowth.Chart` 明列截面坐标、密度、矩阵、面参数和三个投影条件测度的等式。它以 `FaceGrowth.Data` 为输入，后者包含正系数条件，以及密度乘外幂二次型在锥上与全局二次连续可微函数一致的条件。已验证上述样本条件足以给出这些性质。`FaceGrowth.strict_sum_growth` 适用于任意这样的可数分片和非负权重。法向积分使用扩展非负实数，允许初始值无穷大。

球面形式用任一固定正交标架下的环境外形式系数表示。`extension_independence` 证明能量只取决于它们在单位球面切平面上的限制。形算子沿法向补零。`principal_curvatures` 将其外幂能量写成主曲率乘积和，并给出逆二次型上界的等价条件。法向积分 `normalIntegral` 的两个凸体参数分别为文中的 P′ 和 Q′，膨胀系数另传。原稿的局部因子由 `Upper.graph_element` 验证。对可测输入不作先验可积性假设。`spherical_growth` 的前提为极小对、合格扰动及次数范围。

## 第 7 节　光滑体的单调性

| 原稿内容 | 已检查的结论 | 主要文件 |
| --- | --- | --- |
| 第 7 节的外代数 | 由连续交错映射到有序坐标，外乘和内乘，拉回与微分，对偶度量，联络换位和曲率收缩 | [`FormBasis.lean`](Paper/FormBasis.lean)、[`ContractionCoordinates.lean`](Paper/ContractionCoordinates.lean)、[`DerivativeOfPull.lean`](Paper/DerivativeOfPull.lean)、[`CurvatureTerm.lean`](Paper/CurvatureTerm.lean)、[`ConnectionDivergence.lean`](Paper/ConnectionDivergence.lean) |
| 第 7 节的 Bochner 公式 | 任意坐标基下内部恒等式、Neumann 条件下的逐点边界通量、非负性及加权估计 | [`ConnectionJet.lean`](Paper/ConnectionJet.lean)、[`MetricFlux.lean`](Paper/MetricFlux.lean)、[`PointwiseIdentity.lean`](Paper/PointwiseIdentity.lean)、[`BochnerBound.lean`](Paper/BochnerBound.lean)、[`IntegratedBochner.lean`](Paper/IntegratedBochner.lean) |
| 第 7 节的局部弱解 | 均方逼近、光滑化与变系数算子的 Friedrichs 交换子估计、弱闭性和弱余闭性、对紧支集截断的积分不等式 | [`MeanSquareDensity.lean`](Paper/MeanSquareDensity.lean)、[`Friedrichs.lean`](Paper/Friedrichs.lean)、[`DualDivergence.lean`](Paper/DualDivergence.lean)、[`TraceApproximation.lean`](Paper/TraceApproximation.lean)、[`WeakBochner.lean`](Paper/WeakBochner.lean) |
| 第 7 节的极小化 | 平方可积形式的完备化，仿射试探集中的极小元，弱闭性和对紧支集恰当形式的正交性 | [`SquareCompletion.lean`](Paper/SquareCompletion.lean)、[`MinimumCompletion.lean`](Paper/MinimumCompletion.lean)、[`WeakTesting.lean`](Paper/WeakTesting.lean)、[`HarmonicMinimum.lean`](Paper/HarmonicMinimum.lean) |
| 第 7 节的变分 | 边界消失的密度，紧支集截断，单侧积分极限，向外变形和内部变形，驻定性与右侧斜率的符号 | [`ExhaustedBochner.lean`](Paper/ExhaustedBochner.lean)、[`UpperFatou.lean`](Paper/UpperFatou.lean)、[`VariationComparison.lean`](Paper/VariationComparison.lean)、[`Stationarity.lean`](Paper/Stationarity.lean)、[`FirstVariationSign.lean`](Paper/FirstVariationSign.lean) |
| 第 7 节的正次数单调性 | 小微分同胚，能量换元，周期不变性，扩大区域再去掉权重。在 `Band` 和 `Fits` 等条件下得到未加权下确界的单调性 | [`SmallDiffeomorphism.lean`](Paper/SmallDiffeomorphism.lean)、[`EnergyTransport.lean`](Paper/EnergyTransport.lean)、[`PeriodTransport.lean`](Paper/PeriodTransport.lean)、[`LevelLower.lean`](Paper/LevelLower.lean)、[`RaisedLimit.lean`](Paper/RaisedLimit.lean)、[`BoundaryLimit.lean`](Paper/BoundaryLimit.lean) |
| 第 7 节的法向标架 | 两个互为对偶的标架、度量导数、曲率、形算子和漂移项。从这些恒等式验证变分条件 | [`NormalFrames.lean`](Paper/NormalFrames.lean)、[`FrameMetric.lean`](Paper/FrameMetric.lean)、[`FrameCurvature.lean`](Paper/FrameCurvature.lean)、[`BoundaryShape.lean`](Paper/BoundaryShape.lean)、[`NormalJet.lean`](Paper/NormalJet.lean)、[`SurfaceGeometry.lean`](Paper/SurfaceGeometry.lean) |
| 命题 7.1 的正次数部分 | 光滑凸体的法向参数化，胀开域上的横截性，周期外推，以及原始能量的单调性 | [`GaugeInverse.lean`](Paper/GaugeInverse.lean)、[`StereographicChart.lean`](Paper/StereographicChart.lean)、[`SmoothParametrization.lean`](Paper/SmoothParametrization.lean)、[`UniformTransversality.lean`](Paper/UniformTransversality.lean)、[`PositiveDegree.lean`](Paper/PositiveDegree.lean)、[`TerminalTrials.lean`](Paper/TerminalTrials.lean) |
| 命题 7.1 的零次部分 | 分支上的常数、统一平移、支撑变分、扫过体积的雅可比、Brunn–Minkowski 和二阶估计 | [`CenteredVariation.lean`](Paper/CenteredVariation.lean)、[`TimeSecondTest.lean`](Paper/TimeSecondTest.lean)、[`SlabJacobian.lean`](Paper/SlabJacobian.lean)、[`SlabVolumes.lean`](Paper/SlabVolumes.lean)、[`ScalarBrunn.lean`](Paper/ScalarBrunn.lean)、[`ZeroDegree.lean`](Paper/ZeroDegree.lean)、[`ScalarForms.lean`](Paper/ScalarForms.lean) |

第 7 节中，`Bochner.Jet.bochner` 证明联络的逐点恒等式，`Bochner.Jet.neumann` 在形式为切向且内乘的外微分切向限制为零时给出原文边界通量。这里没有将一般 Hodge 定理作为公理导入。为避免预先假定极小元在边界光滑，局部估计引入密度的对数导数作为漂移项。`Bochner.Field.weak_bound` 的前提是光滑系数满足 `Field.Valid`，漂移的协变导数满足 `Field.Barrier`，且形式在开域内局部平方可积、弱闭且弱余闭。在这个紧支集不等式中，含截断导数的误差由 `ExhaustedBochner.lean` 处理。

正次数部分保留极小化、Bochner 恒等式和变分的证明路线。原稿引用带边界的 Hodge 理论取得光滑 Neumann 极小元。Lean 采取弱解形式的边界正则化。给定正的内侧定义函数 h，在扩大区域 h+s>0 内引入密度 exp(−2s²/(h+s))，在外部取零。最小化时对形式乘以此密度的平方根。通过严格向外的变形与单侧 Fatou 引理可得边界附近所需的可积性。先对内部紧支集变形计算驻定性，再用截断推广到边界。这一步消去变形速度引入的项。反向比较给出下半连续性，右侧斜率估计给出加权能量的单调性。

`Bochner.Minimum.Family.regular_decrease` 对扩大区域分别利用限制和外推来去掉权重，得到原始下确界的单调性。定理的 `Band` 前提要求一个紧区域控制各个时间的水平集，靠近边界时空间微分非零。`Fits` 要求相应场满足联络、漂移和度量对时间求导的相容条件。周期由紧集上的有界闭流给定，还要求在稍大区域上有代表元。该结论没有把一般的边界正则性或极小元的光滑性列为公理。

在 `NormalChart.Pair.positive_degree` 中，K 和 L 是光滑且含正半径球加项的凸体，原点属于二者内部，满足原稿的横截条件。取支撑差非正的方向作坐标图的极点。图上用时间和法向位置对接触点参数化。两个标架给出质量密度 |det D| 和度量 R。恒等式由 `Surface.metric_valid` 传给变分部分。正次数定理需要给定一族周期测试，承载在初始接触域内的紧集上，并在终点域上存在光滑代表元。扩大区域上的代表元由这两个前提推得。结论是以这些周期为约束的未加权能量下确界单调不增。`Pair.trial` 允许任意正误差，因而后续选取代表元时不必假定下确界在光滑类中取得。

零次形式的约化类以终点域上的局部常数表示，在各个较早的域上限制后允许加同一个常数。对每个内部时刻，紧性把要区分的常数值限为有限个。改动支撑半空间的高度时，在固定标签的邻域内采用相应偏移时间处的支撑高度。通过不同标签间的严格分离验证交集只在这些邻域中发生变化。用进入时间及唯一外法向作换元得到精确的体积增量。Brunn–Minkowski 给出中点乘积不等式。为避免对移动域积分再求一次导数，先在短时间区间积分，再作相同的二阶变分检验，由两个端点的质量之差得到单侧斜率估计。这个实现只要求分支质量连续。`Pair.zero_minimum` 以与正次数相同的能量定义表述结论。

## 第 8 节　退化曲率与初始类

| 原稿内容 | 已检查的结论 | 主要文件 |
| --- | --- | --- |
| 第 8 节的径向坐标 | 球极坐标的锥积分公式，半正定二次型的扩展能量，法向拉回与径向能量的等式 | [`RadialArea.lean`](Paper/RadialArea.lean)、[`ExtendedCost.lean`](Paper/ExtendedCost.lean)、[`TangentialCost.lean`](Paper/TangentialCost.lean)、[`RadialNormalEnergy.lean`](Paper/RadialNormalEnergy.lean) |
| 第 8 节的光滑情形 | 径向与法向接触域的微分同胚，周期在不同时间的相容性，用同一个终点形式得到所有较早时刻的能量上界 | [`NormalUpper.lean`](Paper/NormalUpper.lean)、[`TransitionEnergy.lean`](Paper/TransitionEnergy.lean)、[`ChartPeriods.lean`](Paper/ChartPeriods.lean)、[`CommonTrial.lean`](Paper/CommonTrial.lean) |
| 第 8 节的规范函数逼近 | 光滑、正曲率及一致球被加数，旋转平均后 Hessian 的几乎处处子列收敛 | [`GaugeBalls.lean`](Paper/GaugeBalls.lean)、[`AveragedGauge.lean`](Paper/AveragedGauge.lean)、[`TensorMean.lean`](Paper/TensorMean.lean)、[`SmoothedHessian.lean`](Paper/SmoothedHessian.lean) |
| 第 8.1 节的初始类 | 平移平均下周期不变，局部均方闭包，逆能量控制系数，初始下确界严格为正 | [`InitialClass.lean`](Paper/InitialClass.lean)、[`PeriodEstimate.lean`](Paper/PeriodEstimate.lean)、[`RadialCoercivity.lean`](Paper/RadialCoercivity.lean)、[`InitialPositivity.lean`](Paper/InitialPositivity.lean) |
| 第 8.1 节的有限性 | 对交体选取光滑支撑点，射线投影同伦，球面拉回的能量上界，光滑法向映射的逼近 | [`SupportSelection.lean`](Paper/SupportSelection.lean)、[`SupportPeriod.lean`](Paper/SupportPeriod.lean)、[`FinitePullback.lean`](Paper/FinitePullback.lean)、[`NormalMember.lean`](Paper/NormalMember.lean)、[`InitialInfimum.lean`](Paper/InitialInfimum.lean) |
| 第 8.1 至 8.2 节的恢复序列 | 对紧含于初始域的代表元作均方逼近，固定扰动量的支配收敛，恢复标量权重及光滑序列的统一能量上界 | [`GaugeRecovery.lean`](Paper/GaugeRecovery.lean)、[`SelectedTrial.lean`](Paper/SelectedTrial.lean)、[`InitialRecovery.lean`](Paper/InitialRecovery.lean)、[`CommonRecovery.lean`](Paper/CommonRecovery.lean)、[`InitialInfimum.lean`](Paper/InitialInfimum.lean) |
| 第 8.2 节的联合极限 | 进入时间的凸支撑与二阶正性，时空坐标换元，联合闭性，弱紧性，对偶测试及时间边缘估计 | [`TimeGraph.lean`](Paper/TimeGraph.lean)、[`TimeHessian.lean`](Paper/TimeHessian.lean)、[`SweepIntegration.lean`](Paper/SweepIntegration.lean)、[`CostLower.lean`](Paper/CostLower.lean)、[`JointSolution.lean`](Paper/JointSolution.lean) |
| 第 8.3 节的线估计 | 内乘的退化二次型估计，平移割线，平滑闭形式的 Cartan 公式，沿线平均和共同子列，积分型唯一性 | [`InsertionEstimate.lean`](Paper/InsertionEstimate.lean)、[`FiberSecant.lean`](Paper/FiberSecant.lean)、[`SmoothedCartan.lean`](Paper/SmoothedCartan.lean)、[`SmoothedSegment.lean`](Paper/SmoothedSegment.lean)、[`LineData.lean`](Paper/LineData.lean)、[`LinePropagation.lean`](Paper/LinePropagation.lean) |
| 第 8.3 节的下降 | 纤维内最小解恒定，按法向的可测选择，共同形式及几乎每个时刻的空间能量上界 | [`FiberConstancy.lean`](Paper/FiberConstancy.lean)、[`JointDisintegration.lean`](Paper/JointDisintegration.lean)、[`BandChoice.lean`](Paper/BandChoice.lean)、[`JointFactor.lean`](Paper/JointFactor.lean)、[`CommonForm.lean`](Paper/CommonForm.lean) |
| 第 8.4 节的周期 | 把移动坐标下的测试传到联合弱极限，并按每个测试选取趋向 0 的良好时刻 | [`TestTransport.lean`](Paper/TestTransport.lean)、[`WeakVariableTest.lean`](Paper/WeakVariableTest.lean)、[`TestPairing.lean`](Paper/TestPairing.lean)、[`SpatialPeriods.lean`](Paper/SpatialPeriods.lean)、[`WeakPeriods.lean`](Paper/WeakPeriods.lean)、[`PeriodTimes.lean`](Paper/PeriodTimes.lean) |
| 第 8.4 节的截断与收敛 | 面积测度统一控制、平方可积逼近、截断误差、法向导数子式的弱收敛和拉回极限 | [`BlendArea.lean`](Paper/BlendArea.lean)、[`TestComposition.lean`](Paper/TestComposition.lean)、[`NormalTruncation.lean`](Paper/NormalTruncation.lean)、[`DominatedPull.lean`](Paper/DominatedPull.lean)、[`NormalDomination.lean`](Paper/NormalDomination.lean)、[`InitialPullLimit.lean`](Paper/InitialPullLimit.lean) |
| 第 8.4 节的初始类 | 由全部线性测试恢复局部均方闭包，验证原始周期条件，并把同一形式用于两个估计 | [`VectorClosure.lean`](Paper/VectorClosure.lean)、[`ClassClosure.lean`](Paper/ClassClosure.lean)、[`ReturnClass.lean`](Paper/ReturnClass.lean)、[`CommonDescent.lean`](Paper/CommonDescent.lean)、[`DescentTarget.lean`](Paper/DescentTarget.lean) |
| 第 8 节末尾的反证 | 由上界得到初始能量有限，结合初始类下界和严格增长导出矛盾，完成 B | [`EndpointLimit.lean`](Paper/EndpointLimit.lean)、[`FinalReduction.lean`](Paper/FinalReduction.lean)、[`AngularReduction.lean`](Paper/AngularReduction.lean)、[`ContactLemma.lean`](Paper/ContactLemma.lean)、[`WeightedInequality.lean`](Paper/WeightedInequality.lean) |

第 8 节使用两个球极坐标图。径向参数和法向参数可以各自选择不同的缺失方向。径向第二基本形式以位置导数和法向导数的内积表示。`NormalChart.interpolate_eq` 在面积公式下对可测输入给出径向能量和法向能量的等式，允许扩展实数无穷值和退化的曲率矩阵。

对光滑体，`NormalChart.Journey.upper` 给出同一个终点闭形式，回到任意较早时刻仍满足指定周期，且能量有原文的时间因子上界。周期由一个公共内部紧集承载。这里给出的上界是相对于任意给定的光滑初始代表元，允许任意正误差。初始能量下确界的恢复在第 8.1 节的相应模块中单独验证。

`Sections.RegularGauge.approx_rate` 给出旋转平均后加上正倍范数的规范函数。用齐次二阶差分不等式直接给出切球半径，同时使用极体把规范函数的光滑性转回支撑函数的光滑性。Hessian 的平均先用带 Lipschitz 界的积分求导验证。旋转对可积张量的作用在平均范数下连续，从而得到强收敛和几乎处处收敛的子列。这样无须对特定的核单独应用 Lebesgue 微分定理。

初始域中的周期由引理 4.1 给出的非零循环支撑集确定，测试这个紧集承载的全部有界循环。零次循环按约化条件消去常数。`R.Member` 在任一紧含于区域内部的开集上要求能由满足周期条件的光滑闭形式均方逼近。这样可以直接固定一组能检测该类的周期，无须建立一般的 Poincaré–Lefschetz 对偶或同调基。平移周期不变以及对平移取平均给出周期的连续估计。有限性用光滑化交体的支撑点映射，取平滑规范函数的子列来验证法向拉回的均方逼近。

`Initial.recovery` 使用原始标量因子作比较。先固定两体的不同增量，旋转平均后的正定度量在同一较大区域上给出可积控制。选择足够大的平均次数，再用原始因子在闭域上的严格正性和一致收敛把因子换回。`Prepared.smooth_sequence` 对所有充分小的终点给出 `Recovery`，初始值来自 `Initial.prepare`。径向与法向坐标图的构造见 `NormalChart.charts`。给出原稿要求的同一个极限形式、边缘上界和初始类条件后，`Prepared.conclude` 推出 `NormalBounds`。

在第 8.2 节的联合图中，使用进入时间作高度坐标。它的梯度为单位外法向除以支撑差。支撑差在扫过的接触区有一致正下界。用径向坐标和法向坐标分别换元，取联合形式的平方可积弱极限。对每个有界测试向量取二次型的对偶下界，再对可数稠密测试逐步取最大。这一步直接得到开时间集上的能量估计。

第 8.3 节中，沿着两端可延长的纤维线段，用凸支撑和二阶展开比较两点的 Hessian，得到外幂二次型的双向比较。退化情形只在像空间上控制逆。平滑尺度取两个相差一倍的核，用外层核支配内层核的导数。对误差、各个系数和能量同时取子列，用同一个可积函数控制所有收敛误差。唯一性由积分不等式乘指数因子得到。线段取几乎每对端点之间的弦，平移第一端点作 Fubini 换元。

共同系数用正则化矩阵逆的极限选出。将系数缩入单位球后在开凸纤维上取条件平均，再反解。固定投影坐标对时间求导，得到 Hessian 消去的速度。用该速度将单位法向的微分变换回联合梯度的微分。分片由可数个两两不交的 Borel 集组成，因而可以直接拼接。时间边缘的上界用有限测度外正则性推广到所有可测时间集。空间切片的结论见 `NormalChart.Track.common_form`。

第 8.4 节先固定一个紧含于初始域的测试区域和一个平方可积测试向量。`Approx.spatial_bound` 把近似体的周期测试传给联合弱极限。`Approx.period_times` 对当前测试挑出一列趋向零的时刻，同时满足测试上界、空间拉回等式和能量上界。不同测试允许选不同的时刻，因此无需对不可数个满测集取交。

由 `area_dominates` 和图上的面积因子下界，所有相关法向推前测度均受同一有限测度的常数倍控制。对有界截断，先用连续函数的平方可积逼近处理系数变化，再用导数子式的弱收敛处理拉回。对截掉的部分，坏集测度一致趋于零，配合空间拉回的一致平方可积范数上界和固定测试平方积分的绝对连续性即可去掉截断。`Track.pull_limit` 给出初始拉回的测试极限。`Approx.initial_class` 再用闭凸集的线性测试刻画恢复初始类。

`Approx.descends` 给出同一个可测法向形式和两个结论。第一，几乎每个正时刻的能量满足终点反推的上界。第二，在初始能量有限时，初始拉回属于指定的类。`Prepared.conclude` 将它们转成 `NormalBounds`。`FaceGrowth.finite_initial` 先在一个良好时刻利用严格增长的定量下界证明初始能量有限，从而可以使用初始类条件得到下界。最后让时刻从左趋向终点 T，`FaceGrowth.endpoint` 推出增长因子不超过 1。`Growth.strict_for_degree` 在充分小的正终点给出严格大于 1 的不等式。这就排除了命题 2.1 中的极小对，得到 `Paper.dar_B`。

## 第 9 节　等号分类

| 原稿内容 | 已检查的结论 | 主要文件 |
| --- | --- | --- |
| 引理 9.1 | 固定指数等号、笛卡尔幂、增加区间的精确等式、缩短纤维的导数、指数函数与取根极限、倾斜概率的凸序 | [`FixedEquality.lean`](Paper/FixedEquality.lean)、[`PowerEquality.lean`](Paper/PowerEquality.lean)、[`Cylinder.lean`](Paper/Cylinder.lean)、[`ThinVariation.lean`](Paper/ThinVariation.lean)、[`ConvexOrder.lean`](Paper/ConvexOrder.lean) |
| 命题 9.2 | 倾斜面积、散度恒等式、法向测度的缩放、两组活跃约束、加权薄层、交集速度和测度上下界、相等端点的刚性、锥概率相等 | [`TiltedArea.lean`](Paper/TiltedArea.lean)、[`Divergence.lean`](Paper/Divergence.lean)、[`WeightedLayer.lean`](Paper/WeightedLayer.lean)、[`Raise.lean`](Paper/Raise.lean)、[`LawBounds.lean`](Paper/LawBounds.lean)、[`EqualEndpoints.lean`](Paper/EqualEndpoints.lean)、[`NormalEquality.lean`](Paper/NormalEquality.lean) |
| 定理 C 的两组法向 | 从几乎处处成立的支撑约束恢复凸体 | [`Determination.lean`](Paper/Determination.lean) |
| 定理 C 的支撑函数族 | 两组法向、半空间表示、可行区间、和与交的几何平均公式、取对数后的弦等式 | [`TwoNormals.lean`](Paper/TwoNormals.lean)、[`TransportConstraints.lean`](Paper/TransportConstraints.lean)、[`GeometricMean.lean`](Paper/GeometricMean.lean)、[`Chord.lean`](Paper/Chord.lean) |
| 定理 C 的幂律 | 混合体积的多项式性、升维和插值、复方向矩、拉格朗日基的增长界、联合解析性、Hessian 的可逆性、解析隐函数定理、延拓至端点 | [`VolumePolynomial.lean`](Paper/VolumePolynomial.lean)、[`RaisedMoments.lean`](Paper/RaisedMoments.lean)、[`MomentInterpolation.lean`](Paper/MomentInterpolation.lean)、[`Grid.lean`](Paper/Grid.lean)、[`MomentBlocks.lean`](Paper/MomentBlocks.lean)、[`EntireSeries.lean`](Paper/EntireSeries.lean)、[`SeriesValue.lean`](Paper/SeriesValue.lean)、[`AnalyticMinimum.lean`](Paper/AnalyticMinimum.lean)、[`PowerLaw.lean`](Paper/PowerLaw.lean) |
| 定理 C 的可行区间 | 无平均的向内切割、正权重上下界、投影归纳、一维区间、互为被加数和越过端点的延拓 | [`InwardCuts.lean`](Paper/InwardCuts.lean)、[`EqualitySummands.lean`](Paper/EqualitySummands.lean)、[`PencilSummands.lean`](Paper/PencilSummands.lean)、[`ExtendPencil.lean`](Paper/ExtendPencil.lean) |
| 定理 C 的必要性 | 非正交坐标的雅可比、无界矩形的指数积分、比较两个幂次、把两组法向各自的基扩成全空间的基、互补子空间分解 | [`Orthant.lean`](Paper/Orthant.lean)、[`CountNormals.lean`](Paper/CountNormals.lean)、[`NormalBasis.lean`](Paper/NormalBasis.lean)、[`Complementary.lean`](Paper/Complementary.lean)、[`PencilProduct.lean`](Paper/PencilProduct.lean)、[`WeightedNecessity.lean`](Paper/WeightedNecessity.lean) |
| 定理 C 的逆命题和普通体积等号 | 斜直和、乘积积分、质心投影、平移交集、最优重叠、和与交的质心、B 推出 C | [`Oblique.lean`](Paper/Oblique.lean)、[`Factors.lean`](Paper/Factors.lean)、[`ProductCenters.lean`](Paper/ProductCenters.lean)、[`ProductOverlap.lean`](Paper/ProductOverlap.lean)、[`ModelValues.lean`](Paper/ModelValues.lean)、[`OrdinaryEquality.lean`](Paper/OrdinaryEquality.lean)、[`Classification.lean`](Paper/Classification.lean)、[`MainTheorems.lean`](Paper/MainTheorems.lean) |
| 文末推论 | 非退化乘积的边界线段、严格凸时只能伸缩、交集的极点、公共边界的凸包等于交集 | [`CompactHull.lean`](Paper/CompactHull.lean)、[`ProductBoundary.lean`](Paper/ProductBoundary.lean)、[`BoundarySegments.lean`](Paper/BoundarySegments.lean) |

第 9 节沿用原稿的逻辑顺序，`Equality.lemma_9_1` 和 `Equality.proposition_9_2` 的前提明确包含定理 B 及固定指数等号的条件。倾斜概率的实值积分用 `Equality.avg` 表示。法向测度和锥概率分别是 `Equality.normalLaw` 与 `Equality.coneLaw`。散度恒等式通过径向流求导证明。提高一组支撑高度时，只有这一组单独活跃的法向贡献正的外向速度，这给出所需的上界。

第 9 节混合体积部分给出实际次数上界。仿射纤维逐次增加一维，得到次数至多 `d+j`，再由偏移量的常数项得到原矩。复方向表示为实空间到复数的实连续线性泛函。以辅助变量作多项式插值，把复矩还原为有限个实矩的线性组合。拉格朗日基引入一个齐次化变量，在该变量为 1 的切片上回到原式。次数 `d+2*j` 的复连续多线性映射控制第 `j` 阶矩，除以 `j!` 后的级数在每个有界球上绝对收敛。由此严格得到联合实解析性。用梯度方程和正定 Hessian 求出的驻点由 `best_of_zero` 保证为全局极小点。

`Equality.Pencil.full_power` 明确假设定理 B 和原始等号对，证明所有正参数均可行且满足同一幂律。延拓到整个正半轴时，对等号对使用未平均的切割，固定交集的上界。高维调用第 3 节的投影结论，一维单独处理两个端点。利用相对闭性、向外延拓和连通性排除有限正端点。

独立法向测试使用由内积坐标定义的线性同构。基的雅可比常数写成 Haar 测度推前的比例因子，各坐标分别代入指数积分公式，等价于把正支撑高度统一归一化到 1。两端的幂函数极限迫使从第二组法向选出的基向量数等于指数。乘积的子空间只要求互补，既允许斜直和，也单独处理了退化为伸缩的情形。普通体积部分通过线性投影积分验证因子的内禀质心为零。文末凸包等式利用 Carathéodory 定理证明有限维中紧集的凸包紧，再对交集应用 Krein–Milman 定理，结论不附加闭包。
