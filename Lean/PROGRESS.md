# Kneser–Poulsen 形式化证明

**原稿第 1 节的两个主定理均已有 Lean 证明。** [Conclusion.lean](KneserPoulsen/Conclusion.lean) 给出 `KneserPoulsen.kneser_poulsen : TheoremA ∧ TheoremB`。两项分别是 `KneserPoulsen.theoremA` 和 `KneserPoulsen.theoremB`。三个证明的传递公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。

## 如何核对结论

1. 对照[原稿第 1 节](../Kneser-Poulsen.tex)和 [MainTheorems.lean](KneserPoulsen/MainTheorems.lean)，检查量词、比较方向、开闭边界及测度。
2. 打开 [CheckStatements.lean](CheckStatements.lean)。`euclidean` 和 `spherical` 用存在量词、全称量词、范数和内积逐项写出六个不等式。`euclidean_product` 将欧氏球写为坐标差的平方和不超过半径平方，体积取实数轴上勒贝格测度的乘积，再转成实数。`area_product` 用开区间中的径向参数给出球面面积的乘积测度公式。这四项的陈述只用项目外部的定义。
3. 检查球面约定。`coordinates` 给出点积、距离与单位球面的坐标公式，`spherical_distance` 核对内积方向与球面距离方向。`invariant_area` 证明任意正交变换不变的有限球面测度是此面积测度的常数倍，`spherical_invariant` 因而对这些测度都给出开、闭球冠的四个比较。
4. 从 [Conclusion.lean](KneserPoulsen/Conclusion.lean) 回看 [DensityCriterion.lean](KneserPoulsen/DensityCriterion.lean)。`both_of_recovery` 是条件定理，`StrictSupport.density_recovery` 已对每个允许的几何和每个所需的正密度层证明其前提。最终声明中只含第 1 节的条件。
5. 运行 `sh verify.sh`。下文的[本地复查](#本地复查)列出了重放及独立检查的方法。

**验证范围**　主定理有完整的形式化证明。原稿每个中间公式和每条参考文献的适用性仍需分别判断。第 5–6 节中，[AnnularExpansion.lean](KneserPoulsen/AnnularExpansion.lean) 把光滑逼近与二次齐次延拓在球壳上的二阶展开联系起来。此处有统一二次下界和斜率界，几乎处处的展开有双侧余项，且同一个零测集适用于所有标架。原稿针对任意局部坐标中的半凸高度和加权 Hessian 子式给出更广的表述。第 11 节的形式化使用单位化的 $(1,\epsilon x)$ 和扇形锥体体积。详见[分节说明](DEPENDENCIES.md)。

## 可以单独复核的关键结论

[CheckManuscript.lean](CheckManuscript.lean) 直接用具体的支撑函数、内点、密度下界和高度来陈述结论。有关原稿命题的下面几项均不要求读者另行提供投影定理、密度恢复或变分恒等式。

| 原稿位置 | 关键声明及检查范围 |
| --- | --- |
| 命题 6.1 | `proposition_6_1` 和 `proposition_6_1_expansion` 分别用一致闭包和球壳二阶展开。对每个 $\epsilon\ge 0$，当下方高度的二阶约束有统一正裕量时，得到最大高度、单调路径和修正代价比较。障碍在终点可行时取到障碍。起点松弛量为零时，整个修正变分测度在非接触区为零 |
| 引理 6.2–6.3 | `compact_and_greatest` 核对改变松弛量时的闭性、带任意小损失的光滑逼近、有界类紧致性、取最大值封闭及最大高度的存在。`approximation_and_order` 核对同一密度下界的严格光滑逼近、第一变分收敛、正测度与严格反序 |
| 命题 8.1 | `proposition_8_1` 和 `proposition_8_1_expansion` 给出当 $B(s)<1$ 时处处严格低于 $s$ 的光滑严格容许高度 |
| 引理 8.3 | `norm_at_positive_density`、`lemma_8_3` 和 `boundary_comparison` 给出统一范数估计、紧致性、内部判据、边界极小值的取到及边界投影比较 |
| 引理 8.4 | `lemma_8_4` 在整个 $0<\epsilon<\min_{S^n}\mathcal M[z]$ 区间给出全测度等式，并排除包含时间方向的正定平面 |
| 命题 9.1 | `proposition_9_1` 的假设、积分、误差系数和 $\delta$ 的范围均写在定理类型中 |
| 引理 10.1 | `lemma_10_1` 从固定几何的估计出发，直接推出一个光滑非扩张映射下的开球冠并集比较 |

## 主定理中的几何约定

| 原稿 | Lean 中的取法 |
| --- | --- |
| 维数和指标 | 所有整数维数 `n ≥ 2`。主命题用 `Fintype` 和 `Nonempty`，展开陈述用 `Finite` 和 `Nonempty`，并在证明内对任意有限非空指标集重新编号 |
| 欧氏球 | `EuclideanSpace ℝ (Fin n)` 的 `Metric.closedBall`，每个半径独立且非负，允许零半径 |
| 球面 | `EuclideanSpace ℝ (Fin (n + 1))` 中的单位球面，球心允许重复 |
| 面积 | 欧氏体积的 `Measure.toSphere`，即单位球内扇形锥体体积乘以环境维数。没有用环境体积直接测量球面子集 |
| 球冠 | 内积严格大于或大于等于阈值。阈值取任意实数 |
| 比较 | 两种空间均为末端并集不增、末端交集不减。只比较初末位置 |
| 光滑性 | [SmoothOnSphere](KneserPoulsen/CapLimits.lean) 要求有一个代表映射，在球面每一点都满足环境空间中的 `ContDiffAt ℝ ∞`。这个充分条件在第 11 节中已构造出来 |

## 证明的关键步骤

第 2 节的四个编号引理、矩阵导数正定性和标量严格不等式已在原稿的维数范围内证明。第 3 节在第 10 节使用的严格支撑函数上，已证明[光滑第一变分与引理 3.1](KneserPoulsen/SupportVariation.lean)及[引理 3.2](KneserPoulsen/AmbientArea.lean)，包括微分同胚、局部面积等式和 $B(z_w)=1$。第 4 节的引理 4.1、线性控制等价式、奇异控制处的连续性、统一裕量与松弛符号均已在正交标架中证明。第 10 节的[二阶与度量比较](KneserPoulsen/LiftGeometry.lean)和[积分极限](KneserPoulsen/LiftCostLimit.lean)均已证明。第 6 节的障碍比较、第 7 节的单球冠与平移估计、第 8 节的临界测度等式与阈值、第 9 节的积分上界和第 10–11 节的归约使用下列构造。

- [第 6 节的投影比较](KneserPoulsen/ProjectionLaw.lean)已在具体几何模型上证明，包括零密度下界和每个正密度层。已经构造[最大高度及其路径](KneserPoulsen/GreatestRelaxed.lean)，证明[局部拼接](KneserPoulsen/InteriorPatch.lean)、[图密度的接触性质](KneserPoulsen/GraphContact.lean)及[路径上的变分公式](KneserPoulsen/PathVariation.lean)。
- [修正变分](KneserPoulsen/SignedVariation.lean)在整个松弛类上可写成两个有限正测度之差。[正则纤维的符号](KneserPoulsen/RegularSign.lean)和[球壳上的下支撑](KneserPoulsen/AnnularControl.lean)把体积密度非负转化成几乎处处的点态约束。[卷积估计](KneserPoulsen/AnnularSmoothing.lean)先保留任意小的正松弛量，再由[一致逼近与右连续性](KneserPoulsen/KernelLimit.lean)恢复无松弛约束。
- 第 5 节已证明[导数的带权弱收敛](KneserPoulsen/WeakParameter.lean)、[图密度的分块行列式公式](KneserPoulsen/GraphInverse.lean)和[球面上与标架无关的连续性](KneserPoulsen/GraphCore.lean)。奇异导数处的密度由多项式定义。[图积分表示及松弛比较](KneserPoulsen/GraphAction.lean)在松弛闭包上成立。
- [HeightTheory](KneserPoulsen/HeightTheory.lean) 和 [ThresholdData](KneserPoulsen/Threshold.lean) 中使用的高度类已取为[光滑容许类的一致闭包](KneserPoulsen/ClosedHeights.lean)，已验证有界集内的紧致性、正密度类的紧致性、严格逼近和[平移公式](KneserPoulsen/ExtendedCost.lean)。[单球冠估计](KneserPoulsen/SingleCap.lean)已证明。[第 8 节所用的二阶变分](KneserPoulsen/SignedHessian.lean)已在整个容许闭包上证明，包括带符号迹等式与时间行下界。[BoundaryConditions](KneserPoulsen/ModelReduction.lean) 所需的松弛和边界投影数据已由投影比较和密度恢复构造，见 [LevelRelaxation](KneserPoulsen/LevelRelaxation.lean)。临界测度等式和驻点条件已由 [Relaxations](KneserPoulsen/CriticalMass.lean) 与 [Variation](KneserPoulsen/CriticalVariation.lean) 中列出的条件推出。
- [ObserverInputs](KneserPoulsen/HeightTheory.lean) 中的[变分数据](KneserPoulsen/ObserverTrial.lean)已经构造，包括第一变分、拉普拉斯恒等式和两项带权估计。[试探高度](KneserPoulsen/RelaxedBoundary.lean)在小扰动下属于松弛类，选取下方高度时已混入一小部分 $z$ 来保证严格余量。各处投影都用 [ProjectionData](KneserPoulsen/ObstacleProjection.lean)，已由 [projection_law](KneserPoulsen/ProjectionLaw.lean) 提供这些数据。

## 已验证的推论

| Lean 声明 | 结论 |
| --- | --- |
| `matrixPolynomial_eq_eigenPolynomial`、`matrixPolynomial_det` | 由特征多项式的系数得到原稿的特征值公式，且在 $d=0$ 时等于行列式 |
| `lemma_2_1` | 当 $m\le n$ 时，$\mathcal P_m(xI,1)$ 的 $m$ 个根互不相同且均在 $(-1,1)$ 内。任意实对称矩阵及实数 $d$ 下，$\mathcal P_m(T+tI,d)$ 按重数有 $m$ 个实根 |
| `lemma_2_2` | $\Gamma_m$ 为闭凸锥，$\mathcal P_m^{1/m}$ 非负、一次齐次、凹且超可加。`mem_Γ_iff_no_positive_root` 和 `closure_interior_Γ` 验证分支与边界的取法 |
| `lemma_2_3_part_one`、`matrix_gradient_pos` | 删除变量、特征值偏导严格正、矩阵正定性及迹配对表示。覆盖重特征值与闭锥边界 |
| `lemma_2_3_part_two` | 沿 $I$ 的导数具有只依赖于 $n$ 的统一正下界，右端为原稿式 (low) 中的加权对称式乘以该常数 |
| `reduce_scalar_strict`、`lemma_2_4_part_one` | 降低正标量时的严格不等式、允许方向上的导数下界与内部归属 |
| `lemma_2_4_part_two`、`lemma_2_4_part_three` | 统一回退量以及对任意有界矩阵和标量扰动的估计，采用欧氏算子范数 |
| `SeriesIntegral.series` | 式 (series) 的复行列式积分，允许行列式为零。使用正交标架中第二基本形式的合同分解 |
| `Stokes.closed_pull`、`Stokes.circulation` | 加权最高次形式的拉回闭合。由参数映射的正则性、仿射性、分母下界、角坐标边界相消及两条局部积分公式推出零环流 |
| `SmoothShifts.AngularChart.MovingFrame.variation` | 从单个光滑高度和法向量的几何导数及角坐标条件，构造复参数映射并推出式 (sphDB) |
| `Stokes.sphereChart`、`Stokes.RoundChart.movingFrame` | 构造所有正维数的球坐标积分，包括退化面、周期面及积分方向。由支撑数据构造复标架和导数 |
| `StrictSupport.smoothCost_deriv`、`StrictSupport.firstVariation`、`lemma_3_1_support` | 直接由严格支撑、内点间隙及维数条件推得式 (sphDB)、对线段的第一变分和任意两个光滑方向的线性化积分对称 |
| `Ray.jet_integral`、`Ray.smooth_jet_integral`、`Ray.uniform_decay` | 射线积分的紧区间表示、参数光滑性及紧集上一致的 $(1+t)^{-n-1}$ 衰减 |
| `SmoothShifts.cost_integrable`、`SmoothShifts.smoothCost_of_areaChange` | 光滑代价的绝对可积性与积分换序。在给定局部公式和面积变换的条件下推出总量 |
| `Ray.ambient_integral`、`massConstant_normalization`、`Ray.normalmass` | 直接计算环境高度的标量积分与球面积常数，给出原稿法向公式的标量部分 |
| `StrictSupport.metric_formula`、`II_formula`、`W_ambient`、`Frame.second_det` | 从齐次延拓的实际微分计算 $g,\mathrm{II}$、环境高度的 $W$ 和第二基本形式行列式 |
| `StrictSupport.model`、`model_linear`、`model_cost_integrable` | 构造具体光滑高度、矩阵密度及有界的一阶和二阶数据，证明光滑代价收敛并可交换积分 |
| `lemma_3_2`、`RegularSupport.ambient_cost` | 在具有严格支撑间隙的内点和光滑严格支撑函数下，$\Omega_w$ 为微分同胚。局部积分给出任意可测区域在像球面上的面积占比。对第 10 节的缩小支撑函数，存在共同的内点使所有充分大的 $k$ 和所有 $w$ 满足 $B(z_w)=1$ |
| `lemma_4_1` | 可容许条件的闭凸性、两种严格性、对 Hessian 的导数正定与行列式上界 |
| `eq_control`、`convex_φ`、`continuousOn_φ` | 线性控制等价式，控制函数对一阶数据凸，对几何系数、密度下界、一阶数据及控制联合连续，包括奇异控制 |
| `strictJets_iff_margin`、`uniform_control_margin`、`tight_density` | 严格可容许等价于正裕量，紧集上可统一取值，单个控制取等号时密度等于下界 |
| `uniform_relaxsign` | 控制取等号时，撤去小松弛后密度不超过下界，正松弛时严格小于下界 |
| `strict_ambient_shift`、`SmoothShifts.toShiftDensity` | 在几何恒等式、光滑质量积分和质量连续性等前提下，从第 4 节的单点不等式构造第 7.2 节的平移比较输入 |
| `maximumTest_of_closure` | 由光滑极大处 Hessian 非正、可容许性和几何行列式条件推出闭包上的常数测试 |
| `SmoothShifts.toShiftMass` | 由光滑第一变分、几何输入和连续延拓构造平移估计所需的代价单调性、导数和尾积分 |
| `theoremB_iff_openUnion` | Theorem B 等价于所有维数下任意阈值的开球冠并集比较 |
| `smoothApproximation` | 任意有限球面收缩可在所给点上由光滑非扩张自映射任意精确地逼近 |
| `theoremB_iff_smoothUnion` | Theorem B 等价于 Lemma 10.1 所需的光滑映射比较 |
| `theoremA_of_theoremB` | Theorem B 蕴含 Theorem A |
| `both_of_smoothUnion` | 同一个光滑比较假设可推出两条主定理 |
| `smooth_capSupport` | 构造光滑支撑函数，保持凸性、1-Lipschitz 界、平台性质及一致误差界 |
| `theoremB_iff_supportComparison` | Theorem B 与固定光滑支撑函数的并集比较等价 |
| `Lift.area_of_softEstimate` | 在固定半径上消去误差，然后由球冠比例积分推出覆盖面积上界 |
| `StrictSupport.W_compose`、`Lift.φ_bounds` | 由齐次延拓求复合高度的二阶形式，证明两项归一化导数的一致界 |
| `RegularSupport.modified_gradient`、`modified_second`、`modified_raised_form` | 在整个 $Z\ge L$ 区域证明平坦性、第二基本形式及 $W_a/a$ 的一致极限，允许该区域最终为空 |
| `RegularSupport.raised_gap`、`raised_strict`、`observer_geometry` | 对充分大的 $k$，在整个球面证明式 (Qa)、严格可容许性和取 $\delta=4/L^2$ 的度量比较 |
| `RegularSupport.plateau_cost`、`decay`、`localCost` | 局部雅可比、两条射线上的一致衰减估计和归一化面积密度的全部条件 |
| `RegularSupport.lift_cost` | 对固定的光滑支撑函数及共同内点，实际光滑代价沿指定序列收敛到 $|\{u_\eta<1\}|/|S^n|$ |
| `both_of_localComparison` | 由局部密度条件和所需的积分估计推出两条主定理 |
| `ProxChart.ae_differentiable`、`ProxChart.exists_lower_quadratic` | 图坐标中的二次增长保证极小点映射几乎处处可微，在内点处可用正扰动构造原高度的二次下支撑 |
| `GraphPoint.contact`、`GraphDensity.off_contact` | 从图多项式的符号和局部拼接等输入推出非接触区域上的测度为零 |
| `exists_greatest_below`、`RelaxedPath.lipschitz` | 容许类满足有界紧性、取最大值、联合凸性等条件时，最大高度存在且随松弛参数 Lipschitz 连续 |
| `GraphVariation.cost_le`、`BoundaryInput.project` | 导出第 6 节的代价比较和边界投影。对测度的极限使用固定接触集 |
| `AdmissibleHeights.continuous_value` | 从紧致性、严格降低等条件推出移动障碍下截断值的连续性 |
| `Hyperbolic.sphereMean_le` | 局部上支撑的迹界推出双曲球面平均不等式 |
| `HeightTheory.positive_below`、`HeightTheory.trial_conditions`、`Hyperbolic.Trial.contact` | 正密度下的严格下界保留到邻近试探障碍，局部极小值与第一变分推出接触条件 |
| `Hyperbolic.soft_comparison` | 从高度类和试探变分条件推出 Proposition 9.1 的估计 |
| `ShiftDensity.bound`、`ShiftMass.shallow` | 由光滑密度沿平移的比较、逼近与尾积分等条件得到统一平移量处的质量正下界 |
| `StrictSupport.first_bound`、`StrictSupport.closed_norm_bound`、`StrictSupport.bounded_compact` | 从齐次延拓的梯度最大值原理推出两侧高度界与梯度界，再用 Arzelà–Ascoli 定理验证有界类紧致性。原稿的测地线方法保留为另一条条件证明 |
| `StrictSupport.model_maximumTest`、`StrictSupport.level_compact`、`SmoothShifts.approximate_level` | 正密度类上验证极大点常数测试、统一范数界与紧致性。任意一致闭包中的高度可用密度有正下界的严格容许光滑高度逼近 |
| `jetDensity_domination`、`SmoothShifts.uniform_oneForm` | 有界光滑扰动后的变号密度及其差值由正向平移的密度控制，给出带连续权函数的一致积分估计 |
| `SmoothShifts.cost_lipschitz`、`SmoothShifts.quotient_limit`、`SmoothShifts.extend_continuous` | 由光滑第一变分导出代价的一致范数估计和差商的一致收敛。证明在闭包的每个光滑平移上连续延拓，取值与逼近序列和平移量无关 |
| `StrictSupport.model_shifts`、`StrictSupport.B_ambient` | 从具体支撑函数和内点构造第 7.2 节平移所需的全部 `ShiftMass` 数据，并验证延拓函数在环境高度上等于一 |
| `positivePlane_of_signedTrace` | 混合行下界和带符号迹下界保证存在正定平面 |
| `signedTrace_at_minimizer` | 由边界极小和驻点等条件排除该平面，推出迹的反向界 |
| `measure_le_of_smoothTests`、`density_of_minimum` | 用非负光滑测试函数比较整个有限测度，进而比较相对于固定体积的密度 |
| `strict_local_minimum`、`exists_lower_minimum` | 由严格负方向导数得到局部严格极小，再在较低障碍下得到可以向下扰动的极小点 |
| `Relaxations.critical_mass`、`ThresholdData.critical_of_variation` | 由松弛、投影、撤去松弛和变分条件推出整个残余测度为零及驻点条件 |
| `ThresholdData.threshold`、`HeightTheory.below` | 由正密度极小点的变分条件和文中其余输入得到阈值及零密度下的严格降低 |
| `SmoothShifts.variation_limit`、`SmoothShifts.corrected_line`、`SmoothShifts.corrected_deriv_smooth` | 第一变分允许连续检验函数一致变化，代价在共同平移类的线段上有积分公式，沿光滑方向有双侧导数 |
| `StrictSupport.strict_approximation`、`StrictSupport.residual`、`StrictSupport.strict_order` | 在同一密度下界内作严格光滑逼近。剩余测度有限、非负，修正代价严格反序。严格反序包括零密度下界 |
| `DensitySamples.slope_bound`、`SmoothShifts.mixed_limit` | 由有限个插值系数和一次正向平移控制双侧差商。混合变分允许缩放高度，也允许连续检验函数随高度一致收敛 |
| `SmoothShifts.parameter_hessian` | 对基准高度作缩放和有限维光滑扰动时，负的修正代价在原点二阶连续可微，且有明确的一阶和二阶公式 |
| `StrictSupport.signed_hessian`、`StrictSupport.causal_hessian` | 在一致闭包上验证引理 8.2 的带符号迹及混合下界，先取时间坐标，最后取缩放坐标 |
| `StrictSupport.variation_of_relaxation` | 由局部松弛类、剩余测度及其投影输入推出 `ThresholdData.Variation` 的全部结论 |
| `lemma_7_1`、`lemma_7_2` | 一致闭包上每点的单球冠下界、深度趋于负无穷时的极限下界，以及任意 $K$ 下的统一平移质量下界 |
| `StrictSupport.thresholdData`、`StrictSupport.compact_level` | 将上述下界、平移数据、最大值检验、积分和正密度序列用于第 8 节，证明每个正密度层紧致 |
| `StrictSupport.lemma_6_4`、`StrictSupport.positive_remainder` | 迹测度和质量测度均为有限正测度。带权估计在一致闭包上成立，第二个估计的差也由有限正测度表示 |
| `StrictSupport.ObserverGeometry.lemma_9_2`、`StrictSupport.ObserverGeometry.variations` | 验证拉普拉斯恒等式、度量下界和两条曲线的参数导数，构造 `Hyperbolic.ObserverVariations` |
| `SmoothShifts.stable_class`、`SmoothShifts.stable_family` | 统一控制密度下界、整体缩放和光滑扰动引起的松弛损失。所需界不依赖原高度的二阶导数上界 |
| `StrictSupport.relaxed_compact`、`StrictSupport.relaxed_maximum` | 有界松弛类紧致，两个成员的逐点最大值仍在原松弛类中 |
| `StrictSupport.greatest_relaxed`、`StrictSupport.obstacle_path` | 对连续障碍证明最大高度存在。严格屏障下得到随松弛量单调而且 Lipschitz 连续的路径 |
| `StrictSupport.relaxation_of_projection`、`both_of_projection` | 将原有三组条件归约到投影比较与测度恢复两个命题 |
| `StrictSupport.GraphFamily.action`、`StrictSupport.GraphFamily.action_le` | 修正变分的图积分等式与非负方向的上界 |
| `StrictSupport.GraphFamily.ae_contact`、`StrictSupport.projection_comparison` | 非接触区的图密度几乎处处为零，最大高度的修正代价不超过障碍的修正代价 |
| `StrictSupport.GraphFamily.regular_sign`、`StrictSupport.GraphFamily.annular_jets` | 由修正变分的体积密度非负，在球壳几乎处处得到满足无松弛约束的正则原像 |
| `StrictSupport.GraphFamily.annular_control` | 同时构造二次下支撑并验证每个正交标架中的约束 |
| `Radial.Proximal.second_order`、`Radial.lowerTests_of_expansion` | 近端映射的微分可逆时得到双侧二阶展开，再由展开得到卷积所需的二次下支撑 |
| `StrictSupport.expansion_iff_right`、`StrictSupport.expansion_iff_of_barrier` | 每个更大松弛量下的光滑一致逼近等价于球壳展开条件。若在某个更小松弛量下已有可行高度，则原松弛量下可以直接逼近 |
| `StrictSupport.closed_iff_expansion`、`StrictSupport.closed_iff_annular` | 在 $0\le\epsilon<\min_{S^n}\mathcal M[z]$ 下，无松弛的光滑容许类的一致闭包分别与球壳展开条件、二次下支撑条件等价 |
| `StrictSupport.annular_smoothing`、`StrictSupport.kernel_close` | 给定正松弛量，足够小的卷积半径对所有控制矩阵同时有效，归一化后的高度一致收敛 |
| `StrictSupport.annular_closed`、`StrictSupport.density_recovery` | 令松弛量趋零，在固定正密度下界下得到无松弛闭包中的高度，证明 `both_of_recovery` 的前提 |
| `both_of_recovery`、`kneser_poulsen` | 将密度恢复用于投影比较、边界变分和积分估计，得到两个主定理 |
| `both_of_obstacles` | 由障碍问题的三组具体输入归约两个主定理 |
| `both_of_model` | 用具体几何模型的 `BoundaryConditions` 与 `ObserverInputs` 归约两个主定理。上述归约继续简化这两组前提 |
| `both_of_fixedGeometry` | 从固定几何下的 `FixedGeometryInputs` 推出 Theorem A 和 Theorem B，已去掉原有的 `LocalCost` 前提 |

## 本地复查

本项目固定 Lean 4.37.1 和 mathlib v4.37.1 的提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。根目录为本文件所在的 `Lean` 文件夹，依赖版本在 `lake-manifest.json` 中。

```sh
cd /Users/heng/Desktop/30-H-Workspace/Proj_Kneser-Poulsen/Lean
sh verify.sh
```

默认命令构建证明库与两个核对文件，运行 [Audit.lean](Audit.lean)，打印最终命题和公理依赖。正常结束时可以看到下列输出。数字包含 Lean 自动生成的辅助定理。

```text
Audited 4406 distinct theorems (4410 entries) in 541 library files and two checks.
KneserPoulsen.kneser_poulsen : KneserPoulsen.TheoremA ∧ KneserPoulsen.TheoremB
'KneserPoulsen.kneser_poulsen' depends on axioms: [propext, Classical.choice, Quot.sound]
'KneserPoulsen.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
'KneserPoulsen.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 各项检查的含义

- [Audit.lean](Audit.lean)、[CheckStatements.lean](CheckStatements.lean) 和 [CheckManuscript.lean](CheckManuscript.lean) 分别用 `#guard_msgs` 核对 530、12 和 14 项声明的公理依赖。还会直接读取内核中的定理类型与证明项，遍历 541 个库文件和两个核对文件中所有定理的传递依赖。缺失证明、项目自设公理、依赖 `unsafe` 或 `partial` 实现、公理名单不符、遗漏源文件等均会使检查失败。
- 显式前提属于定理类型，单看公理名单无法判断是否遗漏了证明步骤。因此另行检查了开头列出的四个展开陈述，确保它们的类型中没有本项目定义的常量。证明库没有导入核对文件或审计程序。运行 `sh verify.sh --verbose` 可以查看具体类型。
- 以下选项可以组合。前四项从同一组 36 个证明出发，包括两个主定理、它们的合取、两个核对文件中的 26 项和二阶展开相关的 7 项，并带上它们用到的全部 Lean 和 mathlib 声明。检查器逐个运行以控制内存。

| 命令 | 用途 |
| --- | --- |
| `sh verify.sh --kernel` | 用 `leanexport` 导出证明，交给 `leanchecker` 从空环境开始重放 |
| `sh verify.sh --paranoid` | 用 `leanchecker-paranoid` 重放同一批导出证明 |
| `sh verify.sh --independent` | 用 Rust 实现的 Nanoda 独立核对。[配置](nanoda.json)只允许上面列出的三条公理，并要求两个主命题定义和 36 项证明都在导出中 |
| `sh verify.sh --lean4lean` | 把导出的 JSON Lines 数据交给 `lean4lean --import` 检查 |
| `sh verify.sh --all-theorems` | 用 `leanexport` 的导出接口选取项目内的每条定理，连同所有依赖交给 Nanoda。包括主定理没有调用的辅助定理 |
| `sh verify.sh --replay` | 从各文件自己的导入环境出发，按文件串行重放证明库和两个核对文件。这一项耗时较长 |

例如，下面的命令同时做默认检查、空环境重放和 Nanoda 检查。

```sh
sh verify.sh --kernel --independent
```

### 本次复查记录

从独立的空构建目录按依赖顺序编译本项目的源码，复用锁定版本的 mathlib 和 Lean。将 36 项证明及其依赖重新导出，与先前通过独立检查的结果逐字节一致。导出文件共 639,881,639 字节，SHA-256 为 `784136dc7783cf65279fac9ec8719915cb0ef605d4fd335b6fc78405117bac29`。该值对应此处的工具链、源码和导出顺序。

另在没有加载项目代码的环境里，仅导入 mathlib，按第 1 节写出两个命题。随后单独导入 [Conclusion.lean](KneserPoulsen/Conclusion.lean)，两个命题与项目的 `TheoremA`、`TheoremB` 分别以 `rfl` 通过定义相等检查。两条证明和合取的证明都能直接应用。这一步核对两份形式化陈述。自然语言与形式化陈述是否对应，仍可按本页开头的步骤逐项复核。

两种 Lean 内核重放均通过。Nanoda 检查了 76,179 条声明，零错误。Lean4Lean 报告检查了 73,760 条声明。两个工具的声明计数方式不同。上述数字包括所需的 Lean 和 mathlib 声明。

全库复查时，4,410 条定理记录对应 4,406 个不同的定理名。重复的四项是 Lean 自动生成的 `area.eq_1`、`jetLength.eq_1`、`jetPair.eq_1` 和 `Radial.scaleTwo.eq_1`，已核实各自的类型和证明项一致。以全部 4,406 条定理为起点，Nanoda 共检查了 77,142 条声明，零错误。

这里区分定理的逻辑依赖和编译器生成的运行代码。将所有常量一并导出时，Nanoda 拒绝了 `partial` 实现。追踪发现，`c`、`Polar.diagonal` 和 `Stokes.PolarBox.sphereBox` 各有一个编译器生成的 `_unsafe_rec` 实现。定理用到的是内核接受的递归定义。这三个运行实现都没有出现在任何定理的传递依赖中。审计从所有定理的类型和证明项出发，遇到任何 `partial` 依赖都会报错。

在新环境中，安装 elan 后可在本目录运行 `lake exe cache get` 和 `sh verify.sh`。导出检查使用 Bash 和对应的工具链程序。编辑时以本目录为项目根，无需将 `.lake` 缓存纳入版本管理。
