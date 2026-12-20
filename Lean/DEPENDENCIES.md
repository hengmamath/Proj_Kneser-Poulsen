# 从主定理回溯证明

依据[原稿](../Kneser-Poulsen.tex)的标签与实际论证整理。第 1 节的命题在 [MainTheorems](KneserPoulsen/MainTheorems.lean) 中定义，直接展开的六个不等式和测度核对见 [CheckStatements](CheckStatements.lean)。本页说明最终证明使用的数学结论和与原文不同的地方。部分文件单独陈述条件定理，是否需要额外条件应以 [Conclusion](KneserPoulsen/Conclusion.lean) 中最终声明的类型为准。

## 从结论回溯

1. [Conclusion](KneserPoulsen/Conclusion.lean) 中 `kneser_poulsen` 直接证明 `TheoremA ∧ TheoremB`。这里调用 [DensityCriterion](KneserPoulsen/DensityCriterion.lean) 的 `both_of_recovery`，由同一文件夹下 [AnnularControl](KneserPoulsen/AnnularControl.lean) 与 [KernelLimit](KneserPoulsen/KernelLimit.lean) 提供密度恢复，具体证明见下文的[密度恢复](#密度恢复)。
2. [ProjectionLaw](KneserPoulsen/ProjectionLaw.lean) 证明投影比较。[ProjectionReduction](KneserPoulsen/ProjectionReduction.lean) 结合密度恢复得到 [ObstacleReduction](KneserPoulsen/ObstacleReduction.lean) 的全部条件，分别用于边界极小值和观察点的试探高度。
3. [ModelReduction](KneserPoulsen/ModelReduction.lean)、[FixedGeometry](KneserPoulsen/FixedGeometry.lean) 与 [HeightTheory](KneserPoulsen/HeightTheory.lean) 将具体几何、严格降低和试探变分用于第 9 节的球面平均估计。[LiftCostLimit](KneserPoulsen/LiftCostLimit.lean) 与 [SupportComparison](KneserPoulsen/SupportComparison.lean) 连接第 10 节的代价极限和光滑收缩下的球冠并集比较。
4. 第 11 节从光滑收缩过渡到任意有限构型，包括退化阈值和两种开闭约定。[Euclidean](KneserPoulsen/Euclidean.lean) 再由球冠比较得到欧氏球比较。

## 最终证明的直接调用

下表沿合取的证明项列出各次归约。每一行最后一项在下一行继续展开，直至分为球面比较与欧氏比较。命名空间从略。

| 调用所在文件 | 声明 | 在证明中使用的两步 |
| --- | --- | --- |
| [Conclusion](KneserPoulsen/Conclusion.lean) | `kneser_poulsen` | `density_recovery`、`both_of_recovery` |
| [DensityCriterion](KneserPoulsen/DensityCriterion.lean) | `both_of_recovery` | `projection_of_recovery`、`both_of_projection` |
| [ProjectionReduction](KneserPoulsen/ProjectionReduction.lean) | `both_of_projection` | `obstacles_of_projections`、`both_of_obstacles` |
| [ObstacleReduction](KneserPoulsen/ObstacleReduction.lean) | `both_of_obstacles` | `model_of_obstacles`、`both_of_model` |
| [ModelReduction](KneserPoulsen/ModelReduction.lean) | `both_of_model` | `fixedGeometry_of_model`、`both_of_fixedGeometry` |
| [FixedGeometry](KneserPoulsen/FixedGeometry.lean) | `both_of_fixedGeometry` | `analyticInputs_of_fixedGeometry`、`both_of_analyticInputs` |
| [HeightTheory](KneserPoulsen/HeightTheory.lean) | `both_of_analyticInputs` | `variationalInputs_of_analyticInputs`、`both_of_variationalInputs` |
| [SoftComparison](KneserPoulsen/SoftComparison.lean) | `both_of_variationalInputs` | `localComparison_of_variationalInputs`、`both_of_localComparison` |
| [LocalCost](KneserPoulsen/LocalCost.lean) | `both_of_localComparison` | `liftComparison_of_localComparison`、`both_of_liftComparison` |
| [Observation](KneserPoulsen/Observation.lean) | `both_of_liftComparison` | `supportComparison_of_liftComparison`、`both_of_supportComparison` |
| [SupportComparison](KneserPoulsen/SupportComparison.lean) | `both_of_supportComparison` | `smoothUnion_of_supportComparison`、`both_of_smoothUnion` |
| [Euclidean](KneserPoulsen/Euclidean.lean) | `both_of_smoothUnion` | `theoremB_of_smoothUnion`、`theoremA_of_theoremB` |

`theoremB_of_smoothUnion` 的证明见 [FiniteContraction](KneserPoulsen/FiniteContraction.lean)。`theoremA_of_theoremB` 使用 [Euclidean](KneserPoulsen/Euclidean.lean) 中的小球冠极限。

从两个最终证明的类型和证明项共追溯到 530 个本项目模块。另有 11 个模块提供辅助结论，包括 `AnnularExpansion`、`GraphPoint`、`JetDerivative`、`MixedEquality`、`MixedMeasure`、`PositiveRemainder`、`ProxExpansion`、`SelfAdjoint`、`ShiftDirection`、`SphereMass` 和 `StrictApproximation`。审计覆盖这 541 个模块和两个核对文件。其中 `AnnularExpansion` 与 `ProxExpansion` 用来核对原稿中几乎处处的二阶展开，主定理本身只需二次下支撑。

## 已验证的第 11 节

1. [Gram](KneserPoulsen/Gram.lean) 由非负权重下的 Gram 比较和严格分离，得到单位球中的单点延拓。
2. [Rigidity](KneserPoulsen/Rigidity.lean) 在末端不包含于任一闭半球时，给每个初始中心的对跖点应用单点延拓。所得向量与相应末端中心之和必须为零。由此得 Gram 矩阵相等，再逐点用反射构造正交变换。原文通过凸包内部的正权关系证明。
3. [Extension](KneserPoulsen/Extension.lean) 在末端包含于闭半球时先沿半球方向提升到球面，再用紧致性和极大图延拓。原文用可数稠密集和完备化。
4. [Radial](KneserPoulsen/Radial.lean)、[Convolution](KneserPoulsen/Convolution.lean) 与 [FiniteContraction](KneserPoulsen/FiniteContraction.lean) 验证齐次延拓、卷积、平移及归一化，全程保持 Lipschitz 常数不超过 1。
5. [CapLimits](KneserPoulsen/CapLimits.lean) 与 [Caps](KneserPoulsen/Caps.lean) 通过阈值的单调逼近处理退化球冠、闭球冠和交集。直接控制集合包含关系，避免使用球冠边界零测度的结论。
6. [Chart](KneserPoulsen/Chart.lean) 与 [SmallCaps](KneserPoulsen/SmallCaps.lean) 用单位化的 $(1,\epsilon x)$ 代替原文的 $(\epsilon x,\sqrt{1-\epsilon^2|x|^2})$。缩放后的弦距从下方趋于欧氏距离，闭球边界上的点也能保留。先对末端作严格收缩，重合中心单独处理。
7. [Sectors](KneserPoulsen/Sectors.lean)、[SectorBounds](KneserPoulsen/SectorBounds.lean)、[ConeVolume](KneserPoulsen/ConeVolume.lean) 与 [SectorLimits](KneserPoulsen/SectorLimits.lean) 用极坐标扇形锥体、截面积和控制收敛推导体积极限。极限锥体的体积等于底面体积除以 $n+1$。这条路线没有验证原文坐标图的雅可比公式。
8. [Euclidean](KneserPoulsen/Euclidean.lean) 用欧氏球面零测度和控制收敛去掉严格收缩参数，得到 `theoremA_of_theoremB`。

## 第 10 节的已验证部分

1. [Support](KneserPoulsen/Support.lean) 验证截断单位球的紧性、凸性、支撑函数的取值、正齐次性、Lipschitz 界、覆盖集等式和内点的严格间隙。
2. [RadialKernel](KneserPoulsen/RadialKernel.lean)、[RadialAverage](KneserPoulsen/RadialAverage.lean) 与 [Sublinear](KneserPoulsen/Sublinear.lean) 用欧氏空间中的径向核光滑化。位移半径与自变量长度成正比。联合凸性和对半径的偶性保证凸性，除以范数的球面平均值再加入小的范数项，恢复长度界并给出严格凸性所需的余量。
3. [FlatConvolution](KneserPoulsen/FlatConvolution.lean) 和 [SmoothSupport](KneserPoulsen/SmoothSupport.lean) 给出球面上差值 $1-u_\eta$ 的光滑代表。在每个取零的点，代表函数的所有阶导数为零。严格凸性条件在这里表为从齐次延拓中减去 $\eta$ 倍范数后仍凸。未把这条条件直接当作已验证的球面 Hessian 公式。
4. [SupportComparison](KneserPoulsen/SupportComparison.lean) 先提高给定阈值，以中间阈值定义截断球，再平滑。原来未覆盖的点全部留在等于一的区域。由集合包含和测度从下连续性完成最后一个极限，也证明了逆向蕴含。
5. [CapFraction](KneserPoulsen/CapFraction.lean)、[Lift](KneserPoulsen/Lift.lean) 与 [Observation](KneserPoulsen/Observation.lean) 取 $L=k+2$、$\epsilon=L^{-4}$，并使用原文规定的光滑截断。固定球冠阈值的正余量和非正的积分下限上界，先选观察半径，再令 $k$ 趋于无穷。随后让下限上界趋于负无穷，最后去掉阈值余量。
6. [LiftDecay](KneserPoulsen/LiftDecay.lean)、[Plateau](KneserPoulsen/Plateau.lean) 和 [LocalCost](KneserPoulsen/LocalCost.lean) 验证移动区域的一致下界、提升后密度的衰减极限、旧密度雅可比表达式的极限及两密度之差的控制收敛。输入的密度以归一化球面测度为基准，[LiftCostLimit](KneserPoulsen/LiftCostLimit.lean) 已在具体高度上证明 `Lift.LocalCost` 中的全部条件。
7. [CompositionHessian](KneserPoulsen/CompositionHessian.lean) 由齐次延拓的导数证明复合高度的 $W$ 公式。[ProfileBounds](KneserPoulsen/ProfileBounds.lean) 在固定区间上控制光滑截断的两项导数，再缩放回原变量。[RaisedHeight](KneserPoulsen/RaisedHeight.lean) 和 [RoundCost](KneserPoulsen/RoundCost.lean) 证明未修改区域的二阶数据和代价相同。
8. [FlatDeficit](KneserPoulsen/FlatDeficit.lean)、[FlatGradient](KneserPoulsen/FlatGradient.lean)、[DeficitGeometry](KneserPoulsen/DeficitGeometry.lean) 对非负齐次函数 $\|x\|-u_\eta(x)$ 证明局部下降估计，代替原稿沿球面测地线的泰勒估计。[ModifiedRegion](KneserPoulsen/ModifiedRegion.lean) 在指标和球面点构成的乘积空间中处理变化区域。[FlatLimit](KneserPoulsen/FlatLimit.lean)、[RoundLimit](KneserPoulsen/RoundLimit.lean)、[ObserverLimit](KneserPoulsen/ObserverLimit.lean) 证明原稿需要的一致极限。
9. [RescaledFrame](KneserPoulsen/RescaledFrame.lean)、[SecondLimit](KneserPoulsen/SecondLimit.lean) 与 [RaisedLimit](KneserPoulsen/RaisedLimit.lean) 以标架的 Gram 矩阵计算 $\mathrm{II}$ 和 $W_a/a$ 的极限。[LiftConstraint](KneserPoulsen/LiftConstraint.lean) 和 [LiftAdmissible](KneserPoulsen/LiftAdmissible.lean) 由第 2 节的正定性推出原稿的二阶约束与严格可容许性。
10. [TangentContraction](KneserPoulsen/TangentContraction.lean)、[CenterDerivative](KneserPoulsen/CenterDerivative.lean) 和 [SphericalMetric](KneserPoulsen/SphericalMetric.lean) 证明式 (formdiff)。[MetricError](KneserPoulsen/MetricError.lean)、[ComparisonMetric](KneserPoulsen/ComparisonMetric.lean) 与 [LiftGeometry](KneserPoulsen/LiftGeometry.lean) 对每一个球面切向量验证度量误差界。
11. [PlateauPolar](KneserPoulsen/PlateauPolar.lean) 和 [PlateauCost](KneserPoulsen/PlateauCost.lean) 用引理 3.2 求 $u_\eta=1$ 处的雅可比。[ScaledRay](KneserPoulsen/ScaledRay.lean) 与 [ScaledIntegral](KneserPoulsen/ScaledIntegral.lean) 将归一化的射线数据写为两个端点的凸组合。[CostDecay](KneserPoulsen/CostDecay.lean) 和 [LiftCostLimit](KneserPoulsen/LiftCostLimit.lean) 给出式 (decay) 与 (cost)。[FixedGeometry](KneserPoulsen/FixedGeometry.lean) 将 §§10–11 的输入限制到固定几何下的 §§5–9。

## 第 9 节的已验证部分

1. [HeightValue](KneserPoulsen/HeightValue.lean) 与 [ObstacleValue](KneserPoulsen/ObstacleValue.lean) 将常数 1 加入可行代价集合，再取下确界。即使没有可行者，这一定义也给出原稿的截断值。由紧致性、可行类的凸性、严格降低和代价连续性推出取值与连续性。
2. [TrialHeight](KneserPoulsen/TrialHeight.lean) 从局部投影给出原稿中的两种试探变分。第二变分的符号由 [SecondDerivative](KneserPoulsen/SecondDerivative.lean) 中的极小值引理推出。
3. [Weights](KneserPoulsen/Weights.lean) 与 [LaplaceBound](KneserPoulsen/LaplaceBound.lean) 在原稿规定的误差范围内合并两个不同的权重。间隙方向的一阶导数由局部极小值得到零，非负间隙的积分为零推出接触条件，进而消去残余积分。这里不要求两个测度对球面面积绝对连续。完整输入见 `Hyperbolic.Trial`。
4. [Rotations](KneserPoulsen/Rotations.lean) 和 [FiniteMean](KneserPoulsen/FiniteMean.lean) 验证球面面积的正交不变性，再用有限覆盖和一致连续性得到平均原理所需的有限平均结论。避开了旋转群上的积分和分割。
5. [Hyperbolic](KneserPoulsen/Hyperbolic.lean)、[UpperTrace](KneserPoulsen/UpperTrace.lean) 与 [HyperbolicMean](KneserPoulsen/HyperbolicMean.lean) 将双曲空间用空间坐标参数化，逐条测地线计算二阶导数。对有限平均减去时间坐标的正倍数，在闭球内取极小值，推出球面平均不等式。
6. [SoftComparison](KneserPoulsen/SoftComparison.lean) 给出带有明确局部假设的 Proposition 9.1，并核对其用于第 10 节时的端点、常数和量词顺序。

7. [HeightTheory](KneserPoulsen/HeightTheory.lean) 由严格降低和正密度逼近给出保持统一间隙的下方高度，用一致拓扑下的连续性将间隙保留到试探函数。此处只需要取到极小代价的一个高度，通过间隙变分另行推出接触条件，因而没有额外假设它是最大高度。

8. [ObserverCurves](KneserPoulsen/ObserverCurves.lean) 把两条试探曲线放到同一个参数族中。[BoostedTrace](KneserPoulsen/BoostedTrace.lean) 和 [ObserverTrace](KneserPoulsen/ObserverTrace.lean) 在 Lorentz 变换后的正交标架中求和并抵消一阶项。[ObserverKernel](KneserPoulsen/ObserverKernel.lean) 用中心化平方的差表示核，[ObserverDifferential](KneserPoulsen/ObserverDifferential.lean) 核对对角线上的一阶数据和二阶型。
9. [ObserverMetric](KneserPoulsen/ObserverMetric.lean) 和 [MetricLimit](KneserPoulsen/MetricLimit.lean) 用矩阵多项式导数的单调性证明度量项的下界，再传到非光滑极限。[ObserverLaplace](KneserPoulsen/ObserverLaplace.lean) 给出两种方向导数和拉普拉斯恒等式。[ObserverTrial](KneserPoulsen/ObserverTrial.lean) 代入引理 6.4 的同一对测度，构造全部变分数据。[TrialDisplacement](KneserPoulsen/TrialDisplacement.lean) 把附近一般试探高度写成有限维仿射扰动，投影比较由 [RelaxedBoundary](KneserPoulsen/RelaxedBoundary.lean) 和 [ProjectionLaw](KneserPoulsen/ProjectionLaw.lean) 给出。

## 第 8 节的已验证部分

1. [Boundary](KneserPoulsen/Boundary.lean) 在固定高度类紧致的前提下验证障碍集合闭、内点的严格可行刻画、边界高度类非空及极小值存在。[EdgeProjection](KneserPoulsen/EdgeProjection.lean) 用闭集投影保留同时成立的高度界和代价界。
2. [SignedTrace](KneserPoulsen/SignedTrace.lean) 验证严格的有限维迹不等式，不需要时间对角项的上界。[PositiveArc](KneserPoulsen/PositiveArc.lean) 和 [NoPositivePlane](KneserPoulsen/NoPositivePlane.lean) 取一条不经过原点的多项式弧。用紧致性和两次中值定理取得一致严格不等式，再用连通性穿越障碍边界。
3. [StrictMinimum](KneserPoulsen/StrictMinimum.lean) 用较大松弛下方向导数的连续性选定一条短线段。[LowerMinimum](KneserPoulsen/LowerMinimum.lean) 用紧集上严格极小值的隔离性质直接选取一个足够低且足够近的障碍。下障碍只在构造和控制距离时使用，向下扰动时没有这个约束。
4. [SmoothTests](KneserPoulsen/SmoothTests.lean) 用环境空间中光滑函数的幂逼近任意相对开集的示性函数。[FirstVariation](KneserPoulsen/FirstVariation.lean) 先从向下扰动的导数得到两个有限正测度的顺序，再比较其 Radon–Nikodym 导数。由此，[CriticalMass](KneserPoulsen/CriticalMass.lean) 与 [CriticalVariation](KneserPoulsen/CriticalVariation.lean) 在所列变分、松弛和投影条件下得到整个残余测度为零，进而推出驻点、质量和迹公式中的代入。
5. [DensityCorrection](KneserPoulsen/DensityCorrection.lean) 与 [Threshold](KneserPoulsen/Threshold.lean) 由单球冠估计得到统一深度界，从高度范数界推出修正项一致趋零，最后由临界点的变分公式推出边界代价的渐近下界。临界点公式的输入见 `ThresholdData.Critical`。
6. [SmallShift](KneserPoulsen/SmallShift.lean) 和 [HeightTheory](KneserPoulsen/HeightTheory.lean) 先选一小段固定的平移区间，再选足够小的密度下界。使用联合极限控制整段上的代价，不必选择首次进入的参数。结论是存在严格低于原高度的零密度可行高度。[HeightApproximation](KneserPoulsen/HeightApproximation.lean) 的逼近结果进一步给出正密度下方高度。

7. [GeodesicBound](KneserPoulsen/GeodesicBound.lean) 沿长度为 $\pi$ 的曲线对 $\sin(t)s'(t)-\cos(t)s(t)$ 求导，得到两端值之和非负。一致逼近把负部估计传给极限。[HeightBounds](KneserPoulsen/HeightBounds.lean) 从常数测试给出的标量不等式推出 $\epsilon^{-1/(n+1)}$ 范数界，将有界集上的紧性转成所需的紧性。[MaximumJet](KneserPoulsen/MaximumJet.lean) 已从极大点的半负定 Hessian 和几何行列式恒等式推出常数测试，并传给一致极限。[ConstantTest](KneserPoulsen/ConstantTest.lean) 和 [ClosedHeights](KneserPoulsen/ClosedHeights.lean) 验证了具体的几何输入。第 8 节和第 9 节现在只使用上界控制范数的推论。下文给出另一条不需要测地线的证明。

8. [ParameterAxes](KneserPoulsen/ParameterAxes.lean) 和 [ParameterBall](KneserPoulsen/ParameterBall.lean) 采用原文的时间、空间、缩放顺序，把时间行中的欧氏单位球与因果方向对应。[SmoothTrace](KneserPoulsen/SmoothTrace.lean) 逐点计算平移核及缩放项，[SmoothCausal](KneserPoulsen/SmoothCausal.lean) 由锥上的一阶比较给出对同一几何中所有容许高度统一的常数。[ExtendedTrace](KneserPoulsen/ExtendedTrace.lean) 由混合变分极限把这两个结论传到闭包。[SignedHessian](KneserPoulsen/SignedHessian.lean) 用实际的 Hessian 证明迹等式和时间行下界。[HessianVariation](KneserPoulsen/HessianVariation.lean) 将引理 8.2 代入临界点证明，所需的局部松弛类和边界投影见 [LevelRelaxation](KneserPoulsen/LevelRelaxation.lean) 和 [RelaxedBoundary](KneserPoulsen/RelaxedBoundary.lean)。

## 第 5 节的参数变分

1. [DensitySamples](KneserPoulsen/DensitySamples.lean) 分别对 Hessian 扰动系数和标量变量插值。[BoundSamples](KneserPoulsen/BoundSamples.lean) 用一次正向平移后的密度归一化，得到有界的系数和一阶数据。[ProfileSlope](KneserPoulsen/ProfileSlope.lean) 与 [DensitySlope](KneserPoulsen/DensitySlope.lean) 在所得紧集上证明差商一致收敛。整个估计没有使用原高度的 Hessian 上界。
2. [MixedEstimate](KneserPoulsen/MixedEstimate.lean) 将上述误差积分，使用正向平移的统一质量界。[MixedRegularity](KneserPoulsen/MixedRegularity.lean) 与 [MixedDerivative](KneserPoulsen/MixedDerivative.lean) 得到混合变分对一致极限及连续检验函数的稳定性，并证明它等于第一变分的双侧导数。基准高度可属于任意固定的平移类。
3. [FiniteDirections](KneserPoulsen/FiniteDirections.lean) 用凸性将每个方向各自的平移量改为有限维邻域上的共同平移量。[FrechetLines](KneserPoulsen/FrechetLines.lean) 在有限维开集上把沿每个固定方向连续的方向导数合成 Fréchet 导数。[ParameterHessian](KneserPoulsen/ParameterHessian.lean) 由此证明修正代价在缩放与任意有限维光滑扰动下的二阶连续可微性。此处使用光滑容许类的平移及一致闭包。原文关于任意局部半凸高度及每一阶参数导数的更广陈述超出这里的结论。

## 第 5 节的第一变分及第 6.3 节

1. [DenseHeights](KneserPoulsen/DenseHeights.lean) 先做连续延拓，再在欧氏空间光滑逼近。[ContinuousTests](KneserPoulsen/ContinuousTests.lean) 利用第一变分的统一范数界，允许检验函数随高度一致收敛。[ShiftClasses](KneserPoulsen/ShiftClasses.lean)、[SegmentVariation](KneserPoulsen/SegmentVariation.lean) 和 [CorrectedLine](KneserPoulsen/CorrectedLine.lean) 给出同一平移类中线段上的变分公式。[TestDerivative](KneserPoulsen/TestDerivative.lean) 将光滑方向放到线段内部求双侧导数。
2. [BranchProduct](KneserPoulsen/BranchProduct.lean) 用每对特征值的乘积下界控制行列式。[StrictDensity](KneserPoulsen/StrictDensity.lean) 给出只涉及一阶数据的密度下界。[RigidMixture](KneserPoulsen/RigidMixture.lean) 证明若开线段上某点的密度达到下界，原来的两个高度在该处相同。[StrictOrder](KneserPoulsen/StrictOrder.lean) 由此推出修正代价的严格单调性，包含零密度下界。
3. [ResidualMeasure](KneserPoulsen/ResidualMeasure.lean) 把正的线性泛函表示为有限测度，保留可能存在的奇异部分。[HeightResidual](KneserPoulsen/HeightResidual.lean) 汇总具体几何模型上的严格逼近、剩余测度以及严格单调性。

## 第 6.4 节的两项带权估计

[NormalTrace](KneserPoulsen/NormalTrace.lean) 证明法向平移的密度导数恰为迹系数，将其分解为有限个固定方向上的混合变分。[TraceFunctional](KneserPoulsen/TraceFunctional.lean) 把积分延拓到连续检验函数并构造非负迹测度。[WeightedMeasures](KneserPoulsen/WeightedMeasures.lean) 证明原稿的两个估计，保留相同的常数。[PositiveRemainder](KneserPoulsen/PositiveRemainder.lean) 用 Riesz 表示定理将第二项不等式的差写成有限正测度。

## 第 7 节的单球冠和平移估计

[KernelIntegral](KneserPoulsen/KernelIntegral.lean) 与 [KernelHalfspace](KneserPoulsen/KernelHalfspace.lean) 由高斯积分给出归一化核及其半空间积分。[PolarShell](KneserPoulsen/PolarShell.lean) 与 [CostShell](KneserPoulsen/CostShell.lean) 将平移后的代价改写为球外积分。[PointJacobian](KneserPoulsen/PointJacobian.lean) 和 [PointIntegral](KneserPoulsen/PointIntegral.lean) 计算放大极限中的线性变换与积分。[ShellLimit](KneserPoulsen/ShellLimit.lean) 至 [ShellDensity](KneserPoulsen/ShellDensity.lean) 用一次齐次延拓求导，证明固定点附近被积函数的极限。[SingleCap](KneserPoulsen/SingleCap.lean) 在开半空间用 Fatou 引理，再用一致逼近得到 `lemma_7_1`。[SphereMass](KneserPoulsen/SphereMass.lean) 给出 `lemma_7_2` 的两项结论。

[ShiftDensity](KneserPoulsen/ShiftDensity.lean) 由加权分子的单调性、分母的增量界和沿平移的光滑逼近，比较当前质量与终点质量。[ShiftMass](KneserPoulsen/ShiftMass.lean) 从单球冠估计得到正下界，先在经过 $z$ 的射线上挑选足够小的尾积分，再用中值定理代替原稿的时间积分，得到同一正平移量处的统一质量下界。[RayTail](KneserPoulsen/RayTail.lean)、[RayClosure](KneserPoulsen/RayClosure.lean) 先作一次固定的反向平移，将零置于区间内部，再将射线的增量公式延拓并求导。[CostOrder](KneserPoulsen/CostOrder.lean)、[ClosureOrder](KneserPoulsen/ClosureOrder.lean) 和 [ShiftImplementation](KneserPoulsen/ShiftImplementation.lean) 把光滑情形的次序比较传给闭包，并将导数、尾积分与质量下界所需的输入汇合。[ModelThreshold](KneserPoulsen/ModelThreshold.lean) 将实际高度的积分、最大值检验、平移量和球冠估计接入阈值论证。[ModelReduction](KneserPoulsen/ModelReduction.lean) 由 `BoundaryConditions` 构造高度理论，[ObstacleReduction](KneserPoulsen/ObstacleReduction.lean) 的 `observer_of_obstacles` 提供 `ObserverInputs`。

## 从具体支撑函数到高度闭包

1. [ClosedHeights](KneserPoulsen/ClosedHeights.lean) 对每个 $\epsilon\ge0$ 取光滑容许类在一致范数中的闭包。[HeightLevels](KneserPoulsen/HeightLevels.lean) 证明凸性，取 $\epsilon_k=\min\mathcal M[z]/(k+2)$。[HeightApproximation](KneserPoulsen/HeightApproximation.lean) 用小的正向平移使光滑逼近严格容许，给出所有充分大的 $k$ 所需的逼近。尚未证明闭包等于原稿中所有几乎处处满足约束的局部半凸高度。
2. [HeightEnergy](KneserPoulsen/HeightEnergy.lean) 在 $s^2+|\nabla_g s|^2$ 的最大点固定提升向量的时间分量。配方后，齐次延拓加上该常数倍的支撑函数，其欧氏梯度范数也在同一点极大。[GradientContact](KneserPoulsen/GradientContact.lean) 利用切向 Hessian 正定和沿直线的二阶导数，证明此梯度是径向向量的非负倍数。[GradientBound](KneserPoulsen/GradientBound.lean) 给出 $s^2+|\nabla_g s|^2\le(\max s)^2$。
3. [UniformHeight](KneserPoulsen/UniformHeight.lean) 通过避开原点的球内的中值定理控制齐次延拓的变化，并传给一致极限。[HeightCompact](KneserPoulsen/HeightCompact.lean) 用 Arzelà–Ascoli 定理得到有界高度类的紧致性。极大点常数测试再给出每个正密度类的紧致性。
4. [MassBound](KneserPoulsen/MassBound.lean) 与 [CostBound](KneserPoulsen/CostBound.lean) 从沿 $z$ 的第一变分和分子单调性控制正向平移后的质量积分。[ConeDomination](KneserPoulsen/ConeDomination.lean)、[ConeDifference](KneserPoulsen/ConeDifference.lean) 和 [DensityDifference](KneserPoulsen/DensityDifference.lean) 用第 2 节的扰动估计和多项式插值，控制有界光滑扰动后可能变号的密度及其差值。估计与起始高度的二阶导数上界无关。
5. [CostLipschitz](KneserPoulsen/CostLipschitz.lean) 和 [VariationContinuity](KneserPoulsen/VariationContinuity.lean) 导出代价的局部 Lipschitz 界，以及沿任意固定光滑方向的差商一致收敛。[ShiftLimit](KneserPoulsen/ShiftLimit.lean) 和 [ShiftExtension](KneserPoulsen/ShiftExtension.lean) 证明所有平移下一致极限的相容性。只在可用某次固定平移进入容许闭包的高度上使用这些延拓。
6. [ExtendedCost](KneserPoulsen/ExtendedCost.lean) 具体实现了第 7.2 节的平移导数、单调性和尾积分。这条证明不要求先建立一般加权 Hessian 子式的弱连续性。图上的奇异贡献由 [GraphAction](KneserPoulsen/GraphAction.lean) 处理，所需的参数二阶导数见 [ParameterHessian](KneserPoulsen/ParameterHessian.lean)。

## 第 5–6 节的二阶展开和光滑逼近

[CheckManuscript](CheckManuscript.lean) 将这部分结论用于第 10 节的具体几何。条件见 [StrictSupport](KneserPoulsen/StrictSupport.lean) 和 [Separated](KneserPoulsen/NormalDirection.lean)。支撑函数在正缩放下一次齐次，在原点以外光滑且微分的范数小于一。减去某个正数倍的欧氏范数后，函数仍凸。选取的点在单位球内部，沿每个单位方向都严格位于对应支撑平面的内侧。

1. [SphereRestriction](KneserPoulsen/SphereRestriction.lean) 将高度的一次齐次延拓乘以欧氏范数，得到二次齐次函数。[AnnularExpansion](KneserPoulsen/AnnularExpansion.lean) 要求它有全局二次下支撑和相应的斜率界，在 $1<|x|<2$ 上几乎处处有二阶展开。余项有双侧估计。限制回球面后，松弛量 $t$ 的约束对所有正交标架同时成立，例外零测集与标架无关。
2. [ProxExpansion](KneserPoulsen/ProxExpansion.lean) 中的 `Proximal.near_preimage` 利用原像的有界性与正则点处的唯一性，证明附近点的所有原像都靠近所选的原像。`Proximal.second_order` 在近端映射的微分可逆处，用对偶函数的上下二次估计得到二阶展开。`lowerTests_of_expansion` 再由展开得到卷积所用的二次下支撑。
3. 对每个 $\epsilon\ge 0$，`expansion_iff_right` 证明上述条件等价于在**每个更大的松弛量**下可用光滑高度一致逼近。一个方向用[卷积](KneserPoulsen/KernelLimit.lean)。反向先对可数个趋于 $t$ 的松弛量取共同满测集，再用图密度的连续性和单调性。`admissible_of_all_shifts` 从足够大的位移出发，按统一步长回退有限次，保证最后仍在正确的容许分支。这一步也适用于 $\epsilon=0$。
4. 如果在某个严格小于 $t$ 的松弛量下已有可行高度，[RelaxedLimit](KneserPoulsen/RelaxedLimit.lean) 的 `relaxed_right_of_barrier` 通过凸组合消去逼近的损失。`expansion_iff_of_barrier` 因而在 $t$ 本身给出一致闭包刻画。在 $0\le\epsilon<\min_{S^n}\mathcal M[z]$ 时，$z$ 提供所需的裕量，`closed_iff_expansion` 给出无松弛情形。
5. 具体命题见 [CheckManuscript](CheckManuscript.lean)。`proposition_6_1_expansion` 允许任意连续障碍。下方高度 $k$ 可以接触障碍，正裕量用于二阶约束。起点松弛量为零时，整个修正变分测度在非接触区为零，包含奇异部分。`compact_and_greatest` 的最大高度结论只要求障碍下有可行高度。`proposition_8_1_expansion` 则直接从展开条件和 $B(s)<1$ 得到处处严格低于 $s$ 的光滑严格容许高度。

这些结论区分了两个范围。主定理使用的高度和变分已得到证明。原稿第 5 节关于任意局部坐标中的半凸函数、一般加权 Hessian 子式以及任意阶参数导数的表述更广，尚未全部逐条形式化。

## 第 6 节的松弛类与最大高度

1. [RelaxedHeights](KneserPoulsen/RelaxedHeights.lean) 在固定松弛量下取光滑类的一致闭包。[RelaxedTranslation](KneserPoulsen/RelaxedTranslation.lean) 给出共同的时间平移量。[RelaxedCompact](KneserPoulsen/RelaxedCompact.lean) 证明有界部分紧致并控制一阶导数。
2. [RelaxedMargin](KneserPoulsen/RelaxedMargin.lean) 证明 $z$ 具有严格余量。[RelaxedControl](KneserPoulsen/RelaxedControl.lean) 与 [RelaxedStability](KneserPoulsen/RelaxedStability.lean) 在所有控制上同时估计扰动。[RelaxedParameters](KneserPoulsen/RelaxedParameters.lean) 处理有限维试探方向和变化的密度下界。
3. [ScalarComposition](KneserPoulsen/ScalarComposition.lean) 把凸复合的二阶项分成切线与半正定余项。[SmoothMaximum](KneserPoulsen/SmoothMaximum.lean) 光滑逼近最大值。[RelaxedLimit](KneserPoulsen/RelaxedLimit.lean) 和 [RelaxedMaximum](KneserPoulsen/RelaxedMaximum.lean) 先保留任意小的松弛损失，再去掉损失，得到同一松弛类内取最大值的封闭性。
4. [GreatestRelaxed](KneserPoulsen/GreatestRelaxed.lean) 和 [RelaxedCost](KneserPoulsen/RelaxedCost.lean) 证明存在最大高度，验证单调性、Lipschitz 估计与线段积分公式。[RelaxedBoundary](KneserPoulsen/RelaxedBoundary.lean) 通过抬高障碍并将下方高度与 $z$ 混合，归约边界和试探高度的投影。
5. [RecoveryData](KneserPoulsen/RecoveryData.lean) 和 [LevelRelaxation](KneserPoulsen/LevelRelaxation.lean) 将正密度层的极小值论证所需假设归约到 `ProjectionLaw` 和 `RecoveryLaw`。没有假定一般局部半凸函数已经等价于光滑类的一致闭包。

## 第 5 节的图密度公式与弱连续性

1. [SignedVariation](KneserPoulsen/SignedVariation.lean) 将修正变分写成两个有限正测度之差，将恢复问题归约为体积密度的比较。
2. [WeakSmall](KneserPoulsen/WeakSmall.lean) 从小 Lipschitz 扰动给出的同胚及换元出发，[WeakInterpolation](KneserPoulsen/WeakInterpolation.lean) 和 [WeakBlock](KneserPoulsen/WeakBlock.lean) 用多项式插值处理含导数的分块行列式。[WeakParameter](KneserPoulsen/WeakParameter.lean) 允许系数连续变化，测试函数只需可积。
3. [SphereRestriction](KneserPoulsen/SphereRestriction.lean) 将高度的原一次齐次延拓再乘以欧氏范数。[SliceFormula](KneserPoulsen/SliceFormula.lean) 在任意正半径上证明限制回球面所得的几何二阶导数公式，包含径向修正项。
4. [GraphPolynomial](KneserPoulsen/GraphPolynomial.lean) 用分块行列式表示图密度。[GraphInverse](KneserPoulsen/GraphInverse.lean) 在可逆处验证与含逆矩阵的表达式相等。[GraphFrame](KneserPoulsen/GraphFrame.lean) 在奇异处也证明换标架不变。[GraphCore](KneserPoulsen/GraphCore.lean) 把连续性从标架空间降到球面，并验证导数变量的弱收敛性质。

5. [UniformTwo](KneserPoulsen/UniformTwo.lean) 和 [GraphFamily](KneserPoulsen/GraphFamily.lean) 在有界松弛类上给出共同的半凸下界与近端映射参数。[GraphCoordinates](KneserPoulsen/GraphCoordinates.lean) 验证近端点对高度的连续依赖及接触后的固定性质。用球壳的径向权重归一化可避开球面上多个局部坐标的重叠。
6. [WeakGraphLimit](KneserPoulsen/WeakGraphLimit.lean) 与 [GraphSign](KneserPoulsen/GraphSign.lean) 把弱连续性及松弛密度的符号推广到一致闭包。[GraphAction](KneserPoulsen/GraphAction.lean) 证明未松弛密度的推前就是修正变分，并验证其在非负方向上受松弛图积分控制。

## 第 5–6 节的已验证部分

1. [GreatestHeight](KneserPoulsen/GreatestHeight.lean) 在有界集内紧致、对最大值封闭且有下方高度的条件下，用紧集的有限交性质取到障碍下的最大高度。[RelaxedPath](KneserPoulsen/RelaxedPath.lean) 从高度与松弛参数的联合凸性和下障碍的正余量推出原稿的混合估计与时间 Lipschitz 界。
2. [ProxChart](KneserPoulsen/ProxChart.lean) 从近端极小化的二次增长估计推出极小点映射的 Lipschitz 界，由 Rademacher 定理得到几乎处处可微。[DualQuadratic](KneserPoulsen/DualQuadratic.lean) 证明对偶函数的导数、二次型非负与二次上界。[LowerQuadratic](KneserPoulsen/LowerQuadratic.lean) 在固定 $\sigma>0$ 后用 $DP(y)+\sigma I$ 的逆得到原高度的二次下支撑，允许 $DP(y)$ 奇异。
3. [LocalRaise](KneserPoulsen/LocalRaise.lean) 构造一个在小球内抬高并取最大值的连续竞争者，证明它仍低于障碍。修改后是否满足微分约束是 `AllowsPatch` 的输入。[GraphPoint](KneserPoulsen/GraphPoint.lean) 在固定的紧区间上同时保持正性，选取同一正分支，并由最大性推出接触。[OffContact](KneserPoulsen/OffContact.lean) 推出图测度在非接触区为零。二次齐次延拓的直接证明见本节第 7 点。
4. [ContactMap](KneserPoulsen/ContactMap.lean) 由两个极小值比较导出距离估计并验证原接触点在整段上保持固定。[WeakWeights](KneserPoulsen/WeakWeights.lean) 与 [GraphDensity](KneserPoulsen/GraphDensity.lean) 从对固定可积测试函数的弱连续性和一致本质界，推出随极小点移动的截断函数乘以图密度后，在每个固定可测集上的质量连续。
5. [ObstacleSegments](KneserPoulsen/ObstacleSegments.lean) 与 [GraphComparison](KneserPoulsen/GraphComparison.lean) 将非负的图测度集中于接触集的结论用于右增量，在所有中间高度上一致控制误差。连续代价加任意小的正线性项后不能在右端点之前取最大值，由此得到代价比较。这样省去了对代价关于松弛参数几乎处处求导的步骤。
6. [ObstacleProjection](KneserPoulsen/ObstacleProjection.lean) 先抬高边界障碍，再把 $z$ 混入下方高度。结合前述比较，最后取极限。所得投影已接入第 8 节的边界极小化和第 9 节的试探高度。
7. [SingularBranch](KneserPoulsen/SingularBranch.lean) 从正密度得到加入标量正扰动后的严格分支。[GraphTestHeight](KneserPoulsen/GraphTestHeight.lean) 将二次下支撑限制到球面。[LocalMaximum](KneserPoulsen/LocalMaximum.lean) 以光滑最大值拼接，[StrictInvariant](KneserPoulsen/StrictInvariant.lean) 和 [LocalStrict](KneserPoulsen/LocalStrict.lean) 消除标架选取的影响。[InteriorPatch](KneserPoulsen/InteriorPatch.lean) 据此证明局部抬高保持约束。[GraphContact](KneserPoulsen/GraphContact.lean) 得到图密度集中在接触集上，允许近端映射的导数奇异。
8. [GraphPath](KneserPoulsen/GraphPath.lean) 和 [PathVariation](KneserPoulsen/PathVariation.lean) 在同一个球壳上构造路径所需的测度及变分。[ProjectionLaw](KneserPoulsen/ProjectionLaw.lean) 将上述结果用于原模型，得到最大高度及其修正代价不等式。

## 密度恢复

这部分对应原文第 5 节和第 6 节中由变分测度恢复点态约束及平滑逼近的步骤。目标是证明 [DensityCriterion](KneserPoulsen/DensityCriterion.lean) 在每个所需的正密度层上成立。变分测度可以有奇异部分，不能直接把其推前后的密度符号当成图上每一点的符号。

1. [DensityDomain](KneserPoulsen/DensityDomain.lean) 从两个有限正测度相对于体积的 Radon–Nikodym 导数比较出发，在体积满测集上同时去掉两个奇异部分，获得该集合内的测度比较。[GraphBalance](KneserPoulsen/GraphBalance.lean) 将图积分等式写为两个非负测度的比较。[FiberMeasure](KneserPoulsen/FiberMeasure.lean) 利用紧集的像及内正则性证明，只要负值在同一纤维上不能被正值抵消，正则部分就几乎处处非负。
2. [ProxScaling](KneserPoulsen/ProxScaling.lean) 从二次齐次性推出近端映射的一次齐次性。在导数满射的点，对单调性不等式求导可得原像唯一。[RegularFiber](KneserPoulsen/RegularFiber.lean) 由此证明，同一球面方向上的其他原像只能沿正射线缩放，导数及图密度的符号保持不变。[RegularSign](KneserPoulsen/RegularSign.lean) 得到无松弛图密度在所需正则部分的非负性。
3. [RegularImage](KneserPoulsen/RegularImage.lean) 用光滑近似和有界原像的紧致性证明近端映射满射，再排除不可微点、异常零测集和行列式为零的点的像。[AnnularJets](KneserPoulsen/AnnularJets.lean) 因此在 $1<|x|<2$ 内几乎处处得到可逆的导数和正确分支。[LowerTests](KneserPoulsen/LowerTests.lean) 与 [AnnularControl](KneserPoulsen/AnnularControl.lean) 给出全局二次下界、局部二次下支撑的极限、径向恒等式及所有正交标架下的约束，无需对二阶数据作可测选择。
4. [LinearDifferences](KneserPoulsen/LinearDifferences.lean) 与 [DifferenceLimit](KneserPoulsen/DifferenceLimit.lean) 将常系数微分不等式写成一阶差分与中心二阶差分的估计。[DifferenceBound](KneserPoulsen/DifferenceBound.lean)、[DifferenceIntegral](KneserPoulsen/DifferenceIntegral.lean) 和 [DifferenceError](KneserPoulsen/DifferenceError.lean) 给出统一下界，交换差分和卷积，并使不等式负部的积分趋零。[DifferenceSmoothing](KneserPoulsen/DifferenceSmoothing.lean) 得到卷积后的线性不等式。[ConvexSmoothing](KneserPoulsen/ConvexSmoothing.lean) 用仿射下界推广到凸函数。
5. [TangentControl](KneserPoulsen/TangentControl.lean)、[SliceControl](KneserPoulsen/SliceControl.lean) 和 [ConvexThreshold](KneserPoulsen/ConvexThreshold.lean) 把每个半正定控制矩阵写成方向二次型之和，分离低阶项并证明阈值的凸性。[ProjectedControl](KneserPoulsen/ProjectedControl.lean) 将固定的环境方向投影到邻点的切平面，借助径向恒等式估计多出的项，故不需要 Hessian 的上界。
6. [NearbyFrame](KneserPoulsen/NearbyFrame.lean) 用反射在指定点附近选择标架。[ContinuousProjection](KneserPoulsen/ContinuousProjection.lean)、[ThresholdLimit](KneserPoulsen/ThresholdLimit.lean)、[NearbyControl](KneserPoulsen/NearbyControl.lean) 与 [UniformTransfer](KneserPoulsen/UniformTransfer.lean) 验证邻点比较。固定正松弛量后，利用紧致性对所有控制矩阵、标架和有界的一阶数据选择同一半径。
7. [AnnularSmoothing](KneserPoulsen/AnnularSmoothing.lean) 把几乎处处的约束传给卷积后的每个点。[KernelHeight](KneserPoulsen/KernelHeight.lean) 将卷积限制到固定半径的球面并归一化。[KernelLimit](KneserPoulsen/KernelLimit.lean) 取半径 $3/2$，用一致收敛得到每个正松弛量下的闭包归属，再利用 $z$ 的严格余量及右连续性得到无松弛闭包归属。[Conclusion](KneserPoulsen/Conclusion.lean) 的 `StrictSupport.density_recovery` 据此证明所需的密度恢复。

## 第 4 节的点态结论

1. [HeightJet](KneserPoulsen/HeightJet.lean) 在正交标架中把高度放在一阶数据的第零项，后面各项为梯度分量。[FirstJet](KneserPoulsen/FirstJet.lean) 验证长度公式与严格凸性。[AdmissiblePair](KneserPoulsen/AdmissiblePair.lean) 和 [Admissibility](KneserPoulsen/Admissibility.lean) 推出闭凸性及行列式上界。[JetDerivative](KneserPoulsen/JetDerivative.lean) 在任意可逆矩阵给出的合同变换下证明 `lemma_4_1`，原文取 $\mathrm{II}^{-1/2}$。
2. [Controls](KneserPoulsen/Controls.lean)、[PositiveFunctional](KneserPoulsen/PositiveFunctional.lean) 和 [ControlSeparation](KneserPoulsen/ControlSeparation.lean) 证明控制紧性与分离。结合 [HessianSlice](KneserPoulsen/HessianSlice.lean) 的可行性和下界，[ControlFunction](KneserPoulsen/ControlFunction.lean) 推出式 (control) 及凸性。
3. [EigenbasisComparison](KneserPoulsen/EigenbasisComparison.lean) 利用正交群紧性，统一比较附近半正定矩阵的权重。[FeasibleTransfer](KneserPoulsen/FeasibleTransfer.lean) 旋转并放缩整个可行矩阵，避免先对角化取平均。[ControlUpper](KneserPoulsen/ControlUpper.lean)、[ControlLower](KneserPoulsen/ControlLower.lean) 和 [UniformMargin](KneserPoulsen/UniformMargin.lean) 推出联合连续性和统一正裕量，不要求正定控制、最优点存在或 Hessian 有界。
4. [ControlMargin](KneserPoulsen/ControlMargin.lean) 和 [RelaxationSign](KneserPoulsen/RelaxationSign.lean) 推出取等号时的密度值、撤去松弛的严格符号以及紧集上一致的松弛范围。
5. [PositiveShift](KneserPoulsen/PositiveShift.lean) 证明正向平移和分子单调性。[SmoothShifts](KneserPoulsen/SmoothShifts.lean) 在光滑容许类的闭包上构造 `ShiftDensity`。它只对标量不变量要求位置连续，允许逐点选择标架。[ExtendedCost](KneserPoulsen/ExtendedCost.lean) 已为实际模型补齐这些输入。文中三维的说明例与积分收敛不属于 `lemma_4_1`。

## 第 3 节的已验证部分

1. [SmoothDensity](KneserPoulsen/SmoothDensity.lean) 和 [JetRay](KneserPoulsen/JetRay.lean) 对积分作代换 $t \mapsto t/(1-t)$，证明紧区间上的光滑表达式和积分的参数光滑性。要求射线方向的一阶数据非零。
2. [RayBound](KneserPoulsen/RayBound.lean) 在紧集上证明 $(1+t)^{-n-1}$ 衰减。[RayFubini](KneserPoulsen/RayFubini.lean) 和 [SmoothCost](KneserPoulsen/SmoothCost.lean) 证明光滑情形的代价收敛及球面积分与射线积分换序。光滑标架只需逐点选取，要求数据有界与标量密度连续。
3. [RayLegendre](KneserPoulsen/RayLegendre.lean)、[RayDensity](KneserPoulsen/RayDensity.lean)、[RayCompact](KneserPoulsen/RayCompact.lean)、[RayPrimitive](KneserPoulsen/RayPrimitive.lean) 和 [RayDifferentiation](KneserPoulsen/RayDifferentiation.lean) 证明 Rodrigues 递推、商的导数、初始原函数和参数积分求导。[RayEvaluation](KneserPoulsen/RayEvaluation.lean)、[RaySubstitution](KneserPoulsen/RaySubstitution.lean) 和 [AmbientIntegral](KneserPoulsen/AmbientIntegral.lean) 由递推得到任意维数的标量射线积分。
4. [SphereNormalization](KneserPoulsen/SphereNormalization.lean) 用 Gamma 倍乘公式核对常数和主命题的面积测度。[AmbientRay](KneserPoulsen/AmbientRay.lean) 和 [AreaTransfer](KneserPoulsen/AreaTransfer.lean) 由环境高度的逐点几何恒等式及换元测度条件导出法向面积公式与总量。法向映射及其换元定理见下文。
5. [RationalMoments](KneserPoulsen/RationalMoments.lean) 用分部积分求偶次矩。[DeterminantSeries](KneserPoulsen/DeterminantSeries.lean)、[ComplexPencil](KneserPoulsen/ComplexPencil.lean) 和 [SeriesIdentity](KneserPoulsen/SeriesIdentity.lean) 将特征多项式、复行列式、实数换元和正交标架下的密度联系起来，得到式 (series)。
6. [HolomorphicForm](KneserPoulsen/HolomorphicForm.lean) 和 [LorentzForm](KneserPoulsen/LorentzForm.lean) 证明复最高次形式限制到实参数后拉回的外微分为零。[BoxStokes](KneserPoulsen/BoxStokes.lean)、[BoxSlice](KneserPoulsen/BoxSlice.lean)、[HeightFaces](KneserPoulsen/HeightFaces.lean) 和 [SixFaces](KneserPoulsen/SixFaces.lean) 在参数盒上应用散度定理，按方向分解各个面。
7. [NormalLine](KneserPoulsen/NormalLine.lean) 和 [FaceBound](KneserPoulsen/FaceBound.lean) 由 $t$ 方向的仿射性和分母下界控制所有面。估计每一行至多一次增长，$n\ge 2$ 时得到 $C/(1+t^2)$。这个较弱的上界足以用于 [FaceLimit](KneserPoulsen/FaceLimit.lean)、[PanelLimit](KneserPoulsen/PanelLimit.lean) 和 [FourFaces](KneserPoulsen/FourFaces.lean) 的消边和积分换序。
8. [FrameDeterminant](KneserPoulsen/FrameDeterminant.lean) 和 [EdgeFrame](KneserPoulsen/EdgeFrame.lean) 由各行分量算出行列式并代入式 (series)。[AngularChart](KneserPoulsen/AngularChart.lean) 还原球面积分。[Circulation](KneserPoulsen/Circulation.lean)、[LinearHeights](KneserPoulsen/LinearHeights.lean)、[EdgeEstimate](KneserPoulsen/EdgeEstimate.lean) 和 [SmoothVariation](KneserPoulsen/SmoothVariation.lean) 在高度矩形上先让远端边趋于无穷，再对近端边用微积分基本定理，推得式 (sphDB)。
9. [MatchingFaces](KneserPoulsen/MatchingFaces.lean) 从角坐标的周期和极点条件推出边界相消。[RectangleMap](KneserPoulsen/RectangleMap.lean)、[RectangleDerivative](KneserPoulsen/RectangleDerivative.lean) 与 [OrthonormalFrame](KneserPoulsen/OrthonormalFrame.lean) 构造复映射及各方向导数。[FrameVariation](KneserPoulsen/FrameVariation.lean) 把球面输入缩减到 [MovingFrame](KneserPoulsen/MovingFrame.lean) 的单个高度和法向量导数以及坐标积分条件。
10. [JetLinearization](KneserPoulsen/JetLinearization.lean)、[UniformLinearization](KneserPoulsen/UniformLinearization.lean) 和 [MixedPairing](KneserPoulsen/MixedPairing.lean) 证明线性化的可测性、统一界和积分下求导。[MixedEquality](KneserPoulsen/MixedEquality.lean) 对零环流等式用两次微积分基本定理。[SelfAdjoint](KneserPoulsen/SelfAdjoint.lean) 得到引理 3.1 在上述标架数据下的自伴等式。
11. [StrictSupport](KneserPoulsen/StrictSupport.lean) 证明第 10 节的缩小构造满足严格条件，且对充分大的 $k$ 可共用内点 $p$。[SupportContact](KneserPoulsen/SupportContact.lean) 从 $u-η‖·‖$ 的凸性直接推出支撑不等式和接触点唯一性。[SupportCurvature](KneserPoulsen/SupportCurvature.lean) 证明接触点微分的对称性、法向零值和切向正下界。[ContactDeterminant](KneserPoulsen/ContactDeterminant.lean) 对切向算子 $A$ 在法向补上恒等映射，证明其行列式为正。
12. [RankUpdate](KneserPoulsen/RankUpdate.lean)、[HomogeneousMap](KneserPoulsen/HomogeneousMap.lean) 与 [RadialExtension](KneserPoulsen/RadialExtension.lean) 计算保半径齐次延拓的行列式。[WeightedSectors](KneserPoulsen/WeightedSectors.lean) 和 [SphericalJacobian](KneserPoulsen/SphericalJacobian.lean) 用带权锥体积推得对任意可测集的球面换元。[SphereInverse](KneserPoulsen/SphereInverse.lean) 由逆函数定理、紧性和连通性推出满射及双射时的逆映射光滑性。
13. [LorentzBoost](KneserPoulsen/LorentzBoost.lean)、[NormalDirection](KneserPoulsen/NormalDirection.lean) 和 [PolarJacobian](KneserPoulsen/PolarJacobian.lean) 证明极方向的单射性与雅可比公式。这里直接用内点射线与支撑面的交点唯一性。[LightCone](KneserPoulsen/LightCone.lean) 与 [IdealJacobian](KneserPoulsen/IdealJacobian.lean) 证明换观察点的逆变换及面积因子。[IdealDirection](KneserPoulsen/IdealDirection.lean) 证明式 (ideal)、复合后的行列式和 $\Omega_w$ 的微分同胚性质。
14. [SupportGeometry](KneserPoulsen/SupportGeometry.lean) 用 $r=\sqrt{\|\theta\|^2-u^2}$ 作一次齐次延拓。[PolarCoordinates](KneserPoulsen/PolarCoordinates.lean)、[GeometricJacobian](KneserPoulsen/GeometricJacobian.lean) 和 [InducedArea](KneserPoulsen/InducedArea.lean) 证明式 (Jac)、面积测度的换元和归一化。参数球面上用 $\sqrt R/r^{n+1}$ 乘以原有球面测度定义体积。
15. [NormalFrame](KneserPoulsen/NormalFrame.lean)、[HomogeneousHeight](KneserPoulsen/HomogeneousHeight.lean) 与 [TangentFrame](KneserPoulsen/TangentFrame.lean) 将高度写为 $rs$ 的一次齐次延拓，逐点选取首向量对应 $b$ 的正交标架。[PlaneDerivative](KneserPoulsen/PlaneDerivative.lean)、[InducedMetric](KneserPoulsen/InducedMetric.lean) 和 [SecondFundamental](KneserPoulsen/SecondFundamental.lean) 从实际微分得出式 (g)、浸入性与两种正定性。
16. [HeightDifferential](KneserPoulsen/HeightDifferential.lean) 构造高度提升并用它的切向导数定义 $W$。[AmbientHessian](KneserPoulsen/AmbientHessian.lean) 验证式 (ambient) 的二阶恒等式。[TangentBasis](KneserPoulsen/TangentBasis.lean)、[FrameDet](KneserPoulsen/FrameDet.lean)、[CurvatureDet](KneserPoulsen/CurvatureDet.lean) 证明 $g$ 正交归一基下 $\det_g\mathrm{II}=(r/\sqrt R)^{n+2}\det A$。[GeometricJet](KneserPoulsen/GeometricJet.lean) 用正平方根的逆归一化矩阵。
17. [LocalArea](KneserPoulsen/LocalArea.lean)、[JetLine](KneserPoulsen/JetLine.lean)、[HeightCoordinates](KneserPoulsen/HeightCoordinates.lean) 与 [LocalPrimitive](KneserPoulsen/LocalPrimitive.lean) 验证任意可测区域的局部面积等式。[FrameSpace](KneserPoulsen/FrameSpace.lean) 和 [FrameContinuity](KneserPoulsen/FrameContinuity.lean) 给出所有点及标架组成的紧空间上的连续性。[FrameChange](KneserPoulsen/FrameChange.lean)、[DensityInvariant](KneserPoulsen/DensityInvariant.lean) 与 [GeometryBounds](KneserPoulsen/GeometryBounds.lean) 证明标量密度不依赖标架，在球面上连续，射线数据一致有界。
18. [SmoothGeometry](KneserPoulsen/SmoothGeometry.lean) 构造具体光滑高度模型并调用换序定理。[AmbientArea](KneserPoulsen/AmbientArea.lean) 的引理 3.2 和缩小推论只要求第 10 节已给出的支撑条件。这里选用度量的显式体积因子，$W$ 由提升向量的切向微分给出。
19. [ComplexCoordinates](KneserPoulsen/ComplexCoordinates.lean)、[FrameDerivatives](KneserPoulsen/FrameDerivatives.lean) 与 [ConcreteFrame](KneserPoulsen/ConcreteFrame.lean) 将具体几何写成复标架并计算参数导数，包括度量的 Gram 行列式和方向符号。
20. [PolarIntegral](KneserPoulsen/PolarIntegral.lean) 用极锥上的换元公式得到球面积分。[CircleBox](KneserPoulsen/CircleBox.lean) 给出一维起点，[SphereCoordinates](KneserPoulsen/SphereCoordinates.lean) 递推构造所有正维数的角坐标，同时证明面在边界处的周期性或退化性。
21. [SupportVariation](KneserPoulsen/SupportVariation.lean) 将上述证明代回第 10 节使用的严格支撑几何，得到任意光滑高度与方向上的第一变分公式和引理 3.1。

## 已验证的第 2.1 节

1. [PolarForm](KneserPoulsen/PolarForm.lean) 与 [LegendreCoefficients](KneserPoulsen/LegendreCoefficients.lean) 将初等对称式写成多重集上的对称多仿射式，验证递推系数、单个变量的仿射性和沿对角线的导数公式。
2. [Rodrigues](KneserPoulsen/Rodrigues.lean) 与 [LegendreRoots](KneserPoulsen/LegendreRoots.lean) 直接证明一般 $m$ 的 Rodrigues 公式。对 $(x^2-1)^n$ 逐次求导，用 Rolle 定理逐个计算开区间内的相异根数。
3. [UpperPlane](KneserPoulsen/UpperPlane.lean)、[Polarization](KneserPoulsen/Polarization.lean) 和 [EigenvalueRoots](KneserPoulsen/EigenvalueRoots.lean) 由对数导数估计证明每次极化保持上半平面内非零，利用共轭对称性得到所有实根。论证不需要除以导数。
4. [MatrixRoots](KneserPoulsen/MatrixRoots.lean) 用 Vieta 公式与实对称矩阵的谱定理把特征值结论转回矩阵形式，给出 `lemma_2_1`。允许 $m=0$，$d$ 可以是任意实数。

## 已验证的第 2.2 节

1. [RealRoots](KneserPoulsen/RealRoots.lean) 与 [RootContinuity](KneserPoulsen/RootContinuity.lean) 从首一实根多项式在虚数单位处的值控制所有根，利用固定节点的插值与紧致性证明有序实根的连续性。重根按重数排列。
2. [NuijStep](KneserPoulsen/NuijStep.lean) 与 [Nuij](KneserPoulsen/Nuij.lean) 验证 $p+\delta p'$ 的实根性、旧根重数递减及新根的单纯性。前者复用极化，后者用实线性因子的乘积证明 Laguerre 不等式。
3. [RootCrossing](KneserPoulsen/RootCrossing.lean) 与 [RootExchange](KneserPoulsen/RootExchange.lean) 对 $P(x+s v+t e)$ 在 $t$ 方向做 Nuij 扰动。取 $s$ 的两个端点，使 $t$ 方向的全部根分别为正和负。每个有序根至少过零一次，单纯性保证过零的参数互异。插值保持 $s$ 方向次数与最高次系数，令扰动趋于零。这条路线无需原文对全体双曲方向作相对开闭性论证。
4. [HyperbolicPolynomial](KneserPoulsen/HyperbolicPolynomial.lean)、[RootCone](KneserPoulsen/RootCone.lean) 与 [ChangeDirection](KneserPoulsen/ChangeDirection.lean) 由此验证内点都可作为双曲方向，开锥与闭锥都不随这次方向改变而变化，且均凸。
5. [ConeConcavity](KneserPoulsen/ConeConcavity.lean) 对线性因子的两组互补比例应用算术平均与几何平均不等式，推出超可加性和凹性。[Forms](KneserPoulsen/Forms.lean) 与 [MatrixCone](KneserPoulsen/MatrixCone.lean) 利用主子式展开及 Lemma 2.1 验证矩阵多项式的全部前提。

## 已验证的第 2.3–2.4 节

1. [DiagonalCone](KneserPoulsen/DiagonalCone.lean)、[Deletion](KneserPoulsen/Deletion.lean) 与 [PositiveEigenvalues](KneserPoulsen/PositiveEigenvalues.lean) 从闭锥和加法导出单调性。比较一个特征值任意大的增量，证明删去该变量后的多项式在正平移下单调非负，再利用首一性排除零区间。删至两个变量给出乘积下界。
2. [CoordinateVariation](KneserPoulsen/CoordinateVariation.lean)、[BoundaryDeletion](KneserPoulsen/BoundaryDeletion.lean) 与 [StrictEllipticity](KneserPoulsen/StrictEllipticity.lean) 取某一坐标在闭锥中的最小值。假如偏导为零，两个平移多项式都可除以平移变量。在最小值处沿 $I$ 的导数只能为零。归纳和偏导差公式迫使全部特征值相同，与 Lemma 2.1 矛盾。
3. [DerivativeWeights](KneserPoulsen/DerivativeWeights.lean)、[LowerSum](KneserPoulsen/LowerSum.lean)、[CompactEllipticity](KneserPoulsen/CompactEllipticity.lean) 与 [UniformEllipticity](KneserPoulsen/UniformEllipticity.lean) 证明 (low)。对大小归纳，有大特征值时删去该变量后用归纳下界控制余项，其余情况用紧致性。无需在无穷远逐个选取特征值子列。
4. [SingleEntry](KneserPoulsen/SingleEntry.lean)、[DiagonalGradient](KneserPoulsen/DiagonalGradient.lean) 与 [MatrixGradient](KneserPoulsen/MatrixGradient.lean) 在特征基底上逐个矩阵单位计算导数。非对角项用三角矩阵处理，再通过正交共轭得到正定的迹配对代表。
5. [LargestRoot](KneserPoulsen/LargestRoot.lean)、[ScalarSection](KneserPoulsen/ScalarSection.lean) 与 [StrictScalar](KneserPoulsen/StrictScalar.lean) 证明最大根的界、标量截面的对称性与严格单调性。[MatrixDifferential](KneserPoulsen/MatrixDifferential.lean) 和 [ShiftDirection](KneserPoulsen/ShiftDirection.lean) 给出方向微分与第一项结论。
6. [ShiftCoefficients](KneserPoulsen/ShiftCoefficients.lean)、[ShiftGrowth](KneserPoulsen/ShiftGrowth.lean) 与 [Rollback](KneserPoulsen/Rollback.lean) 先将矩阵移到 $T-U+\delta d I$，再沿 $I$ 退回。只需 $U\le\delta d I$。原文对一般矩阵扰动的中间估计 (pert) 无需使用。
7. [MatrixOrderBound](KneserPoulsen/MatrixOrderBound.lean) 和 [Perturbation](KneserPoulsen/Perturbation.lean) 用欧氏算子范数控制两侧的锥序。向前平移 $K I$ 后，负平移造成的绝对变化由正平移造成的变化控制。再用锥序归结为原点沿 $I$ 平移 $3K$ 的增长估计。

## 原稿各项结论与本证明的适用范围

| 原稿位置 | 证明与补充核对的范围 |
| --- | --- |
| §10，Lemma 10.1 | 提升几何、代价极限和极限顺序已验证。固定几何的高度类已构造，边界投影和极小值所需的密度恢复均已证明 |
| §9，Proposition 9.1 | Lemma 9.2，§6 的障碍比较和权重估计，Lemma 7.1，Proposition 8.1。截断值连续性和球面平均已经分别证明，局部上支撑所依赖的投影已经构造 |
| §9，Lemma 9.2 | 已在容许闭包上证明，见 `ObserverGeometry.lemma_9_2` 和 `ObserverGeometry.variations` |
| §8，Proposition 8.1 | `HeightTheory.below` 从正密度层的极小值下界推出零密度下的严格降低。`proposition_8_1` 和 `proposition_8_1_expansion` 分别从一致闭包和球壳展开条件得到光滑的严格降低 |
| §8，Lemmas 8.2–8.4 | 容许闭包上的带符号迹与混合下界、正密度紧致性、边界极小值及投影比较已验证。`lemma_8_4` 对每个 $0<\epsilon<\min_{S^n}\mathcal M[z]$ 给出整个测度的等式和正定平面的排除结论 |
| §7，Lemmas 7.1–7.2 | 已在光滑容许类的一致闭包上证明，详见 `lemma_7_1` 和 `lemma_7_2` |
| §6，Lemmas 6.3–6.4 | `approximation_and_order` 在同一密度下界内给出光滑严格逼近、代价与第一变分的收敛、正测度和严格反序。`lemma_6_4` 和 `positive_remainder` 给出两项带权估计及非负余项 |
| §6，Proposition 6.1、Lemma 6.2 | 在一致闭包与球壳展开两种表述下均证明了障碍比较。另核对了松弛量变化时的闭性、带任意小损失的光滑逼近、有界部分紧致、取最大值封闭和最大高度的存在 |
| §5，Lemmas 5.1–5.2 | 已证明主定理所用图密度的弱连续性、球壳上的二阶展开、约束恢复、平滑逼近和二阶参数变分。一般局部半凸高度、任意加权子式及任意阶参数导数的陈述没有逐条形式化 |
| §4 的几何应用 | 已将一般正交标架中的点态定理用于 §3 的具体几何量，构造标架变换、局部估计和全局高度类 |

## mathlib 检索记录

下列记录针对项目锁定的 mathlib 版本。各项实际调用的条件见相应 Lean 文件。

- `Mathlib.MeasureTheory.Constructions.HaarToSphere` 的 `Measure.toSphere_apply'`、`Measure.volumeIoiPow_apply_Iio` 已用于 §11。
- `Mathlib.Analysis.LocallyConvex.Separation` 的 `geometric_hahn_banach_compact_closed` 已用于 §11。
- `Mathlib.Analysis.Calculus.BumpFunction.Convolution` 和 `Mathlib.Analysis.Calculus.ContDiff.Convolution` 已用于欧氏空间卷积。§10 使用上文的欧氏径向光滑化。
- `Mathlib.Analysis.Calculus.Rademacher` 的 `LipschitzWith.ae_differentiableAt` 给出一阶几乎处处可微。本证明使用近端映射的一阶可微性、正则原像和二次下支撑。
- `Mathlib.MeasureTheory.Function.Jacobian` 有可测集上单射的换元工具，其中的单射及可微条件必须单独核对。
- `Mathlib.RingTheory.Polynomial.ShiftedLegendre` 处理平移后的 Legendre 多项式。本项目直接证明原稿取法的 Rodrigues 公式。
- 用原稿中的关键词检索，暂未定位到直接覆盖一般半凸函数 Alexandrov 二阶展开、带权 Hessian 子式测度弱连续性、Gårding 双曲锥或本文障碍比较的现成定理。这只反映当前检索范围。
