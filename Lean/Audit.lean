import KneserPoulsen
import CheckStatements
import CheckManuscript
import Lean

/-!
Inspect the geometric definitions and proof types, then check the exact axiom
dependencies of the final theorems and selected intermediate declarations.
See CheckStatements.lean for the expanded inequalities and measure normalizations.
-/

#print KneserPoulsen.Sphere
#print KneserPoulsen.area
#print KneserPoulsen.openCap
#print KneserPoulsen.closedCap
#print KneserPoulsen.TheoremA
#print KneserPoulsen.TheoremB
#check KneserPoulsen.kneser_poulsen
#check KneserPoulsen.theoremA
#check KneserPoulsen.theoremB

#check CheckStatements.euclidean
#check CheckStatements.spherical
#check CheckStatements.volume_normalization
#check CheckStatements.area_normalization
#check CheckStatements.finite_volumes
#check CheckStatements.positive_finite_area
#check CheckStatements.coordinates
#check CheckStatements.spherical_distance
#check CheckStatements.euclidean_product
#check CheckStatements.area_product
#check CheckStatements.invariant_area
#check CheckStatements.spherical_invariant
#check KneserPoulsen.StrictSupport.contact_measure
#check KneserPoulsen.StrictSupport.proposition_6_1
#check KneserPoulsen.StrictSupport.obstacle_inputs
#check KneserPoulsen.StrictSupport.norm_at_positive_density
#check KneserPoulsen.StrictSupport.lemma_8_3
#check KneserPoulsen.StrictSupport.boundary_comparison
#check KneserPoulsen.StrictSupport.lemma_8_4
#check KneserPoulsen.StrictSupport.proposition_8_1
#check KneserPoulsen.StrictSupport.proposition_9_1
#check KneserPoulsen.lemma_10_1

#print KneserPoulsen.StrictSupport.AnnularExpansion
#check KneserPoulsen.Radial.Proximal.second_order
#check KneserPoulsen.Radial.lowerTests_of_expansion
#check KneserPoulsen.StrictSupport.admissible_of_all_shifts
#check KneserPoulsen.StrictSupport.expansion_iff_right
#check KneserPoulsen.StrictSupport.expansion_iff_of_barrier
#check KneserPoulsen.StrictSupport.closed_iff_expansion
#check KneserPoulsen.StrictSupport.closed_iff_annular
#check KneserPoulsen.StrictSupport.proposition_6_1_expansion
#check KneserPoulsen.StrictSupport.compact_and_greatest
#check KneserPoulsen.StrictSupport.approximation_and_order
#check KneserPoulsen.StrictSupport.proposition_8_1_expansion

#print KneserPoulsen.matrixPolynomial
#check KneserPoulsen.lemma_2_1
#print KneserPoulsen.Γ
#print KneserPoulsen.Garding.cone
#check KneserPoulsen.lemma_2_2
#print KneserPoulsen.OnBranch
#check KneserPoulsen.lemma_2_3_part_one
#check KneserPoulsen.lemma_2_3_part_two
#check KneserPoulsen.lemma_2_4_part_one
#check KneserPoulsen.lemma_2_4_part_two
#check KneserPoulsen.lemma_2_4_part_three
#check KneserPoulsen.matrix_gradient_pos
#check KneserPoulsen.reduce_scalar_strict
#print KneserPoulsen.admissiblePairs
#print KneserPoulsen.jetDensity
#check KneserPoulsen.lemma_4_1
#check KneserPoulsen.maximumTest_of_closure
#print KneserPoulsen.Ray.scalarDensity
#check KneserPoulsen.Ray.ambient_integral
#print KneserPoulsen.massConstant
#check KneserPoulsen.massConstant_normalization
#check KneserPoulsen.Ray.normalmass
#check KneserPoulsen.Ray.jet_integral
#check KneserPoulsen.Ray.smooth_jet_integral
#check KneserPoulsen.Ray.uniform_decay
#check KneserPoulsen.SmoothShifts.cost_integrable
#check KneserPoulsen.SmoothShifts.smoothCost_of_areaChange
#check KneserPoulsen.SmoothShifts.toShiftMass
#check KneserPoulsen.StrictSupport.annular_closed
#check KneserPoulsen.StrictSupport.density_recovery
#check KneserPoulsen.StrictSupport.GraphFamily.annular_control
#check KneserPoulsen.StrictSupport.projection_comparison
#check KneserPoulsen.StrictSupport.DensityCriterion
#check KneserPoulsen.both_of_recovery
#check KneserPoulsen.StrictSupport.GraphFamily.contact
#check KneserPoulsen.StrictSupport.GraphFamily.ae_contact
#check KneserPoulsen.StrictSupport.GraphFamily.strict_perturbation
#check KneserPoulsen.StrictSupport.GraphFamily.regular_branch
#check KneserPoulsen.StrictSupport.local_maximum
#check KneserPoulsen.StrictSupport.GraphFamily.sign
#check KneserPoulsen.StrictSupport.GraphFamily.action
#check KneserPoulsen.StrictSupport.GraphFamily.action_le
#check KneserPoulsen.StrictSupport.uniform_two
#check KneserPoulsen.StrictSupport.GraphFamily.proximal
#check KneserPoulsen.StrictSupport.GraphFamily.fixed
#check KneserPoulsen.StrictSupport.Frame.graphValue_eq
#check KneserPoulsen.StrictSupport.graphCore_stable
#check KneserPoulsen.StrictSupport.graphCore_continuous
#check KneserPoulsen.GraphPolynomial.density_eq
#check KneserPoulsen.GraphPolynomial.stable_density
#check KneserPoulsen.WeakJacobian.stable_affine_matrix
#check KneserPoulsen.WeakJacobian.stable_block
#check KneserPoulsen.WeakJacobian.continuous_weak
#check KneserPoulsen.WeakJacobian.stable_small
#check KneserPoulsen.SmoothShifts.relaxed_signed
#check KneserPoulsen.SmoothShifts.recovery_of_density
#check KneserPoulsen.StrictSupport.relaxation_of_projection
#check KneserPoulsen.StrictSupport.obstacles_of_projection
#check KneserPoulsen.both_of_projection
#print KneserPoulsen.AllProjectionInputs
#print KneserPoulsen.StrictSupport.ProjectionInputs
#print KneserPoulsen.SmoothShifts.ProjectionLaw
#print KneserPoulsen.SmoothShifts.RecoveryLaw
#check KneserPoulsen.StrictSupport.relaxed_maximum
#check KneserPoulsen.StrictSupport.obstacle_path
#check KneserPoulsen.StrictSupport.relaxed_compact
#check KneserPoulsen.StrictSupport.mixed_margin
#check KneserPoulsen.SmoothShifts.stable_family
#check KneserPoulsen.SmoothShifts.stable_floor
#check KneserPoulsen.StrictSupport.ObserverGeometry.lemma_9_2
#check KneserPoulsen.StrictSupport.ObserverGeometry.variations
#check KneserPoulsen.both_of_obstacles
#check KneserPoulsen.StrictSupport.lemma_6_4
#check KneserPoulsen.StrictSupport.positive_remainder
#check KneserPoulsen.StrictSupport.signed_hessian
#check KneserPoulsen.StrictSupport.causal_hessian
#check KneserPoulsen.StrictSupport.variation_of_relaxation
#check KneserPoulsen.SmoothShifts.mixed_limit
#check KneserPoulsen.SmoothShifts.parameter_hessian
#check KneserPoulsen.StrictSupport.smooth_trace
#check KneserPoulsen.StrictSupport.smooth_weight
#check KneserPoulsen.StrictSupport.smooth_positive
#check KneserPoulsen.StrictSupport.smooth_causal
#check KneserPoulsen.StrictSupport.strict_order
#check KneserPoulsen.StrictSupport.residual
#check KneserPoulsen.SmoothShifts.corrected_line
#check KneserPoulsen.SmoothShifts.strict_order
#check KneserPoulsen.StrictSupport.compact_level
#check KneserPoulsen.StrictSupport.below
#check KneserPoulsen.both_of_model
#check KneserPoulsen.lemma_7_1
#check KneserPoulsen.lemma_7_2
#check KneserPoulsen.StrictSupport.model_shifts
#check KneserPoulsen.StrictSupport.B_ambient
#check KneserPoulsen.SmoothShifts.continuous_B
#check KneserPoulsen.SmoothShifts.continuous_mass
#check KneserPoulsen.SmoothShifts.uniform_oneForm
#check KneserPoulsen.StrictSupport.level_compact
#check KneserPoulsen.SmoothShifts.approximate_level
#check KneserPoulsen.StrictSupport.first_bound
#check KneserPoulsen.StrictSupport.bounded_compact
#check KneserPoulsen.StrictSupport.model_maximumTest
#check KneserPoulsen.RegularSupport.observer_geometry
#check KneserPoulsen.RegularSupport.raised_gap
#check KneserPoulsen.RegularSupport.localCost
#check KneserPoulsen.RegularSupport.lift_cost
#check KneserPoulsen.StrictSupport.W_compose
#check KneserPoulsen.RegularSupport.localCost_of_decay
#check KneserPoulsen.StrictSupport.smoothCost_deriv
#check KneserPoulsen.StrictSupport.firstVariation
#check KneserPoulsen.lemma_3_1_support
#check KneserPoulsen.StrictSupport.Frame.gram_det
#check KneserPoulsen.Stokes.RoundChart.movingFrame
#check KneserPoulsen.StrictSupport.model_cost_integrable
#check KneserPoulsen.lemma_3_2
#check KneserPoulsen.RegularSupport.ambient_cost
#check KneserPoulsen.StrictSupport.Frame.second_det
#check KneserPoulsen.StrictSupport.Frame.jet_ambient
#check KneserPoulsen.StrictSupport.primitive_area
#check KneserPoulsen.StrictSupport.metric_formula
#check KneserPoulsen.StrictSupport.II_formula
#check KneserPoulsen.StrictSupport.W_ambient
#check KneserPoulsen.StrictSupport.Ω_area_map
#check KneserPoulsen.StrictSupport.areaDensity_integral
#check KneserPoulsen.StrictSupport.Ω_det
#check KneserPoulsen.StrictSupport.Ω_diffeomorphism
#check KneserPoulsen.StrictSupport.curvature_lower
#check KneserPoulsen.StrictSupport.polarDirection_det
#check KneserPoulsen.Radial.Extension.area_map
#check KneserPoulsen.Radial.Extension.diffeomorphism
#check KneserPoulsen.SmoothShifts.oneForm_deriv
#check KneserPoulsen.lemma_3_1
#check KneserPoulsen.SmoothShifts.AngularChart.MovingFrame.variation
#check KneserPoulsen.Stokes.closed_pull
#check KneserPoulsen.Stokes.circulation
#check KneserPoulsen.Stokes.EdgeData.integral
#check KneserPoulsen.SmoothShifts.AngularChart.firstVariation
#check KneserPoulsen.SeriesIntegral.series
#check KneserPoulsen.SmoothShifts.smoothCost_deriv
#check KneserPoulsen.SmoothShifts.toShiftMass_of_closed
#print KneserPoulsen.controls
#print KneserPoulsen.φ
#check KneserPoulsen.eq_control
#check KneserPoulsen.continuousOn_φ
#check KneserPoulsen.uniform_control_margin
#check KneserPoulsen.uniform_relaxsign
#print KneserPoulsen.SmoothUnion
#check KneserPoulsen.both_of_smoothUnion
#print KneserPoulsen.LiftComparison
#print KneserPoulsen.Lift.SoftEstimate
#check KneserPoulsen.both_of_liftComparison
#print KneserPoulsen.LocalComparison
#print KneserPoulsen.Lift.LocalCost
#check KneserPoulsen.both_of_localComparison
#print KneserPoulsen.VariationalInputs
#print KneserPoulsen.AdmissibleHeights
#print KneserPoulsen.Hyperbolic.ObserverVariations
#print KneserPoulsen.Hyperbolic.TrialConditions
#print KneserPoulsen.Hyperbolic.Trial
#check KneserPoulsen.both_of_variationalInputs
#print KneserPoulsen.AnalyticInputs
#print KneserPoulsen.MaximumTest
#print KneserPoulsen.GeodesicBounds
#print KneserPoulsen.UpperBoundControlsNorm
#print KneserPoulsen.ShiftDensity
#print KneserPoulsen.ShiftMass
#print KneserPoulsen.ThresholdData
#print KneserPoulsen.RelaxedPath
#print KneserPoulsen.ContactMap
#print KneserPoulsen.GraphDensity
#print KneserPoulsen.ProxChart
#print KneserPoulsen.AllowsPatch
#print KneserPoulsen.GraphPoint
#print KneserPoulsen.GraphDensity.PointData
#print KneserPoulsen.GraphVariation
#print KneserPoulsen.ProjectionData
#print KneserPoulsen.BoundaryInput
#print KneserPoulsen.Relaxations
#print KneserPoulsen.ThresholdData.Variation
#print KneserPoulsen.ThresholdData.Critical
#print KneserPoulsen.HeightTheory
#print KneserPoulsen.HeightTheory.ObserverInputs
#check KneserPoulsen.both_of_analyticInputs
#print KneserPoulsen.StrictSupport.ObserverGeometry
#print KneserPoulsen.FixedGeometryInputs
#check KneserPoulsen.both_of_fixedGeometry

/-- info: 'KneserPoulsen.smoothApproximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.smoothApproximation

/-- info: 'KneserPoulsen.theoremB_iff_smoothUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.theoremB_iff_smoothUnion

/-- info: 'KneserPoulsen.theoremA_of_theoremB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.theoremA_of_theoremB

/-- info: 'KneserPoulsen.both_of_smoothUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_smoothUnion

/-- info: 'KneserPoulsen.smooth_capSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.smooth_capSupport

/-- info: 'KneserPoulsen.theoremB_iff_supportComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.theoremB_iff_supportComparison

/-- info: 'KneserPoulsen.Lift.area_of_softEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Lift.area_of_softEstimate

/-- info: 'KneserPoulsen.both_of_liftComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_liftComparison

/-- info: 'KneserPoulsen.Lift.LocalCost.tendsto_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Lift.LocalCost.tendsto_cost

/-- info: 'KneserPoulsen.both_of_localComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_localComparison

/-- info: 'KneserPoulsen.sphereMean_le_of_finite_averages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.sphereMean_le_of_finite_averages

/-- info: 'KneserPoulsen.SecondAtZero.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SecondAtZero.nonneg

/-- info: 'KneserPoulsen.Hyperbolic.sphereMean_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.sphereMean_le

/-- info: 'KneserPoulsen.Hyperbolic.joint_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.joint_absorption

/-- info: 'KneserPoulsen.AdmissibleHeights.continuous_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.AdmissibleHeights.continuous_value

/-- info: 'KneserPoulsen.Hyperbolic.soft_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.soft_comparison

/-- info: 'KneserPoulsen.both_of_variationalInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_variationalInputs

/-- info: 'KneserPoulsen.positivePlane_of_signedTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.positivePlane_of_signedTrace

/-- info: 'KneserPoulsen.no_positivePlane_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.no_positivePlane_of_boundary

/-- info: 'KneserPoulsen.signedTrace_at_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.signedTrace_at_minimizer

/-- info: 'KneserPoulsen.ThresholdData.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ThresholdData.threshold

/-- info: 'KneserPoulsen.HeightTheory.below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.HeightTheory.below

/-- info: 'KneserPoulsen.both_of_analyticInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_analyticInputs

/-- info: 'KneserPoulsen.measure_le_of_smoothTests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.measure_le_of_smoothTests

/-- info: 'KneserPoulsen.strict_local_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.strict_local_minimum

/-- info: 'KneserPoulsen.exists_lower_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.exists_lower_minimum

/-- info: 'KneserPoulsen.density_of_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.density_of_minimum

/-- info: 'KneserPoulsen.Relaxations.critical_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Relaxations.critical_mass

/-- info: 'KneserPoulsen.ThresholdData.critical_of_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ThresholdData.critical_of_variation

/-- info: 'KneserPoulsen.ShiftDensity.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ShiftDensity.bound

/-- info: 'KneserPoulsen.ShiftMass.shallow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ShiftMass.shallow

/-- info: 'KneserPoulsen.endpoint_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.endpoint_sum_nonneg

/-- info: 'KneserPoulsen.GeodesicBounds.compact_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GeodesicBounds.compact_below

/-- info: 'KneserPoulsen.ThresholdData.norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ThresholdData.norm_bound

/-- info: 'KneserPoulsen.ThresholdData.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ThresholdData.compact

/-- info: 'KneserPoulsen.exists_greatest_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.exists_greatest_below

/-- info: 'KneserPoulsen.RelaxedPath.lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RelaxedPath.lipschitz

/-- info: 'KneserPoulsen.MinimumMap.fixed_at_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.MinimumMap.fixed_at_contact

/-- info: 'KneserPoulsen.GraphVariation.uniform_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphVariation.uniform_increment

/-- info: 'KneserPoulsen.GraphVariation.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphVariation.cost_le

/-- info: 'KneserPoulsen.ProjectionData.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ProjectionData.project

/-- info: 'KneserPoulsen.BoundaryInput.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.BoundaryInput.project

/-- info: 'KneserPoulsen.continuousOn_weighted_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.continuousOn_weighted_integral

/-- info: 'KneserPoulsen.GraphDensity.setwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphDensity.setwise

/-- info: 'KneserPoulsen.dual_quadratic_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.dual_quadratic_upper

/-- info: 'KneserPoulsen.ProxChart.ae_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ProxChart.ae_differentiable

/-- info: 'KneserPoulsen.ProxChart.exists_lower_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ProxChart.exists_lower_quadratic

/-- info: 'KneserPoulsen.contact_of_lower_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.contact_of_lower_test

/-- info: 'KneserPoulsen.GraphPoint.contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphPoint.contact

/-- info: 'KneserPoulsen.GraphDensity.off_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphDensity.off_contact

/-- info: 'KneserPoulsen.Hyperbolic.Trial.contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.Trial.contact

/-- info: 'KneserPoulsen.HeightTheory.positive_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.HeightTheory.positive_below

/-- info: 'KneserPoulsen.HeightTheory.trial_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.HeightTheory.trial_conditions

/-- info: 'KneserPoulsen.c_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.c_formula

/-- info: 'KneserPoulsen.eigenPolynomial_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.eigenPolynomial_eq_sum

/-- info: 'KneserPoulsen.equalEigenvalues_rodrigues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.equalEigenvalues_rodrigues

/-- info: 'KneserPoulsen.equalEigenvalues_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.equalEigenvalues_roots

/-- info: 'KneserPoulsen.Polar.polarize_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Polar.polarize_nonzero

/-- info: 'KneserPoulsen.eigenvalueShift_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.eigenvalueShift_roots

/-- info: 'KneserPoulsen.matrixPolynomial_eq_eigenPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.matrixPolynomial_eq_eigenPolynomial

/-- info: 'KneserPoulsen.matrixPolynomial_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.matrixPolynomial_det

/-- info: 'KneserPoulsen.lemma_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_2_1

/-- info: 'KneserPoulsen.RealRoots.tuple_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RealRoots.tuple_tendsto

/-- info: 'KneserPoulsen.RealRoots.product_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RealRoots.product_limit

/-- info: 'KneserPoulsen.Nuij.simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Nuij.simple

/-- info: 'KneserPoulsen.RealRoots.exchange_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RealRoots.exchange_splits

/-- info: 'KneserPoulsen.Garding.Direction.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Garding.Direction.change

/-- info: 'KneserPoulsen.Garding.Direction.superadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Garding.Direction.superadditive

/-- info: 'KneserPoulsen.matrixForm_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.matrixForm_direction

/-- info: 'KneserPoulsen.mem_Γ_iff_no_positive_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.mem_Γ_iff_no_positive_root

/-- info: 'KneserPoulsen.closure_interior_Γ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.closure_interior_Γ

/-- info: 'KneserPoulsen.lemma_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_2_2

/-- info: 'KneserPoulsen.OnBranch.delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.OnBranch.delete

/-- info: 'KneserPoulsen.OnBranch.pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.OnBranch.pair_bound

/-- info: 'KneserPoulsen.OnBranch.partial_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.OnBranch.partial_pos

/-- info: 'KneserPoulsen.lemma_2_3_part_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_2_3_part_one

/-- info: 'KneserPoulsen.bounded_ellipticity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.bounded_ellipticity

/-- info: 'KneserPoulsen.uniform_ellipticity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.uniform_ellipticity

/-- info: 'KneserPoulsen.lemma_2_3_part_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_2_3_part_two

/-- info: 'KneserPoulsen.largest_root_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.largest_root_bounds

/-- info: 'KneserPoulsen.smooth_matrixForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.smooth_matrixForm

/-- info: 'KneserPoulsen.lemma_2_4_part_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_2_4_part_one

/-- info: 'KneserPoulsen.uniform_derivative_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.uniform_derivative_positive

/-- info: 'KneserPoulsen.lemma_2_4_part_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_2_4_part_two

/-- info: 'KneserPoulsen.perturbation_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.perturbation_comparison

/-- info: 'KneserPoulsen.lemma_2_4_part_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_2_4_part_three

/-- info: 'KneserPoulsen.reduce_scalar_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.reduce_scalar_strict

/-- info: 'KneserPoulsen.diagonalGradient_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.diagonalGradient_trace

/-- info: 'KneserPoulsen.matrix_gradient_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.matrix_gradient_pos

/-- info: 'KneserPoulsen.trace_pair_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.trace_pair_pos

/-- info: 'KneserPoulsen.matrix_strict_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.matrix_strict_increase

/-- info: 'KneserPoulsen.convex_admissiblePairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.convex_admissiblePairs

/-- info: 'KneserPoulsen.jetLength_strictConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.jetLength_strictConvex

/-- info: 'KneserPoulsen.jetDensity_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.jetDensity_hessian

/-- info: 'KneserPoulsen.lemma_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_4_1

/-- info: 'KneserPoulsen.compact_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.compact_controls

/-- info: 'KneserPoulsen.positive_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.positive_representation

/-- info: 'KneserPoulsen.separate_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.separate_control

/-- info: 'KneserPoulsen.glb_φ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.glb_φ

/-- info: 'KneserPoulsen.eq_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.eq_control

/-- info: 'KneserPoulsen.convex_φ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.convex_φ

/-- info: 'KneserPoulsen.strictJets_iff_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.strictJets_iff_margin

/-- info: 'KneserPoulsen.tight_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.tight_density

/-- info: 'KneserPoulsen.eq_relaxsign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.eq_relaxsign

/-- info: 'KneserPoulsen.uniform_relaxsign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.uniform_relaxsign

/-- info: 'KneserPoulsen.nearby_trace_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.nearby_trace_comparison

/-- info: 'KneserPoulsen.φ_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.φ_transfer

/-- info: 'KneserPoulsen.tendsto_φ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.tendsto_φ

/-- info: 'KneserPoulsen.continuousOn_φ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.continuousOn_φ

/-- info: 'KneserPoulsen.uniform_control_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.uniform_control_margin

/-- info: 'KneserPoulsen.strict_ambient_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.strict_ambient_shift

/-- info: 'KneserPoulsen.jetLength_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.jetLength_shift_le

/-- info: 'KneserPoulsen.numerator_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.numerator_shift

/-- info: 'KneserPoulsen.SmoothShifts.B_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.B_nonneg

/-- info: 'KneserPoulsen.SmoothShifts.toShiftDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.toShiftDensity

/-- info: 'KneserPoulsen.maximumTest_of_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.maximumTest_of_closure

/-- info: 'KneserPoulsen.Ray.legendre_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.legendre_step

/-- info: 'KneserPoulsen.Ray.quotient_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.quotient_deriv

/-- info: 'KneserPoulsen.Ray.compact_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.compact_initial

/-- info: 'KneserPoulsen.Ray.compact_integral_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.compact_integral_deriv

/-- info: 'KneserPoulsen.Ray.ambient_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.ambient_integral

/-- info: 'KneserPoulsen.area_unit_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.area_unit_formula

/-- info: 'KneserPoulsen.massConstant_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.massConstant_normalization

/-- info: 'KneserPoulsen.Ray.normalmass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.normalmass

/-- info: 'KneserPoulsen.smooth_jetDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.smooth_jetDensity

/-- info: 'KneserPoulsen.Ray.jet_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.jet_integral

/-- info: 'KneserPoulsen.Ray.smooth_jet_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.smooth_jet_integral

/-- info: 'KneserPoulsen.Ray.uniform_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.uniform_decay

/-- info: 'KneserPoulsen.Ray.sphere_ray_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.sphere_ray_swap

/-- info: 'KneserPoulsen.SmoothShifts.cost_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.cost_integrable

/-- info: 'KneserPoulsen.SmoothShifts.local_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.local_ambient

/-- info: 'KneserPoulsen.SmoothShifts.smoothCost_of_areaChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.smoothCost_of_areaChange

/-- info: 'KneserPoulsen.rayCost_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.rayCost_deriv

/-- info: 'KneserPoulsen.derivative_of_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.derivative_of_closure

/-- info: 'KneserPoulsen.order_of_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.order_of_closure

/-- info: 'KneserPoulsen.SmoothShifts.smooth_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.smooth_order

/-- info: 'KneserPoulsen.SmoothShifts.toShiftMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.toShiftMass

/-- info: 'KneserPoulsen.Ray.circulation_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.circulation_of_mixed

/-- info: 'KneserPoulsen.Ray.Circulation.ray_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.Circulation.ray_deriv

/-- info: 'KneserPoulsen.SmoothShifts.edge_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.edge_limit

/-- info: 'KneserPoulsen.SmoothShifts.smoothCost_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.smoothCost_deriv

/-- info: 'KneserPoulsen.SmoothShifts.toShiftMass_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.toShiftMass_of_closed

/-- info: 'KneserPoulsen.SeriesIntegral.moment_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SeriesIntegral.moment_even

/-- info: 'KneserPoulsen.SeriesIntegral.scaled_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SeriesIntegral.scaled_formula

/-- info: 'KneserPoulsen.SeriesIntegral.series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SeriesIntegral.series

/-- info: 'KneserPoulsen.SeriesIntegral.jetDensity_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SeriesIntegral.jetDensity_eq_integral

/-- info: 'KneserPoulsen.Stokes.holomorphic_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.holomorphic_closed

/-- info: 'KneserPoulsen.Stokes.closed_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.closed_pull

/-- info: 'KneserPoulsen.Stokes.pull_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.pull_box

/-- info: 'KneserPoulsen.Stokes.six_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.six_faces

/-- info: 'KneserPoulsen.Stokes.NormalLine.uniform_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.NormalLine.uniform_coeff

/-- info: 'KneserPoulsen.Stokes.cap_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.cap_vanish

/-- info: 'KneserPoulsen.Stokes.panel_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.panel_limit

/-- info: 'KneserPoulsen.Stokes.circulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.circulation

/-- info: 'KneserPoulsen.Stokes.frame_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.frame_det

/-- info: 'KneserPoulsen.Stokes.EdgeData.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.EdgeData.integral

/-- info: 'KneserPoulsen.SmoothShifts.AngularChart.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.AngularChart.closed

/-- info: 'KneserPoulsen.SmoothShifts.AngularChart.firstVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.AngularChart.firstVariation

/-- info: 'KneserPoulsen.Stokes.matching_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.matching_of_boundary

/-- info: 'KneserPoulsen.Stokes.rectangle_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.rectangle_line

/-- info: 'KneserPoulsen.Stokes.angular_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.angular_deriv

/-- info: 'KneserPoulsen.Stokes.Orthonormal.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.Orthonormal.length

/-- info: 'KneserPoulsen.Stokes.pencil_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.pencil_row

/-- info: 'KneserPoulsen.SmoothShifts.AngularChart.MovingFrame.rectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KneserPoulsen.SmoothShifts.AngularChart.MovingFrame.rectangles

/-- info: 'KneserPoulsen.SmoothShifts.AngularChart.MovingFrame.variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KneserPoulsen.SmoothShifts.AngularChart.MovingFrame.variation

/-- info: 'KneserPoulsen.jetLinearization_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.jetLinearization_deriv

/-- info: 'KneserPoulsen.SmoothShifts.linearization_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.linearization_measurable

/-- info: 'KneserPoulsen.SmoothShifts.uniform_linearization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.uniform_linearization

/-- info: 'KneserPoulsen.SmoothShifts.oneForm_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.oneForm_deriv

/-- info: 'KneserPoulsen.SmoothShifts.continuous_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.continuous_mixed

/-- info: 'KneserPoulsen.Ray.Circulation.mixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.Circulation.mixed_eq

/-- info: 'KneserPoulsen.lemma_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_3_1

/-- info: 'KneserPoulsen.Radial.det_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.det_rank_one

/-- info: 'KneserPoulsen.Radial.det_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.det_rescale

/-- info: 'KneserPoulsen.Radial.weighted_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.weighted_sector

/-- info: 'KneserPoulsen.Radial.Extension.area_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.Extension.area_map

/-- info: 'KneserPoulsen.Radial.Extension.onto_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.Extension.onto_sphere

/-- info: 'KneserPoulsen.Radial.Extension.diffeomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.Extension.diffeomorphism

/-- info: 'KneserPoulsen.RegularSupport.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.strict

/-- info: 'KneserPoulsen.SupportGap.shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SupportGap.shrink

/-- info: 'KneserPoulsen.StrictSupport.support_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.support_gap

/-- info: 'KneserPoulsen.StrictSupport.unique_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.unique_contact

/-- info: 'KneserPoulsen.StrictSupport.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.symmetric

/-- info: 'KneserPoulsen.StrictSupport.curvature_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.curvature_lower

/-- info: 'KneserPoulsen.StrictSupport.det_A_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.det_A_pos

/-- info: 'KneserPoulsen.Hyperbolic.det_boostLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.det_boostLinear

/-- info: 'KneserPoulsen.StrictSupport.polarDirection_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.polarDirection_det

/-- info: 'KneserPoulsen.StrictSupport.polarDirection_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.polarDirection_bijective

/-- info: 'KneserPoulsen.Hyperbolic.ideal_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.ideal_inverse

/-- info: 'KneserPoulsen.Hyperbolic.changeObserver_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.changeObserver_det

/-- info: 'KneserPoulsen.Hyperbolic.changeObserver_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.changeObserver_ideal

/-- info: 'KneserPoulsen.StrictSupport.Ω_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Ω_det

/-- info: 'KneserPoulsen.StrictSupport.Ω_diffeomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Ω_diffeomorphism

/-- info: 'KneserPoulsen.StrictSupport.z_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.z_pos

/-- info: 'KneserPoulsen.StrictSupport.polar_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.polar_sq

/-- info: 'KneserPoulsen.StrictSupport.polar_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.polar_slope

/-- info: 'KneserPoulsen.StrictSupport.jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.jacobian

/-- info: 'KneserPoulsen.StrictSupport.Ω_area_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Ω_area_map

/-- info: 'KneserPoulsen.StrictSupport.areaDensity_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.areaDensity_integral

/-- info: 'KneserPoulsen.StrictSupport.areaDensity_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.areaDensity_total

/-- info: 'KneserPoulsen.Hyperbolic.rest_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.rest_inner

/-- info: 'KneserPoulsen.StrictSupport.frame_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.frame_exists

/-- info: 'KneserPoulsen.StrictSupport.Frame.ambient_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.ambient_inner

/-- info: 'KneserPoulsen.StrictSupport.Frame.ambient_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.ambient_length

/-- info: 'KneserPoulsen.StrictSupport.metric_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.metric_formula

/-- info: 'KneserPoulsen.StrictSupport.immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.immersion

/-- info: 'KneserPoulsen.StrictSupport.g_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.g_pos

/-- info: 'KneserPoulsen.StrictSupport.II_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.II_formula

/-- info: 'KneserPoulsen.StrictSupport.II_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.II_pos

/-- info: 'KneserPoulsen.StrictSupport.lift_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.lift_gradient

/-- info: 'KneserPoulsen.StrictSupport.W_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.W_formula

/-- info: 'KneserPoulsen.StrictSupport.W_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.W_ambient

/-- info: 'KneserPoulsen.StrictSupport.Frame.first_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.first_length

/-- info: 'KneserPoulsen.StrictSupport.Frame.orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.orthonormal

/-- info: 'KneserPoulsen.StrictSupport.Frame.second_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.second_det

/-- info: 'KneserPoulsen.StrictSupport.Frame.second_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.second_pos

/-- info: 'KneserPoulsen.StrictSupport.Frame.inverseRoot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.inverseRoot_eq

/-- info: 'KneserPoulsen.StrictSupport.Frame.jet_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.jet_ambient

/-- info: 'KneserPoulsen.StrictSupport.Frame.normalmass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.normalmass

/-- info: 'KneserPoulsen.StrictSupport.Frame.jet_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.jet_line

/-- info: 'KneserPoulsen.StrictSupport.extension_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.extension_ambient

/-- info: 'KneserPoulsen.StrictSupport.primitive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.primitive_eq

/-- info: 'KneserPoulsen.StrictSupport.primitive_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.primitive_area

/-- info: 'KneserPoulsen.StrictSupport.primitive_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.primitive_total

/-- info: 'KneserPoulsen.StrictSupport.FrameSpace.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.FrameSpace.compact

/-- info: 'KneserPoulsen.StrictSupport.FrameSpace.continuous_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.FrameSpace.continuous_jet

/-- info: 'KneserPoulsen.StrictSupport.FrameSpace.continuous_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.FrameSpace.continuous_frame

/-- info: 'KneserPoulsen.StrictSupport.Frame.density_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.density_eq

/-- info: 'KneserPoulsen.StrictSupport.density_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.density_continuous

/-- info: 'KneserPoulsen.StrictSupport.model_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.model_linear

/-- info: 'KneserPoulsen.StrictSupport.model_cost_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.model_cost_integrable

/-- info: 'KneserPoulsen.StrictSupport.ambient_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.ambient_cost

/-- info: 'KneserPoulsen.lemma_3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_3_2

/-- info: 'KneserPoulsen.RegularSupport.ambient_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.ambient_cost

/-- info: 'KneserPoulsen.Stokes.lorentz_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.lorentz_pack

/-- info: 'KneserPoulsen.StrictSupport.Frame.complex_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.complex_orthonormal

/-- info: 'KneserPoulsen.StrictSupport.Frame.lift_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.lift_vector

/-- info: 'KneserPoulsen.StrictSupport.Frame.v_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.v_expansion

/-- info: 'KneserPoulsen.StrictSupport.Frame.gram_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.gram_det

/-- info: 'KneserPoulsen.StrictSupport.Frame.complex_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.complex_volume

/-- info: 'KneserPoulsen.StrictSupport.Frame.lift_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.lift_row

/-- info: 'KneserPoulsen.Stokes.RoundChart.integral_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.RoundChart.integral_induced

/-- info: 'KneserPoulsen.Stokes.RoundChart.movingFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.RoundChart.movingFrame

/-- info: 'KneserPoulsen.Stokes.PolarBox.angular_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.PolarBox.angular_integral

/-- info: 'KneserPoulsen.Stokes.sphereChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Stokes.sphereChart

/-- info: 'KneserPoulsen.StrictSupport.smoothCost_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.smoothCost_deriv

/-- info: 'KneserPoulsen.StrictSupport.firstVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.firstVariation

/-- info: 'KneserPoulsen.lemma_3_1_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_3_1_support

/-- info: 'KneserPoulsen.StrictSupport.W_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.W_r

/-- info: 'KneserPoulsen.StrictSupport.W_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.W_compose

/-- info: 'KneserPoulsen.Lift.φ_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Lift.φ_bounds

/-- info: 'KneserPoulsen.StrictSupport.Frame.compose_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.compose_form

/-- info: 'KneserPoulsen.StrictSupport.roundCost_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.roundCost_eq

/-- info: 'KneserPoulsen.RegularSupport.flat_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.flat_deficit

/-- info: 'KneserPoulsen.RegularSupport.flat_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.flat_gradient

/-- info: 'KneserPoulsen.RegularSupport.plateau_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.plateau_derivatives

/-- info: 'KneserPoulsen.RegularSupport.plateau_II' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.plateau_II

/-- info: 'KneserPoulsen.RegularSupport.plateau_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.plateau_cost

/-- info: 'KneserPoulsen.RegularSupport.raised_cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.raised_cost_eq

/-- info: 'KneserPoulsen.RegularSupport.localCost_of_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.localCost_of_decay

/-- info: 'KneserPoulsen.RegularSupport.modified_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.modified_gradient

/-- info: 'KneserPoulsen.RegularSupport.modified_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.modified_hessian

/-- info: 'KneserPoulsen.RegularSupport.modified_sqrtR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.modified_sqrtR

/-- info: 'KneserPoulsen.RegularSupport.modified_z_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.modified_z_ratio

/-- info: 'KneserPoulsen.RegularSupport.modified_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.modified_second

/-- info: 'KneserPoulsen.RegularSupport.modified_raised_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.modified_raised_form

/-- info: 'KneserPoulsen.RegularSupport.modified_raised_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.modified_raised_length

/-- info: 'KneserPoulsen.RegularSupport.raised_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.raised_gap

/-- info: 'KneserPoulsen.RegularSupport.raised_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.raised_strict

/-- info: 'KneserPoulsen.RegularSupport.raised_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.raised_admissible

/-- info: 'KneserPoulsen.Ray.eventual_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Ray.eventual_integral_bound

/-- info: 'KneserPoulsen.RegularSupport.decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.decay

/-- info: 'KneserPoulsen.RegularSupport.localCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.localCost

/-- info: 'KneserPoulsen.RegularSupport.cost_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.cost_tendsto

/-- info: 'KneserPoulsen.RegularSupport.lift_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.lift_cost

/-- info: 'KneserPoulsen.Lift.tangent_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Lift.tangent_contraction

/-- info: 'KneserPoulsen.Lift.center_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Lift.center_form

/-- info: 'KneserPoulsen.StrictSupport.metric_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.metric_time

/-- info: 'KneserPoulsen.RegularSupport.metric_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.metric_error

/-- info: 'KneserPoulsen.StrictSupport.small_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.small_metric

/-- info: 'KneserPoulsen.StrictSupport.large_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.large_metric

/-- info: 'KneserPoulsen.RegularSupport.observer_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.RegularSupport.observer_geometry

/-- info: 'KneserPoulsen.analyticInputs_of_fixedGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.analyticInputs_of_fixedGeometry

/-- info: 'KneserPoulsen.both_of_fixedGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_fixedGeometry

/-- info: 'KneserPoulsen.StrictSupport.maximum_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.maximum_hessian

/-- info: 'KneserPoulsen.StrictSupport.model_maximumTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.model_maximumTest

/-- info: 'KneserPoulsen.StrictSupport.model_W_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.model_W_pos

/-- info: 'KneserPoulsen.StrictSupport.gradient_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.gradient_maximum

/-- info: 'KneserPoulsen.StrictSupport.energy_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.energy_maximum

/-- info: 'KneserPoulsen.StrictSupport.maximum_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.maximum_energy

/-- info: 'KneserPoulsen.StrictSupport.first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.first_bound

/-- info: 'KneserPoulsen.StrictSupport.closed_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.closed_norm_bound

/-- info: 'KneserPoulsen.StrictSupport.bounded_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.bounded_compact

/-- info: 'KneserPoulsen.StrictSupport.closedClass_compact_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.closedClass_compact_ball

/-- info: 'KneserPoulsen.SmoothShifts.closedClass_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.closedClass_convex

/-- info: 'KneserPoulsen.SmoothShifts.approximate_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.approximate_level

/-- info: 'KneserPoulsen.StrictSupport.controls_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.controls_norm

/-- info: 'KneserPoulsen.StrictSupport.compact_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.compact_below

/-- info: 'KneserPoulsen.StrictSupport.level_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.level_norm_bound

/-- info: 'KneserPoulsen.StrictSupport.level_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.level_compact

/-- info: 'KneserPoulsen.SmoothShifts.mass_le_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.mass_le_cost

/-- info: 'KneserPoulsen.SmoothShifts.forward_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.forward_mass_bound

/-- info: 'KneserPoulsen.forward_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.forward_cone

/-- info: 'KneserPoulsen.forward_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.forward_difference

/-- info: 'KneserPoulsen.jetDensity_domination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.jetDensity_domination

/-- info: 'KneserPoulsen.SmoothShifts.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.restore

/-- info: 'KneserPoulsen.SmoothShifts.uniform_oneForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.uniform_oneForm

/-- info: 'KneserPoulsen.SmoothShifts.cost_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.cost_lipschitz

/-- info: 'KneserPoulsen.SmoothShifts.quotient_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.quotient_limit

/-- info: 'KneserPoulsen.SmoothShifts.oneForm_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.oneForm_uniform

/-- info: 'KneserPoulsen.SmoothShifts.shift_limit_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.shift_limit_exists

/-- info: 'KneserPoulsen.SmoothShifts.extend_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.extend_continuous

/-- info: 'KneserPoulsen.SmoothShifts.B_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.B_smooth

/-- info: 'KneserPoulsen.SmoothShifts.continuous_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.continuous_B

/-- info: 'KneserPoulsen.SmoothShifts.continuous_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.continuous_mass

/-- info: 'KneserPoulsen.SmoothShifts.continuous_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.continuous_variation

/-- info: 'KneserPoulsen.SmoothShifts.B_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.B_nonnegative

/-- info: 'KneserPoulsen.SmoothShifts.shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.shifts

/-- info: 'KneserPoulsen.StrictSupport.lineVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.lineVariation

/-- info: 'KneserPoulsen.StrictSupport.model_shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.model_shifts

/-- info: 'KneserPoulsen.StrictSupport.B_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.B_ambient

/-- info: 'KneserPoulsen.PointCap.kernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.PointCap.kernel_integral

/-- info: 'KneserPoulsen.PointCap.kernel_halfspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.PointCap.kernel_halfspace

/-- info: 'KneserPoulsen.PointCap.shell_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.PointCap.shell_integral

/-- info: 'KneserPoulsen.PointCap.limitLinear_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.PointCap.limitLinear_det

/-- info: 'KneserPoulsen.PointCap.limitIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.PointCap.limitIntegral

/-- info: 'KneserPoulsen.PointCap.shell_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.PointCap.shell_limit

/-- info: 'KneserPoulsen.PointCap.smooth_single_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.PointCap.smooth_single_cap

/-- info: 'KneserPoulsen.lemma_7_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_7_1

/-- info: 'KneserPoulsen.lemma_7_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.lemma_7_2

/-- info: 'KneserPoulsen.StrictSupport.thresholdData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.thresholdData

/-- info: 'KneserPoulsen.StrictSupport.compact_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.compact_level

/-- info: 'KneserPoulsen.StrictSupport.below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.below

/-- info: 'KneserPoulsen.fixedGeometry_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.fixedGeometry_of_model

/-- info: 'KneserPoulsen.both_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_model

/-- info: 'KneserPoulsen.StrictSupport.dense_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.dense_heights

/-- info: 'KneserPoulsen.SmoothShifts.variation_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.variation_limit

/-- info: 'KneserPoulsen.SmoothShifts.segment_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.segment_deriv

/-- info: 'KneserPoulsen.SmoothShifts.corrected_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.corrected_line

/-- info: 'KneserPoulsen.det_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.det_floor

/-- info: 'KneserPoulsen.density_limit_rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.density_limit_rigid

/-- info: 'KneserPoulsen.StrictSupport.volume_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.volume_full

/-- info: 'KneserPoulsen.SmoothShifts.corrected_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.corrected_nonneg

/-- info: 'KneserPoulsen.SmoothShifts.strict_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.strict_order

/-- info: 'KneserPoulsen.SmoothShifts.residual_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.residual_measure

/-- info: 'KneserPoulsen.SmoothShifts.corrected_deriv_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.corrected_deriv_smooth

/-- info: 'KneserPoulsen.StrictSupport.strict_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.strict_approximation

/-- info: 'KneserPoulsen.StrictSupport.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.residual

/-- info: 'KneserPoulsen.StrictSupport.strict_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.strict_order

/-- info: 'KneserPoulsen.jetLinearization_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.jetLinearization_formula

/-- info: 'KneserPoulsen.jetLinearization_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.jetLinearization_radial

/-- info: 'KneserPoulsen.jetLinearization_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.jetLinearization_positive

/-- info: 'KneserPoulsen.jetLinearization_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.jetLinearization_causal

/-- info: 'KneserPoulsen.trace_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.trace_ray

/-- info: 'KneserPoulsen.StrictSupport.smooth_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.smooth_weight

/-- info: 'KneserPoulsen.StrictSupport.smooth_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.smooth_positive

/-- info: 'KneserPoulsen.StrictSupport.smooth_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.smooth_causal

/-- info: 'KneserPoulsen.StrictSupport.translation_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.translation_kernel

/-- info: 'KneserPoulsen.StrictSupport.signed_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.signed_pointwise

/-- info: 'KneserPoulsen.StrictSupport.smooth_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.smooth_trace

/-- info: 'KneserPoulsen.DensitySamples.slope_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.DensitySamples.slope_bound

/-- info: 'KneserPoulsen.SmoothShifts.restore_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.restore_affine

/-- info: 'KneserPoulsen.SmoothShifts.mixed_uniform_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.mixed_uniform_limit

/-- info: 'KneserPoulsen.SmoothShifts.mixed_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.mixed_limit

/-- info: 'KneserPoulsen.SmoothShifts.variation_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.variation_deriv

/-- info: 'KneserPoulsen.ContinuousLines.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.ContinuousLines.twice

/-- info: 'KneserPoulsen.finite_directions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.finite_directions

/-- info: 'KneserPoulsen.SmoothShifts.parameter_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.parameter_hessian

/-- info: 'KneserPoulsen.StrictSupport.extended_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.extended_trace

/-- info: 'KneserPoulsen.StrictSupport.extended_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.extended_causal

/-- info: 'KneserPoulsen.StrictSupport.parameter_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.parameter_derivatives

/-- info: 'KneserPoulsen.StrictSupport.signed_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.signed_hessian

/-- info: 'KneserPoulsen.StrictSupport.causal_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.causal_constants

/-- info: 'KneserPoulsen.StrictSupport.causal_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.causal_hessian

/-- info: 'KneserPoulsen.StrictSupport.variation_of_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.variation_of_relaxation

/-- info: 'KneserPoulsen.StrictSupport.boundary_of_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.boundary_of_relaxation

/-- info: 'KneserPoulsen.StrictSupport.trace_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.trace_normal

/-- info: 'KneserPoulsen.StrictSupport.trace_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.trace_limit

/-- info: 'KneserPoulsen.StrictSupport.trace_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.trace_measure

/-- info: 'KneserPoulsen.StrictSupport.lemma_6_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.lemma_6_4

/-- info: 'KneserPoulsen.StrictSupport.positive_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.positive_remainder

/-- info: 'KneserPoulsen.Hyperbolic.boosted_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Hyperbolic.boosted_trace

/-- info: 'KneserPoulsen.Observer.laplace_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Observer.laplace_identity

/-- info: 'KneserPoulsen.StrictSupport.ObserverGeometry.kernel_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KneserPoulsen.StrictSupport.ObserverGeometry.kernel_metric

/-- info: 'KneserPoulsen.StrictSupport.ObserverGeometry.extended_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KneserPoulsen.StrictSupport.ObserverGeometry.extended_metric

/-- info: 'KneserPoulsen.StrictSupport.ObserverGeometry.lemma_9_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.ObserverGeometry.lemma_9_2

/-- info: 'KneserPoulsen.StrictSupport.ObserverGeometry.variations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.ObserverGeometry.variations

/-- info: 'KneserPoulsen.StrictSupport.observer_of_obstacles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.observer_of_obstacles

/-- info: 'KneserPoulsen.model_of_obstacles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.model_of_obstacles

/-- info: 'KneserPoulsen.both_of_obstacles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_obstacles

/-- info: 'KneserPoulsen.relaxJet_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.relaxJet_control

/-- info: 'KneserPoulsen.relaxJet_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.relaxJet_mix

/-- info: 'KneserPoulsen.SmoothShifts.relaxedClass_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.relaxedClass_joint

/-- info: 'KneserPoulsen.SmoothShifts.relaxed_translated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.relaxed_translated

/-- info: 'KneserPoulsen.SmoothShifts.relaxed_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.relaxed_first

/-- info: 'KneserPoulsen.StrictSupport.relaxed_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.relaxed_compact

/-- info: 'KneserPoulsen.StrictSupport.z_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.z_margin

/-- info: 'KneserPoulsen.StrictSupport.mixed_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.mixed_margin

/-- info: 'KneserPoulsen.control_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.control_stability

/-- info: 'KneserPoulsen.SmoothShifts.stable_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.stable_class

/-- info: 'KneserPoulsen.SmoothShifts.stable_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.stable_family

/-- info: 'KneserPoulsen.SmoothShifts.stable_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.stable_floor

/-- info: 'KneserPoulsen.smoothPositive.convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.smoothPositive.convex

/-- info: 'KneserPoulsen.smoothPositive.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.smoothPositive.error

/-- info: 'KneserPoulsen.StrictSupport.scalar_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.scalar_jet

/-- info: 'KneserPoulsen.SmoothShifts.relaxed_right_of_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.relaxed_right_of_barrier

/-- info: 'KneserPoulsen.SmoothShifts.relaxed_joint_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.relaxed_joint_closed

/-- info: 'KneserPoulsen.StrictSupport.smoothSup_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.smoothSup_jet

/-- info: 'KneserPoulsen.StrictSupport.relaxed_maximum_of_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.relaxed_maximum_of_barrier

/-- info: 'KneserPoulsen.StrictSupport.relaxed_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.relaxed_maximum

/-- info: 'KneserPoulsen.StrictSupport.greatest_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.greatest_relaxed

/-- info: 'KneserPoulsen.StrictSupport.obstacle_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.obstacle_path

/-- info: 'KneserPoulsen.SmoothShifts.derivative_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.derivative_lower

/-- info: 'KneserPoulsen.SmoothShifts.line_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.line_relaxed

/-- info: 'KneserPoulsen.StrictSupport.boundary_of_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.boundary_of_projection

/-- info: 'KneserPoulsen.StrictSupport.boundary_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.boundary_eventually

/-- info: 'KneserPoulsen.StrictSupport.trial_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.trial_projection

/-- info: 'KneserPoulsen.StrictSupport.recovery_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.recovery_data

/-- info: 'KneserPoulsen.StrictSupport.parameter_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.parameter_relaxed

/-- info: 'KneserPoulsen.StrictSupport.relaxation_at_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.relaxation_at_density

/-- info: 'KneserPoulsen.StrictSupport.relaxation_of_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.relaxation_of_projection

/-- info: 'KneserPoulsen.StrictSupport.obstacles_of_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.obstacles_of_projection

/-- info: 'KneserPoulsen.both_of_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_projection

/-- info: 'KneserPoulsen.SmoothShifts.variation_le_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.variation_le_shift

/-- info: 'KneserPoulsen.SmoothShifts.translated_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.translated_signed

/-- info: 'KneserPoulsen.SmoothShifts.relaxed_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.relaxed_signed

/-- info: 'KneserPoulsen.SmoothShifts.recovery_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.recovery_of_density

/-- info: 'KneserPoulsen.WeakJacobian.null_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.null_image

/-- info: 'KneserPoulsen.WeakJacobian.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.change

/-- info: 'KneserPoulsen.WeakJacobian.inverse_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.inverse_tendsto

/-- info: 'KneserPoulsen.WeakJacobian.absolute_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.absolute_limit

/-- info: 'KneserPoulsen.WeakJacobian.Stable.integrals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.Stable.integrals

/-- info: 'KneserPoulsen.WeakJacobian.stable_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.stable_small

/-- info: 'KneserPoulsen.WeakJacobian.stable_shift_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.stable_shift_linear

/-- info: 'KneserPoulsen.WeakJacobian.stable_affine_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.stable_affine_matrix

/-- info: 'KneserPoulsen.WeakJacobian.stable_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.stable_block

/-- info: 'KneserPoulsen.WeakJacobian.stable_location' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.stable_location

/-- info: 'KneserPoulsen.WeakJacobian.continuous_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.WeakJacobian.continuous_weak

/-- info: 'KneserPoulsen.GraphPolynomial.coefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphPolynomial.coefficient_eq

/-- info: 'KneserPoulsen.GraphPolynomial.density_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphPolynomial.density_eq

/-- info: 'KneserPoulsen.GraphPolynomial.continuousOn_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphPolynomial.continuousOn_density

/-- info: 'KneserPoulsen.GraphPolynomial.stable_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphPolynomial.stable_density

/-- info: 'KneserPoulsen.Radial.hessian_restrictOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.hessian_restrictOne

/-- info: 'KneserPoulsen.Radial.hessian_scaleTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.hessian_scaleTwo

/-- info: 'KneserPoulsen.StrictSupport.Frame.slice_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.slice_jet

/-- info: 'KneserPoulsen.StrictSupport.Frame.liftTwo_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.liftTwo_jet

/-- info: 'KneserPoulsen.GraphPolynomial.density_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphPolynomial.density_conjugate

/-- info: 'KneserPoulsen.StrictSupport.Frame.graphValue_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.graphValue_change

/-- info: 'KneserPoulsen.StrictSupport.Frame.graphValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.graphValue_eq

/-- info: 'KneserPoulsen.StrictSupport.FrameSpace.continuous_sliceJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KneserPoulsen.StrictSupport.FrameSpace.continuous_sliceJet

/-- info: 'KneserPoulsen.StrictSupport.graphCore_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.graphCore_stable

/-- info: 'KneserPoulsen.StrictSupport.graphCore_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.graphCore_continuous

/-- info: 'KneserPoulsen.Radial.TwoBound.second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.TwoBound.second_bound

/-- info: 'KneserPoulsen.Radial.TwoBound.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.TwoBound.support

/-- info: 'KneserPoulsen.Radial.TwoBound.proximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.TwoBound.proximal

/-- info: 'KneserPoulsen.Radial.TwoBound.left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.TwoBound.left_inverse

/-- info: 'KneserPoulsen.Radial.proximal_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.proximal_closure

/-- info: 'KneserPoulsen.StrictSupport.liftTwo_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.liftTwo_hessian

/-- info: 'KneserPoulsen.StrictSupport.ambient_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.ambient_lower

/-- info: 'KneserPoulsen.StrictSupport.uniform_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.uniform_two

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.proximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.proximal

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.joint_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.joint_P

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.fixed

/-- info: 'KneserPoulsen.Radial.Proximal.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.Proximal.symmetric

/-- info: 'KneserPoulsen.Radial.TwoBound.jacobian_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.TwoBound.jacobian_pos

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.value_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.value_smooth

/-- info: 'KneserPoulsen.Annulus.map_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Annulus.map_direction

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.weak_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.weak_pairing

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.continuous_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.continuous_set

/-- info: 'KneserPoulsen.SmoothShifts.exists_rollback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothShifts.exists_rollback

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.sign

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.dominates

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.smooth_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.smooth_action

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.action

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.action_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.action_le

/-- info: 'KneserPoulsen.large_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.large_shift

/-- info: 'KneserPoulsen.strict_of_positive_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.strict_of_positive_path

/-- info: 'KneserPoulsen.StrictSupport.Frame.slice_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.slice_mono

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.strict_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.strict_perturbation

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.regular_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.regular_branch

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.test_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.test_below

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.testHeight_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.testHeight_below

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.testHeight_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.testHeight_jet

/-- info: 'KneserPoulsen.SmoothRamp.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.SmoothRamp.error

/-- info: 'KneserPoulsen.StrictSupport.local_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.local_maximum

/-- info: 'KneserPoulsen.StrictSupport.Frame.strict_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.strict_change

/-- info: 'KneserPoulsen.StrictSupport.strict_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.strict_near

/-- info: 'KneserPoulsen.StrictSupport.allows_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.allows_patch

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.contact

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.ae_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.ae_contact

/-- info: 'KneserPoulsen.GraphDensity.pointData_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.GraphDensity.pointData_of_charts

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.covers

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.graph_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.graph_finite

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.points

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.variation

/-- info: 'KneserPoulsen.StrictSupport.projection_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.projection_law

/-- info: 'KneserPoulsen.StrictSupport.projection_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.projection_comparison

/-- info: 'KneserPoulsen.StrictSupport.projection_of_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.projection_of_recovery

/-- info: 'KneserPoulsen.both_of_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.both_of_recovery

/-- info: 'KneserPoulsen.domination_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.domination_domain

/-- info: 'KneserPoulsen.weightedDensity.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.weightedDensity.balance

/-- info: 'KneserPoulsen.weightedDensity.nonnegative_on_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.weightedDensity.nonnegative_on_fibers

/-- info: 'KneserPoulsen.Radial.Proximal.unique_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.Proximal.unique_of_surjective

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.fiber_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.fiber_sign

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.regular_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.regular_sign

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.regular_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.regular_image

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.annular_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.annular_jets

/-- info: 'KneserPoulsen.Radial.Proximal.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.Proximal.lower_bound

/-- info: 'KneserPoulsen.StrictSupport.Frame.slice_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.slice_change

/-- info: 'KneserPoulsen.StrictSupport.GraphFamily.annular_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.GraphFamily.annular_control

/-- info: 'KneserPoulsen.Radial.LinearTest.smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.LinearTest.smoothing

/-- info: 'KneserPoulsen.Radial.LinearTest.smoothing_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.LinearTest.smoothing_convex

/-- info: 'KneserPoulsen.StrictSupport.Frame.slice_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.slice_control

/-- info: 'KneserPoulsen.StrictSupport.Frame.projected_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.Frame.projected_lower

/-- info: 'KneserPoulsen.StrictSupport.FrameSpace.uniform_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.FrameSpace.uniform_transfer

/-- info: 'KneserPoulsen.StrictSupport.annular_smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.annular_smoothing

/-- info: 'KneserPoulsen.StrictSupport.kernel_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.kernel_relaxed

/-- info: 'KneserPoulsen.StrictSupport.kernel_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.kernel_close

/-- info: 'KneserPoulsen.StrictSupport.annular_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.annular_closed

/-- info: 'KneserPoulsen.Radial.Proximal.second_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.Proximal.second_order

/-- info: 'KneserPoulsen.Radial.lowerTests_of_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.Radial.lowerTests_of_expansion

/-- info: 'KneserPoulsen.StrictSupport.admissible_of_all_shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.admissible_of_all_shifts

/-- info: 'KneserPoulsen.StrictSupport.expansion_iff_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.expansion_iff_right

/-- info: 'KneserPoulsen.StrictSupport.expansion_iff_of_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.expansion_iff_of_barrier

/-- info: 'KneserPoulsen.StrictSupport.closed_iff_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.closed_iff_expansion

/-- info: 'KneserPoulsen.StrictSupport.closed_iff_annular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.closed_iff_annular

/-- info: 'KneserPoulsen.StrictSupport.density_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.StrictSupport.density_recovery

/-- info: 'KneserPoulsen.kneser_poulsen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.kneser_poulsen

/-- info: 'KneserPoulsen.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.theoremA

/-- info: 'KneserPoulsen.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KneserPoulsen.theoremB

/-
Read the kernel's declarations directly, including the bodies of imported theorems.
The audit is a consumer of the library. No proof file imports it.
-/
open Lean in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let mut todo : Array Name := #[]
  let ours (name : Name) := (`KneserPoulsen).isPrefixOf name ||
    name == `CheckStatements || name == `CheckManuscript
  let mut modules : Std.HashSet Name := {}
  for name in env.header.moduleNames, entries in env.header.moduleData do
    if ours name then
      if name != `KneserPoulsen then modules := modules.insert name
      for n in entries.constNames do
        let some ci := kernel.find? n | throwError "Missing project declaration {n}"
        if ci.isAxiom then throwError "Axiom declared in project module {name}: {n}"
        if ci.isUnsafe then throwError "Unsafe declaration {n} in {name}"
        if ci.isTheorem then todo := todo.push n
  let numEntries := todo.size
  let numTheorems := (Std.HashSet.ofArray todo).size
  -- Reject a new source module that the root forgot to import, or a stale import.
  let mut sources : Std.HashSet Name := {}
  for entry in ← ((System.FilePath.mk (← getFileName)).parent.getD "." / "KneserPoulsen").readDir do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throwError "Invalid source path {entry.path}"
      let name := Name.str `KneserPoulsen stem
      sources := sources.insert name
      unless modules.contains name do throwError "Source not covered by audit: {name}"
  unless modules.contains `CheckStatements && modules.contains `CheckManuscript &&
      modules.size == sources.size + 2 do
    throwError "Module list does not match the library and its two checks"
  for target in [`KneserPoulsen.kneser_poulsen, `KneserPoulsen.theoremA, `KneserPoulsen.theoremB] do
    unless todo.contains target do throwError "Missing theorem {target}"
  -- These expanded statements may only mention constants from outside the project.
  -- Their proofs naturally depend on the project.
  for target in [`CheckStatements.euclidean, `CheckStatements.spherical,
      `CheckStatements.euclidean_product, `CheckStatements.area_product] do
    let some ci := kernel.find? target | throwError "Missing statement {target}"
    unless ci.isTheorem do throwError "Not a theorem: {target}"
    for dep in ci.type.getUsedConstants do
      let some i := env.getModuleIdxFor? dep | throwError "No module for {dep}"
      if ours env.header.moduleNames[i]! then
        throwError "Project constant {dep} in the statement of {target}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := kernel.find? n | throwError "Missing dependency {n}"
    if ci.isUnsafe then throwError "Unsafe dependency {n}"
    -- Lean also emits partial implementations for some recursive definitions.
    -- None may occur in the type or proof of any theorem, even transitively.
    if ci.isPartial then throwError "Partial dependency {n}"
    if ci.isAxiom then axioms := axioms.insert n
    if ci.isTheorem && (ci.value? true).isNone then throwError "Missing proof body for {n}"
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  if (axioms.toArray.qsort Name.lt) != allowed.qsort Name.lt then
    throwError "Unexpected axiom dependencies: {axioms.toArray}"
  IO.println s!"Audited {numTheorems} distinct theorems ({numEntries} entries) in {sources.size} library files and two checks."

#check KneserPoulsen.kneser_poulsen
#print axioms KneserPoulsen.kneser_poulsen
#print axioms KneserPoulsen.theoremA
#print axioms KneserPoulsen.theoremB
