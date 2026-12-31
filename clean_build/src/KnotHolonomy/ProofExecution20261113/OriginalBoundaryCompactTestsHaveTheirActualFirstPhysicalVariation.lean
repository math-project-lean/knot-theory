import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
import KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Set Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private actual_mul_norm_le_two actual_adjoint_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation

private theorem orderedPrimitive_le_actual_operator_time_mass
    (A V D : MatrixTimePath)
    (hA : ∀ t : I, ‖A t‖ ≤ 1) (hV : ∀ t : I, ‖V t‖ ≤ 1) :
    ‖matrixTimePrimitive (actualOrderedInsertion A V D) (1 : I)‖ ≤
      2 * actualTimeCoefficientMass (matrixMultiplicationPath D) := by
  let f := matrixTimeExtend (actualOrderedInsertion A V D)
  let g := actualTimeCoefficientNorm (matrixMultiplicationPath D)
  have hg : Continuous g := actualTimeCoefficientNorm_continuous _
  have hPoint (s : ℝ) : ‖f s‖ ≤ 2 * g s := by
    let u : I := projIcc 0 1 zero_le_one s
    change ‖actualOrderedInsertion A V D u‖ ≤ 2 * ‖matrixMultiplicationPath D u‖
    rw [actualOrderedInsertion_apply, mul_assoc, ← matrixMultiplicationPath_apply D u (V u)]
    have hr : ‖matrixMultiplicationPath D u (V u)‖ ≤ ‖matrixMultiplicationPath D u‖ := by
      exact ((matrixMultiplicationPath D u).le_opNorm (V u)).trans
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hV u) (norm_nonneg (matrixMultiplicationPath D u)))
    calc
      _ ≤ 2 * ‖A u‖ * ‖matrixMultiplicationPath D u (V u)‖ :=
        actual_mul_norm_le_two _ _
      _ ≤ 2 * 1 * ‖matrixMultiplicationPath D u‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hA u) (by norm_num)) hr (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_one]
  rw [matrixTimePrimitive_apply]
  change ‖∫ s in (0 : ℝ)..1, f s‖ ≤ 2 * actualTimeCoefficientMass (matrixMultiplicationPath D)
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, ‖f s‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, 2 * g s :=
      intervalIntegral.integral_mono_on zero_le_one
        (f.continuous.norm.intervalIntegrable _ _)
        ((continuous_const.mul hg).intervalIntegrable _ _) (fun s _ => hPoint s)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl

/-- Signed original difference with pointwise unitary factors, controlled by the
 true L1 mass in time of the very same operator coefficient, not its sup norm. -/
theorem original_unitary_endpoint_difference_has_its_actual_operator_time_mass_bound
    (B C : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) :
    ‖((nonflatMatrixHolonomy C hC : SU2) : Matrix2) -
        ((nonflatMatrixHolonomy B hB : SU2) : Matrix2)‖ ≤
      4 * actualTimeCoefficientMass (matrixMultiplicationPath (B - C)) := by
  let U := actualCompactTransport B hB
  let Adj := actualCompactTransportAdjoint B hB
  let V := actualCompactTransport C hC
  let F := matrixTimePrimitive (actualOrderedInsertion Adj V (B-C)) (1 : I)
  have hUnit (E : MatrixTimePath) (hE : ∀ t, E t ∈ su2) (t : I) :
      ‖actualCompactTransport E hE t‖ ≤ 1 :=
    actual_su2_norm_le_one ⟨_,nonflatMatrixTransport_mem_SU2 E hE t.property⟩
  have hAdj (t : I) : ‖Adj t‖ ≤ 1 := by
    change ‖(actualCompactTransport B hB t)ᴴ‖ ≤ 1
    exact (actual_adjoint_norm_le _).trans (hUnit B hB t)
  have hU := hUnit B hB (1 : I)
  have hAux := orderedPrimitive_le_actual_operator_time_mass Adj V (B-C) hAdj (hUnit C hC)
  have hDiff := the_actual_unitary_transport_difference_is_its_ordered_volterra_integral
    B C hB hC (1 : I)
  change ‖V (1 : I) - U (1 : I)‖ ≤ _
  rw [show V (1 : I) - U (1 : I) = U (1 : I) * F from hDiff]
  calc
    _ ≤ 2 * ‖U (1 : I)‖ * ‖F‖ := actual_mul_norm_le_two _ _
    _ ≤ 2 * 1 * (2 * actualTimeCoefficientMass (matrixMultiplicationPath (B-C))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num)) hAux (norm_nonneg _) (by positivity)
    _ = _ := by ring

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation

open Bundle Manifold
open scoped ENNReal ContDiff Manifold BigOperators
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation

open private affineLine_eval from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
open private actual_original_scalar_class_has_global_unitary_tuple_secants from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
open private total_direction_masses_controlled totalDirectionalMass totalDirectionalMass_nonneg
  one_mass_le_total nonnegative_holder_real_lp_two from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation

private theorem actual_operator_mass_smul (a : ℝ) (T : MatrixTimePath) :
    actualTimeCoefficientMass (matrixMultiplicationPath (a • T)) =
      |a| * actualTimeCoefficientMass (matrixMultiplicationPath T) := by
  unfold actualTimeCoefficientMass
  calc
    _ = ∫ s in (0 : ℝ)..1, |a| * actualTimeCoefficientNorm (matrixMultiplicationPath T) s := by
      apply intervalIntegral.integral_congr
      intro s _
      have h : matrixMultiplicationPath (a • T) = a • matrixMultiplicationPath T :=
        (matrixMultiplicationPathCLM.map_smul a T)
      rw [h]
      simp only [actualTimeCoefficientNorm,ContinuousMap.smul_apply,norm_smul,Real.norm_eq_abs]
    _ = _ := intervalIntegral.integral_const_mul _ _

private theorem original_intrinsic_direction_time_secant
    (K : Representative) (g : IntrinsicGenerator K) (A H : SmoothConnection K)
    (s t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (i : Fin g.arity) :
    ‖(intrinsicHolonomyTuple g (affineLine A H t) z hz i : Matrix2) -
       (intrinsicHolonomyTuple g (affineLine A H s) z hz i : Matrix2)‖ ≤
      4 * |t-s| * sameOriginalDiskTimeMass K g H i z := by
  let Z : UnitDisk := ⟨z,hz⟩
  let B (c : ℝ) := actualOriginalDiskCurve K g (affineLine A H c) i Z
  let T := actualOriginalDiskCurve K g H i Z
  have hB (c : ℝ) (u : I) : B c u ∈ su2 := by
    simpa only [B,actualOriginalDiskCurve,curveCoefficientPath_apply,Z] using
      (affineLine A H c).property.1 (g.tori.curve i z u.val) (realCurveTangent (𝓡 3) (g.tori.curve i z) u.val)
  have hRead (c : ℝ) :
      (intrinsicHolonomyTuple g (affineLine A H c) z hz i : Matrix2) =
        (nonflatMatrixHolonomy (B c) (hB c) : Matrix2) := by
    unfold intrinsicHolonomyTuple curveHolonomy B actualOriginalDiskCurve <;> rfl
  have hDif : B s - B t = (s-t) • T := by
    apply ContinuousMap.ext
    intro u
    simp only [B,T,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      actualOriginalDiskCurve,curveCoefficientPath_apply,affineLine_eval]
    rw [sub_smul]
    abel
  have habs : |s-t| = |t-s| := abs_sub_comm _ _
  rw [hRead s,hRead t]
  have h := original_unitary_endpoint_difference_has_its_actual_operator_time_mass_bound (B s) (B t) (hB s) (hB t)
  rw [hDif,actual_operator_mass_smul,habs] at h
  simpa only [sameOriginalDiskTimeMass,dif_pos hz,Z,mul_assoc] using h

private theorem actual_disk_density_abs_bound (K : Representative) (g : IntrinsicGenerator K) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ z, ‖z‖ ≤ 1 → |g.disk_density.density z| ≤ d := by
  let disk := Metric.closedBall (0 : ℂ) 1
  have hm (z : ℂ) : z ∈ disk ↔ ‖z‖ ≤ 1 := by simp [disk,Metric.mem_closedBall,dist_zero_right]
  have h : ContinuousOn (fun z => |g.disk_density.density z|) disk := fun z hz =>
    (g.disk_density.smooth_at z ((hm z).1 hz)).continuousAt.abs.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h
  refine ⟨max 0 M, le_max_left _ _,fun z hz => ?_⟩
  have h' := hM z ((hm z).2 hz)
  rw [Real.norm_eq_abs, abs_abs] at h'
  exact h'.trans (le_max_right _ _)

/-- The signed scalar atom is globally Lipschitz only along actual compact smooth
 tests in the same physical norm, with weight independent of the smooth base. -/
theorem original_signed_disk_atom_has_absolute_compact_physical_first_secants
    (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)) (g : IntrinsicGenerator K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A H : SmoothConnection K), HasCompactSupport (testNormSquare ν H) →
        ∀ s t : ℝ,
          |intrinsicValue g (affineLine A H t) - intrinsicValue g (affineLine A H s)| ≤
            C * actualPhysicalTestL2 ν H * |t-s| := by
  obtain ⟨d, hd, hD⟩ := actual_disk_density_abs_bound K g
  obtain ⟨q, hq, hQ⟩ := actual_original_scalar_class_has_global_unitary_tuple_secants K g
  obtain ⟨b, hb, hB⟩ := total_direction_masses_controlled K g ν hν
  let disk := Metric.closedBall (0 : ℂ) 1
  let μD := (volume : Measure ℂ).restrict disk
  letI : IsFiniteMeasure μD := ⟨by
    dsimp only [μD]
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : ℂ) 1).measure_lt_top⟩
  have hOne : MemLp (fun _ : ℂ => (1 : ℝ)) 2 μD := memLp_const _
  let k := (eLpNorm (fun _ : ℂ => (1 : ℝ)) 2 μD).toReal
  let C := d * q * 4 * b * k
  have hC : 0 ≤ C := by dsimp [C,k]; positivity
  refine ⟨C,hC,?_⟩
  intro A H hH s t
  let X := totalDirectionalMass K g H
  obtain ⟨hX,hXB⟩ := hB H hH
  have hX' : MemLp X 2 μD := hX
  have hXb : (eLpNorm X 2 μD).toReal ≤ b * actualPhysicalTestL2 ν H := hXB
  let B (c : ℝ) := intrinsicIntegrand g (affineLine A H c)
  let a := d * q * 4 * |t-s|
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hBint (r : ℝ) : Integrable (B r) volume :=
    ((the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation
      K g 1 A (fun _ => H)).2.1 (fun _ => r)).1
  have hPoint (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖B t z - B s z‖ ≤ a * X z := by
    let U := intrinsicHolonomyTuple g (affineLine A H s) z hz
    let V := intrinsicHolonomyTuple g (affineLine A H t) z hz
    have h0 : 0 ≤ 4 * |t-s| * X z := by
      exact mul_nonneg (by positivity) (totalDirectionalMass_nonneg K g H z)
    have htup : ‖(fun i => (V i : Matrix2)) - (fun i => (U i : Matrix2))‖ ≤
        4 * |t-s| * X z := by
      apply (pi_norm_le_iff_of_nonneg h0).2
      intro i
      change ‖(V i : Matrix2) - (U i : Matrix2)‖ ≤ _
      exact (original_intrinsic_direction_time_secant K g A H s t z hz i).trans
        (mul_le_mul_of_nonneg_left (one_mass_le_total K g H z i) (by positivity))
    have hval := (hQ U V).trans (mul_le_mul_of_nonneg_left htup hq)
    change ‖intrinsicIntegrand g (affineLine A H t) z - intrinsicIntegrand g (affineLine A H s) z‖ ≤ _
    simp only [intrinsicIntegrand,dif_pos hz,← mul_sub,norm_mul,Real.norm_eq_abs]
    exact (mul_le_mul (hD z hz) hval (abs_nonneg _) (by positivity)).trans_eq (by dsimp [a]; ring)
  have hRow : ∀ᵐ z ∂μD, ‖B t z - B s z‖ ≤ a * X z :=
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun z hz =>
      hPoint z (by simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz)
  have hCut : disk.indicator (fun z => B t z - B s z) = fun z => B t z - B s z := by
    funext z
    by_cases hz : z ∈ disk
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hz' : ¬ ‖z‖ ≤ 1 := by simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz
      simp [B,intrinsicIntegrand,hz']
  have hXint : Integrable X μD := by
    have hf : X * (fun _ : ℂ => (1 : ℝ)) = X := by
      funext x
      change X x * 1 = X x
      exact mul_one _
    rw [← hf]
    exact hX'.integrable_mul hOne
  have hHolder : (∫ z, X z ∂μD) ≤ (eLpNorm X 2 μD).toReal * k := by
    simpa only [mul_one] using nonnegative_holder_real_lp_two μD X (fun _ => 1)
      hX' hOne (totalDirectionalMass_nonneg K g H) (fun _ => zero_le_one)
  unfold intrinsicValue
  change |(∫ z, B t z) - ∫ z, B s z| ≤ _
  rw [← integral_sub (hBint t) (hBint s), ← Real.norm_eq_abs, ← hCut,
    integral_indicator Metric.isClosed_closedBall.measurableSet]
  calc
    _ ≤ ∫ z, a * X z ∂μD := norm_integral_le_of_norm_le (hXint.const_mul a) hRow
    _ = a * ∫ z, X z ∂μD := integral_const_mul _ _
    _ ≤ a * ((eLpNorm X 2 μD).toReal * k) := mul_le_mul_of_nonneg_left hHolder ha
    _ ≤ a * ((b * actualPhysicalTestL2 ν H) * k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXb ENNReal.toReal_nonneg) ha
    _ = _ := by dsimp [C,a]; ring

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation

open scoped _root_.Topology
open private exact_param_hasSum_norm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation

private def actualFlatAxialParameter : ℝ →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)

private theorem actual_atom_derivative_on_compact_line {K : Representative}
    (g : IntrinsicGenerator K) (A H : SmoothConnection K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => intrinsicValue g (affineLine A H s))
      (deriv (fun s : ℝ => intrinsicValue g (affineLine A H s)) t) t := by
  have hD := (the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation
    K g 1 A (fun _ => H)).2.2.2.2
  have hAx (x : ℝ) : actualFlatAxialParameter x = fun _ : Fin 1 => x := by
    funext j
    rfl
  have ha : ContDiff ℝ 1 (fun s : ℝ => intrinsicValue g (affineLine A H s)) := by
    simpa only [Function.comp_def, affineLine,hAx] using hD.comp actualFlatAxialParameter.contDiff
  exact ((ha.differentiable (by norm_num)) t).hasDerivAt

/-- Bounds on the real original input atoms, not derivatives/smoothness of the
 full series, existence of a gradient, or any all-directions condition. -/
def ActualOriginalCompactFirstBudget {K : Representative} (ν : ℕ) (Q : WeightedFamily K) : Prop :=
  (∀ i A, |intrinsicValue (Q.generator i) A| ≤ Q.weight i) ∧
  (∀ i (A H : SmoothConnection K), HasCompactSupport (testNormSquare ν H) →
    ∀ s t : ℝ,
      |intrinsicValue (Q.generator i) (affineLine A H t) -
        intrinsicValue (Q.generator i) (affineLine A H s)| ≤
        Q.weight i * actualPhysicalTestL2 ν H * |t-s|)

def originalSignedCompactFirstRate {K : Representative} (Q : WeightedFamily K)
    (p : Perturbation) (A H : SmoothConnection K) (s : ℝ) : ℝ :=
  ∑' i : ℕ, coefficient Q p i *
    deriv (fun t : ℝ => intrinsicValue (Q.generator i) (affineLine A H t)) s

private theorem original_bounded_value_hasSum {K : Representative} (ν : ℕ)
    (Q : WeightedFamily K) (hQ : ActualOriginalCompactFirstBudget ν Q)
    (p : Perturbation) (A : SmoothConnection K) :
    HasSum (seriesTerm Q p A) (seriesValue Q p A) := by
  have hLen := exact_param_hasSum_norm p
  have hB (i : ℕ) : ‖seriesTerm Q p A i‖ ≤ ‖p i‖ := by
    rw [seriesTerm, norm_mul, Real.norm_eq_abs, coefficient, abs_div, abs_of_pos (Q.weight_pos i),
      Real.norm_eq_abs]
    calc
      _ ≤ |p i| / Q.weight i * Q.weight i :=
        mul_le_mul_of_nonneg_left (hQ.1 i A) (div_nonneg (abs_nonneg _) (Q.weight_pos i).le)
      _ = _ := by rw [div_mul_cancel₀ _ (Q.weight_pos i).ne', Real.norm_eq_abs]
  exact (Summable.of_norm_bounded hLen.summable hB).hasSum

/-- True convergence of the same full ℓ¹ derivative, with the actual atomic
 derivatives and a physical H bound. No finite-support restriction on p. -/
theorem original_fixed_family_has_its_actual_compact_test_first_series_derivative {K : Representative}
    (ν : ℕ) (Q : WeightedFamily K) (hQ : ActualOriginalCompactFirstBudget ν Q)
    (p : Perturbation) (A H : SmoothConnection K) (hH : HasCompactSupport (testNormSquare ν H))
    (s : ℝ) :
    HasDerivAt (fun t : ℝ => seriesValue Q p (affineLine A H t))
      (originalSignedCompactFirstRate Q p A H s) s ∧
    Summable (fun i : ℕ => |coefficient Q p i *
      deriv (fun t : ℝ => intrinsicValue (Q.generator i) (affineLine A H t)) s|) ∧
    (∑' i : ℕ, |coefficient Q p i *
      deriv (fun t : ℝ => intrinsicValue (Q.generator i) (affineLine A H t)) s|) ≤
        actualPhysicalTestL2 ν H * ‖p‖ := by
  let f (i : ℕ) (t : ℝ) := seriesTerm Q p (affineLine A H t) i
  let F (t : ℝ) := seriesValue Q p (affineLine A H t)
  let d := actualPhysicalTestL2 ν H
  let b (i : ℕ) := d * ‖p i‖
  let k (i : ℕ) := coefficient Q p i *
    deriv (fun t : ℝ => intrinsicValue (Q.generator i) (affineLine A H t)) s
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hb : HasSum b (d * ‖p‖) := (exact_param_hasSum_norm p).mul_left d
  have ha (i : ℕ) : HasDerivAt (f i) (k i) s :=
    (actual_atom_derivative_on_compact_line (Q.generator i) A H s).const_mul _
  have ha' (i : ℕ) : Tendsto (slope (f i) s) (𝓝[≠] s) (𝓝 (k i)) := (ha i).tendsto_slope
  have hS (t : ℝ) : HasSum (fun i => f i t) (F t) :=
    original_bounded_value_hasSum ν Q hQ p (affineLine A H t)
  have hSlope (t : ℝ) : HasSum (fun i => slope (f i) s t) (slope F s t) := by
    simpa only [slope, smul_eq_mul, vsub_eq_sub] using ((hS t).sub (hS s)).mul_left (t-s)⁻¹
  have hNo : ∀ᶠ t in 𝓝[≠] s, t ≠ s := by
    filter_upwards [self_mem_nhdsWithin] with t ht using ht
  have hDom : ∀ᶠ t in 𝓝[≠] s, ∀ i : ℕ, ‖slope (f i) s t‖ ≤ b i := by
    filter_upwards [hNo] with t hts i
    have hz : |t-s| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hts)
    rw [slope, smul_eq_mul, vsub_eq_sub, norm_mul,Real.norm_eq_abs, abs_inv, Real.norm_eq_abs]
    have hB : |f i t - f i s| ≤ |p i| * d * |t-s| := by
      dsimp [f,seriesTerm]
      rw [← mul_sub,abs_mul,coefficient,abs_div,abs_of_pos (Q.weight_pos i)]
      calc
        _ ≤ |p i| / Q.weight i * (Q.weight i * d * |t-s|) :=
          mul_le_mul_of_nonneg_left (hQ.2 i A H hH s t) (div_nonneg (abs_nonneg _) (Q.weight_pos i).le)
        _ = _ := by
          rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (Q.weight_pos i).ne']
    calc
      _ ≤ |t-s|⁻¹ * (|p i| * d * |t-s|) :=
        mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (abs_nonneg _))
      _ = d * |p i| := by
        calc
          _ = (|t-s|⁻¹ * |t-s|) * (d * |p i|) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hz,one_mul]
      _ = b i := congrArg (fun x : ℝ => d * x) (Real.norm_eq_abs (p i)).symm
  have hEnd : Tendsto (slope F s) (𝓝[≠] s) (𝓝 (∑' i : ℕ, k i)) :=
    (tendsto_tsum_of_dominated_convergence hb.summable ha' hDom).congr'
      (Filter.Eventually.of_forall fun t => (hSlope t).tsum_eq)
  have hLimBound (i : ℕ) : |k i| ≤ b i := by
    rw [← Real.norm_eq_abs]
    exact le_of_tendsto (ha' i).norm (hDom.mono (fun t ht => ht i))
  have hAbs : Summable (fun i => |k i|) :=
    Summable.of_nonneg_of_le (fun i => abs_nonneg (k i)) hLimBound hb.summable
  exact ⟨(hasDerivAt_iff_tendsto_slope).2 hEnd,hAbs,
    (hAbs.tsum_le_tsum hLimBound hb.summable).trans_eq hb.tsum_eq⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open KnotHolonomy.Dots.Development
open BoundaryTransport FixedConeBridge GaugeGeometry HolonomyPerturbation ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.FullContracts20261013
open BoundaryOrbifoldSobolev CobordismPerturbations FloerCriticalContracts FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
open scoped InnerProductSpace _root_.Topology

open private compactNativeAdd compactNativeSmul compactNative_readout_add compactNative_readout_smul
  compactCoreZero actualCompactNativeL2Readout_ae actual_compact_core_reads_matrix
  dense_original_compact_inclusion actual_compact_metric_dominates_physical_read_norm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian
open private divisorTransferLinear divisorTransferLinear_bound coefficient_divisorTransfer seriesValue_divisorTransfer from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
open KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
open private prefix_converges_in_the_original_parameter from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation

/-- Actual first read of the full perturbation subtracts in the same ℓ¹
catalogue. The right side is the true physical test norm, not a higher jet. -/
theorem actual_original_compact_first_rate_has_its_exact_parameter_tail {K : Representative}
    (ν : ℕ) (Q : WeightedFamily K) (hQ : ActualOriginalCompactFirstBudget ν Q)
    (p p' : Perturbation) (A H : SmoothConnection K) (hH : HasCompactSupport (testNormSquare ν H))
    (s : ℝ) :
    |originalSignedCompactFirstRate Q p A H s - originalSignedCompactFirstRate Q p' A H s| ≤
      actualPhysicalTestL2 ν H * ‖p-p'‖ := by
  let d i := deriv (fun t : ℝ => intrinsicValue (Q.generator i) (affineLine A H t)) s
  let f (q : Perturbation) (i : ℕ) := coefficient Q q i * d i
  have hf (q : Perturbation) : Summable (fun i => ‖f q i‖) := by
    simpa only [f,d,Real.norm_eq_abs] using
      (original_fixed_family_has_its_actual_compact_test_first_series_derivative ν Q hQ q A H hH s).2.1
  have hS (q : Perturbation) : Summable (f q) := (hf q).of_norm
  have hDiff : (fun i => f p i - f p' i) = f (p-p') := by
    funext i
    change coefficient Q p i * d i - coefficient Q p' i * d i =
      coefficient Q (p-p') i * d i
    rw [← sub_mul]
    congr 1
    change p i / Q.weight i - p' i / Q.weight i = (p-p') i / Q.weight i
    have he : (p-p') i = p i - p' i :=
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i).map_sub p p'
    exact (sub_div (p i) (p' i) (Q.weight i)).symm.trans
      (congrArg (fun x : ℝ => x / Q.weight i) he).symm
  change |(∑' i,f p i) - (∑' i,f p' i)| ≤ _
  rw [← (hS p).tsum_sub (hS p'),hDiff,← Real.norm_eq_abs]
  calc
    _ ≤ ∑' i, ‖f (p-p') i‖ := norm_tsum_le_tsum_norm (hf _)
    _ ≤ _ := by simpa only [f,d,Real.norm_eq_abs] using
      (original_fixed_family_has_its_actual_compact_test_first_series_derivative
        ν Q hQ (p-p') A H hH s).2.2

theorem the_same_original_coefficient_prefix_has_its_actual_compact_first_rate_limit
    {K : Representative} (ν : ℕ) (Q : WeightedFamily K)
    (hQ : ActualOriginalCompactFirstBudget ν Q) (p : Perturbation)
    (A H : SmoothConnection K) (hH : HasCompactSupport (testNormSquare ν H)) (s : ℝ) :
    let cut := originalCoefficientPrefix p
    (∀ m : ℕ,
      |originalSignedCompactFirstRate Q p A H s -
        originalSignedCompactFirstRate Q (cut m) A H s| ≤
          actualPhysicalTestL2 ν H * ‖p-cut m‖) ∧
    Tendsto (fun m => originalSignedCompactFirstRate Q (cut m) A H s) atTop
      (𝓝 (originalSignedCompactFirstRate Q p A H s)) := by
  intro cut
  have hh (m : ℕ) := actual_original_compact_first_rate_has_its_exact_parameter_tail
    ν Q hQ p (cut m) A H hH s
  refine ⟨hh,?_⟩
  have hp : Tendsto cut atTop (𝓝 p) := prefix_converges_in_the_original_parameter p
  have hn : Tendsto (fun m => ‖p-cut m‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x := p)).sub hp).norm
  have hm : Tendsto (fun m => actualPhysicalTestL2 ν H * ‖p-cut m‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hn.const_mul (actualPhysicalTestL2 ν H)
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero (fun _ => dist_nonneg) (fun m => by rw [Real.dist_eq,abs_sub_comm]; exact hh m) hm

private theorem original_atom_derivative_is_its_finite_affine_read {K : Representative}
    (g : IntrinsicGenerator K) (A H : SmoothConnection K)
    {m : ℕ} (V : Fin m → SmoothConnection K) (c : Fin m → ℝ)
    (hH : ∀ p v, H.val p v = ∑ j : Fin m, c j • (V j).val p v) :
    deriv (fun t : ℝ => intrinsicValue g (affineLine A H t)) 0 =
      fderiv ℝ (fun a : Fin m → ℝ => intrinsicValue g (affineConnection A V a)) 0 c := by
  let f (a : Fin m → ℝ) := intrinsicValue g (affineConnection A V a)
  have hAtom := (the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation K g m A V).2.2.1 0
  have hF : HasFDerivAt f (fderiv ℝ f 0) 0 := hAtom.differentiableAt.hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => t • c) c 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const c)
  have hDer := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF hγ (by simp)
  have hEq (t : ℝ) : affineConnection A V (t • c) = affineLine A H t := by
    apply Subtype.ext
    funext p
    apply ContinuousLinearMap.ext
    intro u
    rw [affineLine_eval,hH]
    change affineTangentForm (𝓡 3) A.val (fun j => (V j).val) (t • c) p u =
      A.val p u + t • ∑ j : Fin m, c j • (V j).val p u
    simp only [affineTangentForm_apply,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
  exact ((hDer.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    congrArg (intrinsicValue g) (hEq t).symm)).deriv)

private theorem original_atom_first_add_compact {K : Representative}
    (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (g : IntrinsicGenerator K) (A : SmoothConnection K)
    (H W : NativeCompactDirection K ν) :
    deriv (fun t : ℝ => intrinsicValue g (affineLine A (compactNativeAdd ν hν H W).1 t)) 0 =
      deriv (fun t : ℝ => intrinsicValue g (affineLine A H.1 t)) 0 +
      deriv (fun t : ℝ => intrinsicValue g (affineLine A W.1 t)) 0 := by
  let V : Fin 2 → SmoothConnection K := ![H.1,W.1]
  let c : Fin 2 → ℝ := ![1,0]
  let d : Fin 2 → ℝ := ![0,1]
  have hC (p : Complement K) (u : TangentSpace (𝓡 3) p) :
      H.1.val p u = ∑ j : Fin 2, c j • (V j).val p u := by
    simp [V,c,Fin.sum_univ_two]
  have hD (p : Complement K) (u : TangentSpace (𝓡 3) p) :
      W.1.val p u = ∑ j : Fin 2, d j • (V j).val p u := by
    simp [V,d,Fin.sum_univ_two]
  have hS (p : Complement K) (u : TangentSpace (𝓡 3) p) :
      (compactNativeAdd ν hν H W).1.val p u = ∑ j : Fin 2, (c + d) j • (V j).val p u := by
    change (affineLine H.1 W.1 1).val p u = _
    rw [affineLine_eval]
    simp [V,c,d,Fin.sum_univ_two,Pi.add_apply]
  rw [original_atom_derivative_is_its_finite_affine_read g A _ V (c+d) hS,
      original_atom_derivative_is_its_finite_affine_read g A H.1 V c hC,
      original_atom_derivative_is_its_finite_affine_read g A W.1 V d hD, map_add]

open private scaleConnection scaleConnection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

private theorem original_atom_first_smul_compact {K : Representative}
    (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (g : IntrinsicGenerator K) (A : SmoothConnection K)
    (c : ℝ) (H : NativeCompactDirection K ν) :
    deriv (fun t : ℝ => intrinsicValue g (affineLine A (compactNativeSmul ν hν c H).1 t)) 0 =
      c * deriv (fun t : ℝ => intrinsicValue g (affineLine A H.1 t)) 0 := by
  let V : Fin 1 → SmoothConnection K := fun _ => H.1
  let b : Fin 1 → ℝ := fun _ => (1 : ℝ)
  have hB (p : Complement K) (u : TangentSpace (𝓡 3) p) :
      H.1.val p u = ∑ j : Fin 1, b j • (V j).val p u := by simp [V,b,Fin.sum_univ_one]
  have hC (p : Complement K) (u : TangentSpace (𝓡 3) p) :
      (compactNativeSmul ν hν c H).1.val p u = ∑ j : Fin 1, (c • b) j • (V j).val p u := by
    change (scaleConnection (fun _ => c) contMDiff_const H.1).val p u = _
    rw [scaleConnection_apply]
    simp [V,b,Fin.sum_univ_one,Pi.smul_apply,smul_eq_mul]
  rw [original_atom_derivative_is_its_finite_affine_read g A _ V (c • b) hC,
      original_atom_derivative_is_its_finite_affine_read g A H.1 V b hB, map_smul, smul_eq_mul]

private theorem original_first_parameter_pair_add {K : Representative}
    (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (Q : WeightedFamily K)
    (hQ : ActualOriginalCompactFirstBudget ν Q) (p : Perturbation) (A : SmoothConnection K)
    (H W : NativeCompactDirection K ν) :
    originalSignedCompactFirstRate Q p A (compactNativeAdd ν hν H W).1 0 =
      originalSignedCompactFirstRate Q p A H.1 0 +
      originalSignedCompactFirstRate Q p A W.1 0 := by
  have hS (D : NativeCompactDirection K ν) :
      Summable (fun i => coefficient Q p i *
        deriv (fun t : ℝ => intrinsicValue (Q.generator i) (affineLine A D.1 t)) 0) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using
      (original_fixed_family_has_its_actual_compact_test_first_series_derivative ν Q hQ p A D.1 D.2 0).2.1
  unfold originalSignedCompactFirstRate
  rw [← (hS H).tsum_add (hS W)]
  apply tsum_congr
  intro i
  rw [original_atom_first_add_compact ν hν (Q.generator i) A H W, mul_add]

private theorem original_first_parameter_pair_smul {K : Representative}
    (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (Q : WeightedFamily K) (p : Perturbation) (A : SmoothConnection K)
    (c : ℝ) (H : NativeCompactDirection K ν) :
    originalSignedCompactFirstRate Q p A (compactNativeSmul ν hν c H).1 0 =
      c * originalSignedCompactFirstRate Q p A H.1 0 := by
  unfold originalSignedCompactFirstRate
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [original_atom_first_smul_compact ν hν (Q.generator i) A c H]
  ring

/-- The normalizing cone measure and same old test readout are literal. The
reference R belongs to the existing Core 0 readout, never to the arbitrary A
where the original functional is differentiated. -/
def ActualOriginalCompactFirstRead {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R : SmoothConnection K)
    (Q : WeightedFamily K) (p : Perturbation) (A : SmoothConnection K)
    (G : L2Tangent K ν ell hν.ne' R 0) : Prop :=
  ∀ W : NativeCompactDirection K ν,
    ⟪(G : FixedCone.H K (ν : ℝ)), actualCompactNativeL2Readout ν ell hν.ne' R W⟫_ℝ =
      originalSignedCompactFirstRate Q p A W.1 0

theorem original_fixed_family_has_its_unique_actual_compact_closure_first_pair
    {K : Representative} (ν ell : ℕ) (hν : 0 < (ν : ℝ))
    (R A : SmoothConnection K) (Q : WeightedFamily K)
    (hQ : ActualOriginalCompactFirstBudget ν Q) (p : Perturbation) :
    ∃! G : L2Tangent K ν ell hν.ne' R 0,
      ‖G‖ ≤ ‖p‖ ∧ ActualOriginalCompactFirstRead ν ell hν R Q p A G := by
  classical
  let S := actualCompactNativeTestSubmodule ν ell hν.ne' R
  let U := l2TangentSubmodule K ν ell hν.ne' R 0
  let e := actualCompactNativeL2Readout ν ell hν.ne' R
  have hCl := actual_compact_test_closure_is_same_original_physical_tangent_zero ν ell hν.ne' R
  have hSU : S ≤ U := by
    change actualCompactNativeTestSubmodule ν ell hν.ne' R ≤ l2TangentSubmodule K ν ell hν.ne' R 0
    rw [← hCl]
    exact Submodule.le_topologicalClosure _
  let emb : S →ₗ[ℝ] U := Submodule.inclusion hSU
  have hDense : DenseRange emb := dense_original_compact_inclusion ν ell hν.ne' R hSU
  letI : CompleteSpace U := (show IsClosed (U : Set (FixedCone.H K (ν : ℝ))) from isClosed_closure).completeSpace_coe
  let δ (W : NativeCompactDirection K ν) := originalSignedCompactFirstRate Q p A W.1 0
  have hAdd (X Y : NativeCompactDirection K ν) : δ (compactNativeAdd ν hν.ne' X Y) = δ X + δ Y :=
    original_first_parameter_pair_add ν hν.ne' Q hQ p A X Y
  have hSmul (c : ℝ) (X : NativeCompactDirection K ν) : δ (compactNativeSmul ν hν.ne' c X) = c * δ X :=
    original_first_parameter_pair_smul ν hν.ne' Q p A c X
  have hB (W : NativeCompactDirection K ν) : ‖δ W‖ ≤ ‖p‖ * ‖e W‖ := by
    let k i := coefficient Q p i *
      deriv (fun t : ℝ => intrinsicValue (Q.generator i) (affineLine A W.1 t)) 0
    obtain ⟨_,hs,hBound⟩ := original_fixed_family_has_its_actual_compact_test_first_series_derivative ν Q hQ p A W.1 W.2 0
    have hn : Summable (fun i => ‖k i‖) := by simpa only [k,Real.norm_eq_abs] using hs
    calc
      _ ≤ ∑' i, |k i| := by simpa only [δ,originalSignedCompactFirstRate,k,Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
      _ ≤ actualPhysicalTestL2 ν W.1 * ‖p‖ := hBound
      _ ≤ ‖p‖ * ‖e W‖ := by
        rw [mul_comm (actualPhysicalTestL2 ν W.1)]
        exact mul_le_mul_of_nonneg_left (actual_compact_metric_dominates_physical_read_norm ν ell hν R W) (norm_nonneg _)
  have hEq (W Z : NativeCompactDirection K ν) (h : e W = e Z) : δ W = δ Z := by
    let D := compactNativeAdd ν hν.ne' W (compactNativeSmul ν hν.ne' (-1) Z)
    have hZero : e D = 0 := by
      simp only [D,e,compactNative_readout_add,compactNative_readout_smul,neg_smul,one_smul]
      change e W + -(e Z) = 0
      rw [h,add_neg_cancel]
    have hBD := hB D
    rw [hZero,norm_zero,mul_zero,norm_le_zero_iff] at hBD
    have hδ : δ D = δ W - δ Z := by simp only [D,hAdd,hSmul,neg_mul,one_mul,sub_eq_add_neg]
    exact sub_eq_zero.mp (hδ.symm.trans hBD)
  let get (x : S) : NativeCompactDirection K ν := Classical.choose x.property
  have hGet (x : S) : e (get x) = x.val := Classical.choose_spec x.property
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun x => δ (get x)
      map_add' := by
        intro x y
        rw [← hAdd]
        apply hEq
        rw [hGet]
        change x.val + y.val = e (compactNativeAdd ν hν.ne' (get x) (get y))
        rw [show e (compactNativeAdd ν hν.ne' (get x) (get y)) = e (get x) + e (get y)
          from compactNative_readout_add ν ell hν.ne' R _ _, hGet,hGet]
      map_smul' := by
        intro c x
        change δ (get (c • x)) = c * δ (get x)
        rw [← hSmul]
        apply hEq
        rw [hGet]
        change c • x.val = e (compactNativeSmul ν hν.ne' c (get x))
        rw [show e (compactNativeSmul ν hν.ne' c (get x)) = c • e (get x)
          from compactNative_readout_smul ν ell hν.ne' R c _,hGet] }
  have hL (x : S) : ‖L x‖ ≤ ‖p‖ * ‖emb x‖ := by
    change ‖δ (get x)‖ ≤ ‖p‖ * ‖x.val‖
    rw [← hGet x]
    exact hB (get x)
  let F : U →L[ℝ] ℝ := L.extendOfNorm emb
  let G : U := (InnerProductSpace.toDual ℝ U).symm F
  have hg : ‖G‖ ≤ ‖p‖ := by
    rw [show ‖G‖ = ‖F‖ from (InnerProductSpace.toDual ℝ U).symm.norm_map F]
    exact LinearMap.opNorm_extendOfNorm_le hDense (norm_nonneg _) hL
  have hRead : ActualOriginalCompactFirstRead ν ell hν R Q p A G := by
    intro W
    let x : S := ⟨e W,⟨W,rfl⟩⟩
    have hFX : F (emb x) = δ W := by
      rw [show F (emb x) = L x from LinearMap.extendOfNorm_eq hDense ⟨‖p‖,hL⟩ x]
      change δ (get x) = δ W
      exact hEq (get x) W (hGet x)
    change ⟪G,emb x⟫_ℝ = _
    rw [show ⟪G,emb x⟫_ℝ = F (emb x) from InnerProductSpace.toDual_symm_apply, hFX]
  refine ⟨G,⟨hg,hRead⟩,?_⟩
  intro G' hG'
  let δG : U := G' - G
  let f : U →L[ℝ] ℝ := innerSL ℝ δG
  have hAll : Set.range emb ⊆ {x : U | f x = 0} := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨W,hW⟩ := x.property
    change ⟪((G' - G : U) : FixedCone.H K (ν : ℝ)), (x : FixedCone.H K (ν : ℝ))⟫_ℝ = 0
    rw [Submodule.coe_sub,inner_sub_left,← hW,hG'.2 W,hRead W,sub_self]
  have hClosed : IsClosed {x : U | f x = 0} := isClosed_eq f.continuous continuous_const
  have hδ : f δG = 0 := closure_minimal hAll hClosed (hDense δG)
  change ⟪δG,δG⟫_ℝ = 0 at hδ
  rw [real_inner_self_eq_norm_sq] at hδ
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg δG] : ‖δG‖ = 0))

/-- Original physical sign retaining every slot in its original complement
 frame. The measurable representative is consumed only under its integrals. -/
def originalWeakFirstTraceDensity {K : Representative} (ν : ℕ)
    (G : FixedCone.H K (ν : ℝ)) (W : SmoothConnection K) (p : Complement K) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin 3,
    (Matrix.trace (SU2HilbertTrace.toMatrix (G p i.succ) *
      W.val p (patchedConeFrame K (ν : ℝ) 1 p i))).re

theorem original_compact_test_inner_is_its_actual_signed_trace_integral {K : Representative}
    (ν ell : ℕ) (hν : (ν : ℝ) ≠ 0) (R : SmoothConnection K)
    (G : FixedCone.H K (ν : ℝ)) (W : NativeCompactDirection K ν) :
    Integrable (originalWeakFirstTraceDensity ν G W.1) (patchedConeMeasure K (ν : ℝ)) ∧
      ⟪G,actualCompactNativeL2Readout ν ell hν R W⟫_ℝ =
        ∫ p, originalWeakFirstTraceDensity ν G W.1 p ∂patchedConeMeasure K (ν : ℝ) := by
  let H := actualCompactNativeL2Readout ν ell hν R W
  have he := actualCompactNativeL2Readout_ae ν ell hν R W
  have hTrace : (fun p => ⟪G p,H p⟫_ℝ) =ᵐ[patchedConeMeasure K (ν : ℝ)]
      originalWeakFirstTraceDensity ν G W.1 := by
    filter_upwards [he] with x hx
    change ⟪G x,H x⟫_ℝ = _
    let B := (compactCoreZero ν ell hν R W).val
    let Hx := fieldCoordinates K (ν : ℝ) 1 (nativePerturbationField K B) x
    have h0 : Hx (0 : Fin 4) = (0 : HilbertSU2) := rfl
    have hs (i : Fin 3) : Hx i.succ = B x (patchedConeFrame K (ν : ℝ) 1 x i) := by
      fin_cases i <;> rfl
    rw [show H x = Hx from hx,PiLp.inner_apply,Fin.sum_univ_succ,h0,inner_zero_right,zero_add]
    simp only [hs,originalWeakFirstTraceDensity,inner_eq_neg_half_trace,← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← actual_compact_core_reads_matrix ν ell hν R W]
    rfl
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) G H).congr hTrace,
    (L2.inner_def G H).trans (integral_congr_ae hTrace)⟩

open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative

private theorem original_signed_disk_total_value_uniform_bound (K : Representative)
    (g : IntrinsicGenerator K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A, |intrinsicValue g A| ≤ C := by
  obtain ⟨q,hq,hQ⟩ := actual_original_scalar_class_has_global_unitary_tuple_secants K g
  obtain ⟨d,hd,hD⟩ := actual_disk_density_abs_bound K g
  let disk := Metric.closedBall (0 : ℂ) 1
  let μD := (volume : Measure ℂ).restrict disk
  letI : IsFiniteMeasure μD := ⟨by
    dsimp only [μD]
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : ℂ) 1).measure_lt_top⟩
  let J : Fin g.arity → SU2 := fun _ => 1
  let M : ℝ := |g.class_function.scalar J| + 2 * q
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (by positivity)
  have hb (V : Fin g.arity → SU2) : |g.class_function.scalar V| ≤ M := by
    have hh : ‖(fun i => (V i : Matrix2)) - (fun i => (J i : Matrix2))‖ ≤ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).2 fun i => ?_
      change ‖(V i : Matrix2) - (J i : Matrix2)‖ ≤ 2
      exact (norm_sub_le _ _).trans ((add_le_add (actual_su2_norm_le_one (V i))
        (actual_su2_norm_le_one (J i))).trans_eq (by norm_num))
    calc
      _ = |g.class_function.scalar V - g.class_function.scalar J + g.class_function.scalar J| := by rw [sub_add_cancel]
      _ ≤ |g.class_function.scalar V - g.class_function.scalar J| + |g.class_function.scalar J| := abs_add_le _ _
      _ ≤ q * 2 + |g.class_function.scalar J| := add_le_add
        ((hQ J V).trans (mul_le_mul_of_nonneg_left hh hq)) le_rfl
      _ = M := by dsimp [M]; ring
  have hConst : Integrable (fun _ : ℂ => d*M) μD := integrable_const _
  let C := ∫ z : ℂ, d*M ∂μD
  have hC : 0 ≤ C := integral_nonneg fun _ => mul_nonneg hd hM
  refine ⟨C,hC,?_⟩
  intro A
  let f := intrinsicIntegrand g A
  have hf : disk.indicator f = f := by
    funext z
    by_cases hz : z ∈ disk
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      have hz' : ¬ ‖z‖ ≤ 1 := by simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz
      simp [f,intrinsicIntegrand,hz']
  have hnorm : ∀ᵐ z ∂μD, ‖f z‖ ≤ d*M :=
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun z hz => by
      have hz' : ‖z‖ ≤ 1 := by simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz
      simp only [f,intrinsicIntegrand,dif_pos hz',norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (hD z hz') (hb _) (abs_nonneg _) hd
  change |∫ z, f z| ≤ C
  rw [← Real.norm_eq_abs,← hf,integral_indicator Metric.isClosed_closedBall.measurableSet]
  exact norm_integral_le_of_norm_le hConst hnorm

/-- One enlargement of the weights on exactly the same geometric catalogue,
 fixed before all connections, compact tests and full ℓ¹ parameters. -/
theorem one_same_original_catalogue_has_its_absolute_compact_first_weights
    (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)) (P : WeightedFamily K) :
    ∃ Q : WeightedFamily K, Q.generator = P.generator ∧
      (∀ i, P.weight i ≤ Q.weight i) ∧ ActualOriginalCompactFirstBudget ν Q := by
  choose V hV hval using fun i => original_signed_disk_total_value_uniform_bound K (P.generator i)
  choose D hD hd using fun i => original_signed_disk_atom_has_absolute_compact_physical_first_secants K ν hν (P.generator i)
  let Q : WeightedFamily K := ⟨P.generator, fun i => max (P.weight i) (max (V i) (D i)),
    fun i => (P.weight_pos i).trans_le (le_max_left _ _)⟩
  have hv (i : ℕ) : V i ≤ Q.weight i := (le_max_left _ _).trans (le_max_right _ _)
  have hd' (i : ℕ) : D i ≤ Q.weight i := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Q,rfl,fun i => le_max_left _ _,⟨fun i A => (hval i A).trans (hv i),?_⟩⟩
  intro i A H hH s t
  exact (hd i A H hH s t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hd' i) ENNReal.toReal_nonneg) (abs_nonneg _))

theorem the_original_fixed_and_transition_values_have_their_actual_weak_first_slice_pair
    {K : Representative} (D : CobordismPerturbations.Data K) (side : Bool)
    (ν ell : ℕ) (hν : 0 < (ν : ℝ))
    (R A : SmoothConnection (ASDGeometry.endKnot (K := K) side))
    (hQ : ActualOriginalCompactFirstBudget ν (D.family side)) (r : ℝ)
    (W : NativeCompactDirection (ASDGeometry.endKnot (K := K) side) ν) :
    ∃ Gf Gt : L2Tangent (ASDGeometry.endKnot (K := K) side) ν ell hν.ne' R 0,
      let G := D.cutoff side r • Gf + D.bump side r • Gt
      let e := actualCompactNativeL2Readout ν ell hν.ne' R W
      let μ := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (ν : ℝ)
      let row := fun x => D.cutoff side r * originalWeakFirstTraceDensity ν Gf.val W.1 x +
        D.bump side r * originalWeakFirstTraceDensity ν Gt.val W.1 x
      ‖Gf‖ ≤ ‖D.fixed side‖ ∧ ‖Gt‖ ≤ ‖D.transition side‖ ∧
      Integrable row μ ∧
      HasDerivAt (fun t : ℝ => D.sliceFunctional side r (affineLine A W.1 t))
        (∫ x, row x ∂μ) 0 ∧
      ⟪G.val,e⟫_ℝ = ∫ x, row x ∂μ ∧
      ⟪((2 * Real.pi ^ 2 : ℝ) • G.val),e⟫_ℝ =
        (2 * Real.pi ^ 2) * (∫ x, row x ∂μ) := by
  obtain ⟨Gf,⟨hGf,hPf⟩,_⟩ := original_fixed_family_has_its_unique_actual_compact_closure_first_pair
    ν ell hν R A (D.family side) hQ (D.fixed side)
  obtain ⟨Gt,⟨hGt,hPt⟩,_⟩ := original_fixed_family_has_its_unique_actual_compact_closure_first_pair
    ν ell hν R A (D.family side) hQ (D.transition side)
  refine ⟨Gf,Gt,?_⟩
  intro G e μ row
  obtain ⟨hIf,hLf⟩ := original_compact_test_inner_is_its_actual_signed_trace_integral ν ell hν.ne' R Gf.val W
  obtain ⟨hIt,hLt⟩ := original_compact_test_inner_is_its_actual_signed_trace_integral ν ell hν.ne' R Gt.val W
  have hReadf : originalSignedCompactFirstRate (D.family side) (D.fixed side) A W.1 0 =
      ∫ p, originalWeakFirstTraceDensity ν Gf.val W.1 p ∂μ := (hPf W).symm.trans hLf
  have hReadt : originalSignedCompactFirstRate (D.family side) (D.transition side) A W.1 0 =
      ∫ p, originalWeakFirstTraceDensity ν Gt.val W.1 p ∂μ := (hPt W).symm.trans hLt
  have hR :
      (∫ x, row x ∂μ) = D.cutoff side r * (∫ p, originalWeakFirstTraceDensity ν Gf.val W.1 p ∂μ) +
        D.bump side r * (∫ p, originalWeakFirstTraceDensity ν Gt.val W.1 p ∂μ) := by
    dsimp only [row]
    rw [integral_add (hIf.const_mul _) (hIt.const_mul _),integral_const_mul,integral_const_mul]
  have hPair : ⟪G.val,e⟫_ℝ = ∫ x, row x ∂μ := by
    change ⟪D.cutoff side r • Gf.val + D.bump side r • Gt.val,e⟫_ℝ = _
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hR,hLf,hLt]
  refine ⟨hGf,hGt,(hIf.const_mul _).add (hIt.const_mul _),?_,hPair,?_⟩
  · have p₁ := (original_fixed_family_has_its_actual_compact_test_first_series_derivative ν
      (D.family side) hQ (D.fixed side) A W.1 W.2 0).1
    have p₂ := (original_fixed_family_has_its_actual_compact_test_first_series_derivative ν
      (D.family side) hQ (D.transition side) A W.1 W.2 0).1
    rw [hReadf] at p₁
    rw [hReadt] at p₂
    rw [hR]
    exact (p₁.const_mul (D.cutoff side r)).add (p₂.const_mul (D.bump side r))
  · rw [real_inner_smul_left,hPair]

/-- Genuine first-only original interface: per-atom same-family bounds, before
all smooth base connections and all full ℓ¹ perturbations. No all-directions
regularity, smooth representative, or completed Floer package carries in. -/
def ExpectedWholeB2882FirstCompactWeak : Prop :=
  ∀ (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ))
    (P : WeightedFamily K),
    ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation),
      Q.generator = P.generator ∧ (∀ i, P.weight i ≤ Q.weight i) ∧
      ActualOriginalCompactFirstBudget ν Q ∧
      ‖T‖ ≤ 1 ∧ (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
      (∀ p A, seriesValue P (T p) A = seriesValue Q p A) ∧
      ∀ (ell : ℕ) (R A : SmoothConnection K) (p : Perturbation),
        ∃! G : L2Tangent K ν ell hν.ne' R 0, ‖G‖ ≤ ‖p‖ ∧
          ∀ W : NativeCompactDirection K ν,
            let e := actualCompactNativeL2Readout ν ell hν.ne' R W
            let μ := patchedConeMeasure K (ν : ℝ)
            Integrable (originalWeakFirstTraceDensity ν G.val W.1) μ ∧
            ⟪G.val,e⟫_ℝ = (∫ x, originalWeakFirstTraceDensity ν G.val W.1 x ∂μ) ∧
            HasDerivAt (fun t : ℝ => seriesValue Q p (affineLine A W.1 t))
              (∫ x, originalWeakFirstTraceDensity ν G.val W.1 x ∂μ) 0 ∧
            HasDerivAt (fun t : ℝ => seriesValue P (T p) (affineLine A W.1 t))
              (∫ x, originalWeakFirstTraceDensity ν G.val W.1 x ∂μ) 0

theorem the_original_same_catalogue_has_its_full_compact_weak_first_variation :
    ExpectedWholeB2882FirstCompactWeak := by
  intro K ν hν P
  obtain ⟨Q,hSame,hL,hBudget⟩ := one_same_original_catalogue_has_its_absolute_compact_first_weights K ν hν P
  let T := divisorTransfer P Q hL
  have hNorm : ‖T‖ ≤ 1 := (divisorTransferLinear P Q hL).mkContinuous_norm_le zero_le_one
    (divisorTransferLinear_bound P Q hL)
  refine ⟨Q,T,hSame,hL,hBudget,hNorm,coefficient_divisorTransfer P Q hL,
    seriesValue_divisorTransfer P Q hSame hL,?_⟩
  intro ell R A p
  obtain ⟨G,⟨hG,hRead⟩,hUni⟩ := original_fixed_family_has_its_unique_actual_compact_closure_first_pair
    ν ell hν R A Q hBudget p
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · intro W e μ
    obtain ⟨hI,he⟩ := original_compact_test_inner_is_its_actual_signed_trace_integral ν ell hν.ne' R G.val W
    have hD : HasDerivAt (fun t : ℝ => seriesValue Q p (affineLine A W.1 t))
        (∫ x, originalWeakFirstTraceDensity ν G.val W.1 x ∂μ) 0 := by
      rw [← he,hRead W]
      exact (original_fixed_family_has_its_actual_compact_test_first_series_derivative ν Q hBudget
        p A W.1 W.2 0).1
    exact ⟨hI,he,hD,hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      seriesValue_divisorTransfer P Q hSame hL p (affineLine A W.1 t))⟩
  · intro U hU
    apply hUni U
    refine ⟨hU.1,?_⟩
    intro W
    obtain ⟨_,hEq,hδ,_⟩ := hU.2 W
    exact hEq.trans (hδ.unique (original_fixed_family_has_its_actual_compact_test_first_series_derivative
      ν Q hBudget p A W.1 W.2 0).1)

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
