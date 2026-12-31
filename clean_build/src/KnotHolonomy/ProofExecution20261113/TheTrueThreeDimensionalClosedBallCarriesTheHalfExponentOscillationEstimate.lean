import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Ball := Metric.ball (0 : E3) 1
private abbrev ClosedBall := Metric.closedBall (0 : E3) 1
private abbrev μ : Measure E3 := (volume : Measure E3).restrict Ball
private abbrev V (U : Set E3) : ℝ := (volume : Measure E3).real U

local instance {W : Type*} [TopologicalSpace W] : SecondCountableTopologyEither E3 W :=
  secondCountableTopologyEither_of_left E3 W

private lemma memLp_unit {W' : Type*} [NormedAddCommGroup W'] {g : E3 → W'}
    (hg : Continuous g) {U : Set E3} (hU : MeasurableSet U) (hUB : U ⊆ Ball)
    (p : ℝ≥0∞) :
    MemLp g p ((volume : Measure E3).restrict U) := by
  have : IsFiniteMeasure ((volume : Measure E3).restrict U) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_mono hUB).trans_lt (measure_ball_lt_top (μ := (volume : Measure E3)))⟩
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
    hg.continuousOn
  apply MemLp.of_bound hg.aestronglyMeasurable K
  exact (ae_restrict_iff' hU).mpr
    (Filter.Eventually.of_forall fun x hx => hK x (Metric.ball_subset_closedBall (hUB hx)))

private def segment (x : E3) (t : ℝ) (z : E3) : E3 := x + t • (z - x)

private lemma affine_integral_le {g : E3 → ℝ} (hg : Continuous g) (hg₀ : ∀ z, 0 ≤ g z)
    {U : Set E3} (hU : MeasurableSet U) (hUB : U ⊆ Ball) {x : E3} (hx : x ∈ ClosedBall)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z in U, g (segment x t z)) ≤ (t ^ 3)⁻¹ * ∫ z in Ball, g z := by
  have segment_mem_ball (x z : E3) (hx : x ∈ ClosedBall) (hz : z ∈ Ball)
      {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : segment x t z ∈ Ball := by
    have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [Metric.mem_ball, dist_zero_right]
    have heq : segment x t z = (1 - t) • x + t • z := by
      simp [segment, sub_smul, smul_sub]
      abel
    rw [heq]
    calc
      ‖(1 - t) • x + t • z‖ ≤ ‖(1 - t) • x‖ + ‖t • z‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_pos ht.1]
      _ < (1 - t) * 1 + t * 1 :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ht.2))
          (mul_lt_mul_of_pos_left hz' ht.1)
      _ = 1 := by ring
  have hmap : segment x t '' U ⊆ Ball := by
    rintro _ ⟨z, hz, rfl⟩
    exact segment_mem_ball x z hx (hUB hz) ht
  let D : E3 →L[ℝ] E3 := t • ContinuousLinearMap.id ℝ E3
  have hderiv (z : E3) : HasFDerivAt (segment x t) D z := by
    change HasFDerivAt (fun a => x + t • (a - x)) D z
    exact (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).const_smul t).const_add x
  have hinj : Function.Injective (segment x t) := by
    intro a b hab
    have h : t • (a - x) = t • (b - x) := add_left_cancel hab
    have h' := congrArg (fun v : E3 => t⁻¹ • v) h
    simpa [smul_smul, ht.1.ne'] using h'
  have hdet : |D.det| = t ^ 3 := by
    have dim_three : Module.finrank ℝ E3 = 3 := by simp [E3]
    change |(t • LinearMap.id (R := ℝ) (M := E3)).det| = _
    rw [LinearMap.det_smul, LinearMap.det_id, dim_three, mul_one, abs_of_nonneg (pow_nonneg ht.1.le 3)]
  have hsub := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E3) hU
    (fun z _ => (hderiv z).hasFDerivWithinAt) hinj.injOn g
  simp_rw [hdet, smul_eq_mul, integral_const_mul] at hsub
  have hbound := setIntegral_mono_set (memLp_one_iff_integrable.mp
    (memLp_unit hg Metric.isOpen_ball.measurableSet (Subset.rfl) 1)) (Filter.Eventually.of_forall hg₀)
    (Filter.Eventually.of_forall hmap)
  rw [hsub, mul_comm] at hbound
  exact ((le_div_iff₀ (pow_pos ht.1 3)).mpr hbound).trans_eq (div_eq_inv_mul _ _)

private lemma integrate_segment_derivative_le {W : Type u} [NormedAddCommGroup W]
    {g : E3 → W} (hg : Continuous g) {x : E3} (hx : x ∈ ClosedBall)
    {U : Set E3} (hU : MeasurableSet U) (hUB : U ⊆ Ball)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z in U, ‖g (segment x t z)‖) ≤ V U ^ (5 / 6 : ℝ) *
      (eLpNorm g 6 μ).toReal * t ^ (-1 / 2 : ℝ) := by
  have isFiniteMeasure_unit {U : Set E3} (hUB : U ⊆ Ball) :
      IsFiniteMeasure ((volume : Measure E3).restrict U) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_mono hUB).trans_lt (measure_ball_lt_top (μ := (volume : Measure E3)))⟩
  have lp6_toReal_eq {g : E3 → W}
      (hg : Continuous g) :
      (eLpNorm g 6 μ).toReal = (∫ z in Ball, ‖g z‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
    rw [(memLp_unit hg Metric.isOpen_ball.measurableSet (Subset.rfl) 6).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num)]
    rw [show (6 : ℝ≥0∞).toReal = (6 : ℝ) by norm_num, ← one_div, ENNReal.toReal_ofReal]
    have h : 0 ≤ ∫ z in Ball, ‖g z‖ ^ (6 : ℝ) :=
      integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg (g z)) _
    exact Real.rpow_nonneg h _
  have integrate_norm_le {g : E3 → W}
      (hg : Continuous g) {U : Set E3} (hU : MeasurableSet U) (hUB : U ⊆ Ball) :
      (∫ z in U, ‖g z‖) ≤ V U ^ (5 / 6 : ℝ) *
        (∫ z in U, ‖g z‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
    have := isFiniteMeasure_unit hUB
    have hpq : (6 : ℝ).HolderConjugate (6 / 5 : ℝ) :=
      Real.holderConjugate_iff.mpr (by norm_num)
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure E3).restrict U)
      (f := fun z => ‖g z‖) (g := fun _ => (1 : ℝ)) hpq
      (Filter.Eventually.of_forall fun z => norm_nonneg (g z))
      (Filter.Eventually.of_forall fun _ => zero_le_one)
      (memLp_unit hg.norm hU hUB _) (memLp_const 1)
    simpa [V, mul_comm, measureReal_def, div_div_eq_mul_div] using h
  have hg' : Continuous (fun z => g (segment x t z)) :=
    hg.comp (by unfold segment; fun_prop)
  have hpow : Continuous (fun z => ‖g z‖ ^ (6 : ℝ)) := by
    exact hg.norm.rpow_const (fun _ => Or.inr (by norm_num))
  have hscale : ((t ^ 3)⁻¹ : ℝ) ^ (1 / 6 : ℝ) = t ^ (-1 / 2 : ℝ) := by
    rw [Real.inv_rpow (pow_nonneg ht.1.le 3), ← Real.rpow_natCast_mul ht.1.le 3,
      ← Real.rpow_neg ht.1.le]
    norm_num
  calc
    _ ≤ V U ^ (5 / 6 : ℝ) *
        (∫ z in U, ‖g (segment x t z)‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
      integrate_norm_le hg' hU hUB
    _ ≤ V U ^ (5 / 6 : ℝ) * (((t ^ 3)⁻¹ *
        ∫ z in Ball, ‖g z‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      apply Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) _ (by norm_num)
      exact affine_integral_le hpow (fun _ => by positivity) hU hUB hx ht
    _ = _ := by
      rw [Real.mul_rpow (inv_nonneg.mpr (pow_nonneg ht.1.le 3))
        (integral_nonneg (fun _ => by positivity)), hscale,
        lp6_toReal_eq hg]
      ring

private lemma integrate_difference_le {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {F : E3 → W} (hF : ContDiff ℝ 1 F)
    {x : E3} (hx : x ∈ ClosedBall) {U : Set E3} (hU : MeasurableSet U) (hUB : U ⊆ Ball)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ z ∈ U, ‖z - x‖ ≤ L) :
    (∫ z in U, ‖F z - F x‖) ≤
      L * (2 : ℝ) * V U ^ (5 / 6 : ℝ) * (eLpNorm (fderiv ℝ F) 6 μ).toReal := by
  have fundamental_segment (x z : E3) :
      F z - F x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ F (segment x t z) (z - x) := by
    have hpath (t : ℝ) : HasDerivAt (fun s => segment x s z) (z - x) t := by
      simpa [segment] using HasDerivAt.const_add x ((hasDerivAt_id t).smul_const (z - x))
    have hF' (t : ℝ) : HasDerivAt (fun s => F (segment x s z))
        (fderiv ℝ F (segment x t z) (z - x)) t :=
      (hF.differentiable (by norm_num) (segment x t z)).hasFDerivAt.comp_hasDerivAt t (hpath t)
    have hC : Continuous (fun t => fderiv ℝ F (segment x t z) (z - x)) := by
      have h := hF.continuous_fderiv (by norm_num)
      unfold segment
      fun_prop
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hF' t) (hC.intervalIntegrable (μ := volume) 0 1)
    simpa [intervalIntegral.integral_of_le zero_le_one, segment] using hFTC.symm
  have kernel_integral :
      (∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ)) = (2 : ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow, Real.one_rpow]
  let g := fderiv ℝ F
  let k := fun (z : E3) (t : ℝ) => ‖g (segment x t z)‖
  have hg : Continuous g := hF.continuous_fderiv (by norm_num)
  have hk : Continuous (Function.uncurry k) := by
    unfold Function.uncurry k segment
    fun_prop
  have hprod : Integrable (Function.uncurry k)
      (((volume : Measure E3).restrict U).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    have hs : IsCompact (ClosedBall ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    exact (hk.continuousOn.integrableOn_compact hs).mono_set
      (Set.prod_mono (hUB.trans Metric.ball_subset_closedBall) Ioc_subset_Icc_self)
  have houter : IntegrableOn (fun z => ∫ t in Ioc (0 : ℝ) 1, k z t) U volume :=
    hprod.integral_prod_left
  have hinner : IntegrableOn (fun t => ∫ z in U, k z t) (Ioc (0 : ℝ) 1) volume :=
    hprod.integral_prod_right
  have hpoint : ∀ z ∈ U, ‖F z - F x‖ ≤ L * ∫ t in Ioc (0 : ℝ) 1, k z t := by
    intro z hz
    have hc₁ : Continuous (fun t => ‖g (segment x t z) (z - x)‖) := by
      unfold segment
      fun_prop
    have hc₂ : Continuous (fun t => L * k z t) := by
      unfold k segment
      fun_prop
    have hInt {f : ℝ → ℝ} (hf : Continuous f) :
        IntegrableOn f (Ioc (0 : ℝ) 1) volume :=
      (hf.intervalIntegrable 0 1).1
    rw [fundamental_segment x z]
    calc
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖g (segment x t z) (z - x)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, L * k z t :=
        setIntegral_mono_on (hInt hc₁) (hInt hc₂) measurableSet_Ioc fun t _ =>
          ((g (segment x t z)).le_opNorm (z - x)).trans (by
            rw [mul_comm L]
            exact mul_le_mul_of_nonneg_left (hL z hz) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioc 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num) (a := 0) (b := 1)).1
  calc
    _ ≤ ∫ z in U, L * ∫ t in Ioc (0 : ℝ) 1, k z t :=
      setIntegral_mono_on (memLp_one_iff_integrable.mp (memLp_unit (hF.continuous.sub continuous_const).norm hU hUB 1))
        (houter.const_mul L) hU hpoint
    _ = L * ∫ t in Ioc (0 : ℝ) 1, ∫ z in U, k z t := by
      rw [integral_const_mul, integral_integral_swap hprod]
    _ ≤ L * ∫ t in Ioc (0 : ℝ) 1,
        (V U ^ (5 / 6 : ℝ) * (eLpNorm g 6 μ).toReal) * t ^ (-1 / 2 : ℝ) := by
      have hInt := hpow.const_mul (V U ^ (5 / 6 : ℝ) * (eLpNorm g 6 μ).toReal)
      have hle := setIntegral_mono_on hinner hInt measurableSet_Ioc
        (fun t ht => integrate_segment_derivative_le hg hx hU hUB ht)
      exact mul_le_mul_of_nonneg_left hle hL₀
    _ = _ := by rw [integral_const_mul, kernel_integral]; ring

private lemma common_ball {x y : E3} (hx : x ∈ ClosedBall) (hy : y ∈ ClosedBall)
    (hxy : x ≠ y) :
    let d := ‖x - y‖
    ∃ c : E3, Metric.ball c (d / 8) ⊆ Ball ∧
      ∀ z ∈ Metric.ball c (d / 8), ‖z - x‖ ≤ 2 * d ∧ ‖z - y‖ ≤ 2 * d := by
  dsimp only
  set d := ‖x - y‖ with hd
  have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hd₀ : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd₂ : d ≤ 2 := (norm_sub_le x y).trans (by linarith)
  let c := (1 - d / 4) • x
  have ha : 0 ≤ 1 - d / 4 := by linarith
  have hc : ‖c‖ ≤ 1 - d / 4 := by
    dsimp [c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha hx'
  have hcx : ‖c - x‖ ≤ d / 4 := by
    have he : c - x = -(d / 4) • x := by
      simp [c, sub_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hx'
  refine ⟨c, ?_, ?_⟩
  · intro z hz
    have hz' : ‖z - c‖ < d / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [Metric.mem_ball, dist_zero_right]
    have hh : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      simpa using norm_add_le (z - c) c
    linarith
  · intro z hz
    have hz' : ‖z - c‖ < d / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hh : ‖z - x‖ ≤ ‖z - c‖ + ‖c - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hh' : ‖z - y‖ ≤ ‖z - x‖ + d := norm_sub_le_norm_sub_add_norm_sub _ _ _
    exact ⟨by linarith, by linarith⟩

theorem the_original_three_ball_controls_the_half_holder_oscillation_by_the_actual_six_norm_of_the_derivative :
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    let E := EuclideanSpace ℝ (Fin 3)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → F, ContDiff ℝ 1 u →
    ∀ x ∈ Metric.closedBall (0 : E) 1, ∀ y ∈ Metric.closedBall (0 : E) 1,
      ‖u x - u y‖ ≤ C * Real.sqrt ‖x - y‖ * (eLpNorm (fderiv ℝ u) 6 μ).toReal := by
  intro W _ _ _
  dsimp only
  let _ : CompleteSpace W := FiniteDimensional.complete ℝ W
  have volume_ball_pos (c : E3) {r : ℝ} (hr : 0 < r) : 0 < V (Metric.ball c r) := by
    exact ENNReal.toReal_pos
      (ne_of_gt (Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self hr⟩))
      (measure_ball_lt_top (μ := (volume : Measure E3))).ne

  have volume_ball_scale (c : E3) {r : ℝ} (hr : 0 < r) :
      V (Metric.ball c r) = r ^ 3 * V Ball := by
    simp only [V, measureReal_def]
    have dim_three : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [Measure.addHaar_ball_of_pos _ c hr, dim_three, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]

  have volume_power_split {U : Set E3} (hV : 0 < V U) :
      V U ^ (5 / 6 : ℝ) = V U * V U ^ (-1 / 6 : ℝ) := by
    rw [show (5 / 6 : ℝ) = 1 + (-1 / 6) by norm_num, Real.rpow_add hV, Real.rpow_one]

  let K := V Ball ^ (-1 / 6 : ℝ)
  let H := (8 : ℝ) ^ (1 / 2 : ℝ)
  let C := 8 * K * H
  have hVB : 0 < V Ball := volume_ball_pos 0 zero_lt_one
  have hK : 0 < K := Real.rpow_pos_of_pos hVB _
  have hH : 0 < H := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C, by positivity, ?_⟩
  intro F hF
  let N := (eLpNorm (fderiv ℝ F) 6 μ).toReal
  have hDiff {U : Set E3} (hU : MeasurableSet U) (hUB : U ⊆ Ball) (x : E3) :
      IntegrableOn (fun z => ‖F z - F x‖) U volume :=
    memLp_one_iff_integrable.mp (memLp_unit (hF.continuous.sub continuous_const).norm hU hUB 1)
  intro x hx y hy
  change ‖F x - F y‖ ≤ C * Real.sqrt ‖x - y‖ * N
  by_cases hxy : x = y
  · subst y
    simp
  set d := ‖x - y‖
  have hd₀ : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨c, hc, hdist⟩ := common_ball hx hy hxy
  let U := Metric.ball c (d / 8)
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure ((volume : Measure E3).restrict U) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_mono hc).trans_lt (measure_ball_lt_top (μ := (volume : Measure E3)))⟩
  have hVU : 0 < V U := volume_ball_pos c (by positivity)
  have hDx := hDiff hU hc x
  have hDy := hDiff hU hc y
  have hTwo : 0 ≤ 2 * d := by positivity
  have hNx := integrate_difference_le hF hx hU hc hTwo (fun z hz => (hdist z hz).1)
  have hNy := integrate_difference_le hF hy hU hc hTwo (fun z hz => (hdist z hz).2)
  have hbound : V U * ‖F x - F y‖ ≤ V U * (8 * d * V U ^ (-1 / 6 : ℝ) * N) := by
    calc
      _ = ∫ _z in U, ‖F x - F y‖ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in U, (‖F z - F x‖ + ‖F z - F y‖) :=
        setIntegral_mono_on (integrable_const _) (hDx.add hDy) hU fun z _ => by
          simpa only [norm_sub_rev (F x) (F z)] using
            norm_sub_le_norm_sub_add_norm_sub (F x) (F z) (F y)
      _ = (∫ z in U, ‖F z - F x‖) + ∫ z in U, ‖F z - F y‖ := integral_add hDx hDy
      _ ≤ _ := (add_le_add hNx hNy).trans_eq (by rw [volume_power_split hVU]; ring)
  have hvolume : V U ^ (-1 / 6 : ℝ) = d ^ (-1 / 2 : ℝ) * H * K := by
    change V (Metric.ball c (d / 8)) ^ (-1 / 6 : ℝ) = _
    rw [volume_ball_scale c (by positivity), Real.mul_rpow (by positivity) hVB.le,
      ← Real.rpow_natCast_mul (show 0 ≤ d / 8 by positivity) 3]
    norm_num
    rw [Real.div_rpow hd₀.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num [H, K]
  have hd : d * d ^ (-1 / 2 : ℝ) = Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = d ^ (1 : ℝ) * d ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hd₀]; norm_num
  calc
    _ ≤ 8 * d * V U ^ (-1 / 6 : ℝ) * N := le_of_mul_le_mul_left hbound hVU
    _ = C * Real.sqrt d * N := by rw [hvolume, ← hd]; dsimp only [C]; ring

end KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate
