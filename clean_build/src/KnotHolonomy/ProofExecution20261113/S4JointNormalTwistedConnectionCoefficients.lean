import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCovariantCoordinates
import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4NativeNormalToProjectedDiracPhase
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4JointNormalTwistedConnectionCoefficients

universe u
open scoped NNReal ENNReal Pointwise

private abbrev S4 := S4StereographicMetric.S4
private abbrev NormalAt (p : S4) := (ℝ ∙ (p : E5))ᗮ
private abbrev Pair := E4 × E4

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B649:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b61a2debac4c_B649_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B649" then
    IO.FS.withFile "B649_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem sinc_mul_arg (r : ℝ) : Real.sinc r * r = Real.sin r := by
  by_cases h : r = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]

private def evenCoeff (k n : ℕ) : ℝ := (-1 : ℝ) ^ n / ↑((2*n+k).factorial)

private def evenExtension (k : ℕ) : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) (evenCoeff k)

private theorem evenExtension_smooth (k : ℕ) : ContDiff ℝ ∞ (evenExtension k) := by
  let P := FormalMultilinearSeries.ofScalars ℝ (evenCoeff k)
  have hRad : P.radius = ⊤ := by
    apply P.radius_eq_top_of_summable_norm
    intro r
    refine ((NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable).of_nonneg_of_le ?_ ?_
    · exact fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
    · intro n
      rw [show ‖P n‖ = ‖evenCoeff k n‖ from FormalMultilinearSeries.ofScalars_norm _ _ _]
      have hfac : (↑(n.factorial) : ℝ) ≤ ↑((2*n+k).factorial) := by
        exact_mod_cast Nat.factorial_le (show n ≤ 2*n+k by omega)
      have hn : (0 : ℝ) < ↑(n.factorial) := by exact_mod_cast Nat.factorial_pos n
      rw [evenCoeff, norm_div, norm_pow, norm_neg, norm_one, one_pow]
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (pow_nonneg r.coe_nonneg _) hn hfac
  have hAnalytic := P.analyticOnNhd
  rw [hRad, Metric.eball_top] at hAnalytic
  exact hAnalytic.contDiff

private theorem evenExtension_cos (r : ℝ) :
    evenExtension 0 (r ^ 2) = Real.cos r := by
  rw [Real.cos_eq_tsum, evenExtension, FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro n
  rw [evenCoeff, Nat.add_zero, ← pow_mul, smul_eq_mul]
  ring

private theorem evenExtension_sinc (r : ℝ) :
    evenExtension 1 (r ^ 2) = Real.sinc r := by
  by_cases hr : r = 0
  · subst r
    simp [evenExtension, evenCoeff]
  · apply (mul_right_cancel₀ hr)
    rw [sinc_mul_arg, Real.sin_eq_tsum, evenExtension, FormalMultilinearSeries.ofScalars_sum_eq,
      ← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [evenCoeff, ← pow_mul, smul_eq_mul, pow_succ]
    ring

private theorem radial_cos_smooth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : ContDiff ℝ ∞ (fun v : V => Real.cos ‖v‖) := by
  have h := (evenExtension_smooth 0).comp (contDiff_norm_sq ℝ (E := V) (n := ∞))
  exact (show (fun v : V => evenExtension 0 (‖v‖ ^ 2)) = fun v => Real.cos ‖v‖ from
    funext fun v => evenExtension_cos ‖v‖) ▸ h

private theorem radial_sinc_smooth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : ContDiff ℝ ∞ (fun v : V => Real.sinc ‖v‖) := by
  have h := (evenExtension_smooth 1).comp (contDiff_norm_sq ℝ (E := V) (n := ∞))
  exact (show (fun v : V => evenExtension 1 (‖v‖ ^ 2)) = fun v => Real.sinc ‖v‖ from
    funext fun v => evenExtension_sinc ‖v‖) ▸ h

private theorem ambient_metric (c : Bool) (q u v : E4) :
    inner ℝ (ambientDerivative c q u) (ambientDerivative c q v) =
      conformalFactor q ^ 2 * inner ℝ u v := by
  have h := (native_metric c q u v).2.2
  unfold roundInner at h
  rw [(native_metric c q u v).1, (native_metric c q v u).1] at h
  change inner ℝ (ambientDerivative c q u) (ambientDerivative c q v) = _ at h
  exact h

private theorem normalized_ambient_norm (c : Bool) (y v : E4) :
    ‖(conformalFactor y)⁻¹ • ambientDerivative c y v‖ = ‖v‖ := by
  have hpos : 0 < conformalFactor y := conformalFactor_positive y
  have hm : ‖ambientDerivative c y v‖ ^ 2 = conformalFactor y ^ 2 * ‖v‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using ambient_metric c y v v
  have hn : ‖ambientDerivative c y v‖ = conformalFactor y * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hpos.le (norm_nonneg _))).mp
    rw [mul_pow]
    exact hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), hn, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

private def normalRead (c : Bool) (y : E4) : E4 →ₗᵢ[ℝ] NormalAt (sphereMap c y) where
  toLinearMap := (((conformalFactor y)⁻¹ • ambientDerivative c y).toLinearMap).codRestrict
    (NormalAt (sphereMap c y)) (fun v => by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      change inner ℝ (sigma c y) ((conformalFactor y)⁻¹ • ambientDerivative c y v) = 0
      rw [real_inner_smul_right, (native_metric c y v v).2.1, mul_zero])
  norm_map' := normalized_ambient_norm c y

private theorem normalRead_value (c : Bool) (y v : E4) :
    (normalRead c y v : E5) = (conformalFactor y)⁻¹ • ambientDerivative c y v := rfl

private def pointExponential (p : S4) : NormalAt p → S4 :=
  Classical.choose
    (S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian p).2

private theorem pointExponential_geometry (p : S4) :
    (∀ v : NormalAt p, (pointExponential p v : E5) =
      Real.cos ‖v‖ • (p : E5) + Real.sinc ‖v‖ • (v : E5)) ∧
    pointExponential p 0 = p ∧
    ∀ v : NormalAt p, ‖v‖ < Real.pi →
      InnerProductGeometry.angle (p : E5) (pointExponential p v : E5) = ‖v‖ := by
  have h := Classical.choose_spec (Classical.choose_spec
    (S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian p).2)
  exact ⟨h.1, h.2.1, fun v hv => (h.2.2.2.1 v hv).1⟩

private def jointNormal (c : Bool) (z : Pair) : S4 :=
  pointExponential (sphereMap c z.2) (normalRead c z.2 z.1)

private def jointValue (c : Bool) (z : Pair) : E5 :=
  Real.cos ‖z.1‖ • (sphereMap c z.2 : E5) +
    Real.sinc ‖z.1‖ • ((conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1)

private theorem jointNormal_value (c : Bool) (z : Pair) :
    (jointNormal c z : E5) = jointValue c z := by
  simpa only [jointNormal, jointValue, LinearIsometry.norm_map, normalRead_value] using
    (pointExponential_geometry (sphereMap c z.2)).1 (normalRead c z.2 z.1)

private theorem jointNormal_zero (c : Bool) (y : E4) : jointNormal c (0, y) = sphereMap c y := by
  change pointExponential (sphereMap c y) (normalRead c y 0) = _
  rw [map_zero]
  exact (pointExponential_geometry (sphereMap c y)).2.1

private theorem jointNormal_angle (c : Bool) (z : Pair) (hz : ‖z.1‖ < Real.pi) :
    InnerProductGeometry.angle (sphereMap c z.2 : E5) (jointNormal c z : E5) = ‖z.1‖ := by
  have hv : ‖normalRead c z.2 z.1‖ < Real.pi := by simpa only [LinearIsometry.norm_map] using hz
  simpa only [jointNormal, LinearIsometry.norm_map] using
    (pointExponential_geometry (sphereMap c z.2)).2.2 _ hv

run_cmd recordBoundary "ACTUAL_B635_NORMALIZED_POINTWISE_VALUE_ANGLE"

private theorem jointValue_smooth (c : Bool) : ContDiff ℝ ∞ (jointValue c) := by
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  have hσ : ContDiff ℝ ∞ (sigma c) := (hi.comp (sphereMap_smooth c ∞)).contDiff
  have hd : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  have hf : ContDiff ℝ ∞ conformalFactor :=
    contDiff_const.div hd (fun x => ne_of_gt (denominator_positive x))
  have hInv := hf.inv (fun x => ne_of_gt (conformalFactor_positive x))
  have hA : ContDiff ℝ ∞ (ambientDerivative c) := by
    have hDiff := hσ.fderiv_right (m := ∞) (by simp)
    have heq : fderiv ℝ (sigma c) = ambientDerivative c :=
      funext fun y => ((ambient_derivative c y).1).fderiv
    rw [heq] at hDiff
    exact hDiff
  have hCos : ContDiff ℝ ∞ (fun z : Pair => Real.cos ‖z.1‖) :=
    (radial_cos_smooth (V := E4)).comp contDiff_fst
  have hSinc : ContDiff ℝ ∞ (fun z : Pair => Real.sinc ‖z.1‖) :=
    (radial_sinc_smooth (V := E4)).comp contDiff_fst
  have hRead : ContDiff ℝ ∞ (fun z : Pair =>
      ((conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1 : E5)) :=
    (hInv.comp contDiff_snd).smul ((hA.comp contDiff_snd).clm_apply contDiff_fst)
  exact (hCos.smul (hσ.comp contDiff_snd)).add (hSinc.smul hRead)

private theorem jointNormal_continuous (c : Bool) : Continuous (jointNormal c) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : Pair => (jointNormal c z : E5))
  have hEq : (fun z : Pair => (jointNormal c z : E5)) = jointValue c :=
    funext (jointNormal_value c)
  rw [hEq]
  exact (jointValue_smooth c).continuous

run_cmd recordBoundary "TRUE_JOINT_NORMAL_AMBIENT_SMOOTHNESS"

private theorem chart_range_eq_source (e : OpenPartialHomeomorph S4 E4)
    (ht : e.target = Set.univ) : Set.range e.symm = e.source := by
  ext q
  constructor
  · rintro ⟨y, rfl⟩
    exact e.symm.map_source (show y ∈ e.target by rw [ht]; exact mem_univ _)
  · intro hq
    exact ⟨e q, e.left_inv hq⟩

private theorem sphereMap_range_open (c : Bool) : IsOpen (Set.range (sphereMap c)) := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · have heq : (RoundS4CyclicGeometry.chartZeroOPH.symm : E4 → S4) = sphereMap false :=
      (funext RoundS4CyclicGeometry.chartZeroOPH_inverse_literal).trans hCharts.1
    rw [← heq, chart_range_eq_source _ RoundS4CyclicGeometry.chartZero_target]
    exact RoundS4CyclicGeometry.chartZeroOPH.open_source
  · have heq : (RoundS4CyclicGeometry.chartInfinityOPH.symm : E4 → S4) = sphereMap true :=
      (funext RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal).trans hCharts.2.1
    rw [← heq, chart_range_eq_source _ RoundS4CyclicGeometry.chartInfinity_target]
    exact RoundS4CyclicGeometry.chartInfinityOPH.open_source

private theorem physical_read_germ (c : Bool) {F : Pair → E4} {z : Pair}
    (hF : DifferentiableAt ℝ F z)
    (hgerm : jointValue c =ᶠ[𝓝 z] fun u => sigma c (F u)) (w : Pair) :
    fderiv ℝ (jointValue c) z w = ambientDerivative c (F z) (fderiv ℝ F z w) := by
  have hcomp := ((ambient_derivative c (F z)).1).comp z hF.hasFDerivAt
  have heq : fderiv ℝ (jointValue c) z =
      (ambientDerivative c (F z)).comp (fderiv ℝ F z) := hgerm.fderiv_eq.trans hcomp.fderiv
  exact congrArg (fun T : Pair →L[ℝ] E5 => T w) heq

private def physicalChart (c : Bool) (q : S4) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q
  else RoundS4CyclicGeometry.chartZeroOPH q

private def ambientChart {pole : E5} (L : (ℝ ∙ pole)ᗮ ≃ₗᵢ[ℝ] E4) (q : E5) : E4 :=
  (1 / 2 : ℝ) • L (stereoToFun pole q)

private theorem ambientChart_smooth {pole : E5} (hPole : ‖pole‖ = 1)
    (L : (ℝ ∙ pole)ᗮ ≃ₗᵢ[ℝ] E4) (q : S4) (hq : (q : E5) ≠ pole) :
    ContDiffAt ℝ ∞ (ambientChart L) (q : E5) := by
  have hOpen : IsOpen {z : E5 | innerSL ℝ pole z ≠ 1} :=
    isOpen_ne_fun (innerSL ℝ pole).continuous continuous_const
  have hNorm : ‖(q : E5)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using q.property
  have hMem : (q : E5) ∈ {z : E5 | innerSL ℝ pole z ≠ 1} := by
    intro hEq
    exact hq ((inner_eq_one_iff_of_norm_eq_one hPole hNorm).mp hEq).symm
  have hStereo : ContDiffAt ℝ ∞ (stereoToFun pole) (q : E5) :=
    (contDiffOn_stereoToFun (v := pole) (n := ∞)).contDiffAt (hOpen.mem_nhds hMem)
  exact (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hStereo).const_smul (1 / 2 : ℝ)

private theorem physical_chart_values (c : Bool) :
    LeftInverse (physicalChart c) (sphereMap c) ∧
    ∃ U : E5 → E4, (∀ q : S4, physicalChart c q = U (q : E5)) ∧
      ∀ q ∈ range (sphereMap c), ContDiffAt ℝ ∞ U (q : E5) := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · refine ⟨?_, ambientChart RoundS4CyclicGeometry.tailNegEquiv.symm, ?_, ?_⟩
    · intro y
      rw [← hCharts.1]
      exact RoundS4CyclicGeometry.chartZero_inverse y
    · exact RoundS4CyclicGeometry.chartZeroOPH_value
    · rintro q ⟨y, rfl⟩
      apply ambientChart_smooth RoundS4CyclicGeometry.neg_north_norm
      rw [← hCharts.1, ← RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]
      apply (RoundS4CyclicGeometry.chartZero_source _).mp
      apply RoundS4CyclicGeometry.chartZeroOPH.symm.map_source
      change y ∈ RoundS4CyclicGeometry.chartZeroOPH.target
      rw [RoundS4CyclicGeometry.chartZero_target]
      exact mem_univ _
  · refine ⟨?_, ambientChart RoundS4CyclicGeometry.reflectedTailPosEquiv.symm, ?_, ?_⟩
    · intro y
      rw [← hCharts.2.1]
      exact RoundS4CyclicGeometry.chartInfinity_inverse y
    · exact RoundS4CyclicGeometry.chartInfinityOPH_value
    · rintro q ⟨y, rfl⟩
      apply ambientChart_smooth RoundS4CyclicGeometry.north_norm
      rw [← hCharts.2.1, ← RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal]
      apply (RoundS4CyclicGeometry.chartInfinity_source _).mp
      apply RoundS4CyclicGeometry.chartInfinityOPH.symm.map_source
      change y ∈ RoundS4CyclicGeometry.chartInfinityOPH.target
      rw [RoundS4CyclicGeometry.chartInfinity_target]
      exact mem_univ _


private def jointPhysical (c : Bool) (z : Pair) : E4 :=
  physicalChart c (jointNormal c z)

private theorem jointPhysical_zero (c : Bool) (y : E4) : jointPhysical c (0,y) = y := by
  change physicalChart c (jointNormal c (0,y)) = y
  rw [jointNormal_zero]
  exact (physical_chart_values c).1 y

private theorem joint_physical_chart_on_product (c : Bool) (U : Set S4) (hU : IsOpen U)
    (y₀ : E4) (hy₀ : sphereMap c y₀ ∈ U) :
    ∃ r R : ℝ, 0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
      let Ω := Metric.ball (0 : E4) r ×ˢ Metric.ball y₀ R
      ContDiffOn ℝ ∞ (jointPhysical c) Ω ∧
      (∀ z ∈ Ω, jointPhysical c z ∈ sphereMap c ⁻¹' U ∧
        sphereMap c (jointPhysical c z) = jointNormal c z ∧
        InnerProductGeometry.angle (sphereMap c z.2 : E5) (jointNormal c z : E5) = ‖z.1‖) ∧
      ∀ z ∈ Ω, ∀ w : Pair, fderiv ℝ (jointValue c) z w =
        ambientDerivative c (jointPhysical c z) (fderiv ℝ (jointPhysical c) z w) := by
  let S := jointNormal c ⁻¹' (U ∩ range (sphereMap c))
  have hS : IsOpen S := (hU.inter (sphereMap_range_open c)).preimage (jointNormal_continuous c)
  have hCenter : ((0, y₀) : Pair) ∈ S := by
    change jointNormal c (0,y₀) ∈ U ∩ range (sphereMap c)
    rw [jointNormal_zero]
    exact ⟨hy₀, mem_range_self y₀⟩
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hCenter)
  let r := min δ (Real.pi / 4)
  have hr : 0 < r := lt_min hδ (div_pos Real.pi_pos (by norm_num))
  have hrHalf : r < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  let Ω := Metric.ball (0 : E4) r ×ˢ Metric.ball y₀ δ
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hLoc (z : Pair) (hz : z ∈ Ω) : jointNormal c z ∈ U ∩ range (sphereMap c) := by
    apply hBall
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hz.1).trans_le (min_le_left _ _), Metric.mem_ball.mp hz.2⟩
  obtain ⟨hRead, Uambient, hUambient, hUsmooth⟩ := physical_chart_values c
  have hFValue : jointPhysical c = fun z : Pair => Uambient (jointValue c z) := by
    funext z
    change physicalChart c (jointNormal c z) = Uambient (jointValue c z)
    rw [hUambient (jointNormal c z), jointNormal_value]
  have hFAt (z : Pair) (hz : z ∈ Ω) : ContDiffAt ℝ ∞ (jointPhysical c) z := by
    rw [hFValue]
    have hu : ContDiffAt ℝ ∞ Uambient (jointValue c z) := by
      rw [← jointNormal_value]
      exact hUsmooth (jointNormal c z) (hLoc z hz).2
    exact hu.comp z (jointValue_smooth c).contDiffAt
  have hBack (z : Pair) (hz : z ∈ Ω) : sphereMap c (jointPhysical c z) = jointNormal c z := by
    obtain ⟨y, hy⟩ := (hLoc z hz).2
    have hY : jointPhysical c z = y := by
      change physicalChart c (jointNormal c z) = y
      rw [← hy]
      exact hRead y
    rw [hY, hy]
  refine ⟨r, δ, hr, hrHalf, hδ, fun z hz => (hFAt z hz).contDiffWithinAt, ?_, ?_⟩
  · intro z hz
    have hzNorm : ‖z.1‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz.1
    have hzPi : ‖z.1‖ < Real.pi := hzNorm.trans (hrHalf.trans (by linarith [Real.pi_pos]))
    refine ⟨?_, hBack z hz, jointNormal_angle c z hzPi⟩
    change sphereMap c (jointPhysical c z) ∈ U
    rw [hBack z hz]
    exact (hLoc z hz).1
  · intro z hz w
    have hGerm : jointValue c =ᶠ[𝓝 z] fun v => sigma c (jointPhysical c v) := by
      filter_upwards [hΩ.mem_nhds hz] with v hv
      exact (jointNormal_value c v).symm.trans
        (congrArg (fun q : S4 => (q : E5)) (hBack v hv)).symm
    exact physical_read_germ c ((hFAt z hz).differentiableAt (by simp)) hGerm w

run_cmd recordBoundary "ACTUAL_OPEN_PRODUCT_CHART_AND_CHAIN_RULE"

private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column

private def frameRead {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (cols : Column → X) : X →ₗ[ℂ] Coordinates :=
  (WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (innerSL ℂ (cols i)).toLinearMap)

private def columnsOperator (cols : Column → Coordinates) : Coordinates →L[ℂ] Coordinates :=
  ∑ j : Column, (EuclideanSpace.proj j).smulRight (cols j)

private theorem columnsOperator_apply (cols : Column → Coordinates) (x : Coordinates) :
    columnsOperator cols x = ∑ j : Column, x j • cols j := by
  simp only [columnsOperator, sum_apply, ContinuousLinearMap.smulRight_apply]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

private theorem columnsOperator_basis (cols : Column → Coordinates) (j : Column) :
    columnsOperator cols (EuclideanSpace.basisFun Column ℂ j) = cols j := by
  classical
  rw [columnsOperator_apply]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem columnsOperator_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} (cols : X → Column → Coordinates)
    (h : ∀ j : Column, ContDiffOn ℝ ∞ (fun x => cols x j) O) :
    ContDiffOn ℝ ∞ (fun x => columnsOperator (cols x)) O := by
  apply ContDiffOn.sum
  intro j _
  let R : Coordinates →L[ℝ] (Coordinates →L[ℂ] Coordinates) :=
    ((ContinuousLinearMap.smulRightL (𝕜 := ℂ) (E := Coordinates) (Fₗ := Coordinates))
      (EuclideanSpace.proj j)).restrictScalars ℝ
  exact R.contDiff.comp_contDiffOn (h j)

private theorem columnsOperator_skew (cols : Column → Coordinates)
    (h : ∀ j k : Column, star (cols j k) + cols k j = 0) :
    (columnsOperator cols).adjoint = -(columnsOperator cols) := by
  let T := columnsOperator cols
  let e := EuclideanSpace.basisFun Column ℂ
  have hb (j : Column) : T (e j) = cols j := columnsOperator_basis cols j
  apply ContinuousLinearMap.coe_injective
  apply e.toBasis.ext
  intro j
  apply PiLp.ext
  intro k
  change (T.adjoint (e j)) k = -(T (e j) k)
  calc
    _ = inner ℂ (e k) (T.adjoint (e j)) := (EuclideanSpace.basisFun_inner Column ℂ (T.adjoint (e j)) k).symm
    _ = inner ℂ (cols k) (e j) := by rw [ContinuousLinearMap.adjoint_inner_right, hb k]
    _ = -(cols j k) := by
      rw [← inner_conj_symm (𝕜 := ℂ) (cols k) (e j)]
      rw [show inner ℂ (e j) (cols k) = cols k j from EuclideanSpace.basisFun_inner Column ℂ (cols k) j]
      exact add_right_cancel (show star (cols k j) + cols j k = -(cols j k) + cols j k by
        rw [h k j, neg_add_cancel])
    _ = _ := by rw [hb j]

run_cmd recordBoundary "FINITE_ORIGINAL_COMPLEX_COORDINATE_OPERATOR_AND_ADJOINT"

private abbrev projectedDirection (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private theorem tangent_from_ambient_columns (c : Bool) (y v : E4) :
    nativeTangent c y v = ∑ i : Fin 5, ambientDerivative c y v i • projectedDirection (sphereMap c y) i := by
  let p := sphereMap c y
  let w := ambientDerivative c y v
  have ha : S4OutwardNativeOrientation.ambientColumn p (nativeTangent c y v) = w :=
    (native_metric c y v v).1
  have hs : (∑ i : Fin 5, w i • EuclideanSpace.single i (1 : ℝ) : E5) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 5) ℝ).sum_repr w
  calc
    nativeTangent c y v = S4NativeProjectedConnection.tangentProjection p w := by
      rw [← ha, S4NativeProjectedConnection.projection_values.2]
    _ = ∑ i : Fin 5, w i • projectedDirection p i := by
      simp_rw [projectedDirection, ← map_smul (S4NativeProjectedConnection.tangentProjection p)]
      rw [← map_sum, hs]

private theorem conjoined_projection_readout {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (c : Bool) (y v : E4) (T : TangentSpace (𝓡 4) (sphereMap c y) →L[ℝ] V)
    (read : V →ₗ[ℂ] Coordinates) :
    read (T (nativeTangent c y v)) =
      ∑ i : Fin 5, ambientDerivative c y v i • read (T (projectedDirection (sphereMap c y) i)) := by
  rw [tangent_from_ambient_columns c y v]
  simp only [map_sum, map_smul, LinearMap.map_smul_of_tower]

run_cmd recordBoundary "NATIVE_TANGENT_PROJECTED_FIVE_COLUMN_EXPANSION"

private def connectionColumns {V : S4 → Type u}
    [∀ p : S4, NormedAddCommGroup (V p)] [∀ p : S4, InnerProductSpace ℂ (V p)]
    (c : Bool) (F : Pair → E4) (d : Pair → Fin 4 → E4) (col : Column → (p : S4) → V p)
    [∀ p : S4, NormedSpace ℝ (V p)]
    (K : (p : S4) → Column → TangentSpace (𝓡 4) p →L[ℝ] V p)
    (i : Fin 4) (z : Pair) (j : Column) : Coordinates :=
  frameRead (fun k => col k (sphereMap c (F z)))
    (K (sphereMap c (F z)) j (nativeTangent c (F z) (d z i)))

private theorem connectionColumns_laws {V : S4 → Type u}
    [∀ p : S4, NormedAddCommGroup (V p)] [∀ p : S4, InnerProductSpace ℂ (V p)]
    [∀ p : S4, NormedSpace ℝ (V p)] [∀ p : S4, IsScalarTower ℝ ℂ (V p)]
    (c : Bool) (F : Pair → E4) (d : Pair → Fin 4 → E4) (W : Fin 4 → Pair → E5)
    (col : Column → (p : S4) → V p)
    (K : (p : S4) → Column → TangentSpace (𝓡 4) p →L[ℝ] V p)
    {Ω : Set Pair} {U : Set S4}
    (hF : ContDiffOn ℝ ∞ F Ω)
    (hU : ∀ z ∈ Ω, sphereMap c (F z) ∈ U)
    (hW : ∀ i, ContDiffOn ℝ ∞ (W i) Ω)
    (hAmbient : ∀ i z, z ∈ Ω → W i z = ambientDerivative c (F z) (d z i))
    (hProjected : ∀ (l : Fin 5) (j : Column),
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞
        (fun p : S4 => frameRead (fun k => col k p) (K p j (projectedDirection p l))) U)
    (hMetric : ∀ p ∈ U, ∀ (v : TangentSpace (𝓡 4) p) (j k : Column),
      inner ℂ (K p j v) (col k p) + inner ℂ (col j p) (K p k v) = 0) :
    let T := fun (i : Fin 4) (z : Pair) => columnsOperator (connectionColumns c F d col K i z)
    (∀ i, ContDiffOn ℝ ∞ (T i) Ω) ∧ ∀ i z, z ∈ Ω → (T i z).adjoint = -(T i z) := by
  intro T
  have hLift : ContMDiffOn 𝓘(ℝ, Pair) (𝓡 4) ∞
      (fun z : Pair => sphereMap c (F z)) Ω :=
    (sphereMap_smooth c ∞).comp_contMDiffOn hF.contMDiffOn
  constructor
  · intro i
    apply columnsOperator_smooth
    intro j
    let b (l : Fin 5) (z : Pair) :=
      frameRead (fun k => col k (sphereMap c (F z)))
        (K (sphereMap c (F z)) j (projectedDirection (sphereMap c (F z)) l))
    have hb (l : Fin 5) : ContDiffOn ℝ ∞ (b l) Ω :=
      ((hProjected l j).comp hLift hU).contDiffOn
    have hs : ContDiffOn ℝ ∞ (fun z : Pair => ∑ l : Fin 5, W i z l • b l z) Ω := by
      apply ContDiffOn.sum
      intro l _
      have hl : ContDiffOn ℝ ∞ (fun z : Pair => W i z l) Ω :=
        (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp_contDiffOn (hW i)
      exact hl.smul (hb l)
    exact hs.congr (fun z hz => by
      change frameRead (fun k => col k (sphereMap c (F z)))
        (K (sphereMap c (F z)) j (nativeTangent c (F z) (d z i))) =
          ∑ l : Fin 5, W i z l • b l z
      rw [hAmbient i z hz]
      exact conjoined_projection_readout c (F z) (d z i)
        (K (sphereMap c (F z)) j) (frameRead (fun k => col k (sphereMap c (F z)))))
  · intro i z hz
    apply columnsOperator_skew
    intro j k
    let p := sphereMap c (F z)
    let v := nativeTangent c (F z) (d z i)
    change star (inner ℂ (col k p) (K p j v)) + inner ℂ (col j p) (K p k v) = 0
    rw [show star (inner ℂ (col k p) (K p j v)) = inner ℂ (K p j v) (col k p) from
      inner_conj_symm _ _]
    exact hMetric p (hU z hz) v j k

run_cmd recordBoundary "EXACT_B252_PROJECTED_MATRICES_SMOOTH_AND_SKEW"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem actual_joint_normal_chart_supplies_both_skew_tensor_connection_coefficients :
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
  ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
    A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
(∀ (s t : (q : S4) → E.Fiber q),
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
    mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
      inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
∀ (a b : S4) (c : Bool),
  let Uplus := S4LocalTwistedCharts.plusBase E a b;
  let Uminus := S4LocalTwistedCharts.minusBase E a b;
  let O := sphereMap c ⁻¹' (Uplus ∩ Uminus);
  let Z := E4 × E4;
  let B := Fin 2 × Fin 2;
  let C := EuclideanSpace ℂ B;
  let L := C →L[ℂ] C;
  let Dplus := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let Dminus := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let colP := fun (j : B) (q : S4) =>
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q);
  let colM := fun (j : B) (q : S4) =>
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q);
  let coordP := fun (q : S4) (z : TwistedPlus E q) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (colP j q) z) : C);
  let coordM := fun (q : S4) (z : TwistedMinus E q) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (colM j q) z) : C);
  let unitRead := fun (y v : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y v;
  let normalValue := fun (z : Z) =>
    Real.cos ‖z.1‖ • ((sphereMap c z.2 : S4) : E5) + Real.sinc ‖z.1‖ • unitRead z.2 z.1;
  let physicalRead := fun q : S4 =>
    if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q;
  ∀ y₀ ∈ O,
    ∃ (r R : ℝ) (N : Z → S4),
      0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
      (∀ z : Z, (N z : E5) = normalValue z) ∧
      (∀ y : E4, N (0,y) = sphereMap c y) ∧
      let Ω := Metric.ball (0 : E4) r ×ˢ Metric.ball y₀ R
      let F := fun z : Z => physicalRead (N z)
      ContDiff ℝ ∞ normalValue ∧
      ContDiffOn ℝ ∞ F Ω ∧
      (∀ z ∈ Ω, F z ∈ O ∧ sphereMap c (F z) = N z ∧
        InnerProductGeometry.angle ((sphereMap c z.2 : S4) : E5) (N z : E5) = ‖z.1‖) ∧
      (∀ y ∈ Metric.ball y₀ R, F (0,y) = y) ∧
      let dF := fun (z : Z) (i : Fin 4) =>
        fderiv ℝ F z (S4StereographicMetric.basis i,0)
      (∀ z ∈ Ω, ∀ i : Fin 4,
        fderiv ℝ normalValue z (S4StereographicMetric.basis i,0) =
          ambientDerivative c (F z) (dF z i)) ∧
      ∃ (ΓP ΓM : Fin 4 → Z → L),
        (∀ i, ContDiffOn ℝ ∞ (ΓP i) Ω ∧ ContDiffOn ℝ ∞ (ΓM i) Ω) ∧
        (∀ i z, z ∈ Ω → (ΓP i z).adjoint = -(ΓP i z) ∧ (ΓM i z).adjoint = -(ΓM i z)) ∧
        ∀ (i : Fin 4) z, z ∈ Ω → ∀ u : C,
          ΓP i z u =
            ∑ j : B, u j • coordP (sphereMap c (F z))
              (Dplus (colP j) (sphereMap c (F z)) (nativeTangent c (F z) (dF z i))) ∧
          ΓM i z u =
            ∑ j : B, u j • coordM (sphereMap c (F z))
              (Dminus (colM j) (sphereMap c (F z)) (nativeTangent c (F z) (dF z i))) := by
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric a b c Uplus Uminus O Z B C L Dplus Dminus colP colM coordP coordM
    unitRead normalValue physicalRead y₀ hy₀
  have hUplus : IsOpen Uplus := S4LocalTwistedCharts.plus_base_open E a b
  have hUminus : IsOpen Uminus := S4LocalTwistedCharts.minus_base_open E a b
  obtain ⟨r, R, hr, hrHalf, hR, hF, hChart, hDerivative⟩ :=
    joint_physical_chart_on_product c (Uplus ∩ Uminus) (hUplus.inter hUminus) y₀ hy₀
  refine ⟨r, R, jointNormal c, hr, hrHalf, hR, jointNormal_value c, jointNormal_zero c, ?_⟩
  intro Ω F
  refine ⟨jointValue_smooth c, hF, hChart, (fun y _ => jointPhysical_zero c y), ?_⟩
  intro dF
  have hDer (z : Z) (hz : z ∈ Ω) (i : Fin 4) :
      fderiv ℝ normalValue z (S4StereographicMetric.basis i,0) =
        ambientDerivative c (F z) (dF z i) :=
    hDerivative z hz (S4StereographicMetric.basis i,0)
  refine ⟨hDer, ?_⟩
  let W (i : Fin 4) (z : Z) := fderiv ℝ normalValue z (S4StereographicMetric.basis i,0)
  have hNormalSmooth : ContDiff ℝ ∞ normalValue := jointValue_smooth c
  have hNormalDerivative : ContDiff ℝ ∞ (fderiv ℝ normalValue) :=
    hNormalSmooth.fderiv_right (m := ∞) (by simp)
  have hW (i : Fin 4) : ContDiffOn ℝ ∞ (W i) Ω :=
    (hNormalDerivative.clm_apply contDiff_const).contDiffOn
  have hPointP (z : Z) (hz : z ∈ Ω) : sphereMap c (F z) ∈ Uplus :=
    (hChart z hz).1.1
  have hPointM (z : Z) (hz : z ∈ Ω) : sphereMap c (F z) ∈ Uminus :=
    (hChart z hz).1.2
  have hB252 :=
    S4TwistedUnitaryCovariantCoordinates.twisted_unitary_covariant_coordinate_laws
      E A hA hComplex hMetric a b
  let KP (p : S4) (j : B) : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p := Dplus (colP j) p
  let KM (p : S4) (j : B) : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p := Dminus (colM j) p
  let ΓP (i : Fin 4) (z : Z) : L := columnsOperator (connectionColumns c F dF colP KP i z)
  let ΓM (i : Fin 4) (z : Z) : L := columnsOperator (connectionColumns c F dF colM KM i z)
  run_tac do liftM (recordBoundary "ACTUAL_COMMON_CHART_AND_ORIGINAL_B252_CONNECTION")
  have hAmbient (i : Fin 4) (z : Z) (hz : z ∈ Ω) :
      W i z = ambientDerivative c (F z) (dF z i) := hDer z hz i
  have hP := connectionColumns_laws c F dF W colP KP hF hPointP hW hAmbient hB252.1.1 hB252.1.2.1
  have hM := connectionColumns_laws c F dF W colM KM hF hPointM hW hAmbient hB252.2.1 hB252.2.2.1
  refine ⟨ΓP, ΓM, (fun i => ⟨hP.1 i, hM.1 i⟩),
    (fun i z hz => ⟨hP.2 i z hz, hM.2 i z hz⟩), ?_⟩
  intro i z _hz u
  exact ⟨columnsOperator_apply (connectionColumns c F dF colP KP i z) u,
    columnsOperator_apply (connectionColumns c F dF colM KM i z) u⟩

run_cmd recordBoundary "ORIGINAL_JOINT_PROJECTED_TENSOR_CONNECTION_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4JointNormalTwistedConnectionCoefficients
