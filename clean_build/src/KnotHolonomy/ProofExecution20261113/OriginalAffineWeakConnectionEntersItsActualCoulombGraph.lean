import KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall
import KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombKeepsItsCommonEnergyAndW16

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet weakJet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
  (integerDeck integerRotationEntry integerLift)

def OriginalNativeAffineWeakRows (K O : Set E4) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) : Prop :=
  let ν : Measure E4 := volume.restrict K
  (∀ i, MemLp (A i) 2 ν) ∧ (∀ j i, MemLp (J j i) 2 ν) ∧
  ∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∀ j i, (∫ x, φ x • J j i x ∂ν) =
      -(∫ x, fderiv ℝ φ x (S4StereographicMetric.basis j) • A i x ∂ν)

def ExpectedActualAffineUnitBallKeepsItsOriginalWeakRows : Prop :=
  ∀ (K O : Set E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (y : E4) (r : ℝ),
    let ψ := fun x : E4 => y + r • x
    IsCompact K → IsOpen O → O ⊆ K → 0 < r → ψ '' Ball ⊆ O →
    OriginalNativeAffineWeakRows K O A J →
    OriginalNativeAffineWeakRows Ball Ball (fun i x => r • A i (ψ x))
      (fun j i x => r ^ 2 • J j i (ψ x))

def ExpectedActualAffineConnectionEntersTheSameTraceGraphAndCurvature : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (K O : Set E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (y : E4) (r : ℝ) (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X),
    let ψ := fun x : E4 => y + r • x
    IsCompact K → IsOpen O → O ⊆ K → 0 < r → ψ '' Ball ⊆ O →
    OriginalNativeAffineWeakRows K O A J → actualTraceGraph X tr →
    ∃ a : Fin 4 → X,
      (∀ i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ] fun x => r • A i (ψ x)) ∧
      (∀ j i, (fun x : E4 => (a i).val.2 j x) =ᵐ[μ] fun x => r ^ 2 • J j i (ψ x)) ∧
      ∀ᵐ x ∂μ, ∀ i j,
        curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j =
          r ^ 2 • curvatureRow (fun k => A k (ψ x)) (fun k l => J k l (ψ x)) i j

def ExpectedActualAffineConnectionKeepsTheSameIntegerDeckRows : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (x₀ y : E4) (r : ℝ)
    (A : Fin 4 → E4 → V) (X : Submodule ℝ (Jet 2)) (a : Fin 4 → X),
    let ψ := fun x : E4 => y + r • x
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
    let μ₀ : Measure E4 := volume.restrict (ψ '' Ball)
    0 < r →
    (∀ k x, ψ (integerDeck ν k x) = centered k (ψ x)) →
    (∀ i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ] fun x => r • A i (ψ x)) →
    (∀ (k : ℤ) i, A i =ᵐ[μ₀] fun x : E4 =>
      ∑ j : Fin 4, integerRotationEntry ν k j i • actualAd (integerLift ν ell k)⁻¹ (A j (centered k x))) →
    ∀ (k : ℤ) i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ] fun x =>
      ∑ j : Fin 4, integerRotationEntry ν k j i •
        actualAd (integerLift ν ell k)⁻¹ ((a j).val.1 (integerDeck ν k x))

open scoped InnerProductSpace
open OriginalWeakAffineRescalingPreservesItsActualCurvatureMass
  (the_original_weak_derivatives_and_physical_energy_follow_the_same_rescaling)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (colorRead the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalCompactGaugeLimitKeepsItsActualDeckAction
  (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume)

open private affineHomeomorph map_affine_volume from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

set_option Elab.async false
set_option maxRecDepth 4096

private theorem affine_ball_pushforward (y : E4) (r : ℝ) (hr : 0 < r) :
    let ψ := fun x : E4 => y + r • x
    MeasurePreserving ψ μ
      (ENNReal.ofReal ((r ^ 4)⁻¹) • (volume : Measure E4).restrict (ψ '' Ball)) := by
  intro ψ
  have hEmb : MeasurableEmbedding ψ := (affineHomeomorph y r hr.ne').measurableEmbedding
  refine ⟨hEmb.measurable, ?_⟩
  calc
    Measure.map ψ μ = (Measure.map ψ (volume : Measure E4)).restrict (ψ '' Ball) := by
      rw [hEmb.restrict_map, Set.preimage_image_eq Ball hEmb.injective]
      rfl
    _ = _ := by rw [map_affine_volume y r hr, Measure.restrict_smul]

private theorem compact_test_integrable {S K : Set E4} (hK : IsCompact K) (hS : MeasurableSet S)
    (hSK : S ⊆ K) {φ : E4 → ℝ} (hφ : Continuous φ) {f : E4 → V}
    (hf : MemLp f 2 ((volume : Measure E4).restrict S)) :
    Integrable (fun x => φ x • f x) ((volume : Measure E4).restrict S) := by
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hSK).trans_lt hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  apply (hf.integrable (by norm_num)).bdd_smul C hφ.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hS] with x hx
  exact hC x (hSK hx)

private theorem affine_ball_slot_memLp {K : Set E4} {f : E4 → V}
    (y : E4) (r s : ℝ) (hr : 0 < r) (hSub : (fun x : E4 => y + r • x) '' Ball ⊆ K)
    (hf : MemLp f 2 ((volume : Measure E4).restrict K)) :
    MemLp (fun x => s • f (y + r • x)) 2 μ := by
  have hImage := hf.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hWeighted := hImage.smul_measure
    (c := ENNReal.ofReal ((r ^ 4)⁻¹)) ENNReal.ofReal_ne_top
  exact (hWeighted.comp_measurePreserving (affine_ball_pushforward y r hr)).const_smul s

theorem the_actual_affine_unit_ball_keeps_its_original_weak_rows :
    ExpectedActualAffineUnitBallKeepsItsOriginalWeakRows := by
  intro K O A J y r ψ hK hO hOK hr hImage hRows
  obtain ⟨hA, hJ, hWeak⟩ := hRows
  have hImageK : ψ '' Ball ⊆ K := hImage.trans hOK
  have hBallO : Ball ⊆ ψ ⁻¹' O := fun x hx => hImage ⟨x, hx, rfl⟩
  have hBallK : Ball ⊆ ψ ⁻¹' K := fun x hx => hImageK ⟨x, hx, rfl⟩
  let Aρ (i : Fin 4) (x : E4) : V := r • A i (ψ x)
  let Jρ (j i : Fin 4) (x : E4) : V := r ^ 2 • J j i (ψ x)
  have hAρ (i : Fin 4) : MemLp (Aρ i) 2 μ :=
    affine_ball_slot_memLp y r r hr hImageK (hA i)
  have hJρ (j i : Fin 4) : MemLp (Jρ j i) 2 μ :=
    affine_ball_slot_memLp y r (r ^ 2) hr hImageK (hJ j i)
  let m := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin m) ℝ V := stdOrthonormalBasis ℝ V
  let u (c : Fin m) (i : Fin 4) (x : E4) := colorRead b c (A i x)
  let w (c : Fin m) (j i : Fin 4) (x : E4) := colorRead b c (J j i x)
  let κ (c d e : Fin m) := colorRead b c (bracket (b d) (b e))
  let H (c d : Fin m) := colorRead b c (b d)
  have hNativeColor (c : Fin m) (j i : Fin 4) (φ : E4 → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
      Integrable (fun x => w c j i x * φ x) ((volume : Measure E4).restrict K) ∧
      Integrable (fun x => u c i x * fderiv ℝ φ x (S4StereographicMetric.basis j))
        ((volume : Measure E4).restrict K) ∧
      (∫ x in K, w c j i x * φ x) =
        -(∫ x in K, u c i x * fderiv ℝ φ x (S4StereographicMetric.basis j)) := by
    let T := colorRead b c
    let D := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
    have hD : Continuous D := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hLeft := compact_test_integrable hK hK.measurableSet (Subset.rfl) hφ.continuous (hJ j i)
    have hRight := compact_test_integrable hK hK.measurableSet (Subset.rfl) hD (hA i)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [w, T, Function.comp_apply, map_smul, smul_eq_mul, mul_comm] using
        T.integrable_comp hLeft
    · simpa only [u, T, D, Function.comp_apply, map_smul, smul_eq_mul, mul_comm] using
        T.integrable_comp hRight
    · calc
        (∫ x in K, w c j i x * φ x) = T (∫ x in K, φ x • J j i x) := by
          simpa only [w, T, map_smul, smul_eq_mul, mul_comm] using T.integral_comp_comm hLeft
        _ = -T (∫ x in K, D x • A i x) := by rw [hWeak φ hφ hφK hφO j i, map_neg]
        _ = -(∫ x in K, u c i x * D x) := by
          congr 1
          simpa only [u, T, map_smul, smul_eq_mul, mul_comm] using (T.integral_comp_comm hRight).symm
  obtain ⟨hPullK, -, -, hRescaledColor, -⟩ :=
    the_original_weak_derivatives_and_physical_energy_follow_the_same_rescaling
      K O hK hO hOK m κ H u w (fun _ => 1) hNativeColor y r hr
  refine ⟨hAρ, hJρ, ?_⟩
  intro φ hφ hφCompact hSupport j i
  let D := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
  have hD : Continuous D := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hLeft : Integrable (fun x => φ x • Jρ j i x) μ :=
    compact_test_integrable (isCompact_closedBall (0 : E4) 1)
      Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall hφ.continuous (hJρ j i)
  have hRight : Integrable (fun x => D x • Aρ i x) μ :=
    compact_test_integrable (isCompact_closedBall (0 : E4) 1)
      Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall hD (hAρ i)
  change (∫ x, φ x • Jρ j i x ∂μ) = -(∫ x, D x • Aρ i x ∂μ)
  apply (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.2
  intro c
  let T := colorRead b c
  change T (∫ x, φ x • Jρ j i x ∂μ) = T (-(∫ x, D x • Aρ i x ∂μ))
  rw [map_neg, ← T.integral_comp_comm hLeft, ← T.integral_comp_comm hRight]
  let L : E4 → ℝ := fun x => (r ^ 2 * w c j i (ψ x)) * φ x
  let R : E4 → ℝ := fun x => (r * u c i (ψ x)) * D x
  have hL (x : E4) : T (φ x • Jρ j i x) = L x := by
    simp only [T, Jρ, L, w, map_smul, smul_eq_mul]
    ring
  have hR (x : E4) : T (D x • Aρ i x) = R x := by
    simp only [T, Aρ, R, u, map_smul, smul_eq_mul]
    ring
  simp_rw [hL, hR]
  have hOff (x : E4) (hx : x ∉ Ball) : x ∉ tsupport φ := fun h => hx (hSupport h)
  have hLIntegral : (∫ x in ψ ⁻¹' K, L x) = ∫ x, L x ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hPullK.measurableSet hBallK
    intro x hx
    have hZero : φ x = 0 := by
      by_contra h
      exact hOff x hx.2 (subset_tsupport φ h)
    simp only [L, hZero, mul_zero]
  have hRIntegral : (∫ x in ψ ⁻¹' K, R x) = ∫ x, R x ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hPullK.measurableSet hBallK
    intro x hx
    simp only [R, D, fderiv_of_notMem_tsupport ℝ (hOff x hx.2), _root_.zero_apply, mul_zero]
  have hScaled : (∫ x in ψ ⁻¹' K, L x) = -(∫ x in ψ ⁻¹' K, R x) :=
    (hRescaledColor c j i φ hφ hφCompact (hSupport.trans hBallO)).2.2
  rwa [hLIntegral, hRIntegral] at hScaled

private theorem affine_curvature_scale (r : ℝ) (A : Fin 4 → V)
    (J : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    curvatureRow (fun k => r • A k) (fun k l => r ^ 2 • J k l) i j =
      r ^ 2 • curvatureRow A J i j := by
  simp only [curvatureRow, map_smul, _root_.smul_apply, smul_smul, ← pow_two, smul_sub, smul_add]

theorem the_same_actual_affine_connection_enters_its_trace_graph_and_curvature :
    ExpectedActualAffineConnectionEntersTheSameTraceGraphAndCurvature := by
  intro K O A J y r X tr ψ hK hO hOK hr hImage hRows hGraph
  obtain ⟨hA, hJ, hWeak⟩ :=
    the_actual_affine_unit_ball_keeps_its_original_weak_rows K O A J y r hK hO hOK hr hImage hRows
  let jet (i : Fin 4) : Jet 2 :=
    ⟨(hA i).toLp (fun x => r • A i (ψ x)), fun j => (hJ j i).toLp (fun x => r ^ 2 • J j i (ψ x))⟩
  have hValue (i : Fin 4) : (fun x => (jet i).1 x) =ᵐ[μ] fun x => r • A i (ψ x) :=
    (hA i).coeFn_toLp
  have hDerivative (j i : Fin 4) : (fun x => (jet i).2 j x) =ᵐ[μ] fun x => r ^ 2 • J j i (ψ x) :=
    (hJ j i).coeFn_toLp
  have hMember (i : Fin 4) : jet i ∈ X := by
    change jet i ∈ (X : Set (Jet 2))
    rw [hGraph.1]
    intro φ hφ hφK hφBall j
    calc
      _ = ∫ x, φ x • (r ^ 2 • J j i (ψ x)) ∂μ :=
        integral_congr_ae ((hDerivative j i).mono fun x hx => congrArg (φ x • ·) hx)
      _ = -(∫ x, fderiv ℝ φ x (S4StereographicMetric.basis j) • (r • A i (ψ x)) ∂μ) :=
        hWeak φ hφ hφK hφBall j i
      _ = _ := by
        congr 1
        exact integral_congr_ae ((hValue i).symm.mono fun x hx =>
          congrArg (fderiv ℝ φ x (S4StereographicMetric.basis j) • ·) hx)
  let a (i : Fin 4) : X := ⟨jet i, hMember i⟩
  refine ⟨a, hValue, hDerivative, ?_⟩
  have hValues : ∀ᵐ x ∂μ, ∀ i, (jet i).1 x = r • A i (ψ x) := eventually_all.2 hValue
  have hDerivatives : ∀ᵐ x ∂μ, ∀ j i, (jet i).2 j x = r ^ 2 • J j i (ψ x) :=
    eventually_all.2 (fun j => eventually_all.2 (hDerivative j))
  filter_upwards [hValues, hDerivatives] with x hx hdx
  intro i j
  change curvatureRow (fun k => (jet k).1 x) (fun k l => (jet l).2 k x) i j = _
  rw [show (fun k => (jet k).1 x) = (fun k => r • A k (ψ x)) from funext hx,
      show (fun k l => (jet l).2 k x) = (fun k l => r ^ 2 • J k l (ψ x)) from
        funext (fun k => funext (hdx k))]
  exact affine_curvature_scale r (fun k => A k (ψ x)) (fun k l => J k l (ψ x)) i j

theorem the_same_actual_affine_connection_keeps_its_integer_deck_rows :
    ExpectedActualAffineConnectionKeepsTheSameIntegerDeckRows := by
  intro ν ell hν x₀ y r A X a ψ centered μ₀ hr hIntertwine hRead hCentered k i
  obtain ⟨O, hO, _⟩ := the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  let R := O (Multiplicative.ofAdd (k : ZMod ν))
  have hR : (fun x : E4 => R x) = integerDeck ν k := funext (hO k)
  have hDeckMeasure : MeasurePreserving (integerDeck ν k) μ μ := by
    rw [← hR]
    exact the_actual_orthogonal_unit_ball_preserves_its_restricted_volume R
  let c := ENNReal.ofReal ((r ^ 4)⁻¹)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr 4))).ne'
  have hWeighted : ∀ᵐ x ∂(c • μ₀),
      A i x = ∑ j : Fin 4, integerRotationEntry ν k j i •
        actualAd (integerLift ν ell k)⁻¹ (A j (centered k x)) := by
    rw [Measure.ae_ennreal_smul_measure_eq hc]
    exact hCentered k i
  have hNative := (affine_ball_pushforward y r hr).quasiMeasurePreserving.ae hWeighted
  have hMoved : ∀ᵐ x ∂μ, ∀ j, (a j).val.1 (integerDeck ν k x) =
      r • A j (ψ (integerDeck ν k x)) :=
    eventually_all.2 fun j => hDeckMeasure.quasiMeasurePreserving.ae_eq_comp (hRead j)
  filter_upwards [hRead i, hNative, hMoved] with x hx hNativeX hMovedX
  change (a i).val.1 x = ∑ j : Fin 4, integerRotationEntry ν k j i •
    actualAd (integerLift ν ell k)⁻¹ ((a j).val.1 (integerDeck ν k x))
  rw [hx, hNativeX, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hIntertwine k x, hMovedX j, map_smul, smul_comm r]

end KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
