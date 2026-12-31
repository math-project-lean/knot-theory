import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualConvolutionDerivatives
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialContinuousWeakPrimitivesHaveTheirActualConstantDifference

def ExpectedWholeB2418 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O : Set E), IsOpen O → IsPreconnected O → IsCompact (closure O) →
    let ν := μ.restrict O
    (∀ (u : Lp ℝ 2 ν) (f : E → ℝ), ContinuousOn f O → f =ᵐ[ν] ⇑u →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ i : Fin 3, (∫ x, u x * D i φ x ∂ν) = 0) →
      ∃ c : ℝ, ∀ x ∈ O, f x = c) ∧
    ∀ (u v : Lp ℝ 2 ν) (f g : E → ℝ), ContinuousOn f O → ContinuousOn g O →
      f =ᵐ[ν] ⇑u → g =ᵐ[ν] ⇑v →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ i : Fin 3, (∫ x, u x * D i φ x ∂ν) = (∫ x, v x * D i φ x ∂ν)) →
      ∃ c : ℝ, ∀ x ∈ O, f x - g x = c


open Function
open scoped Convolution
open SpatialRestrictedLpHasItsActualConvolutionDerivatives
  (the_spatial_restricted_lp_has_its_actual_convolution_derivatives)
open private lp_integrable_on_compact_closure from
  KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualConvolutionDerivatives

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev partialRead (i : Fin 3) (f : E3 → ℝ) (x : E3) := fderiv ℝ f x (basis3 i)

private def cutoffRadius (b : ℝ) (n : ℕ) : ℝ := b / (n + 1 : ℝ)

private theorem cutoffRadius_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 < cutoffRadius b n :=
  div_pos hb (by positivity)

private theorem cutoffRadius_le {b : ℝ} (hb : 0 < b) (n : ℕ) : cutoffRadius b n ≤ b :=
  div_le_self hb.le (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem cutoffRadius_tendsto (b : ℝ) : Tendsto (cutoffRadius b) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => b / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat b).comp (tendsto_add_atTop_nat 1)

private def mollifierBump (b : ℝ) (hb : 0 < b) (n : ℕ) : ContDiffBump (0 : E3) where
  rIn := cutoffRadius b n / 2
  rOut := cutoffRadius b n
  rIn_pos := half_pos (cutoffRadius_pos hb n)
  rIn_lt_rOut := half_lt_self (cutoffRadius_pos hb n)

private def convolveRestricted {ν : Measure E3} (u : Lp ℝ 2 ν)
    (κ : E3 → ℝ) (x : E3) : ℝ := ∫ y, u y * κ (x - y) ∂ν

private theorem reflected_tsupport_subset {κ : E3 → ℝ} {r : ℝ} {O : Set E3}
    (hκ : tsupport κ ⊆ Metric.closedBall 0 r)
    (x : E3) (hBall : Metric.closedBall x r ⊆ O) :
    tsupport (fun y => κ (x - y)) ⊆ O := by
  have hReflect : Continuous (fun y : E3 => x - y) := continuous_const.sub continuous_id
  have hSupp : tsupport (fun y => κ (x - y)) ⊆ (fun y => x - y) ⁻¹' tsupport κ :=
    closure_minimal (fun y hy => subset_closure hy) ((isClosed_tsupport κ).preimage hReflect)
  intro y hy
  have hR : ‖x - y‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hκ (hSupp hy)
  apply hBall
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact hR

private abbrev mulMap : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ

private theorem indicator_convolution_eq_restrict {O : Set E3} (hO : MeasurableSet O)
    (f κ : E3 → ℝ) (x : E3) :
    (κ ⋆[mulMap, (volume : Measure E3)] O.indicator f) x =
      ∫ y in O, f y * κ (x - y) := by
  rw [convolution_eq_swap, ← integral_indicator hO]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change κ (x - y) * O.indicator f y = O.indicator (fun z => f z * κ (x - z)) y
    by_cases hy : y ∈ O
    · simp only [indicator_of_mem hy, mul_comm]
    · simp only [indicator_of_notMem hy, mul_zero]

private theorem convolution_tendsto_interior {O : Set E3} (hO : IsOpen O)
    (hOCompact : IsCompact (closure O)) {f : E3 → ℝ}
    (u : Lp ℝ 2 ((volume : Measure E3).restrict O))
    (hf : ContinuousOn f O) (hfu : f =ᵐ[(volume : Measure E3).restrict O] ⇑u)
    (b : ℝ) (hb : 0 < b) {x : E3} (hx : x ∈ O) :
    Tendsto (fun n => convolveRestricted u ((mollifierBump b hb n).normed volume) x)
      atTop (𝓝 (f x)) := by
  let μ := (volume : Measure E3)
  let G : E3 → ℝ := O.indicator f
  have hu : Integrable (u : E3 → ℝ) (μ.restrict O) := lp_integrable_on_compact_closure hOCompact u
  have hfI : Integrable f (μ.restrict O) := (integrable_congr hfu).2 hu
  have hG : Integrable G μ := (integrable_indicator_iff hO.measurableSet).2 hfI
  have hfAt : Tendsto f (𝓝 x) (𝓝 (f x)) :=
    ((hf x hx).continuousAt (hO.mem_nhds hx)).tendsto
  have hInterior : ∀ᶠ y in 𝓝 x, y ∈ O := hO.mem_nhds hx
  have hNear : f =ᶠ[𝓝 x] G :=
    hInterior.mono fun y hy => (indicator_of_mem hy f).symm
  have hGAt : Tendsto G (𝓝 x) (𝓝 (f x)) := hfAt.congr' hNear
  have hProd : Tendsto (Function.uncurry (fun _ : ℕ => G)) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
    hGAt.comp tendsto_snd
  have hConv := ContDiffBump.convolution_tendsto_right
    (μ := μ) (φ := mollifierBump b hb) (g := fun _ : ℕ => G) (k := fun _ : ℕ => x)
    (cutoffRadius_tendsto b) (Eventually.of_forall fun _ => hG.aestronglyMeasurable)
    hProd tendsto_const_nhds
  apply hConv.congr
  intro n
  let κ := (mollifierBump b hb n).normed μ
  calc
    (κ ⋆[mulMap, μ] G) x = ∫ y in O, f y * κ (x - y) :=
      indicator_convolution_eq_restrict hO.measurableSet f κ x
    _ = convolveRestricted u κ x :=
      integral_congr_ae (hfu.mono fun y hy => congrArg (· * κ (x - y)) hy)

private theorem zeroLp_pair {ν : Measure E3} (φ : E3 → ℝ) :
    (∫ y, (0 : Lp ℝ 2 ν) y * φ y ∂ν) = 0 := by
  have h : (fun y => (0 : Lp ℝ 2 ν) y * φ y) =ᵐ[ν] fun _ => (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with y hy
    change (0 : Lp ℝ 2 ν) y = (0 : ℝ) at hy
    rw [hy, zero_mul]
  rw [integral_congr_ae h, integral_zero]

private theorem fderiv_eq_zero_of_basis {f : E3 → ℝ} {x : E3}
    (h : ∀ i : Fin 3, partialRead i f x = 0) : fderiv ℝ f x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hr : (∑ i : Fin 3, v i • basis3 i) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  calc
    fderiv ℝ f x v = fderiv ℝ f x (∑ i : Fin 3, v i • basis3 i) :=
      congrArg (fderiv ℝ f x) hr.symm
    _ = 0 := by simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]
    _ = (0 : E3 →L[ℝ] ℝ) v := rfl

private theorem weak_zero_is_locally_constant {O : Set E3} (hO : IsOpen O)
    (hCompact : IsCompact (closure O)) {f : E3 → ℝ}
    (u : Lp ℝ 2 ((volume : Measure E3).restrict O))
    (hf : ContinuousOn f O) (hfu : f =ᵐ[(volume : Measure E3).restrict O] ⇑u)
    (hWeak : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ i : Fin 3, (∫ y in O, u y * partialRead i φ y) = 0) :
    ∀ x ∈ O, ∃ r > 0, Metric.ball x r ⊆ O ∧ ∀ y ∈ Metric.ball x r, f y = f x := by
  intro x hx
  obtain ⟨a, ha, hBall⟩ := Metric.isOpen_iff.mp hO x hx
  let b := a / 2
  have hb : 0 < b := half_pos ha
  have hb' : b < a := half_lt_self ha
  let ν := (volume : Measure E3).restrict O
  let κ (n : ℕ) := (mollifierBump b hb n).normed (volume : Measure E3)
  let F (n : ℕ) := convolveRestricted u (κ n)
  have hSmall : Metric.ball x b ⊆ O := (Metric.ball_subset_ball hb'.le).trans hBall
  have hBuffer (y : E3) (hy : y ∈ Metric.ball x b) (n : ℕ) :
      Metric.closedBall y (cutoffRadius b n) ⊆ O := by
    intro z hz
    apply hBall
    have hy' : dist y x < b := hy
    have hz' : dist z y ≤ cutoffRadius b n := hz
    change dist z x < a
    have hRad := cutoffRadius_le hb n
    have hTri := dist_triangle z y x
    dsimp only [b] at hy' hRad
    linarith
  have hData (n : ℕ) :=
    the_spatial_restricted_lp_has_its_actual_convolution_derivatives O hO hCompact u (κ n)
      (mollifierBump b hb n).contDiff_normed (mollifierBump b hb n).hasCompactSupport_normed
  have hS (n : ℕ) : ContDiff ℝ ∞ (F n) := (hData n).1
  have hZero (n : ℕ) (y : E3) (hy : y ∈ Metric.ball x b) : fderiv ℝ (F n) y = 0 := by
    apply fderiv_eq_zero_of_basis
    intro i
    have hK : tsupport (κ n) ⊆ Metric.closedBall 0 (cutoffRadius b n) :=
      ((mollifierBump b hb n).tsupport_normed_eq (μ := (volume : Measure E3))).le
    have hInside : tsupport (fun z => κ n (y - z)) ⊆ O :=
      reflected_tsupport_subset hK y (hBuffer y hy n)
    have hTest (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
        (hφO : tsupport φ ⊆ O) :
        (∫ z, u z * partialRead i φ z ∂ν) = -(∫ z, (0 : Lp ℝ 2 ν) z * φ z ∂ν) := by
      rw [zeroLp_pair, neg_zero]
      exact hWeak φ hφ hφc hφO i
    have hDeriv := (hData n).2.2 i (0 : Lp ℝ 2 ν) hTest y hInside
    change partialRead i (F n) y = ∫ z, (0 : Lp ℝ 2 ν) z * κ n (y - z) ∂ν at hDeriv
    exact hDeriv.trans (zeroLp_pair (fun z => κ n (y - z)))
  refine ⟨b, hb, hSmall, fun y hy => ?_⟩
  have hConst (n : ℕ) : F n y = F n x := by
    have hBound (z : E3) (hz : z ∈ Metric.ball x b) : ‖fderiv ℝ (F n) z‖ ≤ (0 : ℝ) := by
      rw [hZero n z hz, norm_zero]
    have hMV := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ Metric.ball x b) => (hS n).differentiable (by simp) z) hBound
      (convex_ball x b) (Metric.mem_ball_self hb) hy
    rw [zero_mul] at hMV
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hMV (norm_nonneg _)))
  have hX : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    convolution_tendsto_interior hO hCompact u hf hfu b hb hx
  have hY : Tendsto (fun n => F n y) atTop (𝓝 (f y)) :=
    convolution_tendsto_interior hO hCompact u hf hfu b hb (hSmall hy)
  exact tendsto_nhds_unique hY (hX.congr fun n => (hConst n).symm)

private theorem constant_of_local_balls {O : Set E3} (hO : IsPreconnected O) (f : E3 → ℝ)
    (hLocal : ∀ x ∈ O, ∃ r > 0, Metric.ball x r ⊆ O ∧ ∀ y ∈ Metric.ball x r, f y = f x) :
    ∃ c : ℝ, ∀ x ∈ O, f x = c := by
  by_cases hne : O.Nonempty
  · obtain ⟨a, ha⟩ := hne
    let U := {x ∈ O | f x = f a}
    let V := {x ∈ O | f x ≠ f a}
    have hU : IsOpen U := by
      apply Metric.isOpen_iff.mpr
      intro x hx
      obtain ⟨r, hr, hIn, hEq⟩ := hLocal x hx.1
      exact ⟨r, hr, fun z hz => ⟨hIn hz, (hEq z hz).trans hx.2⟩⟩
    have hV : IsOpen V := by
      apply Metric.isOpen_iff.mpr
      intro x hx
      obtain ⟨r, hr, hIn, hEq⟩ := hLocal x hx.1
      exact ⟨r, hr, fun z hz => ⟨hIn hz, fun he => hx.2 ((hEq z hz).symm.trans he)⟩⟩
    have hCover : O ⊆ U ∪ V := by
      intro z hz
      by_cases h : f z = f a
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    refine ⟨f a, fun y hy => ?_⟩
    by_contra hne'
    obtain ⟨z, hz⟩ := hO U V hU hV hCover ⟨a, ha, ha, rfl⟩ ⟨y, hy, hy, hne'⟩
    exact hz.2.2.2 hz.2.1.2
  · exact ⟨0, fun x hx => (hne ⟨x, hx⟩).elim⟩

private theorem derivative_pair_integrable {O : Set E3} (hCompact : IsCompact (closure O))
    (u : Lp ℝ 2 ((volume : Measure E3).restrict O)) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (i : Fin 3) :
    Integrable (fun x => u x * partialRead i φ x) ((volume : Measure E3).restrict O) := by
  let ψ := partialRead i φ
  have hψ : Continuous ψ :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hψC : HasCompactSupport ψ := hφc.fderiv_apply ℝ (basis3 i)
  obtain ⟨M, hM⟩ := hψC.isCompact.exists_bound_of_continuousOn hψ.continuousOn
  have hB (x : E3) : ‖ψ x‖ ≤ max M 0 := by
    by_cases hx : x ∈ tsupport ψ
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  exact (lp_integrable_on_compact_closure hCompact u).mul_bdd
    hψ.aestronglyMeasurable (Eventually.of_forall hB)

/-- Continuous representatives of the same weak first derivative differ by a constant. -/
theorem the_spatial_continuous_weak_primitives_have_their_actual_constant_difference :
    ExpectedWholeB2418 := by
  intro O hO hConnected hCompact ν
  have hZero (u : Lp ℝ 2 ν) (f : E3 → ℝ) (hf : ContinuousOn f O) (hfu : f =ᵐ[ν] ⇑u)
      (hWeak : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ i : Fin 3, (∫ x, u x * partialRead i φ x ∂ν) = 0) :
      ∃ c : ℝ, ∀ x ∈ O, f x = c :=
    constant_of_local_balls hConnected f (weak_zero_is_locally_constant hO hCompact u hf hfu hWeak)
  refine ⟨hZero, ?_⟩
  intro u v f g hf hg hfu hgv hWeak
  let w : Lp ℝ 2 ν := u - v
  have hRep : (fun x => f x - g x) =ᵐ[ν] ⇑w := (hfu.sub hgv).trans (Lp.coeFn_sub u v).symm
  apply hZero w (fun x => f x - g x) (hf.sub hg) hRep
  intro φ hφ hφc hφO i
  have hu := derivative_pair_integrable hCompact u hφ hφc i
  have hv := derivative_pair_integrable hCompact v hφ hφc i
  have hProduct : (∫ x, w x * partialRead i φ x ∂ν) =
      ∫ x, (u x * partialRead i φ x - v x * partialRead i φ x) ∂ν := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x hx
    change w x = u x - v x at hx
    rw [hx, sub_mul]
  rw [hProduct, integral_sub hu hv]
  exact sub_eq_zero.mpr (hWeak φ hφ hφc hφO i)

end KnotHolonomy.ProofExecution20261113.SpatialContinuousWeakPrimitivesHaveTheirActualConstantDifference
