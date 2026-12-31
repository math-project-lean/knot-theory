import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators Convolution
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualConvolutionDerivatives

def ExpectedWholeB2408 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O : Set E), IsOpen O → IsCompact (closure O) →
    let ν := μ.restrict O
    ∀ (u : Lp ℝ 2 ν) (κ : E → ℝ), ContDiff ℝ ∞ κ → HasCompactSupport κ →
      let smooth := fun x : E => ∫ y, u y * κ (x - y) ∂ν
      ContDiff ℝ ∞ smooth ∧
      (∀ x : E,
        Integrable (fun y => u y * κ (x - y)) ν ∧
        ∀ i j : Fin 3,
          Integrable (fun y => u y * D i κ (x - y)) ν ∧
          Integrable (fun y => u y * D i (D j κ) (x - y)) ν ∧
          D i smooth x = (∫ y, u y * D i κ (x - y) ∂ν) ∧
          D i (D j smooth) x = (∫ y, u y * D i (D j κ) (x - y) ∂ν)) ∧
      ∀ (i : Fin 3) (d : Lp ℝ 2 ν),
        (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          (∫ y, u y * D i φ y ∂ν) = -(∫ y, d y * φ y ∂ν)) →
        ∀ x : E, tsupport (fun y => κ (x - y)) ⊆ O →
          D i smooth x = (∫ y, d y * κ (x - y) ∂ν)


open Function Filter
open scoped Topology

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def readPartial (v : E3) (f : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ f x v

private def restrictedConvolution (ν : Measure E3) (f g : E3 → ℝ) (x : E3) : ℝ :=
  ∫ y, f y * g (x - y) ∂ν

private theorem lp_integrable_on_compact_closure {O : Set E3} (hO : IsCompact (closure O))
    (u : Lp ℝ 2 ((volume : Measure E3).restrict O)) :
    Integrable (u : E3 → ℝ) ((volume : Measure E3).restrict O) := by
  have : IsFiniteMeasure ((volume : Measure E3).restrict O) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hO.measure_lt_top⟩
  exact memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num))

private theorem integrable_shifted_product {ν : Measure E3} {f g : E3 → ℝ}
    (hf : Integrable f ν) (hg : Continuous g) (hgc : HasCompactSupport g) (x : E3) :
    Integrable (fun y => f y * g (x - y)) ν := by
  obtain ⟨B, hB⟩ := hgc.isCompact.exists_bound_of_continuousOn hg.continuousOn
  let A := max B 0
  have hAbs (z : E3) : ‖g z‖ ≤ A := by
    by_cases hz : z ∈ tsupport g
    · exact (hB z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact le_max_right _ _
  refine (hf.norm.mul_const A).mono'
    (hf.aestronglyMeasurable.mul (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hAbs (x - y)) (norm_nonneg _)

private theorem partial_smooth (v : E3) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (readPartial v g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partial_hasCompactSupport (v : E3) {g : E3 → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (readPartial v g) :=
  hg.fderiv_apply ℝ v

private abbrev mulMap : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.lsmul ℝ ℝ

private theorem indicator_convolution_eq_restrict {O : Set E3} (hO : MeasurableSet O)
    (f g : E3 → ℝ) :
    (O.indicator f ⋆[mulMap, (volume : Measure E3)] g) =
      restrictedConvolution ((volume : Measure E3).restrict O) f g := by
  funext x
  rw [convolution_def, restrictedConvolution, ← integral_indicator hO]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change O.indicator f y * g (x - y) = O.indicator (fun t => f t * g (x - t)) y
    by_cases hy : y ∈ O
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy, zero_mul]

private theorem smooth_restricted_convolution {O : Set E3} (hO : MeasurableSet O) {f g : E3 → ℝ}
    (hf : Integrable f ((volume : Measure E3).restrict O))
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (restrictedConvolution ((volume : Measure E3).restrict O) f g) := by
  have hLift : Integrable (O.indicator f) (volume : Measure E3) :=
    (integrable_indicator_iff hO).2 hf
  rw [← indicator_convolution_eq_restrict hO]
  exact hgc.contDiff_convolution_right mulMap hLift.locallyIntegrable hg

private theorem partial_restricted_convolution {O : Set E3} (hO : MeasurableSet O) {f g : E3 → ℝ}
    (hf : Integrable f ((volume : Measure E3).restrict O))
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v x : E3) :
    readPartial v (restrictedConvolution ((volume : Measure E3).restrict O) f g) x =
      restrictedConvolution ((volume : Measure E3).restrict O) f (readPartial v g) x := by
  have hLift : Integrable (O.indicator f) (volume : Measure E3) :=
    (integrable_indicator_iff hO).2 hf
  have hDer := hgc.hasFDerivAt_convolution_right mulMap hLift.locallyIntegrable hg x
  have hValue := DFunLike.congr_fun hDer.fderiv v
  change fderiv ℝ (O.indicator f ⋆[mulMap, (volume : Measure E3)] g) x v =
    (O.indicator f ⋆[mulMap.precompR E3, (volume : Measure E3)] fderiv ℝ g) x v at hValue
  rw [convolution_precompR_apply mulMap hLift.locallyIntegrable (hgc.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero), indicator_convolution_eq_restrict hO,
    indicator_convolution_eq_restrict hO] at hValue
  exact hValue

private theorem reflection_hasFDerivAt (x y : E3) :
    HasFDerivAt (fun z : E3 => x - z) (-ContinuousLinearMap.id ℝ E3) y :=
  (hasFDerivAt_id y).const_sub x

private theorem reflection_smooth (x : E3) :
    ContDiff ℝ ∞ (fun y : E3 => x - y) := by
  refine contDiff_infty_iff_fderiv.mpr ⟨fun y => (reflection_hasFDerivAt x y).differentiableAt, ?_⟩
  have h : fderiv ℝ (fun y : E3 => x - y) = fun _ : E3 => -ContinuousLinearMap.id ℝ E3 :=
    funext fun y => (reflection_hasFDerivAt x y).fderiv
  rw [h]
  exact contDiff_const

private theorem partial_reflection (v x y : E3) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    readPartial v (fun z => g (x - z)) y = -readPartial v g (x - y) := by
  have hgDer := (hg.differentiable (by simp) (x - y)).hasFDerivAt
  have h := DFunLike.congr_fun (hgDer.comp y (reflection_hasFDerivAt x y)).fderiv v
  simpa only [readPartial, Function.comp_def, ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg] using h

private theorem weak_reflection_identity {ν : Measure E3} {f d g : E3 → ℝ}
    {O : Set E3} (v : E3) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hWeak : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ y, f y * readPartial v φ y ∂ν) = -(∫ y, d y * φ y ∂ν))
    (x : E3) (hInside : tsupport (fun y => g (x - y)) ⊆ O) :
    restrictedConvolution ν f (readPartial v g) x = restrictedConvolution ν d g x := by
  let φ := fun y => g (x - y)
  have hφ : ContDiff ℝ ∞ φ := hg.comp (reflection_smooth x)
  have hφc : HasCompactSupport φ := hgc.comp_homeomorph (Homeomorph.subLeft x)
  have hWeakEq := hWeak φ hφ hφc hInside
  have hLeft : (∫ y, f y * readPartial v φ y ∂ν) =
      -(restrictedConvolution ν f (readPartial v g) x) := by
    rw [restrictedConvolution, ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change f y * readPartial v (fun z => g (x - z)) y = -(f y * readPartial v g (x - y))
      rw [partial_reflection v x y hg, mul_neg]
  rw [hLeft] at hWeakEq
  exact neg_injective hWeakEq

/-- Smooth convolution on the original restricted spatial measure, with exact derivative reads. -/
theorem the_spatial_restricted_lp_has_its_actual_convolution_derivatives :
    ExpectedWholeB2408 := by
  intro O hOpen hCompact ν u κ hκ hκc smooth
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D (i : Fin 3) (f : E3 → ℝ) := readPartial (basis i) f
  have hO : MeasurableSet O := hOpen.measurableSet
  have hu : Integrable (u : E3 → ℝ) ν := lp_integrable_on_compact_closure hCompact u
  have hFirst (i : Fin 3) : D i smooth = restrictedConvolution ν u (D i κ) := by
    funext x
    exact partial_restricted_convolution hO hu (hκ.of_le (by simp)) hκc (basis i) x
  have hPartial (i : Fin 3) : ContDiff ℝ ∞ (D i κ) :=
    partial_smooth (basis i) hκ
  have hPartialC (i : Fin 3) : HasCompactSupport (D i κ) :=
    partial_hasCompactSupport (basis i) hκc
  refine ⟨smooth_restricted_convolution hO hu hκ hκc, ?_, ?_⟩
  · intro x
    refine ⟨integrable_shifted_product hu hκ.continuous hκc x, ?_⟩
    intro i j
    refine ⟨integrable_shifted_product hu (hPartial i).continuous (hPartialC i) x,
      integrable_shifted_product hu (partial_smooth (basis i) (hPartial j)).continuous
        (partial_hasCompactSupport (basis i) (hPartialC j)) x, congrFun (hFirst i) x, ?_⟩
    exact (congrArg (fun a : E3 → ℝ => D i a x) (hFirst j)).trans
      (partial_restricted_convolution hO hu ((hPartial j).of_le (by simp))
        (hPartialC j) (basis i) x)
  · intro i d hWeak x hInside
    have hTransfer : restrictedConvolution ν u (D i κ) x = restrictedConvolution ν d κ x :=
      weak_reflection_identity (basis i) hκ hκc hWeak x hInside
    exact (congrFun (hFirst i) x).trans hTransfer

end KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualConvolutionDerivatives
