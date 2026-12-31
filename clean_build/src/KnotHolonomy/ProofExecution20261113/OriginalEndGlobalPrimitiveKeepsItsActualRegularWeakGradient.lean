import KnotHolonomy.ProofExecution20261113.OriginalEndRegularChartEstimateKeepsItsActualSmallerRadius
import KnotHolonomy.ProofExecution20261113.OriginalEndWeakRegularKernelHasItsActualPhysicalLocalPrimitive
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open Set Filter Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndGlobalPrimitiveKeepsItsActualRegularWeakGradient

open OriginalEndConeHasItsActualFiniteRegularAndAxisCover (RegularChartData)

def ExpectedWholeB2445 : Prop :=
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0),
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    ∀ (q : P) (C : RegularChartData K n hn q) (r : ℝ),
      0 < r → Metric.closedBall (0 : E) r ⊆ Metric.ball 0 (C.r / 2) →
      let O := Metric.ball (0 : E) (C.r / 2)
      let ν := (volume : Measure E).restrict O
      let chart := extChartAt (𝓡 3) q
      let z := fun w : E => chart q + C.L w
      let point := fun w : E => chart.symm (z w)
      let B := Metric.ball (0 : E) r
      ∀ (u : Lp E 2 μ) (uc : Lp E 2 ν) (prim : P → ℝ) (f : C(S3,ℝ)),
        (∀ᵐ w ∂ν, ∀ i : Fin 3, uc w i = ∑ j : Fin 3,
          u (point w) j * g.tensor (point w)
            (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z w) (C.L (basis i))) (e (point w) j)) →
        (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∀ i : Fin 3,
            Integrable (fun w => prim (point w) * fderiv ℝ φ w (basis i)) ν ∧
            Integrable (fun w => uc w i * φ w) ν ∧
            (∫ w, prim (point w) * fderiv ℝ φ w (basis i) ∂ν) =
              -(∫ w, uc w i * φ w ∂ν)) →
        (∃ (W : Set P) (c : ℝ), IsOpen W ∧ q ∈ W ∧
          ∀ p ∈ W, f p.val - prim p = c) →
        ∃ D : RegularChartData K n hn q,
          let O' := Metric.ball (0 : E) (D.r / 2)
          let ν' := (volume : Measure E).restrict O'
          let z' := fun w : E => chart q + D.L w
          let point' := fun w : E => chart.symm (z' w)
          D.L = C.L ∧ O' ⊆ B ∧
          ∃ ud : Lp E 2 ν',
            (∀ᵐ w ∂ν', ∀ i : Fin 3, ud w i = ∑ j : Fin 3,
              u (point' w) j * g.tensor (point' w)
                (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z' w) (D.L (basis i))) (e (point' w) j)) ∧
            ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O' →
              ∀ i : Fin 3,
                Integrable (fun w => f (point' w).val * fderiv ℝ φ w (basis i)) ν' ∧
                Integrable (fun w => ud w i * φ w) ν' ∧
                (∫ w, f (point' w).val * fderiv ℝ φ w (basis i) ∂ν') =
                  -(∫ w, ud w i * φ w ∂ν')

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

open OriginalEndRegularChartEstimateKeepsItsActualSmallerRadius

private abbrev Coordinates := EuclideanSpace ℝ (Fin 3)

private theorem compact_test_derivative (φ : Coordinates → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hK : HasCompactSupport φ) (v : Coordinates) :
    Integrable (fun x => fderiv ℝ φ x v) volume ∧ (∫ x, fderiv ℝ φ x v) = 0 := by
  have hDCont : Continuous (fun x => fderiv ℝ φ x v) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hD : Integrable (fun x => fderiv ℝ φ x v) volume :=
    hDCont.integrable_of_hasCompactSupport (hK.fderiv_apply ℝ v)
  have hVal : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hK
  have hZero : Integrable (fun x => fderiv ℝ (fun _ : Coordinates => (1 : ℝ)) x v * φ x) volume := by
    simp only [fderiv_const_apply, _root_.zero_apply, zero_mul]
    exact integrable_zero _ _ _
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Coordinates)) (f := fun _ : Coordinates => (1 : ℝ)) (g := φ) (v := v)
    hZero (by simpa only [one_mul] using hD) (by simpa only [one_mul] using hVal)
    (fun _ _ => differentiableAt_const (1 : ℝ)) (fun x _ => hφ.differentiable (by simp) x)
  refine ⟨hD, ?_⟩
  simpa only [one_mul, fderiv_const_apply, _root_.zero_apply, zero_mul, integral_zero, neg_zero] using hIBP

/-- Shrinking the original chart preserves the actual weak rows of the global primitive. -/
theorem the_same_original_end_global_primitive_keeps_its_actual_regular_weak_gradient :
    ExpectedWholeB2445 := by
  classical
  intro K n hn P E μ g e basis q C r hr hrO O ν chart z point B u uc prim f hRead hWeak hConst
  obtain ⟨W, c, hWO, hqW, hSame⟩ := hConst
  have hCR : 0 < C.r := C.estimate.1
  have hOOpen : IsOpen O := Metric.isOpen_ball
  have h0O : (0 : E) ∈ O := Metric.mem_ball_self (half_pos hCR)
  have hTarget (w : E) (hw : w ∈ O) : z w ∈ chart.target :=
    (C.estimate.2.2.2.2.2.1 w (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hw))).1
  have hPointO : ContinuousOn point O :=
    (continuousOn_extChartAt_symm q).comp
      (continuous_const.add C.L.continuous).continuousOn hTarget
  have hPoint0 : point 0 = q := by
    change chart.symm (chart q + C.L 0) = q
    rw [map_zero, add_zero]
    exact chart.left_inv (mem_extChartAt_source q)
  have hPointAt := (hPointO 0 h0O).continuousAt (hOOpen.mem_nhds h0O)
  have hWNear : point ⁻¹' W ∈ 𝓝 (0 : E) :=
    hPointAt.preimage_mem_nhds (hWO.mem_nhds (hPoint0.symm ▸ hqW))
  have hBNear : B ∈ 𝓝 (0 : E) := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hBNear hWNear)
  let r' := min ε C.r
  have hr' : 0 < r' := lt_min hε hCR
  have hr'C : r' ≤ C.r := min_le_right _ _
  obtain ⟨D,hL,hDr,_,_,_⟩ :=
    the_same_original_end_regular_chart_estimate_keeps_its_actual_smaller_radius
      K n hn q C r' hr' hr'C
  let Od := Metric.ball (0 : E) (D.r / 2)
  let νd := (volume : Measure E).restrict Od
  have hDBall : Od ⊆ Metric.ball (0 : E) ε := by
    apply Metric.ball_subset_ball
    rw [hDr]
    exact (by linarith : r' / 2 ≤ r').trans (min_le_left _ _)
  have hDB : Od ⊆ B := fun _ hw => (hεsub (hDBall hw)).1
  have hDW : MapsTo point Od W := fun _ hw => (hεsub (hDBall hw)).2
  have hDO : Od ⊆ O := hDB.trans (Metric.ball_subset_closedBall.trans hrO)
  have hMeasureLE : νd ≤ ν := Measure.restrict_mono_set (volume : Measure E) hDO
  have hRestrict : ν.restrict Od = νd := Measure.restrict_restrict_of_subset hDO
  obtain ⟨ud, hUd⟩ : ∃ ud : Lp E 2 νd, (ud : E → E) =ᵐ[νd] (uc : E → E) := by
    rw [← hRestrict]
    exact ⟨LpToLpRestrictCLM E E ℝ ν 2 Od uc, LpToLpRestrictCLM_coeFn ℝ Od uc⟩
  refine ⟨D,hL,hDB,ud,?_,?_⟩
  · filter_upwards [hUd, hRead.filter_mono (ae_mono hMeasureLE)] with w hw hRow
    intro i
    let readBody (L : E ≃L[ℝ] E) : ℝ :=
      let y := chart q + L w
      let p := chart.symm y
      ∑ j : Fin 3, u p j * g.tensor p
        (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm y (L (basis i))) (e p j)
    have hR : uc w i = readBody C.L := hRow i
    have hNormalizer := congrArg readBody hL.symm
    have hValue := congrArg (fun v : E => v i) hw
    exact hValue.trans (hR.trans hNormalizer)
  · simp only [hL]
    intro φ hφ hφK hφO i
    let d := fun w : E => fderiv ℝ φ w (basis i)
    have hφZero (w : E) (hw : w ∉ Od) : φ w = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hw (hφO h))
    have hDZero (w : E) (hw : w ∉ Od) : d w = 0 := by
      change fderiv ℝ φ w (basis i) = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hw (hφO h)), _root_.zero_apply]
    obtain ⟨hDGlob, hDIntZeroGlob⟩ := compact_test_derivative φ hφ hφK (basis i)
    have hDInt : Integrable d νd := hDGlob.mono_measure Measure.restrict_le_self
    have hDZeroInt : (∫ w, d w ∂νd) = 0 := by
      change (∫ w in Od, d w ∂volume) = 0
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hDZero]
      exact hDIntZeroGlob
    obtain ⟨hLeft, hRight, hIdentity⟩ := hWeak φ hφ hφK (hφO.trans hDB) i
    let left := fun w : E => prim (point w) * d w
    let right := fun w : E => uc w i * φ w
    let right' := fun w : E => ud w i * φ w
    have hLeftD : Integrable left νd := hLeft.mono_measure hMeasureLE
    have hRightEq : right =ᵐ[νd] right' := by
      filter_upwards [hUd] with w hw
      exact congrArg (fun v : E => v i * φ w) hw.symm
    have hRightD : Integrable right' νd := (hRight.mono_measure hMeasureLE).congr hRightEq
    have hLeftRestrict : (∫ w, left w ∂νd) = ∫ w, left w ∂ν := by
      rw [← hRestrict]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by simp only [left,hDZero w hw,mul_zero]
    have hRightRestrict : (∫ w, right w ∂νd) = ∫ w, right w ∂ν := by
      rw [← hRestrict]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by simp only [right,hφZero w hw,mul_zero]
    have hWeakD : (∫ w, left w ∂νd) = -(∫ w, right' w ∂νd) := by
      rw [hLeftRestrict, ← integral_congr_ae hRightEq, hRightRestrict]
      exact hIdentity
    have hDifference : (fun w : E => f (point w).val * d w) =
        fun w => left w + c * d w := by
      funext w
      by_cases hw : w ∈ Od
      · have hWc := hSame (point w) (hDW hw)
        change f (point w).val - prim (point w) = c at hWc
        change f (point w).val * d w = prim (point w) * d w + c * d w
        rw [show f (point w).val = prim (point w) + c by linarith, add_mul]
      · simp only [left, hDZero w hw, mul_zero, add_zero]
    have hConstD : Integrable (fun w => c * d w) νd := hDInt.const_mul c
    change Integrable (fun w => f (point w).val * d w) νd ∧ Integrable right' νd ∧
      (∫ w, f (point w).val * d w ∂νd) = -(∫ w, right' w ∂νd)
    rw [hDifference]
    refine ⟨hLeftD.add hConstD, hRightD, ?_⟩
    rw [integral_add hLeftD hConstD, integral_const_mul, hDZeroInt, mul_zero, add_zero, hWeakD]

end KnotHolonomy.ProofExecution20261113.OriginalEndGlobalPrimitiveKeepsItsActualRegularWeakGradient
