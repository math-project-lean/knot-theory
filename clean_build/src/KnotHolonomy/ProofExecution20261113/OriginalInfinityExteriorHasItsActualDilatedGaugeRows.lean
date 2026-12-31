import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy

noncomputable section

open Filter Set
open scoped _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityExteriorHasItsActualDilatedGaugeRows

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection originalCurvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead)

def ExpectedWholeB2584 : Prop :=
  ∀ (R : ℝ) (scale cut : ℕ → ℝ) (sC : ℕ → ℕ)
    (Ainv : Fin 4 → E4 → V) (Finv : E4 → Fin 4 → Fin 4 → V)
    (outsideGauge : ℕ → E4 → SU2) (outer soft : ℕ → Fin 4 → E4 → V)
    (softF : ℕ → E4 → Fin 4 → Fin 4 → V),
    0 < R → StrictMono sC → (∀ n, 0 < scale n) → Tendsto cut atTop (𝓝 0) →
    (∀ n, ContDiffOn ℝ ∞ (fun x : E4 => (outsideGauge n x : Matrix2)) {x | x ≠ 0}) →
    (∀ n i x, x ≠ 0 →
      direction (fun y => (outsideGauge n y : Matrix2)) i x =
        overlapRelativeRow (fun y => (outsideGauge n y : Matrix2)) (outer n)
          (fun j y => scale n • Ainv j (scale n • y)) i x) →
    (∀ᶠ n in atTop, ∀ x : E4, 3 * cut n < ‖x‖ →
      (∀ i, soft n i x = (scale n)⁻¹ • outer n i ((scale n)⁻¹ • x)) ∧
      ∀ i j, softF n x i j = actualAd (outsideGauge n ((scale n)⁻¹ • x)) (Finv x i j)) →
    (∀ n i j x, originalCurvature (dilatedConnection R (soft n)) i j x =
      R ^ 2 • softF n (R • x) i j) →
    ∀ δ : ℝ, 0 < δ →
      let W := {x : E4 | δ < ‖x‖}
      let H := fun n x => outsideGauge (sC n) ((scale (sC n))⁻¹ • (R • x))
      let before := fun n => dilatedConnection R (soft (sC n))
      let base := dilatedConnection R Ainv
      ∀ᶠ n in atTop,
        ContDiffOn ℝ ∞ (fun x : E4 => (H n x : Matrix2)) W ∧
        (∀ i x, x ∈ W →
          direction (fun y => (H n y : Matrix2)) i x =
            (H n x : Matrix2) * matrixRead (base i x) -
            matrixRead (before n i x) * (H n x : Matrix2)) ∧
        ∀ i j x, x ∈ W →
          originalCurvature (before n) i j x = actualAd (H n x) (R ^ 2 • Finv (R • x) i j)


private theorem matrixRead_real_smul (r : ℝ) (v : V) :
    matrixRead (r • v) = r • matrixRead v := by
  ext i j
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  change ((r • FullContracts20261013.ASDAdjoint.AdjointFiber.toEnd
    FullContracts20261013.ASDSectors.SU2Model v) (b j)) i =
    r • ((FullContracts20261013.ASDAdjoint.AdjointFiber.toEnd
      FullContracts20261013.ASDSectors.SU2Model v) (b j)) i
  rw [_root_.smul_apply, PiLp.smul_apply]

private def exteriorDilation (r : ℝ) : E4 →L[ℝ] E4 :=
  r • ContinuousLinearMap.id ℝ E4

private theorem direction_exterior_dilation (r : ℝ) {F : E4 → Matrix2} {x : E4}
    (hF : DifferentiableAt ℝ F (r • x)) (i : Fin 4) :
    direction (fun y : E4 => F (r • y)) i x = r • direction F i (r • x) := by
  have hD := (hF.hasFDerivAt.comp x (exteriorDilation r).hasFDerivAt).fderiv
  change fderiv ℝ (fun y : E4 => F (r • y)) x =
    (fderiv ℝ F (r • x)).comp (exteriorDilation r) at hD
  change fderiv ℝ (fun y : E4 => F (r • y)) x (S4StereographicMetric.basis i) =
    r • fderiv ℝ F (r • x) (S4StereographicMetric.basis i)
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply, exteriorDilation, _root_.smul_apply,
    ContinuousLinearMap.id_apply, map_smul]

/-- The original exterior gauge has the dilated matrix and curvature rows on
every fixed punctured exterior, along the original subsequence. -/
theorem the_same_infinity_exterior_has_its_actual_dilated_gauge_rows : ExpectedWholeB2584 := by
  intro R scale cut sC Ainv Finv outsideGauge outer soft softF
    hR hsC hScale hCut hSmooth hRow hSoft hCurvature δ hδ W H before base
  have hThree : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3) := tendsto_const_nhds
  have hCutDilation : Tendsto (fun n => 3 * cut (sC n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hThree.mul (hCut.comp hsC.tendsto_atTop)
  filter_upwards [hCutDilation.eventually_lt_const (mul_pos hR hδ),
    hsC.tendsto_atTop.eventually hSoft] with n hnCut hnSoft
  let t := scale (sC n)
  let q := t⁻¹ * R
  let F := fun x : E4 => (outsideGauge (sC n) x : Matrix2)
  have ht : 0 < t := hScale (sC n)
  have hq : 0 < q := mul_pos (inv_pos.mpr ht) hR
  have hCancel : t * q = R := by
    change t * (t⁻¹ * R) = R
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hCancel' : q * t = R := (mul_comm q t).trans hCancel
  have hCoord (x : E4) : q • x = t⁻¹ • (R • x) := (smul_smul _ _ _).symm
  have hMap : MapsTo (fun x : E4 => q • x) W {x : E4 | x ≠ 0} := by
    intro x hx
    have hxnorm : 0 < ‖x‖ := hδ.trans (show δ < ‖x‖ from hx)
    exact smul_ne_zero hq.ne' (norm_pos_iff.mp hxnorm)
  have hOutside (x : E4) (hx : x ∈ W) : 3 * cut (sC n) < ‖R • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact hnCut.trans (mul_lt_mul_of_pos_left (show δ < ‖x‖ from hx) hR)
  have hF : ContDiffOn ℝ ∞ F {x : E4 | x ≠ 0} := hSmooth (sC n)
  have hH : (fun x => (H n x : Matrix2)) = fun x => F (q • x) :=
    funext fun x => congrArg F (hCoord x).symm
  have hBefore (i : Fin 4) (x : E4) (hx : x ∈ W) :
      before n i x = q • outer (sC n) i (q • x) := by
    change R • soft (sC n) i (R • x) = _
    rw [(hnSoft (R • x) (hOutside x hx)).1 i, ← hCoord x, smul_smul, mul_comm R]
  refine ⟨?_, ?_, ?_⟩
  · rw [hH]
    exact hF.comp (contDiff_id.const_smul q).contDiffOn hMap
  · intro i x hx
    have hqOpen : IsOpen {x : E4 | x ≠ 0} := isClosed_singleton.isOpen_compl
    have hDiff : DifferentiableAt ℝ F (q • x) :=
      (hF.contDiffAt (hqOpen.mem_nhds (hMap hx))).differentiableAt (by simp)
    have hRowAt : direction F i (q • x) =
        overlapRelativeRow F (outer (sC n)) (fun j y => t • Ainv j (t • y)) i (q • x) :=
      hRow (sC n) i (q • x) (hMap hx)
    calc
      direction (fun y => (H n y : Matrix2)) i x = q • direction F i (q • x) := by
        rw [hH, direction_exterior_dilation q hDiff i]
      _ = (H n x : Matrix2) * matrixRead (base i x) -
          matrixRead (before n i x) * (H n x : Matrix2) := by
        rw [hRowAt, congrFun hH x, hBefore i x hx]
        change q • (F (q • x) * matrixRead (t • Ainv i (t • (q • x))) -
            matrixRead (outer (sC n) i (q • x)) * F (q • x)) =
          F (q • x) * matrixRead (R • Ainv i (R • x)) -
            matrixRead (q • outer (sC n) i (q • x)) * F (q • x)
        rw [smul_smul t q, hCancel, smul_sub]
        simp only [matrixRead_real_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hCancel']
  · intro i j x hx
    change originalCurvature (dilatedConnection R (soft (sC n))) i j x = _
    rw [hCurvature, (hnSoft (R • x) (hOutside x hx)).2 i j]
    exact ((actualAd (H n x)).map_smul (R ^ 2) (Finv (R • x) i j)).symm

end KnotHolonomy.ProofExecution20261113.OriginalInfinityExteriorHasItsActualDilatedGaugeRows
