import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section

open Set MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes

def ExpectedWholeB2662 : Prop :=
  let E2 := EuclideanSpace ℝ (Fin 2)
  let coord : E2 ≃L[ℝ] (Fin 2 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let OneForm := Fin 2 → E2 → ℂ
  let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
  let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
  let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
  let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
  let relative := fun (A B : OneForm) (i : Fin 2) (x : E2) => firstChern (A i x - B i x)
  let flux := fun (A B : OneForm) (i : Fin 2) (x : E2) =>
    (![relative A B 1 x, -relative A B 0 x] : Fin 2 → ℝ) i
  let face := fun (A B : OneForm) (a b : Fin 2 → ℝ) (i : Fin 2) (r : ℝ) =>
    ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      flux A B i (coord.symm (i.insertNth r z))
  ∀ (O : Set E2) (A B : OneForm), IsOpen O →
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) →
    (∀ x ∈ O,
      d 0 (fun y => A 1 y - B 1 y) x - d 1 (fun y => A 0 y - B 0 y) x =
        curv A x - curv B x) ∧
    ∀ (a b : Fin 2 → ℝ), a ≤ b → coord.symm '' Icc a b ⊆ O →
      (∫ z in Icc a b, (firstChern (curv A (coord.symm z)) -
        firstChern (curv B (coord.symm z)))) =
        ∑ i : Fin 2, (face A B a b i (b i) - face A B a b i (a i)) ∧
      ∀ (g : E2 → Circle),
        let transform := fun (C : OneForm) (i : Fin 2) (x : E2) =>
          (g x : ℂ) * C i x * (g x : ℂ)⁻¹ - d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹
        (∀ i x, relative (transform A) (transform B) i x = relative A B i x) ∧
        ∀ (i : Fin 2) (r : ℝ),
          face (transform A) (transform B) a b i r = face A B a b i r

set_option Elab.async false
set_option maxHeartbeats 2000000

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev Coordinates := Fin 2 → ℝ
private abbrev OneForm := Fin 2 → E2 → ℂ

private abbrev coord : E2 ≃L[ℝ] Coordinates :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)

private abbrev basisVector (i : Fin 2) : E2 := EuclideanSpace.single i 1

private abbrev directional (i : Fin 2) (f : E2 → ℂ) (x : E2) :=
  fderiv ℝ f x (basisVector i)

private abbrev curvature (A : OneForm) (x : E2) :=
  directional 0 (A 1) x - directional 1 (A 0) x

private abbrev firstChern (z : ℂ) : ℝ := (Complex.I * z).re / (2 * Real.pi)

private abbrev relative (A B : OneForm) (i : Fin 2) (x : E2) :=
  firstChern (A i x - B i x)

private abbrev flux (A B : OneForm) (i : Fin 2) (x : E2) :=
  (![relative A B 1 x, -relative A B 0 x] : Fin 2 → ℝ) i

private abbrev face (A B : OneForm) (a b : Coordinates) (i : Fin 2) (r : ℝ) :=
  ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    flux A B i (coord.symm (i.insertNth r z))

private abbrev transform (g : E2 → Circle) (A : OneForm) (i : Fin 2) (x : E2) :=
  (g x : ℂ) * A i x * (g x : ℂ)⁻¹ -
    directional i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹

private abbrev SmoothOn (A : OneForm) (O : Set E2) :=
  ∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) O

private def chernMap : ℂ →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • (Complex.reCLM.comp (Complex.I • ContinuousLinearMap.id ℝ ℂ))

private theorem chernMap_apply (z : ℂ) : chernMap z = firstChern z := by
  simp [chernMap, div_eq_mul_inv, mul_comm]

private theorem derivative_at {O : Set E2} {f : E2 → ℂ} {x : E2}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hx : x ∈ O) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp) x hx).differentiableAt (hO.mem_nhds hx)

private theorem directional_continuousOn {O : Set E2} {f : E2 → ℂ}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (i : Fin 2) :
    ContinuousOn (directional i f) O :=
  (ContinuousLinearMap.apply ℝ ℂ (basisVector i)).continuous.comp_continuousOn'
    (hf.continuousOn_fderiv_of_isOpen hO (by simp))

private theorem curvature_continuousOn {O : Set E2} {A : OneForm}
    (hO : IsOpen O) (hA : SmoothOn A O) : ContinuousOn (curvature A) O :=
  (directional_continuousOn hO (hA 1) 0).sub (directional_continuousOn hO (hA 0) 1)

private theorem curvature_difference {O : Set E2} {A B : OneForm}
    (hO : IsOpen O) (hA : SmoothOn A O) (hB : SmoothOn B O) (x : E2) (hx : x ∈ O) :
    directional 0 (fun y => A 1 y - B 1 y) x - directional 1 (fun y => A 0 y - B 0 y) x =
      curvature A x - curvature B x := by
  simp only [directional, curvature,
    fderiv_fun_sub (derivative_at hO (hA 1) hx) (derivative_at hO (hB 1) hx),
    fderiv_fun_sub (derivative_at hO (hA 0) hx) (derivative_at hO (hB 0) hx),
    sub_apply]
  exact sub_sub_sub_comm _ _ _ _

private abbrev coordinateRelativeDerivative (A B : OneForm) (i : Fin 2) (z : Coordinates) :
    Coordinates →L[ℝ] ℝ :=
  (chernMap.comp (fderiv ℝ (fun y => A i y - B i y) (coord.symm z))).comp
    (coord.symm : Coordinates →L[ℝ] E2)

private abbrev fluxDerivative (A B : OneForm) (i : Fin 2) (z : Coordinates) :
    Coordinates →L[ℝ] ℝ :=
  (![coordinateRelativeDerivative A B 1 z, -coordinateRelativeDerivative A B 0 z] :
    Fin 2 → Coordinates →L[ℝ] ℝ) i

private theorem flux_hasFDerivAt {O : Set E2} {A B : OneForm}
    (hO : IsOpen O) (hA : SmoothOn A O) (hB : SmoothOn B O)
    {z : Coordinates} (hz : coord.symm z ∈ O) (i : Fin 2) :
    HasFDerivAt (fun w => flux A B i (coord.symm w)) (fluxDerivative A B i z) z := by
  have h (j : Fin 2) : HasFDerivAt (fun w => relative A B j (coord.symm w))
      (coordinateRelativeDerivative A B j z) z := by
    have hdiff : HasFDerivAt (fun y => A j y - B j y)
        (fderiv ℝ (fun y => A j y - B j y) (coord.symm z)) (coord.symm z) :=
      ((derivative_at hO (hA j) hz).sub (derivative_at hO (hB j) hz)).hasFDerivAt
    simpa only [Function.comp_def, relative, chernMap_apply] using
      (chernMap.hasFDerivAt.comp (coord.symm z) hdiff).comp z coord.symm.hasFDerivAt
  fin_cases i
  · exact h 1
  · exact (h 0).neg

private theorem flux_divergence {O : Set E2} {A B : OneForm}
    (hO : IsOpen O) (hA : SmoothOn A O) (hB : SmoothOn B O)
    {z : Coordinates} (hz : coord.symm z ∈ O) :
    (∑ i : Fin 2, fluxDerivative A B i z (Pi.single i 1)) =
      firstChern (curvature A (coord.symm z)) - firstChern (curvature B (coord.symm z)) := by
  rw [Fin.sum_univ_two]
  change chernMap (directional 0 (fun y => A 1 y - B 1 y) (coord.symm z)) +
    -(chernMap (directional 1 (fun y => A 0 y - B 0 y) (coord.symm z))) = _
  rw [← sub_eq_add_neg, ← map_sub, curvature_difference hO hA hB _ hz, map_sub]
  simp only [chernMap_apply]

private theorem oriented_box {O : Set E2} {A B : OneForm}
    (hO : IsOpen O) (hA : SmoothOn A O) (hB : SmoothOn B O)
    {a b : Coordinates} (hle : a ≤ b) (hbox : coord.symm '' Icc a b ⊆ O) :
    (∫ z in Icc a b, (firstChern (curvature A (coord.symm z)) -
      firstChern (curvature B (coord.symm z)))) =
      ∑ i : Fin 2, (face A B a b i (b i) - face A B a b i (a i)) := by
  have hmem : MapsTo coord.symm (Icc a b) O :=
    fun z hz => hbox (mem_image_of_mem coord.symm hz)
  have hdiv z (hz : z ∈ Icc a b) :=
    flux_divergence hO hA hB (hmem hz)
  have hcont : ContinuousOn (fun z => firstChern (curvature A (coord.symm z)) -
      firstChern (curvature B (coord.symm z))) (Icc a b) := by
    have h (C : OneForm) (hC : SmoothOn C O) :
        ContinuousOn (fun x => firstChern (curvature C x)) O := by
      simpa only [chernMap_apply] using
        chernMap.continuous.comp_continuousOn' (curvature_continuousOn hO hC)
    exact ((h A hA).sub (h B hB)).comp coord.symm.continuous.continuousOn hmem
  have hint : IntegrableOn (fun z => ∑ i, fluxDerivative A B i z (Pi.single i 1)) (Icc a b) :=
    (hcont.congr hdiv).integrableOn_compact isCompact_Icc
  calc
    _ = ∫ z in Icc a b, ∑ i, fluxDerivative A B i z (Pi.single i 1) :=
      setIntegral_congr_fun measurableSet_Icc (fun z hz => (hdiv z hz).symm)
    _ = _ := by
      refine integral_divergence_of_hasFDerivAt_off_countable' (n := 1) a b hle
        (fun i z => flux A B i (coord.symm z)) (fluxDerivative A B)
        ∅ Set.countable_empty ?_ ?_ hint
      · intro i z hz
        exact (flux_hasFDerivAt hO hA hB (hmem hz) i).continuousAt.continuousWithinAt
      · intro z hz i
        have hcoord (j : Fin 2) : z j ∈ Ioo (a j) (b j) := hz.1 j (mem_univ j)
        have hzbox : z ∈ Icc a b :=
          ⟨fun j => (hcoord j).1.le, fun j => (hcoord j).2.le⟩
        exact flux_hasFDerivAt hO hA hB (hmem hzbox) i

private theorem relative_transform (g : E2 → Circle) (A B : OneForm)
    (i : Fin 2) (x : E2) : relative (transform g A) (transform g B) i x = relative A B i x := by
  apply congrArg firstChern
  have conj_eq (w : ℂ) : (g x : ℂ) * w * (g x : ℂ)⁻¹ = w := by
    rw [mul_comm (g x : ℂ) w, mul_assoc, mul_inv_cancel₀ (g x).coe_ne_zero, mul_one]
  change (g x : ℂ) * A i x * (g x : ℂ)⁻¹ -
      directional i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹ -
    ((g x : ℂ) * B i x * (g x : ℂ)⁻¹ -
      directional i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹) = A i x - B i x
  rw [sub_sub_sub_cancel_right, conj_eq, conj_eq]

private theorem face_transform (g : E2 → Circle) (A B : OneForm) (a b : Coordinates)
    (i : Fin 2) (r : ℝ) : face (transform g A) (transform g B) a b i r = face A B a b i r := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  simp only [flux, relative_transform]

/-- The ordered line's curvature difference integrates to the signed relative flux
on the original box faces, with invariance under a common circle-valued gauge. -/
theorem the_same_ordered_axis_line_supplies_its_actual_oriented_box_stokes :
    ExpectedWholeB2662 := by
  dsimp only [ExpectedWholeB2662]
  intro O A B hO hSmooth
  have hA : SmoothOn A O := fun i => (hSmooth i).1
  have hB : SmoothOn B O := fun i => (hSmooth i).2
  refine ⟨curvature_difference hO hA hB, ?_⟩
  intro a b hle hbox
  exact ⟨oriented_box hO hA hB hle hbox,
    fun g => ⟨relative_transform g A B, face_transform g A B a b⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes
