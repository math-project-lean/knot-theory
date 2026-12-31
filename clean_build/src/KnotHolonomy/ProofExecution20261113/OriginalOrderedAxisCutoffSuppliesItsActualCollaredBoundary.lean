import KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisCutoffSuppliesItsActualCollaredBoundary

def ExpectedWholeB2668 : Prop :=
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
  let weightedFace := fun (A B : OneForm) (χ : E2 → ℝ)
      (a b : Fin 2 → ℝ) (i : Fin 2) (r : ℝ) =>
    ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      χ (coord.symm (i.insertNth r z)) * flux A B i (coord.symm (i.insertNth r z))
  let correction := fun (A B : OneForm) (χ : E2 → ℝ) (x : E2) =>
    ∑ i : Fin 2, fderiv ℝ χ x (e i) * flux A B i x
  ∀ (O : Set E2) (A B : OneForm) (χ : E2 → ℝ), IsOpen O →
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) →
    ContDiffOn ℝ ∞ χ O →
    ∀ (a b : Fin 2 → ℝ), a ≤ b → coord.symm '' Icc a b ⊆ O →
      let interiorRead := ∫ z in Icc a b,
        χ (coord.symm z) *
          (firstChern (curv A (coord.symm z)) - firstChern (curv B (coord.symm z))) +
          correction A B χ (coord.symm z)
      interiorRead =
        ∑ i : Fin 2, (weightedFace A B χ a b i (b i) - weightedFace A B χ a b i (a i)) ∧
      (∀ (p : Fin 2), (∀ i, i ≠ p →
        ∀ z ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          χ (coord.symm (i.insertNth (a i) z)) = 0 ∧
          χ (coord.symm (i.insertNth (b i) z)) = 0) →
        interiorRead = weightedFace A B χ a b p (b p) - weightedFace A B χ a b p (a p)) ∧
      ∀ (g : E2 → Circle),
        let transform := fun (C : OneForm) (i : Fin 2) (x : E2) =>
          (g x : ℂ) * C i x * (g x : ℂ)⁻¹ - d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹
        ∀ (i : Fin 2) (r : ℝ),
          weightedFace (transform A) (transform B) χ a b i r = weightedFace A B χ a b i r

set_option Elab.async false

open private E2 Coordinates OneForm coord basisVector directional curvature firstChern relative
  flux face transform SmoothOn chernMap chernMap_apply derivative_at from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes

open OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes
  (the_same_ordered_axis_line_supplies_its_actual_oriented_box_stokes)

private abbrev cutoffLine (A B : OneForm) (χ : E2 → ℝ) : OneForm :=
  fun i x => χ x • (A i x - B i x)

private abbrev weightedFace (A B : OneForm) (χ : E2 → ℝ)
    (a b : Coordinates) (i : Fin 2) (r : ℝ) : ℝ :=
  ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    χ (coord.symm (i.insertNth r z)) * flux A B i (coord.symm (i.insertNth r z))

private abbrev weightedDensity (A B : OneForm) (χ : E2 → ℝ) (x : E2) : ℝ :=
  χ x * (firstChern (curvature A x) - firstChern (curvature B x)) +
    ∑ i : Fin 2, fderiv ℝ χ x (basisVector i) * flux A B i x

private theorem normalized_cutoff_density {O : Set E2} {A B : OneForm} {χ : E2 → ℝ}
    (hO : IsOpen O) (hA : SmoothOn A O) (hB : SmoothOn B O)
    (hχ : ContDiffOn ℝ ∞ χ O) {x : E2} (hx : x ∈ O)
    (hDifference :
      directional 0 (fun y => A 1 y - B 1 y) x - directional 1 (fun y => A 0 y - B 0 y) x =
        curvature A x - curvature B x) :
    firstChern (curvature (cutoffLine A B χ) x) - firstChern (curvature 0 x) =
      weightedDensity A B χ x := by
  have hχAt : DifferentiableAt ℝ χ x :=
    (hχ.differentiableOn (by simp) x hx).differentiableAt (hO.mem_nhds hx)
  have hProduct (i j : Fin 2) :
      directional i (cutoffLine A B χ j) x =
        χ x • directional i (fun y => A j y - B j y) x +
          fderiv ℝ χ x (basisVector i) • (A j x - B j x) := by
    change fderiv ℝ (fun y => χ y • (A j y - B j y)) x (basisVector i) = _
    let hJ := ((derivative_at hO (hA j) hx).sub (derivative_at hO (hB j) hx)).hasFDerivAt
    have h : HasFDerivAt (fun y => χ y • (A j y - B j y))
        (χ x • fderiv ℝ (fun y => A j y - B j y) x +
          (fderiv ℝ χ x).smulRight (A j x - B j x)) x := by
      exact (isBoundedBilinearMap_smul.hasFDerivAt (𝕜 := ℝ) (χ x, A j x - B j x)).comp x
        (hχAt.hasFDerivAt.prodMk hJ)
    exact congrArg (fun L : E2 →L[ℝ] ℂ => L (basisVector i)) h.fderiv
  have hCurl : curvature (cutoffLine A B χ) x =
      χ x • (curvature A x - curvature B x) +
        fderiv ℝ χ x (basisVector 0) • (A 1 x - B 1 x) -
        fderiv ℝ χ x (basisVector 1) • (A 0 x - B 0 x) := by
    rw [← hDifference]
    change directional 0 (cutoffLine A B χ 1) x - directional 1 (cutoffLine A B χ 0) x = _
    rw [hProduct 0 1, hProduct 1 0, smul_sub (χ x)]
    abel
  have hZero : curvature (0 : OneForm) x = 0 := by
    simp [curvature, directional]
  rw [hCurl, hZero]
  unfold weightedDensity
  rw [Fin.sum_univ_two]
  change _ = χ x * (firstChern (curvature A x) - firstChern (curvature B x)) +
    (fderiv ℝ χ x (basisVector 0) * firstChern (A 1 x - B 1 x) +
      fderiv ℝ χ x (basisVector 1) * -firstChern (A 0 x - B 0 x))
  simp only [← chernMap_apply, map_zero, sub_zero, map_add, map_sub, map_smul, smul_eq_mul, mul_neg]
  ring

private theorem cutoff_face (A B : OneForm) (χ : E2 → ℝ) (a b : Coordinates)
    (i : Fin 2) (r : ℝ) : face (cutoffLine A B χ) 0 a b i r = weightedFace A B χ a b i r := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  let x := coord.symm (i.insertNth r z)
  have hRelative (j : Fin 2) : relative (cutoffLine A B χ) 0 j x = χ x * relative A B j x := by
    change firstChern (χ x • (A j x - B j x) - 0) = χ x * firstChern (A j x - B j x)
    rw [sub_zero, ← chernMap_apply, map_smul, smul_eq_mul, chernMap_apply]
  change flux (cutoffLine A B χ) 0 i x = χ x * flux A B i x
  fin_cases i
  · exact hRelative 1
  · change -relative (cutoffLine A B χ) 0 0 x = χ x * -relative A B 0 x
    rw [hRelative 0, mul_neg]

private theorem weighted_face_eq_zero {A B : OneForm} {χ : E2 → ℝ} {a b : Coordinates}
    {i : Fin 2} {r : ℝ}
    (hZero : ∀ z ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      χ (coord.symm (i.insertNth r z)) = 0) :
    weightedFace A B χ a b i r = 0 := by
  calc
    _ = ∫ _ in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc (fun z hz => by rw [hZero z hz, zero_mul])
    _ = _ := integral_zero _ _

theorem the_same_ordered_axis_cutoff_supplies_its_actual_collared_boundary :
    ExpectedWholeB2668 := by
  dsimp only [ExpectedWholeB2668]
  intro O A B χ hO hSmooth hχ a b hle hbox
  have hA : SmoothOn A O := fun i => (hSmooth i).1
  have hB : SmoothOn B O := fun i => (hSmooth i).2
  let C := cutoffLine A B χ
  have hC (i : Fin 2) : ContDiffOn ℝ ∞ (C i) O := hχ.smul ((hA i).sub (hB i))
  have hActual := the_same_ordered_axis_line_supplies_its_actual_oriented_box_stokes O A B hO hSmooth
  have hCut := the_same_ordered_axis_line_supplies_its_actual_oriented_box_stokes O C 0 hO
    (fun i => ⟨hC i, contDiffOn_const⟩)
  have hInterior : (∫ z in Icc a b, weightedDensity A B χ (coord.symm z)) =
      ∑ i : Fin 2, (weightedFace A B χ a b i (b i) - weightedFace A B χ a b i (a i)) := by
    calc
      _ = ∫ z in Icc a b,
          (firstChern (curvature C (coord.symm z)) - firstChern (curvature 0 (coord.symm z))) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro z hz
        have hx : coord.symm z ∈ O := hbox (mem_image_of_mem coord.symm hz)
        exact (normalized_cutoff_density hO hA hB hχ hx (hActual.1 _ hx)).symm
      _ = _ := by
        simpa only [C, cutoff_face] using (hCut.2 a b hle hbox).1
  refine ⟨hInterior, ?_, ?_⟩
  · intro p hCollar
    change (∫ z in Icc a b, weightedDensity A B χ (coord.symm z)) =
      weightedFace A B χ a b p (b p) - weightedFace A B χ a b p (a p)
    rw [hInterior]
    apply Finset.sum_eq_single p
    · intro i _ hip
      have hLower : weightedFace A B χ a b i (a i) = 0 :=
        weighted_face_eq_zero (fun z hz => (hCollar i hip z hz).1)
      have hUpper : weightedFace A B χ a b i (b i) = 0 :=
        weighted_face_eq_zero (fun z hz => (hCollar i hip z hz).2)
      rw [hUpper, hLower, sub_zero]
    · intro hp
      exact (hp (Finset.mem_univ p)).elim
  · intro g i r
    have hRelative := ((hActual.2 a b hle hbox).2 g).1
    change weightedFace (transform g A) (transform g B) χ a b i r = weightedFace A B χ a b i r
    apply setIntegral_congr_fun measurableSet_Icc
    intro z _
    simp only [flux, hRelative]

end KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisCutoffSuppliesItsActualCollaredBoundary
