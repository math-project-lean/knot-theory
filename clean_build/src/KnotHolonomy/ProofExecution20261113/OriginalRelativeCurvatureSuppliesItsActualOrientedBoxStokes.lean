import KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes

set_option linter.unusedVariables false in
def ExpectedWholeB2661 : Prop :=
let E4 := EuclideanSpace ℝ (Fin 4);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  da A i j x + A i x * A j x - A j x * A i x;
let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
  C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  A i x * A j x - A j x * A i x;
let CS := fun (A : OneForm) (i j k : Fin 4) (x : E4) =>
  Matrix.trace (cyc A (da A) i j k x + (2 / 3 : ℂ) • cyc A (sq A) i j k x);
let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
  da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
    - B j x * a A B i x + a A B i x * B j x;
let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
  Matrix.trace (2 • cyc (a A B) (F B) i j k x +
    cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
let Q := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
  Matrix.trace (B i x * a A B j x - B j x * a A B i x);
let dQ := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
  dc i (Q A B j k) x - dc j (Q A B i k) x + dc k (Q A B i j) x;
let dT := fun (A B : OneForm) (x : E4) =>
  dc 0 (T A B 1 2 3) x - dc 1 (T A B 0 2 3) x + dc 2 (T A B 0 1 3) x - dc 3 (T A B 0 1 2) x;
let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
  (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
let coord : E4 ≃L[ℝ] (Fin 4 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ);
let flux := fun (A B : OneForm) (i : Fin 4) (x : E4) =>
  (![T A B 1 2 3 x, -T A B 0 2 3 x, T A B 0 1 3 x, -T A B 0 1 2 x] : Fin 4 → ℂ) i;
let normChar := fun z : ℂ => z.re / (8 * Real.pi ^ 2);
let face := fun (A B : OneForm) (a b : Fin 4 → ℝ) (i : Fin 4) (r : ℝ) =>
  ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    normChar (flux A B i (coord.symm (i.insertNth r z)));
let c4 := fun (A : OneForm) (x : E4) => normChar (wedge A x);
∀ (O : Set E4) (A B : OneForm), IsOpen O →
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) →
  ∀ (a b : Fin 4 → ℝ), a ≤ b → coord.symm '' Icc a b ⊆ O →
    (∫ z in Icc a b, (c4 A (coord.symm z) - c4 B (coord.symm z))) =
      ∑ i : Fin 4, (face A B a b i (b i) - face A B a b i (a i)) ∧
    ∀ (g h : E4 → K), ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
      (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
      let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
        g x * C i x * h x - d i g x * h x;
      ∀ (i : Fin 4) (r : ℝ), r ∈ Icc (a i) (b i) →
        face (transform A) (transform B) a b i r = face A B a b i r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem the_same_relative_curvature_supplies_its_actual_oriented_box_stokes :
    ExpectedWholeB2661 := by
  classical
  delta ExpectedWholeB2661
  intro E4 K OneForm basis d dc da F cyc sq CS rel Da T Q dQ dT wedge
    coord flux normChar face c4 O A B hO hAB lower upper hle hBoxImage
  obtain ⟨hSmooth, _, _, hTrans, hGauge⟩ :=
    OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression.the_original_relative_transgression_differentiates_to_the_curvature_square_difference
      O A B hO hAB
  have hDensity (x : E4) (hx : x ∈ O) : dT A B x = wedge A x - wedge B x :=
    hTrans x hx
  let U : Set (Fin 4 → ℝ) := coord.symm ⁻¹' O
  have hU : IsOpen U := hO.preimage coord.symm.continuous
  have hBox : Icc lower upper ⊆ U := fun z hz => hBoxImage ⟨z, hz, rfl⟩
  let N : ℂ →L[ℝ] ℝ := (8 * Real.pi ^ 2)⁻¹ • Complex.reCLM
  have hN (q : ℂ) : N q = normChar q := by
    change (8 * Real.pi ^ 2)⁻¹ * q.re = q.re / (8 * Real.pi ^ 2)
    rw [div_eq_mul_inv, mul_comm]
  have hBasis (i : Fin 4) : coord.symm (Pi.single i (1 : ℝ)) = basis i := rfl
  have hFlux₀ : flux A B 0 = T A B 1 2 3 := rfl
  have hFlux₁ : flux A B 1 = (fun x => -T A B 0 2 3 x) := rfl
  have hFlux₂ : flux A B 2 = T A B 0 1 3 := rfl
  have hFlux₃ : flux A B 3 = (fun x => -T A B 0 1 2 x) := rfl
  have hFlux (i : Fin 4) : ContDiffOn ℝ ∞ (flux A B i) O := by
    fin_cases i
    · exact hSmooth 1 2 3
    · exact (hSmooth 0 2 3).neg
    · exact hSmooth 0 1 3
    · exact (hSmooth 0 1 2).neg
  have hNegative (x : E4) (i : Fin 4) (v : E4 → ℂ) :
      dc i (fun y => -v y) x = -dc i v x :=
    congrArg (fun L : E4 →L[ℝ] ℂ => L (basis i)) (fderiv_fun_neg (𝕜 := ℝ) (f := v) (x := x))
  have hSigned (x : E4) : (∑ i : Fin 4, dc i (flux A B i) x) = dT A B x := by
    rw [Fin.sum_univ_four, hFlux₀, hFlux₁, hFlux₂, hFlux₃,
      hNegative x 1 (T A B 0 2 3), hNegative x 3 (T A B 0 1 2)]
    dsimp only [dT]
    abel
  let f (i : Fin 4) (z : Fin 4 → ℝ) : ℝ := N (flux A B i (coord.symm z))
  let D (i : Fin 4) (z : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ := fderiv ℝ (f i) z
  have hFSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (f i) U :=
    N.contDiff.comp_contDiffOn
      ((hFlux i).comp coord.symm.contDiff.contDiffOn (fun _ hz => hz))
  have hDifferential (z : Fin 4 → ℝ) (hz : z ∈ U) (i : Fin 4) :
      HasFDerivAt (f i) (D i z) z :=
    (((hFSmooth i) z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
  have hColumn (z : Fin 4 → ℝ) (hz : z ∈ U) (i : Fin 4) :
      D i z (Pi.single i (1 : ℝ)) = N (dc i (flux A B i) (coord.symm z)) := by
    have hFluxDerivative : DifferentiableAt ℝ (flux A B i) (coord.symm z) :=
      (((hFlux i) _ hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hChain :
        HasFDerivAt (f i)
          (N.comp ((fderiv ℝ (flux A B i) (coord.symm z)).comp coord.symm.toContinuousLinearMap)) z :=
      N.hasFDerivAt.comp z (hFluxDerivative.hasFDerivAt.comp z coord.symm.hasFDerivAt)
    change fderiv ℝ (f i) z (Pi.single i (1 : ℝ)) = _
    rw [hChain.fderiv]
    change N (fderiv ℝ (flux A B i) (coord.symm z) (coord.symm (Pi.single i (1 : ℝ)))) = _
    rw [hBasis i]
  have hColContinuous (i : Fin 4) :
      ContinuousOn (fun z => D i z (Pi.single i (1 : ℝ))) U :=
    ((hFSmooth i).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hSumContinuous :
      ContinuousOn (fun z => ∑ i : Fin 4, D i z (Pi.single i (1 : ℝ))) U :=
    continuousOn_finsetSum Finset.univ (fun i _ => hColContinuous i)
  have hSumIntegrable :
      IntegrableOn (fun z => ∑ i : Fin 4, D i z (Pi.single i (1 : ℝ))) (Icc lower upper) :=
    (hSumContinuous.mono hBox).integrableOn_compact isCompact_Icc
  have hDivergence :=
    integral_divergence_of_hasFDerivAt_off_countable' (n := 3) lower upper hle
      f D ∅ countable_empty (fun i => (hFSmooth i).continuousOn.mono hBox)
      (fun z hz i => hDifferential z (hBox
        ⟨(fun j => (hz.1 j (mem_univ j)).1.le), (fun j => (hz.1 j (mem_univ j)).2.le)⟩) i)
      hSumIntegrable
  constructor
  · calc
      (∫ z in Icc lower upper, c4 A (coord.symm z) - c4 B (coord.symm z)) =
          ∫ z in Icc lower upper, ∑ i : Fin 4, D i z (Pi.single i (1 : ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro z hz
        symm
        calc
          _ = ∑ i : Fin 4, N (dc i (flux A B i) (coord.symm z)) :=
            Finset.sum_congr rfl (fun i _ => hColumn z (hBox hz) i)
          _ = N (∑ i : Fin 4, dc i (flux A B i) (coord.symm z)) := by rw [map_sum]
          _ = N (dT A B (coord.symm z)) := by rw [hSigned]
          _ = N (wedge A (coord.symm z) - wedge B (coord.symm z)) := by
            rw [hDensity (coord.symm z) (hBox hz)]
          _ = N (wedge A (coord.symm z)) - N (wedge B (coord.symm z)) := N.map_sub _ _
          _ = _ := by simp only [hN, c4]
      _ = ∑ i : Fin 4, (face A B lower upper i (upper i) - face A B lower upper i (lower i)) := by
        rw [hDivergence]
        simp only [f, hN, face]
  · intro g h hG hH hInv transform i r hr
    have hTOn (x : E4) (hx : x ∈ O) (i j k : Fin 4) :
        T (transform A) (transform B) i j k x = T A B i j k x :=
      hGauge g h hG hH hInv x hx i j k
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    have hInsert : i.insertNth r z ∈ Icc lower upper :=
      ⟨Fin.le_insertNth_iff.mpr ⟨hr.1, hz.1⟩, Fin.insertNth_le_iff.mpr ⟨hr.2, hz.2⟩⟩
    have hx : coord.symm (i.insertNth r z) ∈ O := hBox hInsert
    change normChar (flux (transform A) (transform B) i (coord.symm (i.insertNth r z))) =
      normChar (flux A B i (coord.symm (i.insertNth r z)))
    simp only [flux, hTOn _ hx]

end KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
