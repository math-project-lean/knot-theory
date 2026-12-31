import KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeCutoffFluxSuppliesItsActualCollaredBoundary

set_option linter.unusedVariables false in
def ExpectedWholeB2667 : Prop :=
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
let c4 := fun (A : OneForm) (x : E4) => normChar (wedge A x);
let weightedFace := fun (A B : OneForm) (χ : E4 → ℝ)
    (a b : Fin 4 → ℝ) (i : Fin 4) (r : ℝ) =>
  ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (χ (coord.symm (i.insertNth r z))) *
      normChar (flux A B i (coord.symm (i.insertNth r z)));
let correction := fun (A B : OneForm) (χ : E4 → ℝ) (x : E4) =>
  ∑ i : Fin 4, fderiv ℝ χ x (b i) * normChar (flux A B i x);
∀ (O : Set E4) (A B : OneForm) (χ : E4 → ℝ), IsOpen O →
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) →
  ContDiffOn ℝ ∞ χ O →
  ∀ (a b : Fin 4 → ℝ), a ≤ b → coord.symm '' Icc a b ⊆ O →
    let interiorRead := ∫ z in Icc a b,
      χ (coord.symm z) * (c4 A (coord.symm z) - c4 B (coord.symm z)) +
        correction A B χ (coord.symm z);
    interiorRead =
      ∑ i : Fin 4, (weightedFace A B χ a b i (b i) - weightedFace A B χ a b i (a i)) ∧
    (∀ (p : Fin 4), (∀ i, i ≠ p →
      ∀ z ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        χ (coord.symm (i.insertNth (a i) z)) = 0 ∧
        χ (coord.symm (i.insertNth (b i) z)) = 0) →
      interiorRead = weightedFace A B χ a b p (b p) - weightedFace A B χ a b p (a p)) ∧
    ∀ (g h : E4 → K), ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
      (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
      let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
        g x * C i x * h x - d i g x * h x;
      ∀ (i : Fin 4) (r : ℝ), r ∈ Icc (a i) (b i) →
        weightedFace (transform A) (transform B) χ a b i r = weightedFace A B χ a b i r


private theorem weighted_column {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (coordBack : X →L[ℝ] Y) (normalize : ℂ →L[ℝ] ℝ)
    {χ : Y → ℝ} {v : Y → ℂ} {z : X} (q : X)
    (hχ : DifferentiableAt ℝ χ (coordBack z)) (hv : DifferentiableAt ℝ v (coordBack z)) :
    fderiv ℝ (fun w => χ (coordBack w) * normalize (v (coordBack w))) z q =
      χ (coordBack z) * normalize (fderiv ℝ v (coordBack z) (coordBack q)) +
        fderiv ℝ χ (coordBack z) (coordBack q) * normalize (v (coordBack z)) := by
  have hχChain := hχ.hasFDerivAt.comp z coordBack.hasFDerivAt
  have hvChain := normalize.hasFDerivAt.comp z (hv.hasFDerivAt.comp z coordBack.hasFDerivAt)
  have hProduct :
      fderiv ℝ (fun w => χ (coordBack w) * normalize (v (coordBack w))) z =
        χ (coordBack z) • (normalize.comp ((fderiv ℝ v (coordBack z)).comp coordBack)) +
          normalize (v (coordBack z)) • ((fderiv ℝ χ (coordBack z)).comp coordBack) :=
    (hχChain.fun_mul hvChain).fderiv
  rw [hProduct]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [mul_comm (normalize (v (coordBack z)))]

private theorem weighted_integral_eq_zero {X : Type} [MeasurableSpace X] (μ : Measure X)
    (s : Set X) (hs : MeasurableSet s) (χ v : X → ℝ) (hχ : ∀ z ∈ s, χ z = 0) :
    (∫ z in s, χ z * v z ∂μ) = 0 := by
  calc
    _ = ∫ z in s, (0 : ℝ) ∂μ :=
      setIntegral_congr_fun hs (fun z hz => by rw [hχ z hz, zero_mul])
    _ = 0 := by simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem the_same_relative_cutoff_flux_supplies_its_actual_collared_boundary :
    ExpectedWholeB2667 := by
  classical
  delta ExpectedWholeB2667
  intro E4 K OneForm basis d dc da F cyc sq CS rel Da T Q dQ dT wedge
    coord flux normChar c4 weightedFace correction O A B χ hO hAB hχ lower upper hle hBoxImage
    interiorRead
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
  let f (i : Fin 4) (z : Fin 4 → ℝ) : ℝ := χ (coord.symm z) * N (flux A B i (coord.symm z))
  let D (i : Fin 4) (z : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ := fderiv ℝ (f i) z
  have hχSmooth : ContDiffOn ℝ ∞ (fun z => χ (coord.symm z)) U :=
    hχ.comp coord.symm.contDiff.contDiffOn (fun _ hz => hz)
  have hFSmooth (i : Fin 4) : ContDiffOn ℝ ∞ (f i) U :=
    hχSmooth.mul (N.contDiff.comp_contDiffOn
      ((hFlux i).comp coord.symm.contDiff.contDiffOn (fun _ hz => hz)))
  have hDifferential (z : Fin 4 → ℝ) (hz : z ∈ U) (i : Fin 4) :
      HasFDerivAt (f i) (D i z) z :=
    (((hFSmooth i) z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
  have hColumn (z : Fin 4 → ℝ) (hz : z ∈ U) (i : Fin 4) :
      D i z (Pi.single i (1 : ℝ)) =
        χ (coord.symm z) * N (dc i (flux A B i) (coord.symm z)) +
          fderiv ℝ χ (coord.symm z) (basis i) * normChar (flux A B i (coord.symm z)) := by
    have hχDerivative : DifferentiableAt ℝ χ (coord.symm z) :=
      ((hχ _ hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hFluxDerivative : DifferentiableAt ℝ (flux A B i) (coord.symm z) :=
      (((hFlux i) _ hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hProduct := weighted_column coord.symm.toContinuousLinearMap N
      (Pi.single i (1 : ℝ)) hχDerivative hFluxDerivative
    change D i z (Pi.single i (1 : ℝ)) =
      χ (coord.symm z) * N (fderiv ℝ (flux A B i) (coord.symm z)
        (coord.symm (Pi.single i (1 : ℝ)))) +
      fderiv ℝ χ (coord.symm z) (coord.symm (Pi.single i (1 : ℝ))) *
        N (flux A B i (coord.symm z)) at hProduct
    rw [hBasis i, hN (flux A B i (coord.symm z))] at hProduct
    exact hProduct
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
  have hWhole : interiorRead =
      ∑ i : Fin 4, (weightedFace A B χ lower upper i (upper i) - weightedFace A B χ lower upper i (lower i)) := by
    calc
      interiorRead = ∫ z in Icc lower upper, ∑ i : Fin 4, D i z (Pi.single i (1 : ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro z hz
        symm
        calc
          _ = ∑ i : Fin 4,
              (χ (coord.symm z) * N (dc i (flux A B i) (coord.symm z)) +
                fderiv ℝ χ (coord.symm z) (basis i) * normChar (flux A B i (coord.symm z))) :=
            Finset.sum_congr rfl (fun i _ => hColumn z (hBox hz) i)
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, hSigned,
              hDensity (coord.symm z) (hBox hz), N.map_sub]
            simp only [hN, c4, correction]
      _ = _ := by
        rw [hDivergence]
        simp only [f, hN, weightedFace]
  refine ⟨hWhole, ?_, ?_⟩
  · intro p hZero
    have hLowerZero (i : Fin 4) (hi : i ≠ p) : weightedFace A B χ lower upper i (lower i) = 0 :=
      weighted_integral_eq_zero volume _ measurableSet_Icc
        (fun z => χ (coord.symm (i.insertNth (lower i) z)))
        (fun z => normChar (flux A B i (coord.symm (i.insertNth (lower i) z))))
        (fun z hz => (hZero i hi z hz).1)
    have hUpperZero (i : Fin 4) (hi : i ≠ p) : weightedFace A B χ lower upper i (upper i) = 0 :=
      weighted_integral_eq_zero volume _ measurableSet_Icc
        (fun z => χ (coord.symm (i.insertNth (upper i) z)))
        (fun z => normChar (flux A B i (coord.symm (i.insertNth (upper i) z))))
        (fun z hz => (hZero i hi z hz).2)
    rw [hWhole]
    exact Finset.sum_eq_single p
      (fun i _ hi => by rw [hUpperZero i hi, hLowerZero i hi, sub_self])
      (fun hp => (hp (Finset.mem_univ p)).elim)
  · intro g h hG hH hInv transform i r hr
    have hTOn (x : E4) (hx : x ∈ O) (i j k : Fin 4) :
        T (transform A) (transform B) i j k x = T A B i j k x :=
      hGauge g h hG hH hInv x hx i j k
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    have hInsert : i.insertNth r z ∈ Icc lower upper :=
      ⟨Fin.le_insertNth_iff.mpr ⟨hr.1, hz.1⟩, Fin.insertNth_le_iff.mpr ⟨hr.2, hz.2⟩⟩
    have hx : coord.symm (i.insertNth r z) ∈ O := hBox hInsert
    change χ (coord.symm (i.insertNth r z)) *
        normChar (flux (transform A) (transform B) i (coord.symm (i.insertNth r z))) =
      χ (coord.symm (i.insertNth r z)) * normChar (flux A B i (coord.symm (i.insertNth r z)))
    simp only [flux, hTOn _ hx]


end KnotHolonomy.ProofExecution20261113.OriginalRelativeCutoffFluxSuppliesItsActualCollaredBoundary
