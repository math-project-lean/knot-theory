import KnotHolonomy.ProofExecution20261113.OriginalRelativeCutoffFluxSuppliesItsActualCollaredBoundary
import KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisCutoffSuppliesItsActualCollaredBoundary

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativePartitionsRecoverTheirActualBoundary

universe u

set_option linter.unusedVariables false in
def RankTwoPartition : Prop :=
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
  ∀ (ι : Type u) [Fintype ι], ∀ (O : Set E4) (A B : OneForm) (χ : ι → E4 → ℝ),
    IsOpen O →
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) →
    (∀ j, ContDiffOn ℝ ∞ (χ j) O) →
    (∀ x ∈ O, ∑ j, χ j x = 1) →
    ∀ (lower upper : Fin 4 → ℝ), lower ≤ upper → coord.symm '' Icc lower upper ⊆ O →
      let density := fun (x : E4) => c4 A x - c4 B x
      let χDensity := fun j (x : E4) => χ j x * density x + correction A B (χ j) x
      let atFace := fun (i : Fin 4) (r : ℝ) z => coord.symm (i.insertNth r z)
      let read := fun (i : Fin 4) (x : E4) => normChar (flux A B i x)
      let face := fun (i : Fin 4) (r : ℝ) =>
        ∫ z in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove), read i (atFace i r z)
      (∀ x ∈ O, ∀ p, ∑ j, fderiv ℝ (χ j) x (b p) = 0) ∧
      (∀ x ∈ O, ∑ j, χDensity j x = density x) ∧
      (∀ j, IntegrableOn (fun z => χDensity j (coord.symm z)) (Icc lower upper) volume) ∧
      (∀ j (i : Fin 4) r, r ∈ Icc (lower i) (upper i) →
        IntegrableOn (fun z => χ j (atFace i r z) * read i (atFace i r z))
          (Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove)) volume) ∧
      (∀ i r, r ∈ Icc (lower i) (upper i) →
        (∑ j, weightedFace A B (χ j) lower upper i r) = face i r) ∧
      (∑ j, (∫ z in Icc lower upper, χDensity j (coord.symm z))) =
        (∫ z in Icc lower upper, density (coord.symm z)) ∧
      (∫ z in Icc lower upper, density (coord.symm z)) =
        ∑ i, (face i (upper i) - face i (lower i))

def OrderedFirstLinePartition : Prop :=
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
  ∀ (ι : Type u) [Fintype ι], ∀ (O : Set E2) (A B : OneForm) (χ : ι → E2 → ℝ),
    IsOpen O →
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) →
    (∀ j, ContDiffOn ℝ ∞ (χ j) O) →
    (∀ x ∈ O, ∑ j, χ j x = 1) →
    ∀ (lower upper : Fin 2 → ℝ), lower ≤ upper → coord.symm '' Icc lower upper ⊆ O →
      let density := fun (x : E2) => firstChern (curv A x) - firstChern (curv B x)
      let χDensity := fun j (x : E2) => χ j x * density x + correction A B (χ j) x
      let atFace := fun (i : Fin 2) (r : ℝ) z => coord.symm (i.insertNth r z)
      let read := fun (i : Fin 2) (x : E2) => flux A B i x
      let face := fun (i : Fin 2) (r : ℝ) =>
        ∫ z in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove), read i (atFace i r z)
      (∀ x ∈ O, ∀ p, ∑ j, fderiv ℝ (χ j) x (e p) = 0) ∧
      (∀ x ∈ O, ∑ j, χDensity j x = density x) ∧
      (∀ j, IntegrableOn (fun z => χDensity j (coord.symm z)) (Icc lower upper) volume) ∧
      (∀ j (i : Fin 2) r, r ∈ Icc (lower i) (upper i) →
        IntegrableOn (fun z => χ j (atFace i r z) * read i (atFace i r z))
          (Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove)) volume) ∧
      (∀ i r, r ∈ Icc (lower i) (upper i) →
        (∑ j, weightedFace A B (χ j) lower upper i r) = face i r) ∧
      (∑ j, (∫ z in Icc lower upper, χDensity j (coord.symm z))) =
        (∫ z in Icc lower upper, density (coord.symm z)) ∧
      (∫ z in Icc lower upper, density (coord.symm z)) =
        ∑ i, (face i (upper i) - face i (lower i))

def ExpectedWholeB2672 : Prop := RankTwoPartition.{u} ∧ OrderedFirstLinePartition.{u}


private theorem recover_partition {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type u} [Fintype ι] (coord : E ≃L[ℝ] (Fin (n + 1) → ℝ))
    (basis : Fin (n + 1) → E) (O : Set E) (χ : ι → E → ℝ)
    (density : E → ℝ) (read : Fin (n + 1) → E → ℝ)
    (hO : IsOpen O) (hχ : ∀ j, ContDiffOn ℝ ∞ (χ j) O)
    (hUnity : ∀ x ∈ O, ∑ j, χ j x = 1)
    (hDensity : ContinuousOn density O) (hRead : ∀ i, ContinuousOn (read i) O)
    (lower upper : Fin (n + 1) → ℝ) (hle : lower ≤ upper)
    (hBox : coord.symm '' Icc lower upper ⊆ O) :
    let piece := fun j x => χ j x * density x +
      ∑ i : Fin (n + 1), fderiv ℝ (χ j) x (basis i) * read i x
    let atFace := fun (i : Fin (n + 1)) (r : ℝ) z => coord.symm (i.insertNth r z)
    let weightedFace := fun (j : ι) (i : Fin (n + 1)) (r : ℝ) =>
      ∫ z in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
        χ j (atFace i r z) * read i (atFace i r z)
    let face := fun (i : Fin (n + 1)) (r : ℝ) =>
      ∫ z in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove), read i (atFace i r z)
    (∀ j, (∫ z in Icc lower upper, piece j (coord.symm z)) =
      ∑ i, (weightedFace j i (upper i) - weightedFace j i (lower i))) →
    (∀ x ∈ O, ∀ p, ∑ j, fderiv ℝ (χ j) x (basis p) = 0) ∧
    (∀ x ∈ O, ∑ j, piece j x = density x) ∧
    (∀ j, IntegrableOn (fun z => piece j (coord.symm z)) (Icc lower upper) volume) ∧
    (∀ j (i : Fin (n + 1)) r, r ∈ Icc (lower i) (upper i) →
      IntegrableOn (fun z => χ j (atFace i r z) * read i (atFace i r z))
        (Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove)) volume) ∧
    (∀ i r, r ∈ Icc (lower i) (upper i) → (∑ j, weightedFace j i r) = face i r) ∧
    (∑ j, (∫ z in Icc lower upper, piece j (coord.symm z))) =
      (∫ z in Icc lower upper, density (coord.symm z)) ∧
    (∫ z in Icc lower upper, density (coord.symm z)) =
      ∑ i, (face i (upper i) - face i (lower i)) := by
  classical
  intro piece atFace weightedFace face hParent
  have hDχ (x : E) (hx : x ∈ O) (p : Fin (n + 1)) : ∑ j, fderiv ℝ (χ j) x (basis p) = 0 := by
    have hMem : ∀ᶠ y in nhds x, y ∈ O := hO.mem_nhds hx
    have hLocal : (fun y => ∑ j, χ j y) =ᶠ[nhds x] (fun _ : E => (1 : ℝ)) :=
      hMem.mono (fun y hy => hUnity y hy)
    have hD (j : ι) : DifferentiableAt ℝ (χ j) x :=
      ((hχ j).differentiableOn (by simp) x hx).differentiableAt (hO.mem_nhds hx)
    have hOperator : ∑ j, fderiv ℝ (χ j) x = 0 := by
      rw [← fderiv_fun_sum (fun j _ => hD j), hLocal.fderiv_eq, fderiv_const_apply]
    have hEval := congrArg (fun L : E →L[ℝ] ℝ => L (basis p)) hOperator
    simpa only [_root_.sum_apply, _root_.zero_apply] using hEval
  have hSumPiece (x : E) (hx : x ∈ O) : ∑ j, piece j x = density x := by
    have hCorrection : (∑ j, ∑ i : Fin (n + 1), fderiv ℝ (χ j) x (basis i) * read i x) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_mul, hDχ x hx i, zero_mul]
    simp only [piece]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hUnity x hx, one_mul, hCorrection, add_zero]
  have hMapBox : MapsTo coord.symm (Icc lower upper) O :=
    fun z hz => hBox (mem_image_of_mem _ hz)
  have hPieceContinuous (j : ι) : ContinuousOn (piece j) O :=
    ((hχ j).continuousOn.mul hDensity).add
      (continuousOn_finsetSum Finset.univ (fun i _ =>
        (((hχ j).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const).mul (hRead i)))
  have hInt (j : ι) : IntegrableOn (fun z => piece j (coord.symm z)) (Icc lower upper) volume :=
    ((hPieceContinuous j).comp coord.symm.continuous.continuousOn hMapBox).integrableOn_compact isCompact_Icc
  have hMapFace (i : Fin (n + 1)) (r : ℝ) (hr : r ∈ Icc (lower i) (upper i)) :
      MapsTo (atFace i r) (Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove)) O :=
    fun z hz => hMapBox (Fin.insertNth_mem_Icc.mpr ⟨hr, hz⟩)
  have hI (j : ι) (i : Fin (n + 1)) (r : ℝ) (hr : r ∈ Icc (lower i) (upper i)) :
      IntegrableOn (fun z => χ j (atFace i r z) * read i (atFace i r z))
        (Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove)) volume := by
    have hFace : Continuous (atFace i r) :=
      coord.symm.continuous.comp (continuous_const.finInsertNth i continuous_id)
    exact (((hχ j).continuousOn.mul (hRead i)).comp hFace.continuousOn
      (hMapFace i r hr)).integrableOn_compact isCompact_Icc
  have hSumFace (i : Fin (n + 1)) (r : ℝ) (hr : r ∈ Icc (lower i) (upper i)) :
      (∑ j, weightedFace j i r) = face i r := by
    simp only [weightedFace, face]
    rw [← integral_finsetSum Finset.univ (fun j _ => hI j i r hr)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    change (∑ j, χ j (atFace i r z) * read i (atFace i r z)) = read i (atFace i r z)
    rw [← Finset.sum_mul, hUnity _ (hMapFace i r hr hz), one_mul]
  have hSumBox : (∑ j, ∫ z in Icc lower upper, piece j (coord.symm z)) =
      ∫ z in Icc lower upper, density (coord.symm z) := by
    rw [← integral_finsetSum Finset.univ (fun j _ => hInt j)]
    exact setIntegral_congr_fun measurableSet_Icc (fun z hz => hSumPiece _ (hMapBox hz))
  refine ⟨hDχ, hSumPiece, hInt, hI, hSumFace, hSumBox, ?_⟩
  calc
    _ = ∑ j, ∫ z in Icc lower upper, piece j (coord.symm z) := hSumBox.symm
    _ = ∑ j, ∑ i, (weightedFace j i (upper i) - weightedFace j i (lower i)) :=
      Finset.sum_congr rfl (fun j _ => hParent j)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_sub_distrib, hSumFace i _ ⟨hle i, le_rfl⟩, hSumFace i _ ⟨le_rfl, hle i⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
private theorem recover_rank_two_partition : RankTwoPartition.{u} := by
  classical
  delta RankTwoPartition
  intro E4 K OneForm b d dc da F cyc sq CS a Da T Q dQ dT wedge
    coord flux normChar c4 weightedFace correction ι _ O A B χ hO hAB hχ hUnity lower upper hle hBox
    density χDensity atFace read face
  obtain ⟨hT, _, _, hTrans, _⟩ :=
    OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression.the_original_relative_transgression_differentiates_to_the_curvature_square_difference
      O A B hO hAB
  let N : ℂ →L[ℝ] ℝ := (8 * Real.pi ^ 2)⁻¹ • Complex.reCLM
  have hN (q : ℂ) : N q = normChar q := by
    change (8 * Real.pi ^ 2)⁻¹ * q.re = q.re / (8 * Real.pi ^ 2)
    rw [div_eq_mul_inv, mul_comm]
  have hContT (i j k l : Fin 4) : ContinuousOn (fun x => dc i (T A B j k l) x) O :=
    ((hT j k l).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hContDT : ContinuousOn (dT A B) O :=
    (((hContT 0 1 2 3).sub (hContT 1 0 2 3)).add (hContT 2 0 1 3)).sub (hContT 3 0 1 2)
  have hDensity : ContinuousOn density O := by
    refine (N.continuous.comp_continuousOn' hContDT).congr ?_
    intro x hx
    change normChar (wedge A x) - normChar (wedge B x) = N (dT A B x)
    rw [show dT A B x = wedge A x - wedge B x from hTrans x hx, N.map_sub, hN, hN]
  have hFlux (i : Fin 4) : ContinuousOn (flux A B i) O := by
    fin_cases i
    · exact (hT 1 2 3).continuousOn
    · exact (hT 0 2 3).continuousOn.neg
    · exact (hT 0 1 3).continuousOn
    · exact (hT 0 1 2).continuousOn.neg
  have hRead (i : Fin 4) : ContinuousOn (read i) O := by
    simpa only [read, hN] using N.continuous.comp_continuousOn' (hFlux i)
  have hParent (j : ι) :
      (∫ z in Icc lower upper, χDensity j (coord.symm z)) =
        ∑ i, (weightedFace A B (χ j) lower upper i (upper i) -
          weightedFace A B (χ j) lower upper i (lower i)) :=
    (OriginalRelativeCutoffFluxSuppliesItsActualCollaredBoundary.the_same_relative_cutoff_flux_supplies_its_actual_collared_boundary
      O A B (χ j) hO hAB (hχ j) lower upper hle hBox).1
  exact recover_partition coord b O χ density read hO hχ hUnity hDensity hRead lower upper hle hBox hParent

open private chernMap chernMap_apply curvature_continuousOn from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes

set_option maxHeartbeats 1600000 in
private theorem recover_ordered_first_line_partition : OrderedFirstLinePartition.{u} := by
  classical
  delta OrderedFirstLinePartition
  intro E2 coord OneForm e d curv firstChern relative flux weightedFace correction
    ι _ O A B χ hO hAB hχ hUnity lower upper hle hBox density χDensity atFace read face
  have hA : ContinuousOn (curv A) O := curvature_continuousOn hO (fun i => (hAB i).1)
  have hB : ContinuousOn (curv B) O := curvature_continuousOn hO (fun i => (hAB i).2)
  have hChern (q : ℂ) : chernMap q = firstChern q := chernMap_apply q
  have hDensity : ContinuousOn density O := by
    have h : ContinuousOn
        ((fun x : E2 => firstChern (curv A x)) - fun x : E2 => firstChern (curv B x)) O := by
      simpa only [hChern] using
        (chernMap.continuous.comp_continuousOn' hA).sub (chernMap.continuous.comp_continuousOn' hB)
    apply h.congr
    intro x _
    simp only [density, Pi.sub_apply]
  have hRel (i : Fin 2) : ContinuousOn (relative A B i) O := by
    simpa only [relative, hChern, Pi.sub_apply] using
      chernMap.continuous.comp_continuousOn' ((hAB i).1.continuousOn.sub (hAB i).2.continuousOn)
  have hRead (i : Fin 2) : ContinuousOn (read i) O := by
    fin_cases i
    · exact hRel 1
    · exact (hRel 0).neg
  have hParent (j : ι) :
      (∫ z in Icc lower upper, χDensity j (coord.symm z)) =
        ∑ i, (weightedFace A B (χ j) lower upper i (upper i) -
          weightedFace A B (χ j) lower upper i (lower i)) :=
    (OriginalOrderedAxisCutoffSuppliesItsActualCollaredBoundary.the_same_ordered_axis_cutoff_supplies_its_actual_collared_boundary
      O A B (χ j) hO hAB (hχ j) lower upper hle hBox).1
  exact recover_partition coord e O χ density read hO hχ hUnity hDensity hRead lower upper hle hBox hParent

theorem the_same_relative_partitions_recover_their_actual_boundary : ExpectedWholeB2672.{u} :=
  ⟨recover_rank_two_partition.{u}, recover_ordered_first_line_partition.{u}⟩


end KnotHolonomy.ProofExecution20261113.OriginalRelativePartitionsRecoverTheirActualBoundary
