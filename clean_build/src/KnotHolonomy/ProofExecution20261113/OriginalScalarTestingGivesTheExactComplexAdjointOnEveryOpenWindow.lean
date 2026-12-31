import KnotHolonomy.ProofExecution20261113.OriginalRealWeakScalarRowsTestBothComplexCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4)

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarTestingGivesTheExactComplexAdjointOnEveryOpenWindow

private abbrev Color := Fin 2 × Fin 2
private abbrev Coeff := Fin 4 → Fin 4 → Fin 4 → E4 → ℝ
private abbrev MatrixField := Fin 4 → E4 → C4 →L[ℂ] C4

private theorem component_test {U : Set E4} {φ : E4 → C4}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ U)
    (s : Color) :
    ContDiff ℝ ∞ (fun x => φ x s) ∧ HasCompactSupport (fun x => φ x s) ∧
    tsupport (fun x => φ x s) ⊆ U := by
  have hs : Function.support (fun x => φ x s) ⊆ Function.support φ := by
    intro x hx hz
    apply hx
    change φ x s = 0
    rw [hz]
    rfl
  exact ⟨(contDiff_piLp 2).mp hφ s, hc.mono hs, (closure_mono hs).trans hu⟩

/- Recover the actual transposed row by applying the operator to a single
   basis vector. The matrix entries are real, so conjugation fixes them. -/
private theorem column (p : Color → Color → ℝ) (L : C4 →L[ℂ] C4)
    (hL : ∀ (u : C4) (s : Color), L u s = ∑ i : Color, p s i • u i)
    (i s : Color) :
    L (EuclideanSpace.single i (1 : ℂ)) s = (p s i : ℂ) := by
  rw [hL, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same, Complex.real_smul, mul_one]
  · intro k _ hk
    simp [hk]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

private theorem adjoint_component (p : Color → Color → ℝ) (L : C4 →L[ℂ] C4)
    (hL : ∀ (u : C4) (s : Color), L u s = ∑ i : Color, p s i • u i)
    (z : C4) (i : Color) :
    L.adjoint z i = ∑ s : Color, (p s i : ℂ) * z s := by
  calc
    L.adjoint z i =
        inner ℂ (EuclideanSpace.single i (1 : ℂ)) (L.adjoint z) := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    _ = inner ℂ (L (EuclideanSpace.single i (1 : ℂ))) z :=
      ContinuousLinearMap.adjoint_inner_right L _ _
    _ = _ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro s _
      rw [RCLike.inner_apply, column p L hL i s, Complex.conj_ofReal, mul_comm]

private theorem component_derivative {u : E4 → C4} {x : E4}
    (hu : DifferentiableAt ℝ u x) (i : Color) (w : E4) :
    fderiv ℝ u x w i = fderiv ℝ (fun y => u y i) x w := by
  let L : C4 →L[ℝ] ℂ := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Color => ℂ) i
  change L (fderiv ℝ u x w) = fderiv ℝ (L ∘ u) x w
  rw [(L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv]
  rfl

private def entry (P : Coeff) (coord : Color ≃ Fin 4) (φ : E4 → C4)
    (j i : Fin 4) (s : Color) (x : E4) : ℂ :=
  (P (coord s) j i x : ℂ) * φ x s

private theorem smooth_entry {P : Coeff} (hP : ∀ a j i, ContDiff ℝ ∞ (P a j i))
    (coord : Color ≃ Fin 4) {φ : E4 → C4} (hφ : ContDiff ℝ ∞ φ)
    (j i : Fin 4) (s : Color) :
    ContDiff ℝ ∞ (entry P coord φ j i s) :=
  (Complex.ofRealCLM.contDiff.comp (hP (coord s) j i)).mul ((contDiff_piLp 2).mp hφ s)

private def represents (P : Coeff) (coord : Color ≃ Fin 4) (A : MatrixField) : Prop :=
  ∀ j x, ∀ (u : C4) (s : Color),
    A j x u s = ∑ i : Color, P (coord s) j (coord i) x • u i

private theorem derivative_of_adjoint {P : Coeff} {coord : Color ≃ Fin 4}
    {A : MatrixField} {φ : E4 → C4}
    (hP : ∀ a j i, ContDiff ℝ ∞ (P a j i))
    (ha : represents P coord A) (hφ : ContDiff ℝ ∞ φ)
    (j : Fin 4) (i : Color) (x w : E4) :
    fderiv ℝ (fun y => (A j y).adjoint (φ y)) x w i =
      ∑ s : Color, fderiv ℝ (entry P coord φ j (coord i) s) x w := by
  have he (k : Color) : (fun y => (A j y).adjoint (φ y) k) =
      (fun y => ∑ s : Color, entry P coord φ j (coord k) s y) := by
    funext y
    exact adjoint_component (fun s l => P (coord s) j (coord l) y)
      (A j y) (ha j y) (φ y) k
  have hd (k s : Color) :
      DifferentiableAt ℝ (entry P coord φ j (coord k) s) x :=
    ((smooth_entry hP coord hφ j (coord k) s).differentiable (by simp)) x
  have huv : DifferentiableAt ℝ (fun y => (A j y).adjoint (φ y)) x := by
    apply (differentiableAt_piLp 2).mpr
    intro k
    rw [he k]
    exact DifferentiableAt.fun_sum (fun s _ => hd k s)
  rw [component_derivative huv i w, he i,
    fderiv_fun_sum (A := entry P coord φ j (coord i)) (fun s _ => hd i s), sum_apply]

private def leftTerm (coord : Color ≃ Fin 4) (φ : E4 → C4)
    (F : Fin 4 → E4 → ℝ) (s : Color) (x : E4) : ℂ :=
  star (φ x s) * (F (coord s) x : ℂ)

private def rightTerm (P : Coeff) (coord : Color ≃ Fin 4) (φ : E4 → C4)
    (v : Fin 4 → E4 → ℝ) (s : Color) (j i : Fin 4) (x : E4) : ℂ :=
  star (fderiv ℝ (entry P coord φ j i s) x (S4StereographicMetric.basis j)) *
    (v i x : ℂ)

private theorem source_expansion (coord : Color ≃ Fin 4) (φ : E4 → C4)
    (F : Fin 4 → E4 → ℝ) (G : E4 → C4)
    (hg : ∀ x i, G x i = (F (coord i) x : ℂ)) :
    (fun x => inner ℂ (φ x) (G x)) =
      (fun x => ∑ s : Color, leftTerm coord φ F s x) := by
  funext x
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [RCLike.inner_apply, hg, mul_comm]
  rfl

private theorem direction_expansion {P : Coeff} {coord : Color ≃ Fin 4}
    {A : MatrixField} {φ : E4 → C4}
    (hP : ∀ a j i, ContDiff ℝ ∞ (P a j i))
    (ha : represents P coord A) (hφ : ContDiff ℝ ∞ φ)
    (v : Fin 4 → E4 → ℝ) (V : E4 → C4)
    (hv : ∀ x i, V x i = (v (coord i) x : ℂ)) (x : E4) (j : Fin 4) :
    inner ℂ (fderiv ℝ (fun y => (A j y).adjoint (φ y)) x
      (S4StereographicMetric.basis j)) (V x) =
      ∑ s : Color, ∑ i : Fin 4, rightTerm P coord φ v s j i x := by
  rw [PiLp.inner_apply]
  trans ∑ i : Color, ∑ s : Color, rightTerm P coord φ v s j (coord i) x
  · apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply, hv, derivative_of_adjoint hP ha hφ, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_comm]
    rfl
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    exact coord.sum_comp (fun i => rightTerm P coord φ v s j i x)

private theorem adjoint_expansion {P : Coeff} {coord : Color ≃ Fin 4}
    {A : MatrixField} {φ : E4 → C4}
    (hP : ∀ a j i, ContDiff ℝ ∞ (P a j i))
    (ha : represents P coord A) (hφ : ContDiff ℝ ∞ φ)
    (v : Fin 4 → E4 → ℝ) (V : E4 → C4)
    (hv : ∀ x i, V x i = (v (coord i) x : ℂ)) :
    (fun x => inner ℂ (-(∑ j : Fin 4, fderiv ℝ (fun y => (A j y).adjoint (φ y)) x
      (S4StereographicMetric.basis j)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)) (V x)) =
      (fun x => -(∑ s : Color, ∑ j : Fin 4, ∑ i : Fin 4, rightTerm P coord φ v s j i x)) := by
  funext x
  rw [map_zero, zero_apply, add_zero, inner_neg_left, sum_inner]
  simp only [direction_expansion hP ha hφ v V hv x]
  rw [Finset.sum_comm]

/- First sum the input index, then the derivative direction, then the
   equation index. All exchanges are justified by the scalar row data. -/
private theorem sum_integral {ι : Type} [Fintype ι] (u : ι → E4 → ℂ)
    (hu : ∀ i, Integrable (u i) volume) :
    Integrable (fun x => ∑ i, u i x) volume ∧
    (∫ x, ∑ i, u i x) = ∑ i, ∫ x, u i x :=
  ⟨integrable_finsetSum Finset.univ (f := u) (fun i _ => hu i),
    integral_finsetSum Finset.univ (f := u) (fun i _ => hu i)⟩

private theorem double_integral (u : Fin 4 → Fin 4 → E4 → ℂ)
    (hu : ∀ j i, Integrable (u j i) volume) :
    Integrable (fun x => ∑ j, ∑ i, u j i x) volume ∧
    (∫ x, ∑ j, ∑ i, u j i x) = ∑ j, ∑ i, ∫ x, u j i x := by
  have h (j : Fin 4) := sum_integral (u j) (hu j)
  obtain ⟨hint, he⟩ := sum_integral (fun j x => ∑ i, u j i x) (fun j => (h j).1)
  refine ⟨hint, he.trans ?_⟩
  exact Finset.sum_congr rfl (fun j _ => (h j).2)

private theorem collect_rows (g : Color → E4 → ℂ) (u : Color → Fin 4 → Fin 4 → E4 → ℂ)
    (hr : ∀ s, Integrable (g s) volume ∧ (∀ j i, Integrable (u s j i) volume) ∧
      (∫ x, g s x) = -(∑ j, ∑ i, ∫ x, u s j i x)) :
    Integrable (fun x => ∑ s, g s x) volume ∧
    Integrable (fun x => -(∑ s, ∑ j, ∑ i, u s j i x)) volume ∧
    (∫ x, ∑ s, g s x) = ∫ x, -(∑ s, ∑ j, ∑ i, u s j i x) := by
  have h (s : Color) := double_integral (u s) (hr s).2.1
  obtain ⟨hl, hel⟩ := sum_integral g (fun s => (hr s).1)
  obtain ⟨hu, heu⟩ :=
    sum_integral (fun s x => ∑ j, ∑ i, u s j i x) (fun s => (h s).1)
  refine ⟨hl, hu.neg, ?_⟩
  rw [hel, integral_neg, heu, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  exact (hr s).2.2.trans (congrArg Neg.neg (h s).2.symm)

theorem testAdjoint :
    ∀ (U : Set E4) (P : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
    (∀ a j i, ContDiff ℝ ∞ (P a j i)) →
    ∀ v F : Fin 4 → E4 → ℝ,
    (∀ (a : Fin 4) (t : E4 → ℝ), ContDiff ℝ ∞ t → HasCompactSupport t →
      tsupport t ⊆ U →
      Integrable (fun x => t x * F a x) volume ∧
      (∀ j i : Fin 4, Integrable (fun x =>
        fderiv ℝ (fun z => P a j i z * t z) x (S4StereographicMetric.basis j) * v i x) volume) ∧
      (∫ x, t x * F a x) = -(∑ j : Fin 4, ∑ i : Fin 4, ∫ x,
        fderiv ℝ (fun z => P a j i z * t z) x (S4StereographicMetric.basis j) * v i x)) →
    ∀ (coord : (Fin 2 × Fin 2) ≃ Fin 4) (A : Fin 4 → E4 → C4 →L[ℂ] C4),
    (∀ j, ContDiff ℝ ∞ (A j)) →
    (∀ j x, ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2, P (coord s) j (coord i) x • u i) →
    ∀ V G : E4 → C4, (∀ x i, V x i = (v (coord i) x : ℂ)) →
    (∀ x i, G x i = (F (coord i) x : ℂ)) →
    ∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    let adj := fun x : E4 =>
      -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
        (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
    Integrable (fun x => inner ℂ (φ x) (G x)) ∧
    Integrable (fun x => inner ℂ (adj x) (V x)) ∧
    (∫ x, inner ℂ (φ x) (G x)) = ∫ x, inner ℂ (adj x) (V x) := by
  intro U P hP v F hr coord A _hA ha V G hv hg φ hφ hc hu
  have rows := OriginalRealWeakScalarRowsTestBothComplexCoordinates.testRows U P hP v F hr
  have ha' : represents P coord A := ha
  dsimp only
  rw [source_expansion coord φ F G hg, adjoint_expansion hP ha' hφ v V hv]
  apply collect_rows (leftTerm coord φ F) (rightTerm P coord φ v)
  intro s
  obtain ⟨hs, hk, hw⟩ := component_test hφ hc hu s
  exact rows (coord s) (fun x => φ x s) hs hk hw

private theorem checkedExpected :
  ∀ (U : Set E4) (P : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
    (∀ a j i, ContDiff ℝ ∞ (P a j i)) →
    ∀ v F : Fin 4 → E4 → ℝ,
    (∀ (a : Fin 4) (t : E4 → ℝ), ContDiff ℝ ∞ t → HasCompactSupport t →
      tsupport t ⊆ U →
      Integrable (fun x => t x * F a x) volume ∧
      (∀ j i : Fin 4, Integrable (fun x =>
        fderiv ℝ (fun z => P a j i z * t z) x (S4StereographicMetric.basis j) * v i x) volume) ∧
      (∫ x, t x * F a x) = -(∑ j : Fin 4, ∑ i : Fin 4, ∫ x,
        fderiv ℝ (fun z => P a j i z * t z) x (S4StereographicMetric.basis j) * v i x)) →
    ∀ (coord : (Fin 2 × Fin 2) ≃ Fin 4) (A : Fin 4 → E4 → C4 →L[ℂ] C4),
    (∀ j, ContDiff ℝ ∞ (A j)) →
    (∀ j x, ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2, P (coord s) j (coord i) x • u i) →
    ∀ V G : E4 → C4, (∀ x i, V x i = (v (coord i) x : ℂ)) →
    (∀ x i, G x i = (F (coord i) x : ℂ)) →
    ∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    let adj := fun x : E4 =>
      -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
        (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
    Integrable (fun x => inner ℂ (φ x) (G x)) ∧
    Integrable (fun x => inner ℂ (adj x) (V x)) ∧
    (∫ x, inner ℂ (φ x) (G x)) = ∫ x, inner ℂ (adj x) (V x) := testAdjoint

end KnotHolonomy.ProofExecution20261113.OriginalScalarTestingGivesTheExactComplexAdjointOnEveryOpenWindow
