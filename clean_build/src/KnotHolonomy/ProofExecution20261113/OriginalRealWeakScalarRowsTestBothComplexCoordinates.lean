import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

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
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4)
open private compact_comp_clm from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

namespace KnotHolonomy.ProofExecution20261113.OriginalRealWeakScalarRowsTestBothComplexCoordinates

/- The scalar test for a real functional L is L after conjugation.
   In particular the second real test is the negative imaginary part.
   Relative to this choice both projected equations keep the same minus sign. -/
private def readStar (L : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℝ :=
  L.comp Complex.conjCLE.toContinuousLinearMap

private theorem read_pair (L : ℂ →L[ℝ] ℝ) (z : ℂ) (c : ℝ) :
    L (star z * (c : ℂ)) = readStar L z * c := by
  calc
    L (star z * (c : ℂ)) = L (c • star z) := by rw [Complex.real_smul, mul_comm]
    _ = c * readStar L z := by rw [map_smul]; rfl
    _ = _ := mul_comm _ _

private theorem test_in_window (L : ℂ →L[ℝ] ℝ)
    {U : Set E4} {t : E4 → ℂ}
    (ht : ContDiff ℝ ∞ t) (hc : HasCompactSupport t) (hu : tsupport t ⊆ U) :
    ContDiff ℝ ∞ (fun x => readStar L (t x)) ∧
      HasCompactSupport (fun x => readStar L (t x)) ∧
      tsupport (fun x => readStar L (t x)) ⊆ U := by
  have hs : Function.support (fun x => readStar L (t x)) ⊆ Function.support t := by
    intro x hx hz
    apply hx
    change readStar L (t x) = 0
    rw [hz, map_zero]
  exact ⟨(readStar L).contDiff.comp ht, compact_comp_clm (readStar L) hc,
    (closure_mono hs).trans hu⟩

private theorem read_derivative (L : ℂ →L[ℝ] ℝ)
    {u : E4 → ℂ} (hu : ContDiff ℝ ∞ u) (x w : E4) :
    readStar L (fderiv ℝ u x w) =
      fderiv ℝ (fun z => readStar L (u z)) x w := by
  change _ = fderiv ℝ (readStar L ∘ u) x w
  have hd := (hu.differentiable (by simp)) x
  rw [((readStar L).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

private theorem read_weighted_derivative (L : ℂ →L[ℝ] ℝ)
    {p : E4 → ℝ} {t : E4 → ℂ}
    (hp : ContDiff ℝ ∞ p) (ht : ContDiff ℝ ∞ t) (x w : E4) :
    readStar L (fderiv ℝ (fun z => (p z : ℂ) * t z) x w) =
      fderiv ℝ (fun z => p z * readStar L (t z)) x w := by
  have hs : ContDiff ℝ ∞ (fun z => (p z : ℂ) * t z) :=
    (Complex.ofRealCLM.contDiff.comp hp).mul ht
  have he : (fun z => readStar L ((p z : ℂ) * t z)) =
      (fun z => p z * readStar L (t z)) := by
    funext z
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  rw [read_derivative L hs, he]

private def source (t : E4 → ℂ) (f : E4 → ℝ) (x : E4) : ℂ :=
  star (t x) * (f x : ℂ)

private def flux (t : E4 → ℂ) (p : Fin 4 → Fin 4 → E4 → ℝ)
    (v : Fin 4 → E4 → ℝ) (j i : Fin 4) (x : E4) : ℂ :=
  star (fderiv ℝ (fun z => (p j i z : ℂ) * t z) x
    (S4StereographicMetric.basis j)) * (v i x : ℂ)

/- Keep integrability of each individual term. Neither v nor f is assumed
   integrable outside the window, even locally. -/
private def reading (L : ℂ →L[ℝ] ℝ)
    (g : E4 → ℂ) (h : Fin 4 → Fin 4 → E4 → ℂ) : Prop :=
  Integrable (fun x => L (g x)) volume ∧
  (∀ j i, Integrable (fun x => L (h j i x)) volume) ∧
  (∫ x, L (g x)) = -(∑ j, ∑ i, ∫ x, L (h j i x))

private theorem flux_reading (L : ℂ →L[ℝ] ℝ)
    {p : Fin 4 → Fin 4 → E4 → ℝ} (hp : ∀ j i, ContDiff ℝ ∞ (p j i))
    (v : Fin 4 → E4 → ℝ) {t : E4 → ℂ} (ht : ContDiff ℝ ∞ t)
    (j i : Fin 4) (x : E4) :
    L (flux t p v j i x) =
      fderiv ℝ (fun z => p j i z * readStar L (t z)) x
        (S4StereographicMetric.basis j) * v i x := by
  unfold flux
  rw [read_pair, read_weighted_derivative L (hp j i) ht]

private theorem project_row {U : Set E4} {p : Fin 4 → Fin 4 → E4 → ℝ}
    (hp : ∀ j i, ContDiff ℝ ∞ (p j i)) (v : Fin 4 → E4 → ℝ) (f : E4 → ℝ)
    (hr : ∀ u : E4 → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      tsupport u ⊆ U →
      Integrable (fun x => u x * f x) volume ∧
      (∀ j i, Integrable (fun x =>
        fderiv ℝ (fun z => p j i z * u z) x (S4StereographicMetric.basis j) * v i x) volume) ∧
      (∫ x, u x * f x) = -(∑ j, ∑ i, ∫ x,
        fderiv ℝ (fun z => p j i z * u z) x (S4StereographicMetric.basis j) * v i x))
    {t : E4 → ℂ} (ht : ContDiff ℝ ∞ t) (hc : HasCompactSupport t)
    (hu : tsupport t ⊆ U) (L : ℂ →L[ℝ] ℝ) :
    reading L (source t f) (flux t p v) := by
  obtain ⟨hs, hk, hw⟩ := test_in_window L ht hc hu
  have he (x : E4) : L (source t f x) = readStar L (t x) * f x :=
    read_pair L (t x) (f x)
  unfold reading
  simp only [he, flux_reading L hp v ht]
  exact hr (fun x => readStar L (t x)) hs hk hw

private theorem integrable_of_projections {g : E4 → ℂ}
    (hr : Integrable (fun x => Complex.reCLM (g x)) volume)
    (hi : Integrable (fun x => Complex.imCLM (g x)) volume) :
    Integrable g volume :=
  (Integrable.re_im_iff (f := g) (μ := volume)).mp ⟨hr, hi⟩

private theorem projected_integral {g : E4 → ℂ} {h : Fin 4 → Fin 4 → E4 → ℂ}
    (hg : Integrable g volume) (hh : ∀ j i, Integrable (h j i) volume)
    (L : ℂ →L[ℝ] ℝ) (hr : reading L g h) :
    L (∫ x, g x) = L (-(∑ j, ∑ i, ∫ x, h j i x)) := by
  calc
    L (∫ x, g x) = ∫ x, L (g x) := (L.integral_comp_comm hg).symm
    _ = -(∑ j, ∑ i, ∫ x, L (h j i x)) := hr.2.2
    _ = -(∑ j, ∑ i, L (∫ x, h j i x)) := by
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact L.integral_comp_comm (hh j i)
    _ = _ := by simp only [map_neg, map_sum]

private theorem join_readings {g : E4 → ℂ} {h : Fin 4 → Fin 4 → E4 → ℂ}
    (hr : reading Complex.reCLM g h) (hi : reading Complex.imCLM g h) :
    Integrable g volume ∧ (∀ j i, Integrable (h j i) volume) ∧
    (∫ x, g x) = -(∑ j, ∑ i, ∫ x, h j i x) := by
  have hg : Integrable g volume := integrable_of_projections hr.1 hi.1
  have hh (j i : Fin 4) : Integrable (h j i) volume :=
    integrable_of_projections (hr.2.1 j i) (hi.2.1 j i)
  refine ⟨hg, hh, Complex.ext ?_ ?_⟩
  · exact projected_integral hg hh Complex.reCLM hr
  · exact projected_integral hg hh Complex.imCLM hi

theorem testRows :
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
    ∀ (a : Fin 4) (t : E4 → ℂ), ContDiff ℝ ∞ t → HasCompactSupport t →
    tsupport t ⊆ U →
    Integrable (fun x => star (t x) * (F a x : ℂ)) volume ∧
    (∀ j i : Fin 4, Integrable (fun x =>
      star (fderiv ℝ (fun z => (P a j i z : ℂ) * t z) x
        (S4StereographicMetric.basis j)) * (v i x : ℂ)) volume) ∧
    (∫ x, star (t x) * (F a x : ℂ)) = -(∑ j : Fin 4, ∑ i : Fin 4, ∫ x,
      star (fderiv ℝ (fun z => (P a j i z : ℂ) * t z) x
        (S4StereographicMetric.basis j)) * (v i x : ℂ)) := by
  intro U P hP v F hr a t ht hc hu
  have hp := project_row (hP a) v (F a) (hr a) ht hc hu
  exact join_readings (hp Complex.reCLM) (hp Complex.imCLM)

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
    ∀ (a : Fin 4) (t : E4 → ℂ), ContDiff ℝ ∞ t → HasCompactSupport t →
    tsupport t ⊆ U →
    Integrable (fun x => star (t x) * (F a x : ℂ)) volume ∧
    (∀ j i : Fin 4, Integrable (fun x =>
      star (fderiv ℝ (fun z => (P a j i z : ℂ) * t z) x
        (S4StereographicMetric.basis j)) * (v i x : ℂ)) volume) ∧
    (∫ x, star (t x) * (F a x : ℂ)) = -(∑ j : Fin 4, ∑ i : Fin 4, ∫ x,
      star (fderiv ℝ (fun z => (P a j i z : ℂ) * t z) x
        (S4StereographicMetric.basis j)) * (v i x : ℂ)) := testRows

end KnotHolonomy.ProofExecution20261113.OriginalRealWeakScalarRowsTestBothComplexCoordinates
