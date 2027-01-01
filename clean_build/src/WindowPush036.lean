import P053E29OriginalFiniteActionWindows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 800000

namespace Knot036.Tail

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P043FiniteActionWindows
open MeasureTheory
open Set
open Function
open scoped BigOperators

private theorem regular_domain_disjoint
    {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ} [NeZero n]
    (g : ZMod n → M ≃ₜ M) (g0 : ∀ p, g 0 p = p)
    (hd : ∀ k : ZMod n, k ≠ 0 → ∀ V : Set M, IsOpen V →
      (∀ q ∈ V, g k q = q) → V = ∅)
    (p : M) (hf : Injective (fun k => g k p)) (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    let w := regularData g g0 p hf U hU hpU
    ∀ k : ZMod n, k ≠ 0 → ∀ q ∈ w.domain, ∀ r ∈ w.domain, g k q ≠ r := by
  let w := regularData g g0 p hf U hU hpU
  change ∀ k : ZMod n, k ≠ 0 → ∀ q ∈ w.domain, ∀ r ∈ w.domain, g k q ≠ r
  have hsheet : ∀ q ∈ w.domain, ∀ r ∈ w.domain, (∃ k, g k q = r) → q = r :=
    (free_window g g0 p hf U hU hpU).choose_spec.2.2.2
  intro k hk q hq r hr hqr
  let V : Set M := w.domain ∩ (g k) ⁻¹' w.domain
  have hVo : IsOpen V := w.isOpen.inter (w.isOpen.preimage (g k).continuous)
  have hfix : ∀ z ∈ V, g k z = z := by
    intro z hz
    exact (hsheet z hz.1 (g k z) hz.2 ⟨k, rfl⟩).symm
  have hqV : q ∈ V := ⟨hq, show g k q ∈ w.domain from hqr.symm ▸ hr⟩
  rw [hd k hk V hVo hfix] at hqV
  exact hqV

theorem window_shift
    {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ} [NeZero n]
    (g : ZMod n → M ≃ₜ M) (g0 : ∀ p, g 0 p = p)
    (gadd : ∀ k l p, g (k + l) p = g k (g l p))
    (hd : ∀ k : ZMod n, k ≠ 0 → ∀ V : Set M, IsOpen V →
      (∀ q ∈ V, g k q = q) → V = ∅)
    (p : M) (alt : (∀ k, g k p = p) ∨ Injective (fun k => g k p))
    (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    let w := localData g g0 gadd p alt U hU hpU
    ∀ k : ZMod n, ∀ q ∈ w.domain, g k q ∈ w.domain → ∃ l, w.localIndex l = k := by
  classical
  let w := localData g g0 gadd p alt U hU hpU
  change ∀ k : ZMod n, ∀ q ∈ w.domain, g k q ∈ w.domain → ∃ l, w.localIndex l = k
  by_cases hf : ∀ k, g k p = p
  · have hw : w = fixedData g g0 gadd p hf U hU hpU := by
      simp only [w, localData, dif_pos hf]
    rw [hw]
    intro k q _ _
    exact ⟨k, rfl⟩
  · have hw : w = regularData g g0 p (alt.resolve_left hf) U hU hpU := by
      simp only [w, localData, dif_neg hf]
    rw [hw]
    intro k q hq hkq
    by_cases hk : k = 0
    · exact ⟨0, (map_zero _).trans hk.symm⟩
    · exact (regular_domain_disjoint g g0 hd p (alt.resolve_left hf) U hU hpU
        k hk q hq (g k q) hkq rfl).elim

theorem window_push
    {M X : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} [NeZero n] (g : ZMod n → M ≃ₜ M)
    (g0 : ∀ p, g 0 p = p) (gadd : ∀ k l p, g (k + l) p = g k (g l p))
    (P : M → X) (hp : Continuous P) (ho : IsOpenMap P)
    (hP : ∀ p q, P p = P q ↔ ∃ k, g k p = q)
    (μ : Measure M) (hinv : ∀ k, MeasurePreserving (g k) μ μ)
    (hd : ∀ k : ZMod n, k ≠ 0 → ∀ V : Set M, IsOpen V →
      (∀ q ∈ V, g k q = q) → V = ∅)
    (p : M) (alt : (∀ k, g k p = p) ∨ Injective (fun k => g k p))
    (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    let w := localData g g0 gadd p alt U hU hpU
    Measure.map P ((↑w.order : ENNReal)⁻¹ • μ.restrict w.domain) =
      (Measure.map P ((↑n : ENNReal)⁻¹ • μ)).restrict (P '' w.domain) := by
  classical
  let w := localData g g0 gadd p alt U hU hpU
  change Measure.map P ((↑w.order : ENNReal)⁻¹ • μ.restrict w.domain) =
    (Measure.map P ((↑n : ENNReal)⁻¹ • μ)).restrict (P '' w.domain)
  have hPm : Measurable P := hp.measurable
  have himage : MeasurableSet (P '' w.domain) := (ho _ w.isOpen).measurableSet
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hPm hs, Measure.smul_apply, Measure.restrict_apply (hPm hs),
    Measure.restrict_apply hs, Measure.map_apply hPm (hs.inter himage), Measure.smul_apply]
  change (↑w.order : ENNReal)⁻¹ * μ (P ⁻¹' s ∩ w.domain) =
    (↑n : ENNReal)⁻¹ * μ (P ⁻¹' (s ∩ P '' w.domain))
  by_cases hf : ∀ k, g k p = p
  · have hw : w = fixedData g g0 gadd p hf U hU hpU := by
      simp only [w, localData, dif_pos hf]
    have horder : w.order = n := by
      rw [hw] <;> rfl
    have hwindow : ∀ k q, q ∈ w.domain → g k q ∈ w.domain := by
      rw [hw]
      exact fixedWindow_invariant g gadd U
    have hsat : P ⁻¹' (P '' w.domain) = w.domain := by
      ext q
      constructor
      · intro hq
        change P q ∈ P '' w.domain at hq
        obtain ⟨r, hr, hrq⟩ := hq
        obtain ⟨k, hk⟩ := (hP r q).mp hrq
        exact hk ▸ hwindow k r hr
      · intro hq
        exact ⟨q, hq, rfl⟩
    rw [horder, preimage_inter, hsat]
  · have hw : w = regularData g g0 p (alt.resolve_left hf) U hU hpU := by
      simp only [w, localData, dif_neg hf]
    have horder : w.order = 1 := by
      rw [hw] <;> rfl
    have hsep : ∀ k : ZMod n, k ≠ 0 → ∀ q ∈ w.domain, ∀ r ∈ w.domain, g k q ≠ r := by
      rw [hw]
      exact regular_domain_disjoint g g0 hd p (alt.resolve_left hf) U hU hpU
    let A : Set M := P ⁻¹' s ∩ w.domain
    have hA : MeasurableSet A := (hPm hs).inter w.isOpen.measurableSet
    let B : ZMod n → Set M := fun k => (g k) ⁻¹' A
    have hB : ∀ k, MeasurableSet (B k) := fun k => (hinv k).measurable hA
    have hcover : P ⁻¹' (s ∩ P '' w.domain) = ⋃ k, B k := by
      ext q
      constructor
      · intro hq
        change P q ∈ s ∩ P '' w.domain at hq
        obtain ⟨r, hr, hrq⟩ := hq.2
        obtain ⟨k, hk⟩ := (hP q r).mp hrq.symm
        refine mem_iUnion.mpr ⟨k, ?_⟩
        change g k q ∈ A
        refine ⟨?_, hk.symm ▸ hr⟩
        change P (g k q) ∈ s
        rw [hk, hrq]
        exact hq.1
      · intro hq
        obtain ⟨k, hk⟩ := mem_iUnion.mp hq
        change g k q ∈ A at hk
        have hqk : P q = P (g k q) := (hP q (g k q)).mpr ⟨k, rfl⟩
        change P q ∈ s ∩ P '' w.domain
        refine ⟨?_, ⟨g k q, hk.2, hqk.symm⟩⟩
        change P q ∈ s
        rw [hqk]
        exact hk.1
    have hdis : Pairwise (Disjoint on B) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro q hi hj
      change g i q ∈ A at hi
      change g j q ∈ A at hj
      have hji : j - i ≠ 0 := by
        intro he
        exact hij (sub_eq_zero.mp he).symm
      apply hsep (j - i) hji (g i q) hi.2 (g j q) hj.2
      rw [← gadd, sub_add_cancel]
    have hm : ∀ k, μ (B k) = μ A := fun k => (hinv k).measure_preimage hA.nullMeasurableSet
    have hmeasure : μ (P ⁻¹' (s ∩ P '' w.domain)) = (↑n : ENNReal) * μ A := by
      rw [hcover, measure_iUnion hdis hB, tsum_congr hm, tsum_fintype]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [horder, hmeasure,Nat.cast_one]
    change (1 : ENNReal)⁻¹ * μ A = (↑n : ENNReal)⁻¹ * ((↑n : ENNReal) * μ A)
    have hn : (↑n : ENNReal) ≠ 0 := by exact_mod_cast (NeZero.ne n)
    rw [inv_one, one_mul, ENNReal.inv_mul_cancel_left hn (ENNReal.natCast_ne_top n)]

#print axioms window_shift
#print axioms window_push

end Knot036.Tail
