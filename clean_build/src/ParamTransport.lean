import ParamPoly

noncomputable section

open Finset
open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

variable {Y : Type*} [TopologicalSpace Y] {I : Type*} [Fintype I]

def ParamJet (U : Set Y) (J : Y → Jet I) : Prop :=
  (∀ r i b j k, ParamPoly U (fun y => (J y).second r i b j k)) ∧
    (∀ r i b j, ParamPoly U (fun y => (J y).first r i b j)) ∧
    (∀ r i b, ParamPoly U (fun y => (J y).potential r i b))

theorem ParamJet.correct {U : Set Y} {J : Y → Jet I} (h : ParamJet U J) (r : ℕ)
    (p : Y → I → Poly) (hp : ∀ i, ParamPoly U (fun y => p y i)) (i : I) :
    ParamPoly U (fun y => (J y).correct r (p y) i) := by
  rcases h with ⟨hSecond, hFirst, hPotential⟩
  unfold Jet.correct
  refine ParamPoly.sum univ _ (fun b _ => ?_)
  have hs : ParamPoly U (fun y =>
      ∑ j, ∑ k, (J y).second r i b j k * grad j (grad k (p y b))) := by
    refine ParamPoly.sum univ _ (fun j _ => ?_)
    refine ParamPoly.sum univ _ (fun k _ => ?_)
    exact (hSecond r i b j k).mul (((hp b).gradient k).gradient j)
  have hf : ParamPoly U (fun y => ∑ j, (J y).first r i b j * grad j (p y b)) := by
    refine ParamPoly.sum univ _ (fun j _ => ?_)
    exact (hFirst r i b j).mul ((hp b).gradient j)
  have hc : ParamPoly U (fun y =>
      if r = 0 then 0 else (2 : ℝ) • ((J y).potential (r - 1) i b * p y b)) := by
    by_cases hr : r = 0
    · simpa only [hr, if_true] using (ParamPoly.const (U := U) 0)
    · simpa only [hr, if_false] using
        ((hPotential (r - 1) i b).mul (hp b)).constant_smul 2
  exact ((hs.constant_smul (-2)).add (hf.constant_smul 2)).add hc

theorem param_transport (U : Set Y) (J : Y → Jet I) (a : Y → I → ℝ) (N : ℕ)
    (h : ParamJet U J) (ha : ∀ i, ContinuousOn (fun y => a y i) U) :
    ∃ p : Y → ℕ → I → Poly, (∀ y, solved N (J y).correct (a y) (p y)) ∧
      ∀ m i, ParamPoly U (fun y => p y m i) := by
  classical
  induction N with
  | zero =>
    refine ⟨fun y _ => initial (a y), ?_, ?_⟩
    · intro y
      refine ⟨rfl, ?_⟩
      intro m hm
      have hm' : m = 0 := Nat.eq_zero_of_le_zero hm
      simp [hm', initial_zero]
    · intro m i
      simpa only [initial, MvPolynomial.smul_eq_C_mul, mul_one] using
        (ParamPoly.const (U := U) (1 : Poly)).scale (ha i)
  | succ N ih =>
    obtain ⟨p, hp, hpParam⟩ := ih
    let target (y : Y) (i : I) : Poly :=
      -(∑ j ∈ range (N + 1), (J y).correct (N + 1 - j - 1) (p y j) i)
    have hTarget (i : I) : ParamPoly U (fun y => target y i) := by
      unfold target
      apply ParamPoly.neg
      refine ParamPoly.sum (range (N + 1)) _ (fun j _ => ?_)
      exact h.correct (N + 1 - j - 1) (fun y => p y j) (hpParam j) i
    choose q hq hqRead using fun i =>
      (hTarget i).solve (N + 1) (Nat.succ_pos N)
    let next (y : Y) (m : ℕ) : I → Poly :=
      if m = N + 1 then fun i => q i y else p y m
    have hstable (y : Y) (m : ℕ) (hm : m < N + 1) : next y m = p y m :=
      if_neg hm.ne
    have hnext (y : Y) : next y (N + 1) = (fun i => q i y) := if_pos rfl
    refine ⟨next, ?_, ?_⟩
    · intro y
      refine ⟨(hstable y 0 (Nat.succ_pos N)).trans (hp y).1, ?_⟩
      intro m hm
      have he : (∑ j ∈ range m, (J y).correct (m - j - 1) (next y j)) =
          ∑ j ∈ range m, (J y).correct (m - j - 1) (p y j) := by
        refine sum_congr rfl (fun j hj => ?_)
        rw [hstable y j ((mem_range.mp hj).trans_le hm)]
      rw [he]
      rcases lt_or_eq_of_le hm with hlt | heq
      · rw [hstable y m hlt]
        exact (hp y).2 m (Nat.le_of_lt_succ hlt)
      · subst m
        have hvector : vectorTransport (N + 1) (fun i => q i y) =
            -(∑ j ∈ range (N + 1), (J y).correct (N + 1 - j - 1) (p y j)) := by
          funext i
          simpa only [vectorTransport, target, Pi.neg_apply, Finset.sum_apply] using hqRead i y
        rw [hnext y, hvector, neg_add_cancel]
    · intro m i
      by_cases hm : m = N + 1
      · subst m
        simpa only [hnext] using hq i
      · simpa only [next, hm, if_false] using hpParam m i

#print axioms ParamJet
#print axioms ParamJet.correct
#print axioms param_transport

end Knot036.Gaussian
end
