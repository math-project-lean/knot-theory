import Mathlib.Logic.Relation
import Mathlib.Data.ENat.Lattice

/-!
# Exact finite paths and their minimum cost

This module concerns an arbitrary relation. It does not identify that relation
with geometric crossing changes, and it does not define an actual knot invariant.
Every edge has cost one; unreachable pairs have cost `⊤`, not zero.
Reachability is Mathlib's existing `Relation.ReflTransGen`.
-/

namespace KnotHolonomy.Unknotting

universe u v
variable {α : Type u} {β : Type v}

/-- A path with exactly `n` steps of the relation `R`. -/
inductive ExactPath (R : α → α → Prop) : ℕ → α → α → Prop
  | refl {a : α} : ExactPath R 0 a a
  | tail {n : ℕ} {a b c : α} :
      ExactPath R n a b → R b c → ExactPath R (n + 1) a c

namespace ExactPath

variable {R : α → α → Prop} {S : β → β → Prop}
variable {a b c : α} {m n : ℕ}

@[simp] theorem zero_iff : ExactPath R 0 a b ↔ a = b := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .refl

/-- A single allowed step is an exact path of length one. -/
theorem single (h : R a b) : ExactPath R 1 a b :=
  .tail .refl h

/-- Concatenation adds the exact lengths. -/
theorem append (p : ExactPath R m a b) (q : ExactPath R n b c) :
    ExactPath R (m + n) a c := by
  induction q with
  | refl => simpa using p
  | tail q h ih => simpa [Nat.add_assoc] using (ih p).tail h

/-- A relation-preserving function maps paths without changing their length. -/
theorem map (f : α → β) (hf : ∀ {a b}, R a b → S (f a) (f b))
    (p : ExactPath R n a b) : ExactPath S n (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | tail p h ih => exact ih.tail (hf h)

/-- Path reversal requires the supplied relation to be symmetric. -/
theorem reverse (hR : ∀ {a b}, R a b → R b a) (p : ExactPath R n a b) :
    ExactPath R n b a := by
  induction p with
  | refl => exact .refl
  | tail p h ih =>
      simpa [Nat.add_comm] using (single (hR h)).append ih

/-- Forgetting the length gives Mathlib's reflexive transitive closure. -/
theorem reachable (p : ExactPath R n a b) : Relation.ReflTransGen R a b := by
  induction p with
  | refl => exact .refl
  | tail p h ih => exact ih.tail h

end ExactPath

variable (R : α → α → Prop) (a b c : α)

/-- Exact paths characterize the existing notion of relation reachability. -/
theorem exists_exactPath_iff :
    (∃ n, ExactPath R n a b) ↔ Relation.ReflTransGen R a b := by
  constructor
  · rintro ⟨n, p⟩
    exact p.reachable
  · intro h
    induction h with
    | refl => exact ⟨0, .refl⟩
    | tail h edge ih =>
        obtain ⟨n, p⟩ := ih
        exact ⟨n + 1, p.tail edge⟩

/-- The least length of a finite `R`-path, or `⊤` if there is none. -/
noncomputable def minCost : ℕ∞ :=
  ⨅ n : {n : ℕ // ExactPath R n a b}, (n.val : ℕ∞)

variable {R a b c}

/-- Every explicit path supplies an upper bound for the minimum cost. -/
theorem minCost_le_of_exactPath {n : ℕ} (p : ExactPath R n a b) :
    minCost R a b ≤ (n : ℕ∞) :=
  iInf_le (fun n : {n : ℕ // ExactPath R n a b} => (n.val : ℕ∞)) ⟨n, p⟩

@[simp] theorem minCost_eq_zero_iff : minCost R a b = 0 ↔ a = b := by
  simp only [minCost, ENat.iInf_eq_zero]
  constructor
  · rintro ⟨⟨n, p⟩, hn⟩
    have hn0 : n = 0 := ENat.natCast_inj.mp hn
    subst n
    exact ExactPath.zero_iff.mp p
  · rintro rfl
    exact ⟨⟨0, .refl⟩, rfl⟩

@[simp] theorem minCost_self (R : α → α → Prop) (a : α) : minCost R a a = 0 :=
  minCost_eq_zero_iff.mpr rfl

/-- Finite cost is equivalent to actual finite reachability. -/
theorem minCost_ne_top_iff : minCost R a b ≠ ⊤ ↔ Relation.ReflTransGen R a b := by
  rw [minCost, ENat.iInf_natCast_ne_top]
  constructor
  · rintro ⟨⟨n, p⟩⟩
    exact p.reachable
  · intro h
    obtain ⟨n, p⟩ := (exists_exactPath_iff R a b).mpr h
    exact ⟨⟨n, p⟩⟩

theorem minCost_lt_top_iff : minCost R a b < ⊤ ↔ Relation.ReflTransGen R a b := by
  rw [lt_top_iff_ne_top, minCost_ne_top_iff]

theorem minCost_eq_top_iff : minCost R a b = ⊤ ↔ ¬ Relation.ReflTransGen R a b := by
  rw [← minCost_ne_top_iff]
  exact not_not.symm

/-- On a reachable pair the minimum is attained by a finite path. -/
theorem exists_exactPath_length_eq_minCost (h : Relation.ReflTransGen R a b) :
    ∃ n, ExactPath R n a b ∧ (n : ℕ∞) = minCost R a b := by
  obtain ⟨n, p⟩ := (exists_exactPath_iff R a b).mpr h
  have : Nonempty {n : ℕ // ExactPath R n a b} := ⟨⟨n, p⟩⟩
  obtain ⟨⟨m, q⟩, hm⟩ := ENat.exists_eq_iInf
    (fun n : {n : ℕ // ExactPath R n a b} => (n.val : ℕ∞))
  exact ⟨m, q, hm⟩

/-- A lower bound for the minimum is exactly a lower bound for every path length. -/
theorem le_minCost_iff {k : ℕ∞} :
    k ≤ minCost R a b ↔ ∀ n, ExactPath R n a b → k ≤ (n : ℕ∞) := by
  constructor
  · intro h n p
    exact h.trans (minCost_le_of_exactPath p)
  · intro h
    exact le_iInf (fun n => h n.val n.property)

/-- A finite upper bound has a witnessing path with at most that many steps. -/
theorem minCost_le_nat_iff {n : ℕ} :
    minCost R a b ≤ (n : ℕ∞) ↔ ∃ m, ExactPath R m a b ∧ m ≤ n := by
  constructor
  · intro h
    have hfinite : minCost R a b < ⊤ := lt_of_le_of_lt h (ENat.natCast_lt_top n)
    obtain ⟨m, p, hm⟩ := exists_exactPath_length_eq_minCost (minCost_lt_top_iff.mp hfinite)
    rw [← hm] at h
    exact ⟨m, p, ENat.natCast_le_natCast.mp h⟩
  · rintro ⟨m, p, hmn⟩
    exact (minCost_le_of_exactPath p).trans (ENat.natCast_le_natCast.mpr hmn)

/-- An exact value is certified by a path and a lower bound for all path lengths. -/
theorem minCost_eq_nat_iff {n : ℕ} :
    minCost R a b = (n : ℕ∞) ↔
      ExactPath R n a b ∧ ∀ m, ExactPath R m a b → n ≤ m := by
  constructor
  · intro h
    have hfinite : minCost R a b < ⊤ := by rw [h]; exact ENat.natCast_lt_top n
    obtain ⟨m, p, hm⟩ := exists_exactPath_length_eq_minCost (minCost_lt_top_iff.mp hfinite)
    have hmn : m = n := ENat.natCast_inj.mp (hm.trans h)
    subst m
    refine ⟨p, fun m q => ?_⟩
    have hbound := minCost_le_of_exactPath q
    rw [h] at hbound
    exact ENat.natCast_le_natCast.mp hbound
  · rintro ⟨p, hmin⟩
    exact le_antisymm (minCost_le_of_exactPath p)
      (le_minCost_iff.mpr fun m q => ENat.natCast_le_natCast.mpr (hmin m q))

/-- Concatenation yields the extended triangle inequality, including `⊤`. -/
theorem minCost_triangle (R : α → α → Prop) (a b c : α) :
    minCost R a c ≤ minCost R a b + minCost R b c := by
  by_cases hab : minCost R a b = ⊤
  · simp [hab]
  by_cases hbc : minCost R b c = ⊤
  · simp [hbc]
  obtain ⟨m, p, hm⟩ := exists_exactPath_length_eq_minCost (minCost_ne_top_iff.mp hab)
  obtain ⟨n, q, hn⟩ := exists_exactPath_length_eq_minCost (minCost_ne_top_iff.mp hbc)
  rw [← hm, ← hn, ← Nat.cast_add]
  exact minCost_le_of_exactPath (p.append q)

/-- A relation-preserving map cannot increase minimum cost. -/
theorem minCost_map_le {S : β → β → Prop} (f : α → β)
    (hf : ∀ {a b}, R a b → S (f a) (f b)) (a b : α) :
    minCost S (f a) (f b) ≤ minCost R a b := by
  apply le_iInf
  intro n
  exact minCost_le_of_exactPath (n.property.map f hf)

/-- Symmetry follows from symmetry of the one-step relation. -/
theorem minCost_symm (hR : ∀ {a b}, R a b → R b a) (a b : α) :
    minCost R a b = minCost R b a := by
  have h (a b : α) : minCost R a b ≤ minCost R b a := by
    apply le_iInf
    intro n
    exact minCost_le_of_exactPath (n.property.reverse hR)
  exact le_antisymm (h a b) (h b a)

/-- A relation-preserving equivalence transports exact paths in both directions. -/
theorem exactPath_equiv_iff {S : β → β → Prop} (e : α ≃ β)
    (he : ∀ a b, R a b ↔ S (e a) (e b)) {n : ℕ} :
    ExactPath S n (e a) (e b) ↔ ExactPath R n a b := by
  constructor
  · intro p
    have hback : ∀ {x y}, S x y → R (e.symm x) (e.symm y) := by
      intro x y h
      apply (he (e.symm x) (e.symm y)).mpr
      simpa using h
    simpa using p.map e.symm hback
  · intro p
    exact p.map e (fun {a b} h => (he a b).mp h)

/-- Relabeling by an equivalence preserving exactly the relation preserves cost. -/
theorem minCost_equiv {S : β → β → Prop} (e : α ≃ β)
    (he : ∀ a b, R a b ↔ S (e a) (e b)) (a b : α) :
    minCost S (e a) (e b) = minCost R a b := by
  apply le_antisymm
  · exact minCost_map_le e (fun {a b} h => (he a b).mp h) a b
  · apply le_iInf
    intro n
    exact minCost_le_of_exactPath ((exactPath_equiv_iff e he).mp n.property)

end KnotHolonomy.Unknotting


