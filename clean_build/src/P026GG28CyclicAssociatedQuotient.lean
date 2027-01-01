import P012WholeOriginal
import Mathlib.Dynamics.PeriodicPts.Defs

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28CyclicAssociated
universe u v w

/-- An action of the genuine finite deck group on its original covering carrier. -/
structure CyclicAction (n : ℕ) (Y : Type u) where
  act : ZMod n → Y → Y
  zero : ∀ p, act 0 p = p
  add : ∀ k l p, act (k + l) p = act k (act l p)

variable {n : ℕ} {Y : Type u} {V : Type v}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : CyclicAction n Y) (ρ : ZMod n →+ Additive (V ≃ₗᵢ[ℝ] V))

def pairAct (k : ZMod n) (p : Y × V) : Y × V :=
  (D.act k p.1, Additive.toMul (ρ k) p.2)

theorem pairAct_zero (p : Y × V) : pairAct D ρ 0 p = p := by
  rcases p with ⟨p,v⟩
  simp only [pairAct, D.zero, map_zero]
  rfl

theorem pairAct_add (k l : ZMod n) (p : Y × V) :
    pairAct D ρ (k+l) p = pairAct D ρ k (pairAct D ρ l p) := by
  simp only [pairAct, D.add, map_add]
  rfl

/-- The literal associated cyclic relation: base lift and fibre vector are
changed simultaneously by the same genuine deck element. -/
def associatedSetoid : Setoid (Y × V) where
  r a b := ∃ k, pairAct D ρ k a = b
  iseqv := {
    refl := fun a => ⟨0, pairAct_zero D ρ a⟩
    symm := by
      rintro a b ⟨k,h⟩
      refine ⟨-k, ?_⟩
      rw [← h, ← pairAct_add, neg_add_cancel, pairAct_zero]
    trans := by
      rintro a b c ⟨k,hk⟩ ⟨l,hl⟩
      refine ⟨l+k, ?_⟩
      rw [pairAct_add, hk, hl]
  }

abbrev Associated := Quotient (associatedSetoid D ρ)

def represented (p : Y) (v : V) : Associated D ρ :=
  Quotient.mk (associatedSetoid D ρ) (p,v)

theorem represented_deck (k : ZMod n) (p : Y) (v : V) :
    represented D ρ (D.act k p) (Additive.toMul (ρ k) v) = represented D ρ p v := by
  apply Eq.symm
  exact Quotient.sound ⟨k,rfl⟩

theorem represented_eq_iff (p q : Y) (v w : V) :
    represented D ρ p v = represented D ρ q w ↔
      ∃ k, D.act k p = q ∧ Additive.toMul (ρ k) v = w := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Quotient.exact h
    exact ⟨k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩
  · rintro ⟨k,hk,hw⟩
    exact Quotient.sound ⟨k, Prod.ext hk hw⟩

/-- At every genuine free covering point, its fibre representation is injective.
Thus the regular associated fibre retains exactly the original fibre vectors. -/
theorem represented_injective (p : Y) (hfree : ∀ k, D.act k p = p → k = 0) :
    Injective (represented D ρ p) := by
  intro v w h
  obtain ⟨k,hk,hw⟩ := (represented_eq_iff D ρ p p v w).mp h
  rw [hfree k hk, map_zero] at hw
  exact hw

/-- The fibre norm is independent of the original covering representative. -/
def fibreNorm : Associated D ρ → ℝ :=
  Quotient.lift (fun p : Y × V => ‖p.2‖) (by
    rintro a b ⟨k,h⟩
    rw [← h]
    exact (Additive.toMul (ρ k)).norm_map a.2 |>.symm)

theorem fibreNorm_represented (p : Y) (v : V) : fibreNorm D ρ (represented D ρ p v) = ‖v‖ := rfl

/-- The original physical projection descends, with literal readback. -/
def projection {B : Type w} (π : Y → B) (hπ : ∀ k p, π (D.act k p) = π p) :
    Associated D ρ → B :=
  Quotient.lift (fun p : Y × V => π p.1) (by
    rintro a b ⟨k,h⟩
    rw [← h]
    exact (hπ k a.1).symm)

theorem projection_represented {B : Type w} (π : Y → B)
    (hπ : ∀ k p, π (D.act k p) = π p) (p : Y) (v : V) :
    projection D ρ π hπ (represented D ρ p v) = π p := rfl

#print axioms represented_injective
#print axioms fibreNorm_represented
#print axioms projection_represented
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28CyclicAssociated
end
