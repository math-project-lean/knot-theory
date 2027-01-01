import P026GG28CyclicAssociatedQuotient

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28CyclicAssociated
universe u v w
variable {n : ℕ} {Y : Type u} {V : Type v} {B : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : CyclicAction n Y) (ρ : ZMod n →+ Additive (V ≃ₗᵢ[ℝ] V))
  (π : Y → B) (hπ : ∀ k p, π (D.act k p) = π p)

/-- The physical fibre is the actual inverse image of the original base point
under the associated quotient's descended original projection. -/
def Fibre (b : B) := {q : Associated D ρ // projection D ρ π hπ q = b}

def fibreRepresentation (p : Y) (v : V) : Fibre D ρ π hπ (π p) :=
  ⟨represented D ρ p v, rfl⟩

theorem fibreRepresentation_injective (p : Y)
    (hfree : ∀ k, D.act k p = p → k = 0) :
    Injective (fibreRepresentation D ρ π hπ p) := by
  intro v w h
  exact represented_injective D ρ p hfree (congrArg Subtype.val h)

theorem fibreRepresentation_surjective (p : Y)
    (horbit : ∀ q, π q = π p → ∃ k, D.act k p = q) :
    Surjective (fibreRepresentation D ρ π hπ p) := by
  rintro ⟨q,hq⟩
  induction q using Quotient.inductionOn with
  | h a =>
    obtain ⟨k,hk⟩ := horbit a.1 hq
    refine ⟨(Additive.toMul (ρ k)).symm a.2, ?_⟩
    apply Subtype.ext
    change represented D ρ p ((Additive.toMul (ρ k)).symm a.2) = represented D ρ a.1 a.2
    have he := represented_deck D ρ k p ((Additive.toMul (ρ k)).symm a.2)
    rw [hk, LinearIsometryEquiv.apply_symm_apply] at he
    exact he.symm

/-- Exact coordinates of the regular associated physical fibre; both inverse
laws are derived from genuine deck transitivity and freeness. -/
def fibreEquiv (p : Y)
    (hfree : ∀ k, D.act k p = p → k = 0)
    (horbit : ∀ q, π q = π p → ∃ k, D.act k p = q) :
    V ≃ Fibre D ρ π hπ (π p) :=
  Equiv.ofBijective (fibreRepresentation D ρ π hπ p)
    ⟨fibreRepresentation_injective D ρ π hπ p hfree,
      fibreRepresentation_surjective D ρ π hπ p horbit⟩

theorem fibreEquiv_readback (p : Y)
    (hfree : ∀ k, D.act k p = p → k = 0)
    (horbit : ∀ q, π q = π p → ∃ k, D.act k p = q) (v : V) :
    (fibreEquiv D ρ π hπ p hfree horbit v).val = represented D ρ p v := rfl

theorem fibreEquiv_norm (p : Y)
    (hfree : ∀ k, D.act k p = p → k = 0)
    (horbit : ∀ q, π q = π p → ∃ k, D.act k p = q) (v : V) :
    fibreNorm D ρ (fibreEquiv D ρ π hπ p hfree horbit v).val = ‖v‖ := rfl

#print axioms fibreEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026GG28CyclicAssociated
end
