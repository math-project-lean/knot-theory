import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupPieces

/-! # The explicit finite open-piece gluing relation

Only cross-piece equalities with the center-excluding exterior are identified.
Within the local coproduct, equality is literal equality, so each exceptional
sphere is retained. Transitivity uses the proved nonexceptional inverse.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalBlowupRel (d : ImmersedDisk K) : GlobalBlowupPieces d → GlobalBlowupPieces d → Prop
  | .inl a, .inl b => a = b
  | .inr a, .inr b => a = b
  | .inl a, .inr b => (a.val : E4) = globalLocalMap d b
  | .inr a, .inl b => globalLocalMap d a = (b.val : E4)

theorem globalBlowupRel_equivalence (d : ImmersedDisk K) : Equivalence (globalBlowupRel d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x <;> rfl
  · intro x y h
    cases x <;> cases y <;> exact h.symm
  · rintro (a | a) (b | b) (c | c) hab hbc
    · exact hab.trans hbc
    · change a = b at hab
      subst b
      exact hbc
    · exact Subtype.ext (Subtype.ext (hab.trans hbc))
    · change b = c at hbc
      subst c
      exact hab
    · change b = c at hbc
      subst c
      exact hab
    · exact globalLocalMap_injective_over_exterior d b a c hab.symm hbc
    · change a = b at hab
      subst b
      exact hbc
    · exact hab.trans hbc

def globalBlowupSetoid (d : ImmersedDisk K) : Setoid (GlobalBlowupPieces d) :=
  ⟨globalBlowupRel d, globalBlowupRel_equivalence d⟩

/-- The actual quotient, with the standard coinduced quotient topology. -/
abbrev GlobalBlowup (d : ImmersedDisk K) := Quotient (globalBlowupSetoid d)

def globalBlowupQuotient (d : ImmersedDisk K) : GlobalBlowupPieces d → GlobalBlowup d :=
  Quotient.mk (globalBlowupSetoid d)

theorem globalBlowupQuotient_eq_iff (d : ImmersedDisk K) (a b : GlobalBlowupPieces d) :
    globalBlowupQuotient d a = globalBlowupQuotient d b ↔ globalBlowupRel d a b := Quotient.eq

def globalExteriorInclusion (d : ImmersedDisk K) : globalExteriorOpen d → GlobalBlowup d :=
  fun a => globalBlowupQuotient d (.inl a)

def globalLocalInclusion (d : ImmersedDisk K) : GlobalLocalPieces d → GlobalBlowup d :=
  fun a => globalBlowupQuotient d (.inr a)

theorem globalExteriorInclusion_injective (d : ImmersedDisk K) : Injective (globalExteriorInclusion d) := by
  intro a b h
  exact (globalBlowupQuotient_eq_iff d (.inl a) (.inl b)).mp h

theorem globalLocalInclusion_injective (d : ImmersedDisk K) : Injective (globalLocalInclusion d) := by
  intro a b h
  exact (globalBlowupQuotient_eq_iff d (.inr a) (.inr b)).mp h

theorem globalExterior_local_eq_iff (d : ImmersedDisk K) (a : globalExteriorOpen d) (b : GlobalLocalPieces d) :
    globalExteriorInclusion d a = globalLocalInclusion d b ↔ (a.val : E4) = globalLocalMap d b :=
  globalBlowupQuotient_eq_iff d (.inl a) (.inr b)

/-- Every quotient point comes from one of the actual open pieces. -/
theorem globalBlowupQuotient_surjective (d : ImmersedDisk K) : Surjective (globalBlowupQuotient d) :=
  Quotient.mk_surjective

end KnotHolonomy.Dots.Development.ImmersedCobordism
