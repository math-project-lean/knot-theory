import KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3CycleFilling

/-! Actual open-E3 H3 vanishing and compact-complement corollary, using ONE
closed actual cycle filler. Source-only before Rootgate/registration. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

/- M749 narrow AUTHOR support: the reverse of the actual cycle-filler criterion.
   Complete source candidate, NOT elaborated or executed.  No imports are added.
   Use in the same actual ModuleCat-Q abelian/homology context as M727. -/

open CategoryTheory CategoryTheory.Limits

namespace M749HomologyExactSupport

universe u_m749_exact

private theorem isZero_h3_of_actual_cycle_fillers
    (C : ChainComplex (ModuleCat.{u_m749_exact} ℚ) ℕ)
    (hfill : ∀ z : C.X 3, (C.d 3 2).hom z = 0 →
      ∃ w : C.X 4, (C.d 4 3).hom w = z) :
    IsZero (C.homology 3) := by
  have hsc : (C.sc' 4 3 2).Exact :=
    (CategoryTheory.ShortComplex.moduleCat_exact_iff (C.sc' 4 3 2)).mpr (by
      intro z hz
      exact hfill z hz)
  have hExact : C.ExactAt 3 :=
    (C.exactAt_iff' 4 3 2
      (ChainComplex.prev ℕ 3)
      (ChainComplex.next_nat_succ 2)).mpr hsc
  exact (C.exactAt_iff_isZero_homology 3).mp hExact

end M749HomologyExactSupport


namespace M749Internal
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X3 : Type u := ULift.{u} E3
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev chainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ
private abbrev chains (Y : Type u) [TopologicalSpace Y] :
    ChainComplex (ModuleCat.{u} ℚ) ℕ := chainFunctor.obj (TopCat.of Y)
end M749Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3H3Zero
open M749Internal M749HomologyExactSupport

/-- Actual degree3 homology vanishes on every open set of the same ULiftu E3,
and therefore on the complement of every actual compact K. -/
theorem actual_open_e3_h3_zero :
let E := EuclideanSpace ℝ (Fin 3)
let X : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
(∀ O : Set X, IsOpen O →
  IsZero ((C.obj (TopCat.of ↥O)).homology 3)) ∧
(∀ K : Set X, IsCompact K →
  IsZero ((C.obj (TopCat.of ↥(Kᶜ))).homology 3)) := by
  dsimp only
  have hFill :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3CycleFilling.actual_open_e3_cycle_filling.{u}
  dsimp only at hFill
  have hOpen : ∀ O : Set X3, IsOpen O → IsZero ((chains ↥O).homology 3) := by
    intro O hO
    exact isZero_h3_of_actual_cycle_fillers (chains ↥O) (hFill O hO)
  refine ⟨hOpen, ?_⟩
  intro K hK
  exact hOpen (Kᶜ) hK.isClosed.isOpen_compl

end KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3H3Zero
