import KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3H3Zero
import KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3
import Mathlib.Algebra.Homology.HomologySequence
import Batteries.Tactic.OpenPrivate

/-! Actual canonical relative H4 vanishes for every closed support in ULiftu E3.
The canonical pair LES is used directly, without identifying its relative
chain complex with a separately chosen literal cokernel. Source-only draft. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

open private M661Internal.actual_higher_homology_zero_of_contractible
  from KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3

namespace M752Internal
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X3 : Type u := ULift.{u} E3
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev chainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ
private abbrev chains (Y : Type u) [TopologicalSpace Y] :
    ChainComplex (ModuleCat.{u} ℚ) ℕ := chainFunctor.obj (TopCat.of Y)

/-- Ambient vanishing is supplied internally by actual contractibility. -/
private theorem ambient_h4_zero : IsZero ((chains X3.{u}).homology 4) := by
  letI : ContractibleSpace X3.{u} :=
    (Homeomorph.ulift : X3.{u} ≃ₜ E3).contractibleSpace
  exact M661Internal.actual_higher_homology_zero_of_contractible X3 4 (by decide)

/-- Exact H4(X) -> H4(X,A) -> H3(A) in the ACTUAL canonical pair LES. -/
private theorem actual_pair_h4_zero
    (X : Type u) [TopologicalSpace X] (A : Set X)
    (hX4 : IsZero ((chains X).homology 4))
    (hA3 : IsZero ((chains ↥A).homology 3)) :
    let P :=
      KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X A
    IsZero ((P.chainComplex (C := ModuleCat.{u} ℚ) RQ).homology 4) := by
  let P :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X A
  have hX4' : IsZero (P.right.homology (C := ModuleCat.{u} ℚ) RQ 4) := hX4
  have hA3' : IsZero (P.left.homology (C := ModuleCat.{u} ℚ) RQ 3) := hA3
  exact (P.homology_exact₃ RQ 4 3 (by decide)).isZero_of_both_isZero hX4' hA3'

end M752Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportH4Zero
open M752Internal

/-- Closedness, rather than compactness, is enough: K-complement is open. -/
theorem actual_closed_support_h4_zero :
  let E := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  ∀ K : Set X, IsClosed K →
    let P :=
      KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X (Kᶜ)
    IsZero ((P.chainComplex (C := ModuleCat.{u} ℚ) R).homology 4) := by
  dsimp only
  intro K hK
  have hOpenPackage :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3H3Zero.actual_open_e3_h3_zero.{u}
  dsimp only at hOpenPackage
  have hComplement : IsZero ((chains ↥(Kᶜ)).homology 3) :=
    hOpenPackage.1 (Kᶜ) hK.isOpen_compl
  exact actual_pair_h4_zero X3 (Kᶜ) ambient_h4_zero hComplement

end KnotHolonomy.ProofExecution20261021.Task0304ActualClosedSupportH4Zero
