import P029SC28IndependentForm

/-! The fixed PD inverse-base action.  This is built from the original positive
deck homeomorphism and the original physical PD equivalence.  No selectable
deck operator or de Rham comparison is an input.  The separate DR04 consumer
must identify its geometric pullback with this action before using eta blocks. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
open CurrentCoefficients

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def positiveBaseIso : TopCat.of (SC20Actual.Filled x d n) ≅
    TopCat.of (SC20Actual.Filled x d n) :=
  TopCat.isoOfHomeo (capFilledPositiveDeckHomeomorph x d n hn)

theorem positiveBaseIso_original :
    (positiveBaseIso x d n hn).hom = PD12.originalPositiveDeck x d n hn := by
  ext y
  rfl

def positiveHomologyDeck : Homological x d n ≃ₗ[ℂ] Homological x d n :=
  ((complexH 2).mapIso (positiveBaseIso x d n hn)).toLinearEquiv

theorem positiveHomologyDeck_original :
    (positiveHomologyDeck x d n hn).toLinearMap =
      (PD12.originalComplexDeck x d n hn 2).hom := by
  change ((complexH 2).map (positiveBaseIso x d n hn).hom).hom = _
  rw [positiveBaseIso_original]
  rfl

/-- Homology acts by the inverse of the same positive base homeomorphism. -/
def inverseBaseDeck : Homological x d n ≃ₗ[ℂ] Homological x d n :=
  (positiveHomologyDeck x d n hn).symm

theorem inverseBaseDeck_right (z : Homological x d n) :
    PD12.originalComplexDeck x d n hn 2 (inverseBaseDeck x d n hn z) = z := by
  change (PD12.originalComplexDeck x d n hn 2).hom (inverseBaseDeck x d n hn z) = z
  rw [← positiveHomologyDeck_original]
  exact (positiveHomologyDeck x d n hn).apply_symm_apply z

theorem inverseBaseDeck_left (z : Homological x d n) :
    inverseBaseDeck x d n hn (PD12.originalComplexDeck x d n hn 2 z) = z := by
  change inverseBaseDeck x d n hn ((PD12.originalComplexDeck x d n hn 2).hom z) = z
  rw [← positiveHomologyDeck_original]
  exact (positiveHomologyDeck x d n hn).symm_apply_apply z

/-- The original PD inverse-base action, with the base inverse explicit. -/
def pdInverseBaseAction : ComplexRelative x d n hn ≃ₗ[ℂ] ComplexRelative x d n hn :=
  ((D_Z x d n hn).trans (inverseBaseDeck x d n hn)).trans (D_Z x d n hn).symm

theorem D_Z_pdInverseBase (A : ComplexRelative x d n hn) :
    D_Z x d n hn (pdInverseBaseAction x d n hn A) =
      inverseBaseDeck x d n hn (D_Z x d n hn A) := by
  exact (D_Z x d n hn).apply_symm_apply _

def RelativeEta (η : ℂ) :=
  {A : ComplexRelative x d n hn // pdInverseBaseAction x d n hn A = η • A}

def HomologicalEta (η : ℂ) :=
  {z : Homological x d n // inverseBaseDeck x d n hn z = η • z}

theorem D_Z_same_eta_iff (η : ℂ) (A : ComplexRelative x d n hn) :
    inverseBaseDeck x d n hn (D_Z x d n hn A) = η • D_Z x d n hn A ↔
      pdInverseBaseAction x d n hn A = η • A := by
  rw [← D_Z_pdInverseBase, ← map_smul]
  exact (D_Z x d n hn).injective.eq_iff

/-- The actual D_Z term lands in the identical eta block, without conjugating
or inverting eta. The base inverse is already part of the homological action. -/
def D_Z_eta (η : ℂ) (A : RelativeEta x d n hn η) : HomologicalEta x d n hn η :=
  ⟨D_Z x d n hn A.val, (D_Z_same_eta_iff x d n hn η A.val).mpr A.property⟩

theorem D_Z_eta_value (η : ℂ) (A : RelativeEta x d n hn η) :
    (D_Z_eta x d n hn η A).val = D_Z x d n hn A.val := rfl

theorem normalized_same_eta_pair (η : ℂ) (A B : RelativeEta x d n hn η) :
    normalizedHomological x d n hn (D_Z_eta x d n hn η A).val (D_Z_eta x d n hn η B).val =
      ((1 / (n : ℝ) : ℝ) : ℂ) *
        Q_Z x d n hn (D_Z x d n hn A.val) (D_Z x d n hn B.val) := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28

