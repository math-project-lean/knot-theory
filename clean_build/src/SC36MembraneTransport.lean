import SC36ActualInputs

universe uRaw36

/-! Literal source-matrix and deck readbacks for the P035 contribution to
SC36. The inverse is exposed: the P029 inverse-base eigenvalue is zeta,
whereas the original positive-deck membrane eigenvalue is eta=zeta^-1. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
open CategoryTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC36P035
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261024
open SC01

variable (x : TargetSpectralPoint)

theorem zeta_norm : ‖zeta x‖ = 1 := by
  simp [zeta, KnotHolonomy.ProofContracts20261013.Classical.spectralUnit,
    Complex.norm_exp, Complex.mul_re]

theorem zeta_ne_zero : zeta x ≠ 0 := by
  exact Complex.exp_ne_zero _

theorem eta_eq_star_zeta : eta x = star (zeta x) :=
  Complex.inv_eq_conj (zeta_norm x)

theorem star_eta_eq_zeta : star (eta x) = zeta x := by
  rw [eta_eq_star_zeta, star_star]

/-- The SC34 matrix at eta=zeta^-1 is exactly the original SOURCE LT
matrix at zeta, with W the actual positive SOURCE Gauss matrix. -/
theorem membraneMatrix_eq_sourceMatrix : membraneMatrix x = sourceMatrix x := by
  ext i j
  simp only [membraneMatrix, sourceMatrix, SourcePairingTranspose.actualSourceLTMatrix,
    eta_eq_star_zeta, star_star, sourceW]

theorem sourceMatrix_hermitian : (sourceMatrix x).IsHermitian :=
  SourcePairingTranspose.actualSourceLTMatrix_isHermitian x.m _ (zeta x)

theorem sourceMatrix_signature :
    SeifertMatrixAlgebra.signature (sourceMatrix_hermitian x) =
      SourceLTSignature x.m x.hm x.omega := rfl

/-- The two original kappa branches use the literal W and W-transpose.
This reads the retained physical signed Gauss form itself. -/
theorem original_kappa_matrix (positive : Bool) :
    SourceCapSignedGaussPairing001.capSignedSourceForm x positive =
      Matrix.toBilin
        (KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis.targetCarrierIntegralBasis
          x.m (by have := x.hm; omega))
        (if positive = true then sourceW x else (sourceW x).transpose) := rfl

variable (d : SourceWorkingDisk x) (p : ℕ)
local notation "n" => p+1
local notation "hn" => Nat.succ_pos p
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

/-- The retained MP02 deck is the same original geometric deck used by
PD12 and by the P029 inverse-base action. -/
theorem positiveDeck_original :
    MP02.positiveDeckHom x d p = (PD12.originalComplexDeck x d n hn 2).hom := rfl

theorem actualHomologicalClass_positiveDeck
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (a : SC28.RelativeFormEta x d n hn (zeta x)) :
    MP02.positiveDeckHom x d p (actualHomologicalClass x d n hn raw a.val) =
      eta x • actualHomologicalClass x d n hn raw a.val := by
  have h := congrArg (P029SC28.positiveHomologyDeck x d n hn)
    (actualHomologicalClass_inverseBase x d n hn raw a)
  change P029SC28.positiveHomologyDeck x d n hn
    ((P029SC28.positiveHomologyDeck x d n hn).symm _) = _ at h
  rw [LinearEquiv.apply_symm_apply, map_smul] at h
  have h' := congrArg (fun z => (zeta x)⁻¹ • z) h
  rw [smul_smul, inv_mul_cancel₀ (zeta_ne_zero x), one_smul] at h'
  rw [positiveDeck_original, ← P029SC28.positiveHomologyDeck_original]
  exact h'.symm

def actualMembraneCoordinates
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (a : HRel x d n hn 2) : MP01Port.SheetSum.CapVector :=
  MP02.actualEigenPreimage x d p (eta x) (actualHomologicalClass x d n hn raw a)

theorem eta_root (hroot : zeta x ^ n = 1) : eta x ^ n = 1 := by
  simp only [eta, inv_pow, hroot, inv_one]

theorem eta_ne_one (hne : zeta x ≠ 1) : eta x ≠ 1 := inv_ne_one.mpr hne

/-- Every actual relative input is rewritten by the original SC33
preimage, not by an arbitrary choice of a replacement homology class. -/
theorem actualMembraneCoordinates_readback
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (hroot : zeta x ^ n = 1) (hne : zeta x ≠ 1)
    (a : SC28.RelativeFormEta x d n hn (zeta x)) :
    MP01Port.actualCapEigenClass x d p (eta x)
      (actualMembraneCoordinates x d p raw a.val) =
      actualHomologicalClass x d n hn raw a.val :=
  ((SC33.actual.originalOnto x d p (eta x) (eta_root x p hroot)
    (eta_ne_one x hne)).2.2 _ (actualHomologicalClass_positiveDeck x d p raw a))

/-- Both scalar arguments come from the actual DR04 relative classes, the
same raw object, and the unchanged original membrane map. -/
theorem actualHomologicalClass_source_pairing
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (S34 : OriginalSC34Output x d p)
    (hroot : zeta x ^ n = 1) (hne : zeta x ≠ 1)
    (a b : SC28.RelativeFormEta x d n hn (zeta x)) :
    ((1 / (n : ℝ) : ℝ) : ℂ) * SC28.Q_Z x d n hn
      (actualHomologicalClass x d n hn raw a.val)
      (actualHomologicalClass x d n hn raw b.val) =
      firstMatrixPair (sourceMatrix x)
        (actualMembraneCoordinates x d p raw a.val)
        (actualMembraneCoordinates x d p raw b.val) := by
  have h := S34.normalized_membrane
    (actualMembraneCoordinates x d p raw a.val)
    (actualMembraneCoordinates x d p raw b.val)
  rw [actualMembraneCoordinates_readback x d p raw hroot hne a,
    actualMembraneCoordinates_readback x d p raw hroot hne b,
    membraneMatrix_eq_sourceMatrix] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem original_membrane_sum (v : MP01Port.SheetSum.CapVector) :
    MP01Port.actualCapEigenClass x d p (eta x) v =
      ∑ j : Fin (p+1), ∑ i : Fin 2, (((eta x)⁻¹ ^ (j : ℕ) - 1) * v i) •
        CurrentCoefficients.currentFilledComplexMembrane x d n hn j i :=
  SC33.actual.originalMembranes x d p (eta x) v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC36P035
