import SC36MembraneTransport
import Mathlib.Analysis.Matrix.PosDef

/-! The retained SOURCE signature supplies the finite inertia calculation.
Only finite spectral algebra is used; no SOURCE eigenvalue formula is
reproved and no image form is substituted for the physical SC10 image. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
open CategoryTheory
open scoped BigOperators Pointwise ComplexOrder
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC36P035
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261024

variable (x : TargetSpectralPoint)

theorem sourceW_raw_transpose
    (hraw : KnotHolonomy.ProofContracts20261013.Classical.ActualPairingRealizationGoal) :
    sourceW x =
      (KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ x.m
        (by have := x.hm; omega)).transpose :=
  SourcePairingTranspose.actualSourceGaussMatrixZ_eq_transpose hraw x.m _ x.hm

theorem source_eigenvalues_negative (S35 : OriginalSC35Output x) :
    ∀ i, (sourceMatrix_hermitian x).eigenvalues i < 0 := by
  apply (SeifertMatrixAlgebra.signature_eq_neg_card_iff (sourceMatrix_hermitian x)).mp
  simpa using (sourceMatrix_signature x).trans S35.signature

theorem outgoing_eigenvalues_positive (S35 : OriginalSC35Output x) :
    ∀ i, (sourceMatrix_hermitian x).neg.eigenvalues i > 0 := by
  intro i
  have hi := (sourceMatrix_hermitian x).neg.eigenvalues_mem_spectrum_real i
  rw [← spectrum.neg_eq, Set.mem_neg,
    (sourceMatrix_hermitian x).spectrum_real_eq_range_eigenvalues] at hi
  obtain ⟨j, hj⟩ := hi
  have hjneg := source_eigenvalues_negative x S35 j
  rw [hj] at hjneg
  linarith

def finiteInertia {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) : ℕ × ℕ × ℕ :=
  ((Finset.univ.filter fun i => 0 < hM.eigenvalues i).card,
   (Finset.univ.filter fun i => hM.eigenvalues i < 0).card,
   (Finset.univ.filter fun i => hM.eigenvalues i = 0).card)

theorem native_source_inertia (S35 : OriginalSC35Output x) :
    finiteInertia (sourceMatrix_hermitian x) = (0,2,0) := by
  have h := source_eigenvalues_negative x S35
  have hn : ∀ i, ¬ 0 < (sourceMatrix_hermitian x).eigenvalues i :=
    fun i => not_lt.mpr (h i).le
  have hz : ∀ i, (sourceMatrix_hermitian x).eigenvalues i ≠ 0 := fun i => ne_of_lt (h i)
  simp [finiteInertia, h, hn, hz]

theorem outgoing_source_inertia (S35 : OriginalSC35Output x) :
    finiteInertia (sourceMatrix_hermitian x).neg = (2,0,0) := by
  have h := outgoing_eigenvalues_positive x S35
  have hn : ∀ i, ¬ (sourceMatrix_hermitian x).neg.eigenvalues i < 0 :=
    fun i => not_lt.mpr (h i).le
  have hz : ∀ i, (sourceMatrix_hermitian x).neg.eigenvalues i ≠ 0 := fun i => ne_of_gt (h i)
  simp [finiteInertia, h, hn, hz]

theorem outgoing_signature (S35 : OriginalSC35Output x) :
    SeifertMatrixAlgebra.signature (sourceMatrix_hermitian x).neg =
      - SourceLTSignature x.m x.hm x.omega := by
  have h := outgoing_eigenvalues_positive x S35
  have hn : ∀ i, ¬ (sourceMatrix_hermitian x).neg.eigenvalues i < 0 :=
    fun i => not_lt.mpr (h i).le
  simp [SeifertMatrixAlgebra.signature, h, hn, S35.signature]

theorem firstMatrixPair_dot (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v w : MP01Port.SheetSum.CapVector) :
    firstMatrixPair M v w = star v ⬝ᵥ M.mulVec w := by
  simp only [firstMatrixPair, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Pi.star_apply, mul_assoc]

theorem firstMatrixPair_neg (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v w : MP01Port.SheetSum.CapVector) :
    firstMatrixPair (-M) v w = - firstMatrixPair M v w := by
  simp [firstMatrixPair, Finset.sum_neg_distrib]
  abel

theorem source_pair_negative (S35 : OriginalSC35Output x)
    (v : MP01Port.SheetSum.CapVector) (hv : v ≠ 0) :
    (firstMatrixPair (sourceMatrix x) v v).re < 0 := by
  have hpd : (- sourceMatrix x).PosDef :=
    (Matrix.IsHermitian.posDef_iff_eigenvalues_pos (sourceMatrix_hermitian x).neg).mpr
      (outgoing_eigenvalues_positive x S35)
  have h := hpd.re_dotProduct_pos hv
  rw [← firstMatrixPair_dot, firstMatrixPair_neg] at h
  change 0 < -(firstMatrixPair (sourceMatrix x) v v).re at h
  linarith

variable (d : SourceWorkingDisk x) (p : ℕ)

/-- Injectivity follows from the actual normalized pairing and retained
SOURCE definiteness, using the unchanged original membrane map. -/
theorem original_membrane_injective
    (S34 : OriginalSC34Output x d p) (S35 : OriginalSC35Output x) :
    Function.Injective (MP01Port.actualCapEigenClass x d p (eta x)) := by
  change Function.Injective (MP02.actualEigenLinear x d p (eta x))
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hne
  have h := S34.normalized_membrane v v
  change MP01Port.actualCapEigenClass x d p (eta x) v = 0 at hv
  rw [hv, membraneMatrix_eq_sourceMatrix] at h
  have hzero : SC28.Q_Z x d (p+1) (Nat.succ_pos p) 0 0 = 0 := by
    unfold SC28.Q_Z
    have hz := P029SC28.Q_Z_first_conjugation x d (p+1) (Nat.succ_pos p) 0 0 0
    simpa only [zero_smul, star_zero, zero_mul] using hz
  rw [hzero, mul_zero] at h
  have hneg := source_pair_negative x S35 v hne
  rw [← h] at hneg
  norm_num at hneg

/-- The original SC33 eigenkernel map becomes an actual equivalence. Its
surjectivity is the retained geometric SC33 theorem and its injectivity is
proved above from the concrete SC34 and SOURCE forms. -/
def actualMembraneEquiv
    (S34 : OriginalSC34Output x d p) (S35 : OriginalSC35Output x)
    (hroot : zeta x ^ (p+1) = 1) (hne : zeta x ≠ 1) :
    MP01Port.SheetSum.CapVector ≃ₗ[ℂ]
      ((MP02.positiveDeckHom x d p - eta x • LinearMap.id).ker : Type) :=
  LinearEquiv.ofBijective (MP02.actualEigenKernelMap x d p (eta x) (eta_root x p hroot))
    ⟨fun v w h => original_membrane_injective x d p S34 S35
      (congrArg Subtype.val h), by
      intro z
      refine ⟨MP02.actualEigenPreimage x d p (eta x) z.val, Subtype.ext ?_⟩
      apply (SC33.actual.originalOnto x d p (eta x) (eta_root x p hroot)
        (eta_ne_one x hne)).2.2
      have hz := z.property
      simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero] using hz⟩

theorem actualMembraneEquiv_value
    (S34 : OriginalSC34Output x d p) (S35 : OriginalSC35Output x)
    (hroot : zeta x ^ (p+1) = 1) (hne : zeta x ≠ 1)
    (v : MP01Port.SheetSum.CapVector) :
    (actualMembraneEquiv x d p S34 S35 hroot hne v).val =
      MP01Port.actualCapEigenClass x d p (eta x) v := rfl

theorem actual_eta_finrank
    (S34 : OriginalSC34Output x d p) (S35 : OriginalSC35Output x)
    (hroot : zeta x ^ (p+1) = 1) (hne : zeta x ≠ 1) :
    Module.finrank ℂ ((MP02.positiveDeckHom x d p - eta x • LinearMap.id).ker : Type) = 2 := by
  rw [← (actualMembraneEquiv x d p S34 S35 hroot hne).finrank_eq]
  simp [MP01Port.SheetSum.CapVector]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC36P035
