import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11CollarShrink
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11CompactStage

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open DG01 GC01 PD07Reentry1056

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- At every original compact support: intrinsic singular excision,
then the literal map of pairs (F,B) to (F,F minus K). -/
def originalBoundaryStageMap (q : ℕ)
    (K : CompactSupportIndex (TopCat.of (OriginalInterior x d n hn))) :
    SupportStage (TopCat.of (OriginalInterior x d n hn)) coeff q K →ₗ[ℚ]
      (actualCapPair x d n hn).singularCohomology coeff ℚ coeff q := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact compactBoundaryStageMap (capTop x d n) (capInteriorOpen x d n hn)
    (capInteriorOpen x d n hn).isOpen q K

theorem originalBoundaryStageMap_natural (q : ℕ)
    (K L : CompactSupportIndex (TopCat.of (OriginalInterior x d n hn))) (h : K ≤ L)
    (a : SupportStage (TopCat.of (OriginalInterior x d n hn)) coeff q K) :
    originalBoundaryStageMap x d n hn q L
        (supportStageMap (TopCat.of (OriginalInterior x d n hn)) coeff q K L h a) =
      originalBoundaryStageMap x d n hn q K a := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact compactBoundaryStageMap_natural (capTop x d n) (capInteriorOpen x d n hn)
    (capInteriorOpen x d n hn).isOpen q K L h a

/-- The bijective stages are actual complements of the smaller physical
collars. Every compact support is contained in one such stage. -/
theorem originalBoundaryStageMap_cofinal (q : ℕ)
    (K : CompactSupportIndex (TopCat.of (OriginalInterior x d n hn))) :
    ∃ L : CompactSupportIndex (TopCat.of (OriginalInterior x d n hn)),
      K ≤ L ∧ Bijective (originalBoundaryStageMap x d n hn q L) := by
  classical
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let Y := capTop x d n
  let O : Set Y := capInteriorOpen x d n hn
  let A := imageCompactSupport Y O K
  obtain ⟨U,hU,hBU,hdis,e,he⟩ := originalCofinalCollars x d n hn A.property
    (imageCompactSupport_subset Y O K)
  have hVO : Uᶜ ⊆ O := by
    intro p hp
    by_contra hpo
    exact hp (hBU hpo)
  let C : AmbientSupportIndex Y O := ⟨⟨Uᶜ,hU.isClosed_compl.isCompact⟩,hVO⟩
  let L := ambientSupportPreimage Y O C
  have hKL : K ≤ L := by
    intro p hp
    change p.val ∈ Uᶜ
    intro hu
    exact Set.disjoint_left.mp hdis (show p.val ∈ A.val from ⟨p,hp,rfl⟩) hu
  have hIm : (imageCompactSupport Y O L).val = Uᶜ := by
    have h := (ambientSupportOrderIso Y O).apply_symm_apply C
    exact congrArg (fun Q : AmbientSupportIndex Y O => Q.val.val) h
  have hImc : (imageCompactSupport Y O L).valᶜ = U := by rw [hIm,compl_compl]
  haveI : IsIso (compactBoundaryStage Y O (capInteriorOpen x d n hn).isOpen q L) :=
    compactBoundaryStage_isIso_of_collar Y O (capInteriorOpen x d n hn).isOpen q L hImc hBU e he
  refine ⟨L,hKL,?_⟩
  exact (asIso (compactBoundaryStage Y O (capInteriorOpen x d n hn).isOpen q L)).toLinearEquiv.bijective

#print axioms originalBoundaryStageMap
#print axioms originalBoundaryStageMap_natural
#print axioms originalBoundaryStageMap_cofinal

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
