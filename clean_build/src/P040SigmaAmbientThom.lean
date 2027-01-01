import P040SigmaOriginalInputs
import P040SigmaOriginalProductCycle
import P040DG11TubeExcision

universe uRaw36

/-! The named TE07 class is extended by the actual tube excision inverse
to the original ambient diagonal pair. Its chosen cochain has exact class
readback and differs on the same tube by a degree-one coboundary only. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07 PD05 PD06
open P040SigmaModel
attribute [local instance] quotientTopology

theorem cocycle2_exists (P : TopPair.{0}) (A : (dualQ P).homology 2) :
    ∃ a : (dualQ P).X 2, ∃ ha : ((dualQ P).d 2 3).hom a = 0,
      cohomologyClass2 P a ha = A :=
  HomologicalComplex.exists_homologyπ_moduleCatCyclesMk_eq (dualQ P) 3 (by simp) A

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local notation "T" => originalSigmaTube x d n raw
local notation "P" => tubeDiagonalPair T
local notation "A" => supportPair (diagonalSupport Y)
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

def originalSigmaDeltaCochain (D : TE07OriginalNormalizedRankTwo x d n raw) :
    (relQ P).X 2 ⟶ coeff := D.delta

def originalSigmaAmbientThomClass (D : TE07OriginalNormalizedRankTwo x d n raw) :
    (dualQ A).homology 2 :=
  (P040DG11.tubeCohomologyIso Y T (originalSigmaTube_open x d n raw)
    (originalSigmaTube_diagonal x d n raw) 2).inv.hom
    (cohomologyClass2 P D.delta D.closed)

theorem originalSigmaAmbientThomClass_restrict (D : TE07OriginalNormalizedRankTwo x d n raw) :
    (TopPair.singularCohomologyMap (tubeToDiagonalPair Y T) 2).hom
      (originalSigmaAmbientThomClass x d n raw D) = cohomologyClass2 P D.delta D.closed :=
  ConcreteCategory.congr_hom
    (P040DG11.tubeCohomologyIso Y T (originalSigmaTube_open x d n raw)
      (originalSigmaTube_diagonal x d n raw) 2).inv_hom_id _

def originalSigmaAmbientThomCochain (D : TE07OriginalNormalizedRankTwo x d n raw) :
    (dualQ A).X 2 :=
  Classical.choose (cocycle2_exists A (originalSigmaAmbientThomClass x d n raw D))

theorem originalSigmaAmbientThomCochain_closed (D : TE07OriginalNormalizedRankTwo x d n raw) :
    ((dualQ A).d 2 3).hom (originalSigmaAmbientThomCochain x d n raw D) = 0 :=
  Classical.choose (Classical.choose_spec (cocycle2_exists A (originalSigmaAmbientThomClass x d n raw D)))

theorem originalSigmaAmbientThomCochain_class (D : TE07OriginalNormalizedRankTwo x d n raw) :
    cohomologyClass2 A (originalSigmaAmbientThomCochain x d n raw D)
      (originalSigmaAmbientThomCochain_closed x d n raw D) =
      originalSigmaAmbientThomClass x d n raw D :=
  Classical.choose_spec (Classical.choose_spec
    (cocycle2_exists A (originalSigmaAmbientThomClass x d n raw D)))

theorem originalSigmaAmbientThom_degreeOne (D : TE07OriginalNormalizedRankTwo x d n raw) :
    ∃ β : (relQ P).X 1 ⟶ coeff,
      (pairChainMap (tubeToDiagonalPair Y T)).f 2 ≫ originalSigmaAmbientThomCochain x d n raw D =
        originalSigmaDeltaCochain x d n raw D + (relQ P).d 2 1 ≫ β := by
  apply (cohomologyClass2_eq_iff P _ D.delta
    (pullbackCochain2_closed (tubeToDiagonalPair Y T) _
      (originalSigmaAmbientThomCochain_closed x d n raw D)) D.closed).mp
  have hp := pullbackCochain2_class (tubeToDiagonalPair Y T)
    (originalSigmaAmbientThomCochain x d n raw D) (originalSigmaAmbientThomCochain_closed x d n raw D)
  rw [originalSigmaAmbientThomCochain_class] at hp
  exact hp.trans (originalSigmaAmbientThomClass_restrict x d n raw D)

#print axioms originalSigmaAmbientThomClass_restrict
#print axioms originalSigmaAmbientThomCochain_class
#print axioms originalSigmaAmbientThom_degreeOne
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
