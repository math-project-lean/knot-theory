import P040SigmaActualTube
import P040OriginalPointExt
import P040OriginalCompactIndependence

universe uRaw36

/-! Actual original Sigma point detection and original DG04 compact
degree-one/five-chain representative independence. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8000
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07 PD05 PD06
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local instance : CompactSpace (OriginalSigma x d raw.completion) :=
  originalSigma_compact x d raw.completion
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

theorem originalSigma_homology2_ext (a b : AbsoluteH Y 2)
    (same : ∀ p : Y, (absoluteRestriction Y 2 {p}).hom a =
      (absoluteRestriction Y 2 {p}).hom b) : a=b :=
  P040DG06.absolute_ext_of_separating 2
    (actualSigma_physicalSeparatingNeighborhoods x d n raw) a b same

theorem originalSigma_compact_representative_independence
    (C : Set Y) (hC : IsCompact C) :
    P040DG06.TubeProjectedRepresentatives Y
      (originalSigmaTube x d n raw) C hC.isClosed 2 :=
  P040DG06.tubeProjectedRepresentatives _ _ C hC.isClosed 2 (Or.inl rfl)

#print axioms originalSigma_homology2_ext
#print axioms originalSigma_compact_representative_independence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
