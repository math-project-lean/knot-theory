import P040OriginalXTangentThom
import P040DG03ThomCochain

universe uRaw36

/-! The original GP02-X class through its actual GC02/DG02 tube. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open DG01 DG01.RationalCap DG07 P040DG03
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "I4" => 𝓘(ℝ,E4)
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff
local instance : CompactSpace XX := (actualGP02 x d n raw).compact

abbrev originalXNativeTubePair :=
  TopPair.ofSubset (X:=TopCat.of (originalXExponentialPair x d n raw).W)
    (fun q => q.val.val.2 ≠ q.val.val.1)
abbrev originalXRestrictedTangentPair :=
  TopPair.ofSubset (X:=TopCat.of (originalXExponentialPair x d n raw).V)
    (fun v => v.val.snd ≠ 0)

def originalXAmbientNativePairIso :
    tubeDiagonalPair (originalXTube x d n raw) ≅ originalXNativeTubePair x d n raw := by
  let D := originalXExponentialPair x d n raw
  apply TopPair.ofSubsetIso (nativeTubeHomeomorph D).symm
  intro q
  have h : ((nativeTubeHomeomorph D).symm q).val.val = q.val :=
    congrArg Subtype.val ((nativeTubeHomeomorph D).apply_symm_apply q)
  change (q.val.1 ≠ q.val.2) ↔
    ((nativeTubeHomeomorph D).symm q).val.val.2 ≠
      ((nativeTubeHomeomorph D).symm q).val.val.1
  rw [h]
  exact ne_comm

def originalXTubeTangentPairIso :
    tubeDiagonalPair (originalXTube x d n raw) ≅ originalXRestrictedTangentPair x d n raw :=
  (originalXAmbientNativePairIso x d n raw).trans
    (DG03.globalPunctureIso (originalXExponentialPair x d n raw)
      (originalXMetric x d n raw).metric_smooth
      (originalXMetric x d n raw).metric_symm
      (originalXMetric x d n raw).metric_pos)

def originalXRestrictedTangentInclusion :
    originalXRestrictedTangentPair x d n raw ⟶ originalXTangentPair x d n raw :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩) (fun v hv => hv)

def originalXTubeToTangentPair :
    tubeDiagonalPair (originalXTube x d n raw) ⟶ originalXTangentPair x d n raw :=
  (originalXTubeTangentPairIso x d n raw).hom ≫ originalXRestrictedTangentInclusion x d n raw

/-- This is the transported class, with its model gauge and original
metric tube choices fixed by the preceding construction. -/
def originalXTubeThomClass :
    ((tubeDiagonalPair (originalXTube x d n raw)).singularCohomology AD08.R ℚ AD08.R 4) :=
  (TopPair.singularCohomologyMap (originalXTubeToTangentPair x d n raw) 4).hom
    (originalXTangentClass x d n raw)

def originalXTubeThomCochain : (dualQ (tubeDiagonalPair (originalXTube x d n raw))).X 4 :=
  Classical.choose (cocycle4_exists _ (originalXTubeThomClass x d n raw))

theorem originalXTubeThomCochain_closed :
    ((dualQ (tubeDiagonalPair (originalXTube x d n raw))).d 4 5).hom
      (originalXTubeThomCochain x d n raw) = 0 :=
  Classical.choose (Classical.choose_spec (cocycle4_exists _ (originalXTubeThomClass x d n raw)))

theorem originalXTubeThomCochain_class :
    cohomologyClass4 (tubeDiagonalPair (originalXTube x d n raw))
      (originalXTubeThomCochain x d n raw) (originalXTubeThomCochain_closed x d n raw) =
      originalXTubeThomClass x d n raw :=
  Classical.choose_spec (Classical.choose_spec
    (cocycle4_exists _ (originalXTubeThomClass x d n raw)))

#print axioms originalXTubeThomCochain
#print axioms originalXTubeThomCochain_closed
#print axioms originalXTubeThomCochain_class
#print axioms originalXTubeTangentPairIso
#print axioms originalXTubeThomClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
