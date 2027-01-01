import P040DG03OriginalTube
import P040DG03DoubleThom

universe uRaw36

/-! Transfer of the same original normalized global Thom class through
the actual DG02 exponential pair to its actual ambient diagonal tube. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 DG01 DG01.RationalCap PD07Reentry1056 DG07

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance originalTransportAtlas :
    ChartedSpace DoubleCoordinates (ActualAuxiliaryDouble x d n hn) :=
  (actualGC01Data x d n hn).atlas
local instance originalTransportManifold :
    IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
  originalDoubleManifold x d n hn
local instance originalTransportCompact : CompactSpace (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_compact x d n hn
local instance originalTransportT2 : T2Space (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_hausdorff x d n hn
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)

abbrev originalNativeTubePair :=
  TopPair.ofSubset (X:=TopCat.of (originalExponentialPair x d n hn raw).W)
    (fun q => q.val.val.2 ≠ q.val.val.1)
abbrev originalRestrictedTangentPair :=
  TopPair.ofSubset (X:=TopCat.of (originalExponentialPair x d n hn raw).V)
    (fun v => v.val.snd ≠ 0)

def originalAmbientNativePairIso :
    tubeDiagonalPair (originalTube x d n hn raw) ≅ originalNativeTubePair x d n hn raw := by
  let D := originalExponentialPair x d n hn raw
  apply TopPair.ofSubsetIso (nativeTubeHomeomorph D).symm
  intro q
  have h : ((nativeTubeHomeomorph D).symm q).val.val = q.val :=
    congrArg Subtype.val ((nativeTubeHomeomorph D).apply_symm_apply q)
  change (q.val.1 ≠ q.val.2) ↔
    ((nativeTubeHomeomorph D).symm q).val.val.2 ≠
      ((nativeTubeHomeomorph D).symm q).val.val.1
  rw [h]
  exact ne_comm

def originalTubeTangentPairIso :
    tubeDiagonalPair (originalTube x d n hn raw) ≅ originalRestrictedTangentPair x d n hn raw :=
  (originalAmbientNativePairIso x d n hn raw).trans
    (DG03.globalPunctureIso (originalExponentialPair x d n hn raw)
      (originalTubeMetric x d n hn raw).metric_smooth
      (originalTubeMetric x d n hn raw).metric_symm
      (originalTubeMetric x d n hn raw).metric_pos)

def originalRestrictedTangentInclusion :
    originalRestrictedTangentPair x d n hn raw ⟶ originalDoubleTangentPair x d n hn :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩) (fun v hv => hv)

def originalTubeToTangentPair :
    tubeDiagonalPair (originalTube x d n hn raw) ⟶ originalDoubleTangentPair x d n hn :=
  (originalTubeTangentPairIso x d n hn raw).hom ≫ originalRestrictedTangentInclusion x d n hn raw

/-- This is the transported class, with its model gauge and original
metric tube choices fixed by the preceding construction. -/
def originalTubeThomClass :
    ((tubeDiagonalPair (originalTube x d n hn raw)).singularCohomology AD08.R ℚ AD08.R 4) :=
  (TopPair.singularCohomologyMap (originalTubeToTangentPair x d n hn raw) 4).hom
    (originalDoubleTangentClass x d n hn)

#print axioms originalTubeTangentPairIso
#print axioms originalTubeThomClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
