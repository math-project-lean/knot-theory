import DR02OriginalRelativeZeroReentry
import DR01ActualGC12Selection

universe uRaw36

/- Source-only companion, no new geometry witness or partition selection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 85000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Manifold Topology
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02OriginalRelativeZeroActualConsumer
open GC01 GC02 GC03 GC04 GC05 GC06 GC07 SC01 DR01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceActualCapInteriorModel
open DR02OriginalRelativeZeroReentry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "DM" => ActualAuxiliaryDouble x d n hn
local notation "j" => inclusion B true
local notation "DF" => range j
local notation "W" => actualGC01Data x d n hn
/-- Only the three geometric data already picked under the accepted sameWitness. -/
structure SelectedPartitionCore {X : Type*} [TopologicalSpace X]
    (T : Set X) (Smooth : (X → ℝ) → Prop) where
  S : T → Set X
  a : Finset T
  open_sets : ∀ p : T, IsOpen (S p)
  partition : GC10Data T (↥a) (fun p => S p.val) Smooth

abbrev SelectedPartition :=
  letI := (W).atlas
  SelectedPartitionCore DF (ContMDiff DoubleModel 𝓘(ℝ,ℝ) ∞)

/-- Mirror the original consumer's nested indefinite descriptions *before*
it discards the selected GC10 partition. Do not choose a new GC10 witness. -/
def selectedPartitionOf
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (GC : GC12Data x d n hn gphysical) : SelectedPartition x d n hn := by
  let W₀ := actualGC01Data x d n hn
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := W₀.atlas
  let : IsManifold DoubleModel ∞ DM := (actualDoubleAtlasClasses W₀).1
  let : CompactSpace DM := (actualDoubleAtlasClasses W₀).2.1
  let : T2Space DM := (actualDoubleAtlasClasses W₀).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  have h := GC.sameWitness
  dsimp only at h
  obtain ⟨C, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨γ, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨hdim, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨C', h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨hB, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨_, _, _, _, _, _, _, h⟩
  obtain ⟨L₄, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨L, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨_, h⟩
  obtain ⟨S, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨a, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hballs, _, _, _, _, _, h⟩
  obtain ⟨P, _⟩ := Classical.indefiniteDescription _ h
  exact ⟨S, a, fun p => (hballs p).2.1, P⟩

private theorem trueCopySmooth :
    letI := capFilledChartedSpace x d n hn
    letI := (W).atlas
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) DoubleModel ∞ (j : F → DM) :=
  actualFirstCopy_contMDiff x d n hn W

private def slotOf (P : SelectedPartition x d n hn) (i : P.partition.labels) :
    TopologicalSpace.Opens F := by
  letI := capFilledChartedSpace x d n hn
  letI := (W).atlas
  letI := (actualDoubleAtlasClasses W).1
  exact slot x d n DoubleModel P.partition j (trueCopySmooth x d n hn).continuous
    (fun l => P.open_sets l.val) i

private def emptyActualVector (T : Type*) : Fin 0 → T := fun i => Fin.elim0 i

def HzeroReceives (P : SelectedPartition x d n hn) : Prop :=
  letI := capFilledChartedSpace x d n hn
  letI := (W).atlas
  letI := (actualDoubleAtlasClasses W).1
  ∀ f : Erel x d n hn 0,
    Hzero x d n hn DoubleModel P.partition j (trueCopySmooth x d n hn).continuous (trueCopySmooth x d n hn)
      (fun l => P.open_sets l.val)
      (fun i => restrictRelative x d n hn (slotOf x d n hn P i) 0 f) = f

def OneCellReceives (P : SelectedPartition x d n hn) : Prop :=
  letI := capFilledChartedSpace x d n hn
  letI := (W).atlas
  letI := (actualDoubleAtlasClasses W).1
  ∀ (i : P.partition.labels)
    (α : localRelative x d n hn (slotOf x d n hn P i) 0) (z : F),
    rawOne x d n hn DoubleModel P.partition j (trueCopySmooth x d n hn).continuous
        (fun l => P.open_sets l.val) i α z =
      if hz : j z ∈ P.S (P.partition.index i).val then
        (P.partition.weight i.val (j z) : ℂ) * α.val.val ⟨z,hz⟩ (emptyActualVector _)
      else 0

def Receives (P : SelectedPartition x d n hn) : Prop :=
  HzeroReceives x d n hn P ∧ OneCellReceives x d n hn P

private theorem receives (P : SelectedPartition x d n hn) : Receives x d n hn P := by
  let := capFilledChartedSpace x d n hn
  let := (W).atlas
  let := (actualDoubleAtlasClasses W).1
  constructor
  · intro f
    exact Hzero_original_restrict x d n hn DoubleModel P.partition j
      (trueCopySmooth x d n hn).continuous (trueCopySmooth x d n hn)
      (fun l => P.open_sets l.val) (fun z => ⟨z,rfl⟩) f
  · intro i α z
    exact rawOne_readback x d n hn DoubleModel P.partition j
      (trueCopySmooth x d n hn).continuous (fun l => P.open_sets l.val) i α z

variable (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

/-- Precisely the original selected partition at Raw, named once and opaque to
    downstream proof elaboration; no independent cover or weight is chosen. -/
def rawSelected : SelectedPartition x d n hn :=
  selectedPartitionOf x d n hn gphysical (GC12Data.actual x d n hn gphysical)

attribute [local irreducible] rawSelected

/-- Compatibility spelling for the already staged actual-cell callsites. -/
def actualSlot (GC : GC12Data x d n hn gphysical)
    (i : (selectedPartitionOf x d n hn gphysical GC).partition.labels) :
    TopologicalSpace.Opens F :=
  slotOf x d n hn (selectedPartitionOf x d n hn gphysical GC) i

theorem actual_Hzero_original_restrict (GC : GC12Data x d n hn gphysical) :
    HzeroReceives x d n hn (selectedPartitionOf x d n hn gphysical GC) :=
  (receives x d n hn (selectedPartitionOf x d n hn gphysical GC)).1

theorem actual_rawOne_readback (GC : GC12Data x d n hn gphysical) :
    OneCellReceives x d n hn (selectedPartitionOf x d n hn gphysical GC) :=
  (receives x d n hn (selectedPartitionOf x d n hn gphysical GC)).2

private theorem raw_receives : Receives x d n hn (rawSelected x d n hn gphysical) :=
  receives x d n hn (rawSelected x d n hn gphysical)

theorem actual_Raw_Hzero_original_restrict :
    HzeroReceives x d n hn (rawSelected x d n hn gphysical) :=
  (raw_receives x d n hn gphysical).1

theorem actual_Raw_one_cell :
    OneCellReceives x d n hn (rawSelected x d n hn gphysical) :=
  (raw_receives x d n hn gphysical).2

#print axioms actual_Raw_Hzero_original_restrict
#print axioms actual_Raw_one_cell
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02OriginalRelativeZeroActualConsumer
