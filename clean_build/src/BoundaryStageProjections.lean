import BoundaryFibreCoordinates
import PacketChartCore
import FamilyLocalPairing
import CutoffsOriginal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteJets NativeCompactTestStages
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualPairOrderedCore BoundaryActualJetFamilies BoundaryActualConnection
open P033OriginalBoundaryNegativeDual
open P038.FamilyJets P038.BoundaryCoordinates
namespace P038.BoundaryStageProjections
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side
local notation "C" => connection S hS side
local notation "g" => BoundaryActualMetric.metric S hS side

def scalarStage (i : (A).Chart) (Q : Set (A).Model) :
    boundaryCompactStage S hS side i Q →ₗ[ℝ] nativeChartStage (rankTransport S hS side 0) i Q where
  toFun s := ⟨scalarCore S hS side s.val, by
    constructor
    · intro x hx
      ext v
      change (s.val.val i x).1 = 0
      rw [s.property.1 x hx]
      rfl
    · intro j x hx hp
      ext v
      change (s.val.val j x).1 = 0
      rw [s.property.2 j x hx hp]
      rfl⟩
  map_add' s t := by apply Subtype.ext; exact (scalarCore S hS side).map_add _ _
  map_smul' c s := by apply Subtype.ext; exact (scalarCore S hS side).map_smul _ _

def covectorStage (i : (A).Chart) (Q : Set (A).Model) :
    boundaryCompactStage S hS side i Q →ₗ[ℝ] nativeChartStage (rankTransport S hS side 1) i Q where
  toFun s := ⟨covectorCore S hS side s.val, by
    constructor
    · intro x hx
      ext v
      change (s.val.val i x).2 (v 0) = 0
      rw [s.property.1 x hx]
      rfl
    · intro j x hx hp
      ext v
      change (s.val.val j x).2 (v 0) = 0
      rw [s.property.2 j x hx hp]
      rfl⟩
  map_add' s t := by apply Subtype.ext; exact (covectorCore S hS side).map_add _ _
  map_smul' c s := by apply Subtype.ext; exact (covectorCore S hS side).map_smul _ _

def rawSchwartz (i : (A).Chart) (Q : Set (A).Model)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) :=
  P038.PacketChartCore.schwartz T i Q hQ hQU readout

def rawGraph (i : (A).Chart) (Q : Set (A).Model)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) (m : ℕ) :=
  P038.PacketChartCore.graph T i Q hQ hQU readout m

/-- Exact four probes from the original P033 input, on the same compact stage. -/
theorem four_probe_readback (i : (A).Chart) (Q : Set (A).Model)
    (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i)
    (s : boundaryCompactStage S hS side i Q) (j : Fin 4) (x : (A).Model) :
    (boundaryCompactProbe S hS side i Q hQ hQU j s).val x = slots (s.val.val i x) j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rw [slots_succ]
    rfl

end P038.BoundaryStageProjections
