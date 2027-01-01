import P053N12RetainedScalarSmooth

import P037OriginalRetainedPacket
import P053E29RawOriginalNativePhysicalCore

/-! Actual original-core readback on unchanged retained normalized charts.
The inverse 950 gauge acts in every ordered tangent slot and is defined on
the full normal cover, including its branch axis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRetained
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (β : ℝ)
  (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)

local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "L" => retained950NativeGauge (retained984Weight x d n S p a.val)

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)

def ordered (s : OriginalCore S r R) (z : E4) : NativeOrdered 4 r AdjointModel :=
  (s.val (.inl p) ((L).symm z)).compContinuousLinearMap
    (fun _ => (L).symm.toContinuousLinearMap)

theorem ordered_slots (s : OriginalCore S r R) (z : E4) (v : Fin r → E4) :
    ordered x d n S p a R s z v =
      s.val (.inl p) ((L).symm z) (fun j => (L).symm (v j)) := rfl

theorem ordered_smooth (s : OriginalCore S r R) :
    ContDiffOn ℝ ∞ (ordered x d n S p a R s)
      (retained809NormalizedChart x d n S hn β p a).domain := by
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin r => (L).symm.toContinuousLinearMap)).contDiff.comp_contDiffOn
      (scalar_smooth x d n S hn β p a (s.val (.inl p))
        (NativeCompactCore.core_smooth s (.inl p)))

theorem ordered_add (s t : OriginalCore S r R) :
    ordered x d n S p a R (s+t) =
      ordered x d n S p a R s + ordered x d n S p a R t := by
  funext z
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem ordered_smul (c : ℝ) (s : OriginalCore S r R) :
    ordered x d n S p a R (c • s) = c • ordered x d n S p a R s := by
  funext z
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRetained
