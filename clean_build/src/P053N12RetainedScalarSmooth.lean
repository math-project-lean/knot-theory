import P053N12OriginalFullBaseWeight
import Retained996ReadbackV3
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
open Geometry.GG02
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry996
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P002I02

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (β : ℝ)
  (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)

local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "L" => retained950NativeGauge (retained984Weight x d n S p a.val)

theorem gauge_mapsTo :
    MapsTo (L).symm (retained809NormalizedChart x d n S hn β p a).domain
      ((originalNativeAtlas S).domain (.inl p)) := by
  intro z hz
  exact (retained996_readback x d n S hn β p a z hz).1.1

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem scalar_smooth (s : E4 → F)
    (hs : ContDiffOn ℝ ∞ s ((originalNativeAtlas S).domain (.inl p))) :
    ContDiffOn ℝ ∞ (fun z => s ((L).symm z))
      (retained809NormalizedChart x d n S hn β p a).domain :=
  hs.comp (L).symm.contDiff.contDiffOn (gauge_mapsTo x d n S hn β p a)


#print axioms gauge_mapsTo
#print axioms scalar_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRetained
