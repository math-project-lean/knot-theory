import Incoming996ActualWindowV2
import Native997PositiveConjugate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry999
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualTwoCapShrunkCover
open GG01 GG25Canonical GG02

open GG06.Rescue809 GG02.Reentry981 GG02.Reentry982 GG02.Reentry983 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  originalNativeFilledAttachmentTopology x d S.completion
open GG02.Reentry987 GG02.OriginalBeta809

open GG02.OriginalFrame809
open GC03 GG02.Reentry990
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

theorem gauge999_one : axis953Frame 1=ContinuousLinearEquiv.refl ℝ (Coord 4) :=by
 norm_num [axis953Frame]

theorem incoming999_coordinate_value (center:incomingCapBall) (e:Coord 4≃L[ℝ]Model 4)
 (u:Coord 4) (hu:u∈(incoming872CoordinateChart center e).source):
 (incoming872CoordinateChart center e u).val=e u :=by
 exact (incoming949_chart_exact center).2.2 (e u) hu.2

theorem gauge999_native_apply (a:ℝ) (u:Coord 4):
 retained950NativeGauge a (GG02.original891SourceFrame u)=GG02.original891SourceFrame (axis953Frame a u) :=by
 change GG02.original891SourceFrame (axis953Frame a (GG02.original891SourceFrame.symm
   (GG02.original891SourceFrame u)))=_
 rw [ContinuousLinearEquiv.symm_apply_apply]

theorem gauge999_native_symm_apply (a:ℝ) (u:Coord 4):
 (retained950NativeGauge a).symm (GG02.original891SourceFrame u)=
 GG02.original891SourceFrame ((axis953Frame a).symm u) :=by
 change GG02.original891SourceFrame ((axis953Frame a).symm (GG02.original891SourceFrame.symm
   (GG02.original891SourceFrame u)))=_
 rw [ContinuousLinearEquiv.symm_apply_apply]
#print axioms incoming999_coordinate_value
#print axioms gauge999_native_apply
#print axioms gauge999_native_symm_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry999
