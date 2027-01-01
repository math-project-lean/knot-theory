import Gauge996AgreementV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry996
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
theorem retained996_readback (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk)
 (bp:retained949Domain x d n S p) (v:Model 4)
 (hv:v∈(retained809NormalizedChart x d n S hn β p bp).domain):
 let a:=retained984Weight x d n S p bp.val
 let z:=(retained950NativeGauge a).symm v
 ∃hz:z∈retained949Domain x d n S p,
 (retained809NormalizedChart x d n S hn β p bp).projection v=retained949Map x d n S p ⟨z,hz⟩ ∧
 retained949Map x d n S p ⟨z,hz⟩∈actual950RetainedBetaImage x d S.completion β ∧
 retained950NativeGauge a=retained950NativeGauge (retained984Weight x d n S p z) :=by
 intro a z
 have hz:z∈retained949Domain x d n S p:=hv.1
 have hp:(retained809NormalizedChart x d n S hn β p bp).projection v=retained949Map x d n S p ⟨z,hz⟩:=
  native949_extend_apply (retained949Map x d n S p) bp ⟨z,hz⟩
 refine ⟨hz,hp,?_,?_⟩
 · rw [←hp]
   exact hv.2.1
 · exact gauge996_native_agreement a _ (retained809_normalized_positive x d n S hn β p bp v hv)

theorem retained996_axis (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk)
 (bp:retained949Domain x d n S p) (v:Model 4)
 (hv:v∈(retained809NormalizedChart x d n S hn β p bp).domain):
 let a:=retained984Weight x d n S p bp.val
 let z:=(retained950NativeGauge a).symm v
 (retained809NormalizedChart x d n S hn β p bp).projection v∈
 SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion ↔ z 2=0 ∧ z 3=0 :=by
 intro a z
 exact registry809_axis x d n hn S p bp ⟨z,hv.1⟩
#print axioms retained996_readback
#print axioms retained996_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry996
