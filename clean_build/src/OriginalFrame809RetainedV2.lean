import OriginalBeta809C0Finite
import OriginalWeight809OutgoingV2
import OriginalFrame809Reframe
import Retained987BaseSign
import Deck986ConjugatedV5
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalFrame809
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

def retained809NormalizedChart (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk)
 (bp:retained949Domain x d n S p) : Native949ChartData (ActualTwoCapAttachment x d S.completion) :=
 let a:=retained984Weight x d n S p bp.val
 let C:=retained949Chart x d n hn S p bp
 let V:Set (ActualTwoCapAttachment x d S.completion):=
  actual950RetainedBetaImage x d S.completion β ∩ retained987BaseSign x d n S hn p bp a
 (C.overOriginalOpen V ((actual950RetainedBetaImage x d S.completion β).isOpen.inter
   (retained987_base_sign_open x d n S hn p bp a))).reframe (retained950NativeGauge a).symm

theorem retained809_normalized_center (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk)
 (bp:retained949Domain x d n S p)
 (hb:(retained949Chart x d n hn S p bp).projection bp.val∈actual950RetainedBetaImage x d S.completion β):
 let a:=retained984Weight x d n S p bp.val
 let C:=retained809NormalizedChart x d n S hn β p bp
 retained950NativeGauge a bp.val∈C.domain ∧
 C.projection (retained950NativeGauge a bp.val)=(retained949Chart x d n hn S p bp).projection bp.val :=by
 intro a C
 have hsign:=(retained987_positive_center_base x d n S hn p bp bp).2.1
 constructor
 · change (retained950NativeGauge a).symm (retained950NativeGauge a bp.val)∈retained949Domain x d n S p ∧
    (retained949Chart x d n hn S p bp).projection ((retained950NativeGauge a).symm (retained950NativeGauge a bp.val))∈
     (actual950RetainedBetaImage x d S.completion β:Set _) ∩ retained987BaseSign x d n S hn p bp a
   rw [ContinuousLinearEquiv.symm_apply_apply]
   exact ⟨bp.property,hb,hsign⟩
 · change (retained949Chart x d n hn S p bp).projection
    ((retained950NativeGauge a).symm (retained950NativeGauge a bp.val))=_
   rw [ContinuousLinearEquiv.symm_apply_apply]

theorem retained809_normalized_positive (hn:0<n) (β:ℝ) (p:Completion.Surface d.disk)
 (bp:retained949Domain x d n S p) (v:Model 4)
 (hv:v∈(retained809NormalizedChart x d n S hn β p bp).domain):
 let a:=retained984Weight x d n S p bp.val
 0<axis953Sign a * retained984Weight x d n S p ((retained950NativeGauge a).symm v) :=by
 intro a
 exact (retained987_positive_center_base x d n S hn p bp bp).2.2 _ hv.1 hv.2.2
#print axioms retained809NormalizedChart
#print axioms retained809_normalized_center
#print axioms retained809_normalized_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalFrame809
