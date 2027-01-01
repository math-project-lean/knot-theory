import P043CoreCapCylinderRefinementOrdered
import P043RotationOutgoingPhysicalSource
import P043RotationIncomingCapSource
import P043RotationCapSources
import P043RotationCanonicalGlue
import P043RotationSelectedCore
import P043SourceCapsBetaTransport

set_option maxErrors 1 -- P043_FIRST_ERROR_REPORTING_ONLY

/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043RotationCompactCaps; exact post-import bytes follow. -/
section SourceAssemblyPart2


/-! The actual two-cap column of the compact source rotation on the same
Paired Q. Incoming and outgoing covariance comes from the actual quotient
cores. The original g cutoff supplies smooth zero extension and support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open P037OriginalSourceSections P037PairedNative P037SameWitness

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "betaEq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
variable (si : P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
  (so : P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)

def source :=
  P043RotationCapSources.union QF
    (P043RotationOutgoingPhysicalSource.sourceSection x d n S hS hAb anchor hn w D26 pos hR so)
    (P043RotationIncomingCapSource.sourceSection n x d S hS hAb anchor hn w pos hR D26 si)

def source_smooth (i : P043RotationCapSources.Index x d n) :=
  P043RotationCapSources.union_one_smooth QF
    (P043RotationOutgoingPhysicalSource.sourceSection x d n S hS hAb anchor hn w D26 pos hR so)
    (P043RotationIncomingCapSource.sourceSection n x d S hS hAb anchor hn w pos hR D26 si)
    (P043RotationOutgoingPhysicalSource.one_smooth x d n S hS hAb anchor hn w D26 pos hR so)
    (fun a=>(P043RotationIncomingCapSource.one_smooth n x d S hS hAb anchor D26 si a).contDiffOn) i

def one (i : Normalized809Index x d n S) (z : E4) : E4→L[ℝ]AdjointModel :=
  P043RotationCanonicalSection.multipliedOne w.Q.D7.charts
    (source x d n S hS hAb anchor hn w pos hR D26 si so) g i z

def one_smooth (i : Normalized809Index x d n S) :=
  P043RotationCanonicalSection.multipliedOne_smooth w.Q.D7.charts w.Q.g w.Q.D5
    (source x d n S hS hAb anchor hn w pos hR D26 si so)
    (source_smooth x d n S hS hAb anchor hn w pos hR D26 si so) g
    (cutoff_smooth x d n S anchor hn w)
    (support_source x d n S anchor hn w) i

def one_covariant {i j : Normalized809Index x d n S}
    (A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j)
    (z : E4) (hz : z∈A.base.source) (v : E4) :=
  P043RotationCanonicalSection.multipliedOne_covariant w.Q.D7.charts
    (source x d n S hS hAb anchor hn w pos hR D26 si so) g A z hz v

def core :=
  P043RotationSelectedCore.core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
    (one x d n S hS hAb anchor hn w pos hR D26 si so)
    (one_smooth x d n S hS hAb anchor hn w pos hR D26 si so)
    (one_covariant x d n S hS hAb anchor hn w pos hR D26 si so)
    univ isCompact_univ (fun _ _ _ hp=>False.elim (hp (mem_univ _)))

#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps

end
end SourceAssemblyPart2
