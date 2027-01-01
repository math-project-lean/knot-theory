import P043RotationCanonicalFullGlue
import P043RotationCanonicalReadbacks

/-! Simultaneous scalar, one-form and genuine alternating two-form gluing
through the actual full normalized coefficient family. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (A : GG06Data x d n S hn)
  {D : Family x d n S hn A.beta} {I : Type v}
  {index : I→Normalized809Index x d n S}
  (s : SourceSection x d n S hn A.beta D I index)
  (f : ActualTwoCapAttachment x d S.completion→ℝ)

variable (g : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ)
  (D5 : GG05Data x d n S hn g A.beta)

include g D5
theorem sourceDomain_own (i : I) (z : E4)
    (hz : z∈(normalized809Family x d n S hn A.beta (index i)).domain) :
    z∈sourceDomain (hn:=hn) (β:=A.beta) index (index i) :=
  sourceDomain_of_source_point A g D5 index (index i) z i z hz hz rfl

theorem multipliedOne_on_source (i : I) (z : E4)
    (hz : z∈(normalized809Family x d n S hn A.beta (index i)).domain) :
    multipliedOne A s f (index i) z=
      f ((normalized809Family x d n S hn A.beta (index i)).projection z) • s.one i z := by
  rw [multipliedOne,one_on_source s i z (sourceDomain_own A g D5 i z hz)]

theorem multipliedScalar_on_source (i : I) (z : E4)
    (hz : z∈(normalized809Family x d n S hn A.beta (index i)).domain) :
    multipliedScalar A f s (index i) z=
      f ((normalized809Family x d n S hn A.beta (index i)).projection z) • s.scalar i z := by
  rw [multipliedScalar,scalar_on_source s i z (sourceDomain_own A g D5 i z hz)]

theorem multipliedTwo_on_source (i : I) (z : E4)
    (hz : z∈(normalized809Family x d n S hn A.beta (index i)).domain) :
    multipliedTwo A f s (index i) z=
      f ((normalized809Family x d n S hn A.beta (index i)).projection z) • s.two i z := by
  rw [multipliedTwo,two_on_source s i z (sourceDomain_own A g D5 i z hz)]

#print axioms multipliedOne_on_source
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
