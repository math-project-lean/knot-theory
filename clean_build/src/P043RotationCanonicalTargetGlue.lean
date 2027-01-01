import P043RotationCanonicalTargetSmooth

/-! Actual scalar and alternating-two cutoff gluing on the unchanged
normalized compact family. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u v w
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (A : GG06Data x d n S hn)
  (g : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ)
  (D5 : GG05Data x d n S hn g A.beta)
  {I : Type v} {index : I→Normalized809Index x d n S}
  (f : ActualTwoCapAttachment x d S.completion→ℝ)
  (hf : ∀i,ContDiffOn ℝ ∞ (f∘(normalized809Family x d n S hn A.beta i).projection)
    (normalized809Family x d n S hn A.beta i).domain)
  (hcover : ∀i z,z∈(normalized809Family x d n S hn A.beta i).domain→
    (normalized809Family x d n S hn A.beta i).projection z∈tsupport f→
    z∈sourceDomain (hn:=hn) (β:=A.beta) index i)

include g D5 hf hcover in
theorem smul_sourceDomain_smooth {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Normalized809Index x d n S→E4→V)
    (hT : ∀i,ContDiffOn ℝ ∞ (T i) (sourceDomain (hn:=hn) (β:=A.beta) index i))
    (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (fun z=>f ((normalized809Family x d n S hn A.beta i).projection z) • T i z)
      (normalized809Family x d n S hn A.beta i).domain := by
  intro z hz
  by_cases hp : z∈sourceDomain (hn:=hn) (β:=A.beta) index i
  · exact (hf i z hz).smul
      ((hT i).contDiffAt ((sourceDomain_open index i).mem_nhds hp)).contDiffWithinAt
  · have hnot : (normalized809Family x d n S hn A.beta i).projection z∉tsupport f :=
      fun h=>hp (hcover i z hz h)
    have he := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      (projection_continuousAt A g D5 i z hz)
    have hz' : (fun y=>f ((normalized809Family x d n S hn A.beta i).projection y) • T i y)
        =ᶠ[𝓝 z] (fun _=>0) := by
      filter_upwards [he] with y hy
      change f ((normalized809Family x d n S hn A.beta i).projection y)=0 at hy
      rw [hy,zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq hz').contDiffWithinAt

variable {D : Family x d n S hn A.beta}
  (s : SourceSection x d n S hn A.beta D I index)

def multipliedScalar (i : Normalized809Index x d n S) (z : E4) : AdjointModel :=
  f ((normalized809Family x d n S hn A.beta i).projection z) • canonicalScalar s i z

def multipliedTwo (i : Normalized809Index x d n S) (z : E4) :
    E4 [⋀^Fin 2]→L[ℝ]AdjointModel :=
  f ((normalized809Family x d n S hn A.beta i).projection z) • canonicalTwo s i z

include g D5 hf hcover in
theorem multipliedScalar_smooth
    (hs : ∀j,ContDiffOn ℝ ∞ (s.scalar j)
      (normalized809Family x d n S hn A.beta (index j)).domain)
    (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (multipliedScalar A f s i)
      (normalized809Family x d n S hn A.beta i).domain :=
  smul_sourceDomain_smooth A g D5 f hf hcover _ (canonicalScalar_smooth s hs) i

include g D5 hf hcover in
theorem multipliedTwo_smooth
    (hs : ∀j,ContDiffOn ℝ ∞ (s.two j)
      (normalized809Family x d n S hn A.beta (index j)).domain)
    (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (multipliedTwo A f s i)
      (normalized809Family x d n S hn A.beta i).domain :=
  smul_sourceDomain_smooth A g D5 f hf hcover _ (canonicalTwo_smooth s hs) i

theorem multipliedScalar_covariant {i j : Normalized809Index x d n S}
    (G : Arrow x d n S hn A.beta i j) (z : E4) (hz : z∈G.base.source) :
    multipliedScalar A f s j (G.base z)=D.E G z (multipliedScalar A f s i z) := by
  simp only [multipliedScalar,scalar_covariant s G z hz,map_smul]
  rw [G.projection z hz]

theorem multipliedTwo_covariant {i j : Normalized809Index x d n S}
    (G : Arrow x d n S hn A.beta i j) (z : E4) (hz : z∈G.base.source) (v : Fin 2→E4) :
    multipliedTwo A f s j (G.base z) (fun k=>fderiv ℝ G.base z (v k))=
      D.E G z (multipliedTwo A f s i z v) := by
  change f ((normalized809Family x d n S hn A.beta j).projection (G.base z)) •
      canonicalTwo s j (G.base z) (fun k=>fderiv ℝ G.base z (v k))=
      D.E G z (f ((normalized809Family x d n S hn A.beta i).projection z) • canonicalTwo s i z v)
  rw [two_covariant s G z hz v,G.projection z hz,map_smul]

#print axioms multipliedScalar_covariant
#print axioms multipliedTwo_covariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
