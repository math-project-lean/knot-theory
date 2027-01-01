import P043RotationCanonicalSmooth
import P037OriginalSourceDomain
import Mathlib.Analysis.Normed.Operator.Basic

/-! Smooth multiplication and zero extension on the actual normalized
family. The support condition is geometric source-domain incidence;
actual rotation entries supply it in PhysicalCutoffCover. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (A : GG06Data x d n S hn)
  (g : CapFilledCarrier x d n→ E4→L[ℝ]E4→L[ℝ]ℝ)
  (D5 : GG05Data x d n S hn g A.beta)

include g D5 in
theorem projection_continuousAt (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn A.beta i).domain) :
    ContinuousAt (normalized809Family x d n S hn A.beta i).projection z := by
  let D7 := GG07Data.ofRegistered (P037NativeScalarTransfer.augment x d n S hn A i) g D5
  let k : Fin (A.finite.size+1) := 0
  exact (D7.native.projection_continuous k).continuousAt
    ((D7.native.domain_open k).mem_nhds hz)

variable {D : Family x d n S hn A.beta} {I : Type v}
  {index : I→ Normalized809Index x d n S}
  (s : SourceSection x d n S hn A.beta D I index)
  (hs : ∀ j,ContDiffOn ℝ ∞ (s.one j)
    (normalized809Family x d n S hn A.beta (index j)).domain)
  (f : ActualTwoCapAttachment x d S.completion→ ℝ)
  (hf : ∀ i,ContDiffOn ℝ ∞ (f∘(normalized809Family x d n S hn A.beta i).projection)
    (normalized809Family x d n S hn A.beta i).domain)
  (hcover : ∀ i z,z∈(normalized809Family x d n S hn A.beta i).domain→
    (normalized809Family x d n S hn A.beta i).projection z∈tsupport f→
    z∈sourceDomain (hn:=hn) (β:=A.beta) index i)

def multipliedOne (i : Normalized809Index x d n S) (z : E4) : E4→L[ℝ]AdjointModel :=
  f ((normalized809Family x d n S hn A.beta i).projection z) • canonicalOne s i z

include g D5 hs hf hcover in
theorem multipliedOne_smooth (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (multipliedOne A s f i)
      (normalized809Family x d n S hn A.beta i).domain := by
  intro z hz
  letI : NormedSpace ℝ (E4→L[ℝ]AdjointModel) := ContinuousLinearMap.toNormedSpace
  by_cases hp : z∈sourceDomain (hn:=hn) (β:=A.beta) index i
  · have hS := (canonicalOne_smooth s hs i).contDiffAt ((sourceDomain_open index i).mem_nhds hp)
    exact ((hf i z hz).smul hS.contDiffWithinAt)
  · have hnot : (normalized809Family x d n S hn A.beta i).projection z∉tsupport f :=
      fun h=>hp (hcover i z hz h)
    have he := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      (projection_continuousAt A g D5 i z hz)
    have hz' : multipliedOne A s f i =ᶠ[𝓝 z] (fun _=>0) := by
      filter_upwards [he] with y hy
      change f ((normalized809Family x d n S hn A.beta i).projection y)=0 at hy
      change f ((normalized809Family x d n S hn A.beta i).projection y) • canonicalOne s i y=0
      rw [hy]
      apply ContinuousLinearMap.ext
      intro v
      exact zero_smul ℝ (canonicalOne s i y v)
    exact (contDiffAt_const.congr_of_eventuallyEq hz').contDiffWithinAt

theorem multipliedOne_covariant {i j : Normalized809Index x d n S}
    (G : Arrow x d n S hn A.beta i j) (z : E4) (hz : z∈G.base.source) (v : E4) :
    multipliedOne A s f j (G.base z) (fderiv ℝ G.base z v)=
      D.E G z (multipliedOne A s f i z v) := by
  simp only [multipliedOne,ContinuousLinearMap.smul_apply,map_smul,
    one_covariant s G z hz v]
  rw [G.projection z hz]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
