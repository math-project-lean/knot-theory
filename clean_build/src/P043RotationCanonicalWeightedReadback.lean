import P043RotationCanonicalGlue
import P043RotationCanonicalReadbacks

/-! An actual source-family scalar reading passes through canonical
extension by the original full-arrow laws. The outer cutoff gives the
literal global reading without an unweighted zero-extension assumption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {D : Family x d n S hn β} {I : Type v}
  {index : I→Normalized809Index x d n S}
  (s : SourceSection x d n S hn β D I index)
  (t : SourceSection x d n S hn β D (Normalized809Index x d n S) id)
  (χ : ActualTwoCapAttachment x d S.completion→ℝ)
  (hread : ∀j z,z∈(normalized809Family x d n S hn β (index j)).domain→
    s.one j z=χ ((normalized809Family x d n S hn β (index j)).projection z) • t.one (index j) z)

include hread in
theorem canonicalOne_weighted (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈sourceDomain (hn:=hn) (β:=β) index i) :
    canonicalOne s i z=χ ((normalized809Family x d n S hn β i).projection z) • t.one i z := by
  obtain ⟨j,A,hA⟩ := hz
  rw [canonicalOne_eqOn_fixed s j A hA]
  apply ContinuousLinearMap.ext
  intro v
  change (D.E A z).symm (s.one j (A.base z) (fderiv ℝ A.base z v))=
    χ ((normalized809Family x d n S hn β i).projection z) • t.one i z v
  rw [hread j (A.base z) (A.target (A.base.map_source hA)),
    ContinuousLinearMap.smul_apply,A.projection z hA,
    t.one_compatible i (index j) A z hA v,map_smul,
    LinearIsometryEquiv.symm_apply_apply]

variable (A : GG06Data x d n S hn)
  {D' : Family x d n S hn A.beta}
  (s' : SourceSection x d n S hn A.beta D' I index)
  (t' : SourceSection x d n S hn A.beta D' (Normalized809Index x d n S) id)
  (f χ' : ActualTwoCapAttachment x d S.completion→ℝ)
  (hread' : ∀j z,z∈(normalized809Family x d n S hn A.beta (index j)).domain→
    s'.one j z=χ' ((normalized809Family x d n S hn A.beta (index j)).projection z) • t'.one (index j) z)
  (hcover : ∀i z,z∈(normalized809Family x d n S hn A.beta i).domain→
    (normalized809Family x d n S hn A.beta i).projection z∈tsupport f→
    z∈sourceDomain (hn:=hn) (β:=A.beta) index i)

include hread' hcover in
theorem multipliedOne_weighted (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn A.beta i).domain) :
    multipliedOne A s' f i z=
      f ((normalized809Family x d n S hn A.beta i).projection z) •
        χ' ((normalized809Family x d n S hn A.beta i).projection z) • t'.one i z := by
  classical
  unfold multipliedOne
  by_cases hf : f ((normalized809Family x d n S hn A.beta i).projection z)=0
  · rw [hf]
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℝ) • (canonicalOne s' i z v)=
      (0 : ℝ) • (χ' ((normalized809Family x d n S hn A.beta i).projection z) • t'.one i z v)
    rw [zero_smul,zero_smul]
  · rw [canonicalOne_weighted s' t' χ' hread' i z
      (hcover i z hz (subset_tsupport f hf))]

#print axioms canonicalOne_weighted
#print axioms multipliedOne_weighted
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
