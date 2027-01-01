import P043RotationCanonicalFullGlue
import P043RotationCanonicalReadbacks

/-! Scalar multiplication commutes with the actual canonical extension
where its outer cutoff is active. The same chosen original arrow is used
in both readings; its projection and coefficient laws remove the choice. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedCanonicalGlue
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P043RotationCanonicalSection
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (A : GG06Data x d n S hn) {D : Family x d n S hn A.beta}
  {I : Type v} {index : I→Normalized809Index x d n S}
  (s t : SourceSection x d n S hn A.beta D I index)
  (f χ : ActualTwoCapAttachment x d S.completion→ℝ)
  (hcover : ∀i z,z∈(normalized809Family x d n S hn A.beta i).domain→
    f ((normalized809Family x d n S hn A.beta i).projection z)≠0→
      z∈sourceDomain (hn:=hn) (β:=A.beta) index i)

include hcover in
theorem one
    (hread : ∀j z,z∈(normalized809Family x d n S hn A.beta (index j)).domain→
      f ((normalized809Family x d n S hn A.beta (index j)).projection z)≠0→
      t.one j z=χ ((normalized809Family x d n S hn A.beta (index j)).projection z) • s.one j z)
    (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn A.beta i).domain) :
    multipliedOne A t f i z=
      χ ((normalized809Family x d n S hn A.beta i).projection z) • multipliedOne A s f i z := by
  unfold multipliedOne
  by_cases hf : f ((normalized809Family x d n S hn A.beta i).projection z)=0
  · rw [hf]
    apply ContinuousLinearMap.ext
    intro v
    change (0:ℝ) • (canonicalOne t i z v)=
      χ ((normalized809Family x d n S hn A.beta i).projection z) • ((0:ℝ) • (canonicalOne s i z v))
    simp only [zero_smul,smul_zero]
  · obtain ⟨j,G,hG⟩ := hcover i z hz hf
    rw [canonicalOne_eqOn_fixed t j G hG,canonicalOne_eqOn_fixed s j G hG]
    have hf' : f ((normalized809Family x d n S hn A.beta (index j)).projection (G.base z))≠0 := by
      rwa [G.projection z hG]
    apply ContinuousLinearMap.ext
    intro v
    change f ((normalized809Family x d n S hn A.beta i).projection z) •
        (D.E G z).symm (t.one j (G.base z) (fderiv ℝ G.base z v))=_
    rw [hread j (G.base z) (G.target (G.base.map_source hG)) hf',
      ContinuousLinearMap.smul_apply,map_smul,G.projection z hG]
    exact smul_comm _ _ _

include hcover in
theorem scalar
    (hread : ∀j z,z∈(normalized809Family x d n S hn A.beta (index j)).domain→
      f ((normalized809Family x d n S hn A.beta (index j)).projection z)≠0→
      t.scalar j z=χ ((normalized809Family x d n S hn A.beta (index j)).projection z) • s.scalar j z)
    (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn A.beta i).domain) :
    multipliedScalar A f t i z=
      χ ((normalized809Family x d n S hn A.beta i).projection z) • multipliedScalar A f s i z := by
  unfold multipliedScalar
  by_cases hf : f ((normalized809Family x d n S hn A.beta i).projection z)=0
  · rw [hf,zero_smul,zero_smul,smul_zero]
  · obtain ⟨j,G,hG⟩ := hcover i z hz hf
    rw [canonicalScalar_eqOn_fixed t j G hG,canonicalScalar_eqOn_fixed s j G hG]
    have hf' : f ((normalized809Family x d n S hn A.beta (index j)).projection (G.base z))≠0 := by
      rwa [G.projection z hG]
    change f ((normalized809Family x d n S hn A.beta i).projection z) •
        (D.E G z).symm (t.scalar j (G.base z))=
      χ ((normalized809Family x d n S hn A.beta i).projection z) •
        (f ((normalized809Family x d n S hn A.beta i).projection z) •
          (D.E G z).symm (s.scalar j (G.base z)))
    rw [hread j (G.base z) (G.target (G.base.map_source hG)) hf',map_smul,G.projection z hG]
    exact smul_comm _ _ _

include hcover in
theorem two
    (hread : ∀j z,z∈(normalized809Family x d n S hn A.beta (index j)).domain→
      f ((normalized809Family x d n S hn A.beta (index j)).projection z)≠0→
      t.two j z=χ ((normalized809Family x d n S hn A.beta (index j)).projection z) • s.two j z)
    (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn A.beta i).domain) :
    multipliedTwo A f t i z=
      χ ((normalized809Family x d n S hn A.beta i).projection z) • multipliedTwo A f s i z := by
  unfold multipliedTwo
  by_cases hf : f ((normalized809Family x d n S hn A.beta i).projection z)=0
  · rw [hf]
    apply ContinuousAlternatingMap.ext
    intro v
    change (0:ℝ) • (canonicalTwo t i z v)=
      χ ((normalized809Family x d n S hn A.beta i).projection z) • ((0:ℝ) • (canonicalTwo s i z v))
    simp only [zero_smul,smul_zero]
  · obtain ⟨j,G,hG⟩ := hcover i z hz hf
    rw [canonicalTwo_eqOn_fixed t j G hG,canonicalTwo_eqOn_fixed s j G hG]
    have hf' : f ((normalized809Family x d n S hn A.beta (index j)).projection (G.base z))≠0 := by
      rwa [G.projection z hG]
    apply ContinuousAlternatingMap.ext
    intro v
    change f ((normalized809Family x d n S hn A.beta i).projection z) •
        (D.E G z).symm (t.two j (G.base z) (fun a=>fderiv ℝ G.base z (v a)))=_
    rw [hread j (G.base z) (G.target (G.base.map_source hG)) hf',
      ContinuousAlternatingMap.smul_apply,map_smul,G.projection z hG]
    exact smul_comm _ _ _

#print axioms one
#print axioms scalar
#print axioms two
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedCanonicalGlue
