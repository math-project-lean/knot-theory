import P037OriginalSourceCanonicalCoherence

/-! The original canonical source construction is equivariant on every
full native chart, also outside its sourceDomain.  This uses the actual
inverse arrow and the existing P037 sourceDomain composition lemma. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {D : Family x d n S hn β} {I : Type v}
  {index : I → Normalized809Index x d n S}
  {i j : Normalized809Index x d n S}

theorem sourceDomain_arrow_iff (A : Arrow x d n S hn β i j) (z : E4)
    (hz : z∈A.base.source) :
    A.base z∈sourceDomain (hn:=hn) (β:=β) index j ↔
      z∈sourceDomain (hn:=hn) (β:=β) index i := by
  constructor
  · intro h
    have h' := sourceDomain_arrow A.inverse (A.base z) (A.base.map_source hz) h
    change A.base.symm (A.base z)∈sourceDomain (hn:=hn) (β:=β) index i at h'
    rwa [A.base.left_inv hz] at h'
  · exact sourceDomain_arrow A z hz

variable (s : SourceSection x d n S hn β D I index)

theorem scalar_zero (i : Normalized809Index x d n S) (z : E4)
    (hz : z∉sourceDomain (hn:=hn) (β:=β) index i) : canonicalScalar s i z=0 := by
  simp only [canonicalScalar,copiedScalar,dif_neg hz]

theorem one_zero (i : Normalized809Index x d n S) (z : E4)
    (hz : z∉sourceDomain (hn:=hn) (β:=β) index i) : canonicalOne s i z=0 := by
  simp only [canonicalOne,copiedOne,dif_neg hz]

theorem two_zero (i : Normalized809Index x d n S) (z : E4)
    (hz : z∉sourceDomain (hn:=hn) (β:=β) index i) : canonicalTwo s i z=0 := by
  simp only [canonicalTwo,copiedTwo,dif_neg hz]

theorem scalar_covariant (A : Arrow x d n S hn β i j) (z : E4)
    (hz : z∈A.base.source) :
    canonicalScalar s j (A.base z)=D.E A z (canonicalScalar s i z) := by
  by_cases h : z∈sourceDomain (hn:=hn) (β:=β) index i
  · exact canonicalScalar_native_transition s A z hz h
  · rw [scalar_zero s i z h,scalar_zero s j (A.base z)
      (fun h' => h ((sourceDomain_arrow_iff A z hz).mp h')),map_zero]

theorem one_covariant (A : Arrow x d n S hn β i j) (z : E4)
    (hz : z∈A.base.source) (v : E4) :
    canonicalOne s j (A.base z) (fderiv ℝ A.base z v)=D.E A z (canonicalOne s i z v) := by
  by_cases h : z∈sourceDomain (hn:=hn) (β:=β) index i
  · exact canonicalOne_native_transition s A z hz h v
  · rw [one_zero s i z h,one_zero s j (A.base z)
      (fun h' => h ((sourceDomain_arrow_iff A z hz).mp h'))]
    simp only [ContinuousLinearMap.zero_apply,map_zero]

theorem two_covariant (A : Arrow x d n S hn β i j) (z : E4)
    (hz : z∈A.base.source) (v : Fin 2→E4) :
    canonicalTwo s j (A.base z) (fun a=>fderiv ℝ A.base z (v a))=
      D.E A z (canonicalTwo s i z v) := by
  by_cases h : z∈sourceDomain (hn:=hn) (β:=β) index i
  · exact canonicalTwo_native_transition s A z hz h v
  · rw [two_zero s i z h,two_zero s j (A.base z)
      (fun h' => h ((sourceDomain_arrow_iff A z hz).mp h'))]
    change (0 : AdjointModel)=D.E A z 0
    exact (map_zero _).symm

def fullSection : SourceSection x d n S hn β D (Normalized809Index x d n S) id where
  scalar := canonicalScalar s
  one := canonicalOne s
  two := canonicalTwo s
  scalar_compatible := fun _ _ A z hz=>scalar_covariant s A z hz
  one_compatible := fun _ _ A z hz v=>one_covariant s A z hz v
  two_compatible := fun _ _ A z hz v=>two_covariant s A z hz v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
