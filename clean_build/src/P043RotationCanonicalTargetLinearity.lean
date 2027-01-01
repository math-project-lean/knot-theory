import P043RotationCanonicalLinearity


/-! Scalar and genuine alternating-two linearity of the unchanged
canonical source transport through the same actual chosen arrows. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {D : Family x d n S hn β} {I : Type v}
  {index : I→Normalized809Index x d n S}
  (s t u : SourceSection x d n S hn β D I index)

theorem canonicalScalar_add_of (h : ∀i z,u.scalar i z=s.scalar i z+t.scalar i z)
    (i : Normalized809Index x d n S) (z : E4) :
    canonicalScalar u i z=canonicalScalar s i z+canonicalScalar t i z := by
  by_cases hz : z∈sourceDomain (hn:=hn) (β:=β) index i
  · obtain ⟨j,A,hA⟩ := hz
    rw [canonicalScalar_eqOn_fixed u j A hA,canonicalScalar_eqOn_fixed s j A hA,
      canonicalScalar_eqOn_fixed t j A hA]
    change (D.E A z).symm (u.scalar j (A.base z))=
      (D.E A z).symm (s.scalar j (A.base z))+(D.E A z).symm (t.scalar j (A.base z))
    rw [h,map_add]
  · rw [scalar_zero u i z hz,scalar_zero s i z hz,scalar_zero t i z hz,add_zero]

theorem canonicalScalar_smul_of (c : ℝ) (h : ∀i z,t.scalar i z=c•s.scalar i z)
    (i : Normalized809Index x d n S) (z : E4) :
    canonicalScalar t i z=c•canonicalScalar s i z := by
  by_cases hz : z∈sourceDomain (hn:=hn) (β:=β) index i
  · obtain ⟨j,A,hA⟩ := hz
    rw [canonicalScalar_eqOn_fixed t j A hA,canonicalScalar_eqOn_fixed s j A hA]
    change (D.E A z).symm (t.scalar j (A.base z))=c•(D.E A z).symm (s.scalar j (A.base z))
    rw [h,map_smul]
  · rw [scalar_zero t i z hz,scalar_zero s i z hz]
    rw [smul_zero]

theorem canonicalTwo_add_of (h : ∀i z,u.two i z=s.two i z+t.two i z)
    (i : Normalized809Index x d n S) (z : E4) :
    canonicalTwo u i z=canonicalTwo s i z+canonicalTwo t i z := by
  by_cases hz : z∈sourceDomain (hn:=hn) (β:=β) index i
  · obtain ⟨j,A,hA⟩ := hz
    rw [canonicalTwo_eqOn_fixed u j A hA,canonicalTwo_eqOn_fixed s j A hA,
      canonicalTwo_eqOn_fixed t j A hA]
    apply ContinuousAlternatingMap.ext
    intro v
    change (D.E A z).symm (u.two j (A.base z) (fun k=>fderiv ℝ A.base z (v k)))=
      (D.E A z).symm (s.two j (A.base z) (fun k=>fderiv ℝ A.base z (v k)))+
      (D.E A z).symm (t.two j (A.base z) (fun k=>fderiv ℝ A.base z (v k)))
    rw [h,ContinuousAlternatingMap.add_apply,map_add]
  · rw [two_zero u i z hz,two_zero s i z hz,two_zero t i z hz,add_zero]

theorem canonicalTwo_smul_of (c : ℝ) (h : ∀i z,t.two i z=c•s.two i z)
    (i : Normalized809Index x d n S) (z : E4) :
    canonicalTwo t i z=c•canonicalTwo s i z := by
  by_cases hz : z∈sourceDomain (hn:=hn) (β:=β) index i
  · obtain ⟨j,A,hA⟩ := hz
    rw [canonicalTwo_eqOn_fixed t j A hA,canonicalTwo_eqOn_fixed s j A hA]
    apply ContinuousAlternatingMap.ext
    intro v
    change (D.E A z).symm (t.two j (A.base z) (fun k=>fderiv ℝ A.base z (v k)))=
      c•(D.E A z).symm (s.two j (A.base z) (fun k=>fderiv ℝ A.base z (v k)))
    rw [h,ContinuousAlternatingMap.smul_apply,map_smul]
  · rw [two_zero t i z hz,two_zero s i z hz]
    apply ContinuousAlternatingMap.ext
    intro v
    change (0 : AdjointModel)=c • (0 : AdjointModel)
    rw [smul_zero]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
