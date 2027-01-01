import P043RotationCanonicalSection

/-! Linearity of the actual canonical source transport, with the same
geometric sourceDomain and chosen true arrows for each input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows P037OriginalSourceSections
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
  {index : I→ Normalized809Index x d n S}
  (s t u : SourceSection x d n S hn β D I index)

theorem canonicalOne_add_of (h : ∀i z,u.one i z=s.one i z+t.one i z)
    (i : Normalized809Index x d n S) (z : E4) :
    canonicalOne u i z=canonicalOne s i z+canonicalOne t i z := by
  by_cases hz : z∈sourceDomain (hn:=hn) (β:=β) index i
  · obtain ⟨j,A,hA⟩ := hz
    rw [canonicalOne_eqOn_fixed u j A hA,canonicalOne_eqOn_fixed s j A hA,
      canonicalOne_eqOn_fixed t j A hA]
    apply ContinuousLinearMap.ext
    intro v
    change (D.E A z).symm (u.one j (A.base z) (fderiv ℝ A.base z v))=
      (D.E A z).symm (s.one j (A.base z) (fderiv ℝ A.base z v))+
      (D.E A z).symm (t.one j (A.base z) (fderiv ℝ A.base z v))
    rw [h,ContinuousLinearMap.add_apply,map_add]
  · rw [one_zero u i z hz,one_zero s i z hz,one_zero t i z hz,add_zero]

theorem canonicalOne_smul_of (c : ℝ) (h : ∀i z,t.one i z=c•s.one i z)
    (i : Normalized809Index x d n S) (z : E4) :
    canonicalOne t i z=c•canonicalOne s i z := by
  by_cases hz : z∈sourceDomain (hn:=hn) (β:=β) index i
  · obtain ⟨j,A,hA⟩ := hz
    rw [canonicalOne_eqOn_fixed t j A hA,canonicalOne_eqOn_fixed s j A hA]
    apply ContinuousLinearMap.ext
    intro v
    change (D.E A z).symm (t.one j (A.base z) (fderiv ℝ A.base z v))=
      c•(D.E A z).symm (s.one j (A.base z) (fderiv ℝ A.base z v))
    rw [h,ContinuousLinearMap.smul_apply,map_smul]
  · rw [one_zero t i z hz,one_zero s i z hz]
    apply ContinuousLinearMap.ext
    intro v
    change (0 : AdjointModel)=c • (0 : AdjointModel)
    rw [smul_zero]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
