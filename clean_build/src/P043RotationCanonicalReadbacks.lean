import P043RotationCanonicalSection

/-! The original canonical extension reads back the original SOURCE
values themselves wherever the supplied source chart is reached. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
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
  (s : SourceSection x d n S hn β D I index)

theorem scalar_on_source (i : I) (z : E4)
    (hz : z∈sourceDomain (hn:=hn) (β:=β) index (index i)) :
    canonicalScalar s (index i) z=s.scalar i z := by
  obtain ⟨j,A,hA⟩ := hz
  rw [canonicalScalar_eqOn_fixed s j A hA]
  change (D.E A z).symm (s.scalar j (A.base z))=s.scalar i z
  rw [s.scalar_compatible i j A z hA,LinearIsometryEquiv.symm_apply_apply]

theorem one_on_source (i : I) (z : E4)
    (hz : z∈sourceDomain (hn:=hn) (β:=β) index (index i)) :
    canonicalOne s (index i) z=s.one i z := by
  obtain ⟨j,A,hA⟩ := hz
  rw [canonicalOne_eqOn_fixed s j A hA]
  apply ContinuousLinearMap.ext
  intro v
  change (D.E A z).symm (s.one j (A.base z) (fderiv ℝ A.base z v))=s.one i z v
  rw [s.one_compatible i j A z hA v,LinearIsometryEquiv.symm_apply_apply]

theorem two_on_source (i : I) (z : E4)
    (hz : z∈sourceDomain (hn:=hn) (β:=β) index (index i)) :
    canonicalTwo s (index i) z=s.two i z := by
  obtain ⟨j,A,hA⟩ := hz
  rw [canonicalTwo_eqOn_fixed s j A hA]
  apply ContinuousAlternatingMap.ext
  intro v
  change (D.E A z).symm (s.two j (A.base z) (fun k=> fderiv ℝ A.base z (v k)))=s.two i z v
  rw [s.two_compatible i j A z hA v,LinearIsometryEquiv.symm_apply_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
