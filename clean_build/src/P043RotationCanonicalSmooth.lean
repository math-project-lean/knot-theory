import P043RotationCanonicalSection

/-! Local smoothness of the genuine canonical one-form, using the actual
fixed-arrow formula and smooth matrix inversion. No smooth chosen lift or
extension theorem is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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

theorem inverse_coefficient_smooth (A : Arrow x d n S hn β i j) :
    ContDiffOn ℝ ∞
      (fun z=>(D.E A z).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  intro z hz
  let F := fun y=>(D.E A y).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := (D.smooth A).contDiffAt (A.base.open_source.mem_nhds hz)
  have hi : (F z).IsInvertible := ⟨(D.E A z).toContinuousLinearEquiv,rfl⟩
  have hs := hi.contDiffAt_map_inverse.comp z hf
  have he : (fun y=>(F y).inverse)=
      (fun y=>(D.E A y).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext y
    exact ContinuousLinearMap.inverse_equiv _
  change ContDiffAt ℝ ∞ (fun y=>(F y).inverse) z at hs
  rw [he] at hs
  exact hs.contDiffWithinAt

variable (s : SourceSection x d n S hn β D I index)
  (hs : ∀ j, ContDiffOn ℝ ∞ (s.one j)
    (normalized809Family x d n S hn β (index j)).domain)

include hs in
theorem pullOne_smooth (j : I) (A : Arrow x d n S hn β i (index j)) :
    ContDiffOn ℝ ∞ (pullOne s j A) A.base.source := by
  intro z hz
  have hA := A.smooth.contDiffAt (A.base.open_source.mem_nhds hz)
  have hT := ((hs j).comp A.smooth
    (fun y hy=>A.target (A.base.map_source hy))).contDiffAt
      (A.base.open_source.mem_nhds hz)
  have hE := (inverse_coefficient_smooth (D:=D) A).contDiffAt
    (A.base.open_source.mem_nhds hz)
  exact (hE.clm_comp (hT.clm_comp (hA.fderiv_right (by simp)))).contDiffWithinAt

include hs in
theorem canonicalOne_smooth (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (canonicalOne s i)
      (sourceDomain (hn:=hn) (β:=β) index i) := by
  intro z hz
  obtain ⟨j,A,hA⟩ := hz
  have h := (pullOne_smooth s hs j A).contDiffAt (A.base.open_source.mem_nhds hA)
  apply (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [A.base.open_source.mem_nhds hA] with y hy
  exact canonicalOne_eqOn_fixed s j A hy

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
