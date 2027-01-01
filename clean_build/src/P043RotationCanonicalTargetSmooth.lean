import P043RotationCanonicalGlue
import P043RotationNativeSmooth
import P043AlternatingTwoProjection
import P043RotationTensorPostSmooth
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Smoothness of the actual canonical scalar and genuine alternating
two-form. The bounded alternating projection is used only to prove
smoothness and is the identity on the actual pulled two-form. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open NativeInvariantSmoothing
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {D : Family x d n S hn β} {I : Type v}
  {index : I→Normalized809Index x d n S}
  (s : SourceSection x d n S hn β D I index)

theorem pullScalar_smooth
    (hs : ∀j,ContDiffOn ℝ ∞ (s.scalar j)
      (normalized809Family x d n S hn β (index j)).domain)
    {i : Normalized809Index x d n S} (j : I)
    (A : Arrow x d n S hn β i (index j)) :
    ContDiffOn ℝ ∞ (pullScalar s j A) A.base.source :=
  (inverse_coefficient_smooth (D:=D) A).clm_apply
    ((hs j).comp A.smooth (fun _ hy=>A.target (A.base.map_source hy)))

theorem canonicalScalar_smooth
    (hs : ∀j,ContDiffOn ℝ ∞ (s.scalar j)
      (normalized809Family x d n S hn β (index j)).domain)
    (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (canonicalScalar s i) (sourceDomain (hn:=hn) (β:=β) index i) := by
  intro z hz
  obtain ⟨j,A,hA⟩ := hz
  have hh := (pullScalar_smooth s hs j A).contDiffAt (A.base.open_source.mem_nhds hA)
  apply (hh.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [A.base.open_source.mem_nhds hA] with y hy
  exact canonicalScalar_eqOn_fixed s j A hy

theorem pullTwo_smooth
    (hs : ∀j,ContDiffOn ℝ ∞ (s.two j)
      (normalized809Family x d n S hn β (index j)).domain)
    {i : Normalized809Index x d n S} (j : I)
    (A : Arrow x d n S hn β i (index j)) :
    ContDiffOn ℝ ∞ (pullTwo s j A) A.base.source := by
  have hfield : ContDiffOn ℝ ∞
      (fun y=>(s.two j (A.base y)).toContinuousMultilinearMap) A.base.source :=
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI
      (𝕜:=ℝ) (E:=E4) (F:=AdjointModel) (ι:=Fin 2)).toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hs j).comp A.smooth (fun _ hy=>A.target (A.base.map_source hy)))
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ A.base) A.base.source := by
    intro z hz
    exact ((A.smooth.contDiffAt (A.base.open_source.mem_nhds hz)).fderiv_right
      (by simp)).contDiffWithinAt
  have hp := orderedPullback_smooth 4 2 AdjointModel A.base.source
    (fun y=>(s.two j (A.base y)).toContinuousMultilinearMap) (fderiv ℝ A.base) hfield hd
  have hpost := KnotHolonomy.P043RotationTensorPostSmooth.post_smooth
    (inverse_coefficient_smooth (D:=D) A) hp
  have halt := (P043AlternatingTwoProjection.continuousLinear (E:=E4) (V:=AdjointModel)).contDiff.comp_contDiffOn hpost
  apply halt.congr
  intro y hy
  exact (P043AlternatingTwoProjection.project_alternating (pullTwo s j A y)).symm

theorem canonicalTwo_smooth
    (hs : ∀j,ContDiffOn ℝ ∞ (s.two j)
      (normalized809Family x d n S hn β (index j)).domain)
    (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (canonicalTwo s i) (sourceDomain (hn:=hn) (β:=β) index i) := by
  intro z hz
  obtain ⟨j,A,hA⟩ := hz
  have hh := (pullTwo_smooth s hs j A).contDiffAt (A.base.open_source.mem_nhds hA)
  apply (hh.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [A.base.open_source.mem_nhds hA] with y hy
  exact canonicalTwo_eqOn_fixed s j A hy

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
