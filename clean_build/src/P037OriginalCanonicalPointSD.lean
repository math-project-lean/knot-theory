import P037OriginalCanonicalSelfDual

/-! Literal readout of the SOURCE-only cap pullback through an actual GG07
selected arrow. The coefficient is the stored original family transition and
the tangent slots are the same actual native derivatives used by GG42. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalCanonicalSD
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v w
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
open P037OriginalSourceSections P037BandFields P037Matching P037Hodge
open P037PairedNative P030GG42Retained
variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- Whole point family: the actual native lift and all of its incidence
proofs are constructed before a large original witness is substituted. -/
theorem canonical_point_selfDual (D7 : GG07Data x d n S hn)
    (M : NativeMetricData D7.native)
    (D : Family x d n S hn D7.charts.beta)
    {I : Type v} {index : I → Normalized809Index x d n S}
    (s : SourceSection x d n S hn D7.charts.beta D I index)
    (i : Normalized809Index x d n S) (j : I)
    (c d : D7.native.Chart)
    (hc : D7.charts.finite.index c=i)
    (hd : D7.charts.finite.index d=index j)
    (sourceMetric targetMetric : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hSourceMetric : ∀ z, M.tensor d z=sourceMetric z)
    (hTargetMetric : ∀ y, M.tensor c y=targetMetric y)
    (J : AdjointModel ≃ₗᵢ[ℝ] W) :
    ∀ (y z : E4) (hy : y∈D7.native.domain c) (hz : z∈D7.native.domain d)
      (hp : D7.native.projection c y=D7.native.projection d z),
    calibratedHodge nativeBasis (sourceMetric z) 1 (s.two j z) = s.two j z →
    calibratedHodge nativeBasis (targetMetric y) 1
      (J.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        (canonicalTwo s i y)) =
      J.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        (canonicalTwo s i y) := by
  intro y z hy hz hp hSource
  let a : D7.native.Arrow := (D7.laws.lift_complete c d y z hy hz hp).choose
  have ha : D7.native.sourceChart a=c ∧ D7.native.targetChart a=d ∧
      y∈D7.native.arrowDomain a ∧ D7.native.arrow a y=z :=
    (D7.laws.lift_complete c d y z hy hz hp).choose_spec
  have hs : D7.charts.finite.index (D7.native.sourceChart a)=i :=
    (congrArg D7.charts.finite.index ha.1).trans hc
  have ht : D7.charts.finite.index (D7.native.targetChart a)=index j :=
    (congrArg D7.charts.finite.index ha.2.1).trans hd
  have hSource' : calibratedHodge nativeBasis
      (M.tensor (D7.native.targetChart a) (D7.native.arrow a y)) 1
      (s.two j (D7.native.arrow a y)) = s.two j (D7.native.arrow a y) := by
    rw [ha.2.1,ha.2.2.2,hSourceMetric]
    exact hSource
  have h := canonical_selected_selfDual D7 D s i j a hs ht J y ha.2.2.1 M hSource'
  simpa only [ha.1,hTargetMetric] using h

#print axioms canonical_point_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalCanonicalSD
