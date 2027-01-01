import P037OriginalSourceCanonicalField
import P037OriginalSourceSelectedReadout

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
variable (D7 : GG07Data x d n S hn)
  (D : Family x d n S hn D7.charts.beta)
  {I : Type v} {index : I → Normalized809Index x d n S}
  (s : SourceSection x d n S hn D7.charts.beta D I index)
  (i : Normalized809Index x d n S) (j : I) (a : D7.native.Arrow)
  (hs : D7.charts.finite.index (D7.native.sourceChart a)=i)
  (ht : D7.charts.finite.index (D7.native.targetChart a)=index j)
  (J : AdjointModel ≃ₗᵢ[ℝ] W) (y : E4) (hy : y∈D7.native.arrowDomain a)

include hs ht hy in
/-- The canonically constructed SOURCE-only extension is the literal
inverse original coefficient pullback in both actual native tangent slots. -/
theorem canonical_selected_pullback :
    J.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
      (canonicalTwo s i y) =
      alternatingPullbackEquiv 2 (D7.native.derivative a y)
        ((selectedTransition x d n S hn D7 D a y).symm.trans J)
        (s.two j (D7.native.arrow a y)) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hc := canonicalTwo_eqOn_fixed s j
    (selectedArrow x d n S hn D7 a i (index j) hs ht) hy
  have hr := selected_pullTwo_slots D7 D s i j a hs ht y hy v
  change J (canonicalTwo s i y v) =
    J ((selectedTransition x d n S hn D7 D a y).symm
      (s.two j (D7.native.arrow a y) (fun k => D7.native.derivative a y (v k))))
  exact congrArg J ((congrArg (fun f : E4 [⋀^Fin 2]→L[ℝ] AdjointModel => f v) hc).trans hr)

include hs ht hy in
/-- Only the original SOURCE two-form is assumed self-dual. Cap
self-duality is derived using the actual native metric and orientation. -/
theorem canonical_selected_selfDual (M : NativeMetricData D7.native)
    (hSource : calibratedHodge nativeBasis
      (M.tensor (D7.native.targetChart a) (D7.native.arrow a y)) 1
      (s.two j (D7.native.arrow a y)) = s.two j (D7.native.arrow a y)) :
    calibratedHodge nativeBasis (M.tensor (D7.native.sourceChart a) y) 1
      (J.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        (canonicalTwo s i y)) =
      J.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        (canonicalTwo s i y) := by
  rw [canonical_selected_pullback D7 D s i j a hs ht J y hy]
  have hc := calibratedHodge_pullback nativeBasis
    (M.tensor (D7.native.sourceChart a) y)
    (M.tensor (D7.native.targetChart a) (D7.native.arrow a y))
    (D7.native.derivative a y)
    ((selectedTransition x d n S hn D7 D a y).symm.trans J)
    1 1 (by simp) (by simp)
    (abstractLift_calibration D7.native D7.laws a y hy)
    (abstractLift_metric D7.native M (D7.native.sourceChart a)
      (D7.native.targetChart a) a y (D7.native.arrow a y) hy rfl rfl rfl)
    (s.two j (D7.native.arrow a y))
  exact hc.trans (congrArg
    (alternatingPullbackEquiv 2 (D7.native.derivative a y)
      ((selectedTransition x d n S hn D7 D a y).symm.trans J)) hSource)

#print axioms canonical_selected_pullback
#print axioms canonical_selected_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalCanonicalSD
