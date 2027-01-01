import P037PairedNativeCoefficient

/-! Smooth coefficient and inverse-coefficient maps on genuine fixed native arrows. The physical factor uses the original full-family common frames and actual original lift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapMetricPieces001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open GG28Construction P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open P026FullRegularity P026FullOriginalRead
variable (D7 : GG07Data x d n S hn) (D : Family x d n S hn D7.charts.beta)

/-- Reindex the already smooth genuine full family on a selected native arrow. -/
theorem selectedCoefficient_smooth (a : D7.native.Arrow) :
    ContDiffOn ℝ ∞ (fun y =>
      (selectedTransition x d n S hn D7 D a y).toContinuousLinearEquiv.toContinuousLinearMap)
      (D7.native.arrowDomain a) :=
  D.smooth (selectedArrow x d n S hn D7 a
    (D7.charts.finite.index (D7.native.sourceChart a))
    (D7.charts.finite.index (D7.native.targetChart a)) rfl rfl)

/-- The inverse coefficient varies smoothly on the same true native arrow
domain. This uses the genuine inverse arrow and the stored family inverse law. -/
theorem selectedCoefficient_inverse_smooth (a : D7.native.Arrow) :
    ContDiffOn ℝ ∞ (fun y =>
      (selectedTransition x d n S hn D7 D a y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (D7.native.arrowDomain a) := by
  let A := selectedArrow x d n S hn D7 a
    (D7.charts.finite.index (D7.native.sourceChart a))
    (D7.charts.finite.index (D7.native.targetChart a)) rfl rfl
  have H := (selectedCoefficient_smooth x d n S hn D7 D (D7.laws.inverse a)).comp
    A.smooth (fun y hy => D7.laws.inverse_mem a y hy)
  apply H.congr
  intro y hy
  exact (congrArg (fun E : ModelMap => E.toContinuousLinearEquiv.toContinuousLinearMap)
    (selectedInverse x d n S hn D7 D a y hy)).symm

/-- The true coefficient carries the source physical common frame to the
target physical common frame wherever the original physical readout exists. -/
theorem selectedCoefficient_factor (a : D7.native.Arrow) (y : E4)
    (hy : y ∈ D7.native.arrowDomain a)
    (hr : Regular x d n S hn D7.charts.beta
      (D7.charts.finite.index (D7.native.sourceChart a)) y)
    (p : KnotHolonomy.FullContracts20261013.ASDGeometry.Complement S.completion)
    (hp : OriginalLift x d n S ((normalized809Family x d n S hn D7.charts.beta
      (D7.charts.finite.index (D7.native.sourceChart a))).projection y) p)
    (v : AdjointModel) :
    selectedTransition x d n S hn D7 D a y
      (D.frame (D7.charts.finite.index (D7.native.sourceChart a)) y v) =
    D.frame (D7.charts.finite.index (D7.native.targetChart a)) (D7.native.arrow a y) v :=
  D.factor (selectedArrow x d n S hn D7 a
    (D7.charts.finite.index (D7.native.sourceChart a))
    (D7.charts.finite.index (D7.native.targetChart a)) rfl rfl) y hy hr ⟨p,hp⟩ v

#print axioms selectedCoefficient_smooth
#print axioms selectedCoefficient_inverse_smooth
#print axioms selectedCoefficient_factor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
