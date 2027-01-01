import P043GlobalAddedChartEnergy
import P043CompactCutoffCovariantBounds

set_option linter.unusedSectionVars false


/-! A uniform bound for scalar covariant jets in every auxiliary added
chart. The constant is obtained once on the original compact selection.
Actual lift completeness and intrinsic scalar energy transport give the
same bound, up to a fixed dimension factor, for every added chart. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedScalarBounds
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P043NativeScalarJets P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance scalarBoundsTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance scalarBoundsHausdorff : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "g" j => (P043GlobalAddedChartData.D8 x d n S hn anchor w hS j).metric
local notation "A0" => w.Q.D7.native
variable (rho : ActualTwoCapAttachment x d S.completion→ℝ)

theorem old_field (j : J) (k : ℕ) (i : (A0).Chart) (z : E4) :
    field (D7 j).native (g j) rho k i.succ z=field A0 w.Q.D8.metric rho k i z := by
  exact congrArg
    (fun Gamma : E4 → E4 →L[ℝ] E4 →L[ℝ] E4 =>
      P043NativeTensorAlgebra.jet Gamma
        (0 : E4 → E4 →L[ℝ] ℝ →L[ℝ] ℝ)
        (P043NativeTensorAlgebra.scalarSeed
          (fun y : E4 => rho ((A0).projection i y))) k z)
    (P043GlobalAddedChartEnergy.old_lc x d n S hn anchor w hS j i)

theorem old_energy (j : J) (k : ℕ) (i : (A0).Chart) (z : E4) :
    energy (D7 j).native (g j) rho k i.succ z=energy A0 w.Q.D8.metric rho k i z := by
  have hField := old_field x d n S hn anchor w hS rho j k i z
  have hMetric :
      ((g j).tensor i.succ z : E4 →L[ℝ] E4 →L[ℝ] ℝ) =
        (w.Q.D8.metric.tensor i z : E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
    P043GlobalAddedChartData.old_metric x d n S hn anchor w hS j i z
  have hLeft := P043GlobalSelectedPairingReadback.nativeOrderedSelfPairingLiteral
    (D7 j).native (fun _ => ℝ) (0+k) (g j) i.succ z
    (field (D7 j).native (g j) rho k i.succ z)
  have hRight := P043GlobalSelectedPairingReadback.nativeOrderedSelfPairingLiteral
    A0 (fun _ => ℝ) (0+k) w.Q.D8.metric i z
    (field A0 w.Q.D8.metric rho k i z)
  have hMiddle := congrArg₂
    (fun (G : E4 →L[ℝ] E4 →L[ℝ] ℝ) (T : NativeOrdered 4 (0+k) ℝ) =>
      P043GlobalSelectedPairingReadback.orderedSelfPairingLiteral 4 (0+k) G T)
    hMetric hField
  exact hLeft.trans (hMiddle.trans hRight.symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedScalarBounds
