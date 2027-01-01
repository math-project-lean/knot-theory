import ClosedCapSquare
import IncomingReadPair
import BallSign036

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809
universe u
variable (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega)

open Manifold
open scoped Manifold
open KnotHolonomy.ContractRevision20261110 SourceOpenInclusionSmooth001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)

open SourceActualTwoCapGluing001 GP031050
open P040NE02 P040FourOrientation P040OriginalXGeometry NE02
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "Σx" => OriginalSigma x d S.completion
local instance : TopologicalSpace (X₀) := Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : ChartedSpace Plane (X₀) := (actualGP02 x d n S).ordinaryCharts
local instance : IsManifold I₄ ∞ (X₀) := (actualGP02 x d n S).ordinaryManifold
local instance : T2Space (X₀) := (actualGP02 x d n S).hausdorff
local instance : ChartedSpace Axis2 (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold I₂ ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance : CompactSpace (Σx) := (GP031067.actual_closed_surface_law x d n S).1

local instance : T2Space (Σx) := inferInstanceAs (T2Space ↥(GP031045Divisor.quotientPhysicalDivisor x d S.completion))
local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

local instance : ChartedSpace TE09.Plane (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold 𝓘(ℝ,TE09.Plane) ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance (s : Σx) : AddCommGroup (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (AddCommGroup (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))
local instance (s : Σx) : Module ℝ (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (Module ℝ (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))


variable (D7 : GG07Data x d n S hn)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta)
local notation "Dₙ" => (TE09.actual x d n S hn D7).2
local notation "N₄" => originalXPhysicalTopForm x d n S
local notation "bplus" => zeroBallPositiveDerivative x d n S hn D7 g D5
local notation "braw" => zeroBallRawDerivativeEquiv x d n S hn D7 g D5

theorem signed_ball (t : ℝ) (y : ↥(Dₙ).Z) (b : ActualDiagonalZeroBall x d n S hn D7 g D5 t y) :
    SignType.sign ((bplus) t y b).toLinearMap.det =
      SignType.sign ((Dₙ).verticalDerivative y).det := by
  have hj := b.property.2.1
  let p := y.val.val
  have hp : 0 < (N₄).topForm p (fun i => b.val.E (ballBasis i)) := by
    apply (originalXPhysicalTopForm_positive x d n S p _).mpr
    k036_done hj.1
  have hc : ∀ v, b.val.C (mfderiv I₄ I₄ (chartAt Plane p) p v) = b.val.E.symm v := by
    k036_done hj.2.2.1
  have hs := ball_sign (N₄) p b.val.E b.val.C ((braw) t y b) hp hc
  have he : SignType.sign b.val.B.toLinearMap.det = SignType.sign ((Dₙ).verticalDerivative y).det := by
    k036_done hj.2.2.2.2.2.2.2.2
  k036_done hs.trans he

theorem signed_pair_zeros :
    letI : Fintype ↥(Dₙ).Z := (Dₙ).finite_zeros.fintype
    actualDiagonalSignedCount x d n S hn D7 g D5 =
      ∑ y : ↥(Dₙ).Z, (SignType.sign ((Dₙ).verticalDerivative y).det : ℤ) := by
  letI : Fintype ↥(Dₙ).Z := (Dₙ).finite_zeros.fintype
  refine (actualDiagonalSignedCount_original_zeros x d n S hn D7 g D5).trans ?_
  unfold actualNormalZeroSignedCount
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (fun r : SignType => (r : ℤ))
    (signed_ball x d n hn S D7 g D5 (diagonalGraphScale x d n S hn D7 g D5).val y
      (diagonalZeroBalls x d n S hn D7 g D5 y))
#print axioms signed_ball
#print axioms signed_pair_zeros
end Knot036.Chart
end
