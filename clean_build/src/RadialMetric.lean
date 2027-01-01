import FrameTransfer
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import AlignedCharts
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 270000

open Set Function Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back.Incoming

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original
open P037IncomingAuxiliary P037IncomingGeometry P037NativeAtlas P043RotationNativeCoordinates

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C₀" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "cov" => P037OrientedGeometry.charts_cover (𝓡 4) C₀ cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS


theorem radial_metric :
    letI := CS
    ∀ (i : (P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le).Chart)
      (z : E4), z ∈ (C i).target → ∀ v w : E4,
      let φ := localToGlobal (𝓡 4) C L i
      (gq).tensor () (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w) =
        (g).tensor i z v w := by
  letI := CS
  intro i z hz v w
  let φ := localToGlobal (𝓡 4) C L i
  let Caug := P043RotationAugmentedMetric.charts (𝓡 4) C L
  have hSource : z ∈ φ.source :=
    (congrArg (fun U : Set E4 => z ∈ U) (localToGlobal_source (𝓡 4) C L i)).mpr hz
  have hOverlap : z ∈ (overlap (𝓡 4) Caug (.inl i) (.inr ())).source := by
    k036_done hSource
  have hCov := P043RotationAugmentedMetric.tensor_covariant (𝓡 4) C cov (g) L
    (.inl i) (.inr ()) z hOverlap v w
  have hField := P043RotationIncomingEnergy.new_metric x d n hn S hS anchor B
  have hEval := congrArg
    (fun G : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ =>
      G (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) hField
  k036_done hEval.symm.trans hCov

#print axioms radial_metric

end Knot036.Back.Incoming
end
