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

/-! The original calibrated incoming cap charts preserve orientation when
read in the radial coordinate of the physical cap. -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open scoped Topology ContDiff Manifold

namespace Knot036.Back.Incoming
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original
open P043RotationNativeCoordinates

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C₀" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "L" => P037IncomingGeometry.radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le


/-- The oriented incoming chart-to-radial transition has positive determinant. -/
theorem radial_positive :
    letI := CS
    ∀ (i : (P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le).Chart)
      (z : E4), z ∈ (C i).target →
        0 < (fderiv ℝ (localToGlobal (𝓡 4) C L i) z).toLinearMap.det := by
  letI := CS
  intro i z hz
  have hSign : ∀ j (p : (C₀ j).source),
      (cal).sign j p = P037GlobalCalibration.sourceSign (𝓡 4) C₀ L j p :=
    fun _ _ => rfl
  k036_done P043CoreCapCylinderGlobalPositive.positive (𝓡 4) C₀ cal L hSign i z hz


#print axioms radial_positive
end Knot036.Back.Incoming
end
