import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11ActualOrientationCoefficientWindow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05EuclideanOverlapCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PD05 GC11
local notation "V" => Model 2
local notation "I2" => 𝓡 2
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I2 ∞ Y] [T2Space Y]
theorem pointCorrectionExists (O : SmoothOrientation (n:=2) Y) (p : Y) :
    ∃ e : V ≃L[ℝ] V,0 < e.toContinuousLinearMap.det * physicalSurfaceChartCoefficient O p p := by
  obtain ⟨U,_,pu,_,R,_,h⟩ := actualOrientationCoefficientWindow O p
  have pos := h p pu
  have rn : R.det ≠ 0 := fun hn => by rw [hn,zero_mul] at pos;exact (lt_irrefl _ pos)
  exact ⟨R.toContinuousLinearEquivOfDetNeZero rn,pos⟩
def surfacePointCorrection (O : SmoothOrientation (n:=2) Y) (p : Y) := Classical.choose (pointCorrectionExists O p)
def surfacePointChart (O : SmoothOrientation (n:=2) Y) (p : Y) := convertChartModel (surfacePointCorrection O p) (chartAt V p)
theorem surfacePointChart_source (O : SmoothOrientation (n:=2) Y) (p : Y) : p ∈ (surfacePointChart O p).source := ⟨mem_chart_source _ _,trivial⟩
theorem surfacePointCorrection_pos (O : SmoothOrientation (n:=2) Y) (p : Y) :
    0 < (surfacePointCorrection O p).toContinuousLinearMap.det * physicalSurfaceChartCoefficient O p p := Classical.choose_spec (pointCorrectionExists O p)
#print axioms surfacePointCorrection_pos
#print axioms surfacePointChart_source
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
