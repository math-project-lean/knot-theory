import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SurfaceParameterDeterminant
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SmoothActualCoordinateOverlap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold Function
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open PD05 GC11
local notation "V" => Model 2
local notation "I2" => 𝓡 2
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I2 ∞ Y] [T2Space Y]
theorem nativeSurfaceJacobian (O : SmoothOrientation (n:=2) Y) (j k p : Y)
    (jp : p ∈ (chartAt V j).source) (kp : p ∈ (chartAt V k).source) :
    physicalSurfaceChartCoefficient O j p =
      physicalSurfaceChartCoefficient O k p * (fderiv ℝ (actualRelativeChartOverlap (chartAt V j) (chartAt V k)) (chartAt V j p)).det := by
  let e := chartAt V j
  let z := e p
  have tz : z ∈ e.target := e.map_source jp
  have df : MDifferentiableAt I2 I2 e.symm z :=
    ((contMDiffOn_chart_symm (I:=I2) (n:=∞) (x:=j)).contMDiffAt (e.open_target.mem_nhds tz)).mdifferentiableAt (by simp)
  have jj : e.symm z ∈ (extChartAt I2 j).source := by rw [e.left_inv jp,extChartAt_source];exact jp
  have kk : e.symm z ∈ (extChartAt I2 k).source := by rw [e.left_inv jp,extChartAt_source];exact kp
  have eq := (surfaceParam_clock O j e.symm z df jj).symm.trans (surfaceParam_clock O k e.symm z df kk)
  rw [show e.symm z = p from e.left_inv jp] at eq
  have idloc : (fun w => extChartAt I2 j (e.symm w)) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨e.target,e.open_target.mem_nhds tz,fun w hw => e.right_inv hw⟩
  have der := idloc.fderiv_eq (𝕜:=ℝ)
  change fderiv ℝ (extChartAt I2 j ∘ e.symm) z = _ at der
  rw [der,fderiv_id] at eq
  simpa [ContinuousLinearMap.det] using eq
#print axioms nativeSurfaceJacobian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
