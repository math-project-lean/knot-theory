import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SurfacePositivePointChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualSurfaceChartJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06FormCalibratedOverlap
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
theorem typed_surface_positive_overlap (O : SmoothOrientation (n:=2) Y) (j p : Y)
    (Φ : PartialDiffeomorph I2 I2 Y V ∞) (jp : p ∈ (chartAt V j).source) (cp : p ∈ Φ.source)
    (H : V → V) (hH : ∀ y,Φ y = H (chartAt V j y))
    (pos : 0 < (fderiv ℝ H (chartAt V j p)).det * physicalSurfaceChartCoefficient O j p) :
    DifferentiableAt ℝ (actualRelativeChartOverlap Φ.toOpenPartialHomeomorph (surfacePointChart O p)) (Φ p) ∧
    0 < (fderiv ℝ (actualRelativeChartOverlap Φ.toOpenPartialHomeomorph (surfacePointChart O p)) (Φ p)).det := by
  let R := surfacePointCorrection O p
  have dv := R.differentiableAt (x:=chartAt V p p)
  have sk : ContMDiffOn I2 I2 ∞ (surfacePointChart O p) (surfacePointChart O p).source := by
    apply R.contDiff.contMDiff.comp_contMDiffOn
    exact (contMDiffOn_chart (I:=I2) (n:=∞) (x:=p)).mono inter_subset_left
  have dc := smooth_actual_coordinate_overlap Φ.toOpenPartialHomeomorph (surfacePointChart O p) p cp (surfacePointChart_source O p) Φ.contMDiffOn_invFun sk
  have du : DifferentiableAt ℝ H (chartAt V j p) := by
    by_contra bad; rw [fderiv_zero_of_not_differentiableAt bad] at pos; simp [ContinuousLinearMap.det] at pos
  refine ⟨dc,form_calibrated_overlap_positive (chartAt V j) (chartAt V p) Φ.toOpenPartialHomeomorph (surfacePointChart O p) p jp (mem_chart_source _ _) cp (surfacePointChart_source O p) H R hH (fun _ => rfl) du dv (canonical_native_chart_overlap_differentiable j p p jp (mem_chart_source _ _)) dc _ _ pos ?_ (nativeSurfaceJacobian O j p p jp (mem_chart_source _ _))⟩
  change 0 < (fderiv ℝ (⇑R.toContinuousLinearMap) (chartAt V p p)).det * _
  rw [R.toContinuousLinearMap.fderiv]
  exact surfacePointCorrection_pos O p
#print axioms typed_surface_positive_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
