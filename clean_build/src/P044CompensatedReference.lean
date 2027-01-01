import KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm
import KnotHolonomy.ContractRevision20261029.ActualTangentialNormalCover

/-!
The original physical compensated surface form.  The first summand is the
surface pullback of the curvature of S.ambientReference projected by the
literal S.normalReduction.  The second is the original normal-connection
curvature of S.metricData.  Neither summand is chosen from an axis value.
The remaining PH04 recovery theorem must identify this intrinsic form with
the continuous native reference tensor in every actual atlas chart.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Compensated
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint ASDNormalConventions
open EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261025 NativeNormalCurvatureGluing NativeNormalThomLocal
open KnotHolonomy.ContractRevision20261029 ActualProjectedCurvatureThomForm

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

/-- The actual physical projection on the original surface. -/
def physicalSurfaceProjectedCurvature : SurfaceTwoForm S.completion := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  intro p
  exact (actualProjectedCurvatureTwoForm S.completion S.bundle S.ambientReference
    hS.ambient_smooth (Completion.surfaceMap d p)
    (S.normalReduction.projection
      ⟨Completion.surfaceMap d p, S.normalReduction.contains_surface (mem_range_self p)⟩)).toContinuousMultilinearMap.compContinuousLinearMap
      (fun _ : Fin 2 => mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p)

/-- The uncompromised physical reference value, including its normal
compensation and the original factor i. -/
def referenceAxisCurvature : SurfaceCurvature S.completion := fun p =>
  Complex.I • Complex.ofRealCLM.compContinuousMultilinearMap
    (physicalSurfaceProjectedCurvature S hS p - omega • actualNormalCurvature S p)

theorem referenceAxisCurvature_apply (p : Completion.Surface d) :
    letI := S.completion.surfaceCharts
    ∀ (v : Fin 2 → TangentSpace (𝓡 2) p),
      referenceAxisCurvature S hS p v =
        Complex.I * ((physicalSurfaceProjectedCurvature S hS p v -
          omega * actualNormalCurvature S p v : ℝ) : ℂ) := by
  intro v
  rfl

include hS in
/-- The local Thom term has its literal negative normal-curvature
restriction.  This is a restriction identity, not separate vanishing of
the compensating terms. -/
theorem chartThom_surface_compensation (pos : PositiveNormalConvention S)
    (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.surfaceCharts
    ∀ (v : Fin 2 → TangentSpace (𝓡 2) p),
      2 * Real.pi * omega * (chartThom S s (Completion.surfaceMap d p)
        (fun i => mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v i))) =
        -(omega * actualNormalCurvature S p v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.surfaceCharts
  intro v
  rw [chartThom_surface_restriction S hS s p hp v]
  have hrep := actualNormalCurvature_represents S hS pos s p hp v
  have hchart := NativeNormalCurvatureTensor.chartCurvature_apply S s p v
  have heq : NativeNormalCurvatureTensor.chartCurvature S s p v =
      actualNormalCurvature S p v := hchart.trans hrep.symm
  rw [heq]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  <;> ring

open KnotHolonomy.ContractRevision20261025Resume NativeNormalThomGlobalRaw

include hS in
/-- The genuine global Thom form restricts to the same normal compensation. -/
theorem rawGlobalThom_surface_compensation (p : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.surfaceCharts
    ∀ (v : Fin 2 → TangentSpace (𝓡 2) p),
      2 * Real.pi * omega * (rawGlobalThom S (Completion.surfaceMap d p)
        (fun i => mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v i))) =
        -(omega * actualNormalCurvature S p v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.surfaceCharts
  intro v
  rw [rawGlobalThom_restriction S hS p v]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  <;> ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Compensated
