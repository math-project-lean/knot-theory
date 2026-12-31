import KnotHolonomy.ProofExecution20261113.OriginalTwoActualRimFunctionsComputeCoreCurvature
import KnotHolonomy.Family.DoubleTwistCanonicalPeripheral

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed

open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 1240000
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)
open OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open OriginalCorrectedRimsComputeActualCoreCurvature

open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral (correctionInteger)
open KnotHolonomy.ProofExecution20261113.OriginalTwoActualRimFunctionsComputeCoreCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoActualRimPeriodsFixTheEntireCoreCurvature

theorem the_two_actual_rim_periods_fix_the_entire_core_curvature :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let U := fun p : PuncturedSource d =>
      ∏ i : ActualDoublePoint d × Bool, sourceSheetComplexChart d i.1 i.2 p
    let L := fun p : E2 => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∀ (m : ℕ) (Q : Circle → E2 →L[ℝ] E2) (w : E2 → E2),
        let z := fun s : Circle => g.radius⁻¹ • w (g.radius • circlePoint s)
        let F₁ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm (z (Circle.exp t))
        let wOut := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
        let WOut := fun t => wOut t * U (properSourceBoundaryCurve d true t)
        let WIn := fun t => F₁ t * U (properSourceBoundaryCurve d false t)
        (∀ s : Circle, Bijective (Q s) ∧
          ∀ u : E2, Fr (circlePoint s) (Q s u) = normalDirectionsCLM K s u) →
        (∀ s : Circle,
          let u := g.radius • circlePoint s
          let p : E2 := (innerSourceCircle d s : E2)
          p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
          ∀ v : E2,
            (L p).mkQ (fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
              (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
            (L p).mkQ (Fr p (basis2 0)) ↔ v = g.radius⁻¹ • w u) →
        ContDiff ℝ ∞ WOut → (∀ t, WOut t ≠ 0) →
        ContDiff ℝ ∞ WIn → (∀ t, WIn t ≠ 0) →
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) =
          2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) →
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t) = 0 →
        ∀ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
          (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
          properSourceIntrinsicIntegral d α = 2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro Fr g U L m Q w z F₁ wOut WOut WIn hQ hi hso hno hsi hni hpo hpi Ω α hr
  obtain ⟨A,Ω₀,α₀,c,_,_,_,_,_,_,_,_,_,_,_,H⟩ :=
    the_two_actual_rim_functions_compute_core_curvature d
  have h := (H Q w hQ hi hso hno hsi hni).2.2.2 Ω α hr
  exact h.trans ((congrArg₂ (fun a b : ℝ => a - b) hpo hpi).trans (sub_zero _))

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let U := fun p : PuncturedSource d =>
      ∏ i : ActualDoublePoint d × Bool, sourceSheetComplexChart d i.1 i.2 p
    let L := fun p : E2 => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∀ (m : ℕ) (Q : Circle → E2 →L[ℝ] E2) (w : E2 → E2),
        let z := fun s : Circle => g.radius⁻¹ • w (g.radius • circlePoint s)
        let F₁ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm (z (Circle.exp t))
        let wOut := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
        let WOut := fun t => wOut t * U (properSourceBoundaryCurve d true t)
        let WIn := fun t => F₁ t * U (properSourceBoundaryCurve d false t)
        (∀ s : Circle, Bijective (Q s) ∧
          ∀ u : E2, Fr (circlePoint s) (Q s u) = normalDirectionsCLM K s u) →
        (∀ s : Circle,
          let u := g.radius • circlePoint s
          let p : E2 := (innerSourceCircle d s : E2)
          p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
          ∀ v : E2,
            (L p).mkQ (fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
              (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
            (L p).mkQ (Fr p (basis2 0)) ↔ v = g.radius⁻¹ • w u) →
        ContDiff ℝ ∞ WOut → (∀ t, WOut t ≠ 0) →
        ContDiff ℝ ∞ WIn → (∀ t, WIn t ≠ 0) →
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) =
          2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) →
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t) = 0 →
        ∀ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
          (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
          properSourceIntrinsicIntegral d α = 2 * Real.pi * (4 * (positiveDoublePointCount d : ℝ) - (correctionInteger m : ℝ)) := the_two_actual_rim_periods_fix_the_entire_core_curvature

end KnotHolonomy.ProofExecution20261113.OriginalTwoActualRimPeriodsFixTheEntireCoreCurvature
