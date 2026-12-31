import KnotHolonomy.ProofExecution20261113.OriginalPhysicalNormalReadsAsTheComplexRimProduct
import KnotHolonomy.ProofExecution20261113.OriginalSeamRimReadsTheActualDiskNormalCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
open OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
open OriginalSameBaselinePullsBackOnItsActualSeamTubes
open OriginalCompletedDiskHasItsNativePositiveEndFlatness
open OriginalSameBaselineHasItsActualOrientedNativeEndCorrection
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open CompletionNormalMetricSeam CompletionOrientedNormalFrame CompletionNativeEndNormalMetric
open CompletionNormalQuotientTrivialization CompletionNormalQuotientLocalFactory

open CompletionNormalQuotientTransport
open OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open OriginalSecondNativeColumnIsThePositiveRimRotation

open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)
open OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open OriginalPhysicalNormalReadsAsTheComplexRimProduct
open OriginalSeamRimReadsTheActualDiskNormalCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularRimNormalHasItsNativeComplexValue

theorem the_regular_rim_normal_has_its_native_complex_value :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool),
    let t := fun h : ℝ => if hh : -globalCollarWidth d < h then
        (⟨h,hh⟩ : Completion.SeamTime d)
      else ⟨0,neg_lt_zero.mpr (globalCollarWidth_properties d).1⟩
    let p := fun z : ℝ × ℝ => (Circle.exp z.1,t z.2)
    let s := fun z => CompletionNormalMetricSeam.seamSurface d side (p z)
    let v := fun z => CompletionNormalQuotientTrivialization.localQuotientCoordinate d a (s z)
      (CompletionOrientedNormalFrame.orientedNormalFrame d a 0 (s z))
    let col := fun z => normalComplexCLM
      (CompletionNormalMetricSeam.chartSeamInverse d side a (p z) (v z))
    let γ := fun θ : ℝ => col (θ,0)
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let W := fun (θ : ℝ) (v : E2) => if side then normalDirectionsCLM K (Circle.exp θ) v else
      fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
        (ambientKnot unknotRepresentative (Circle.exp θ)) (normalDirectionsCLM unknotRepresentative (Circle.exp θ) v)
    let r := properSourceBoundaryCurve d side
    let A := fun θ => LinearMap.range (fderiv ℝ d.map (r θ : E2)).toLinearMap
    ∀ (θ : ℝ) (z : ℂ) (u : E2), r θ ∈ goodCorePatch d a →
      (∀ hp : d.map (r θ : E2) ∉ doubleImages d.map,
        Complex.orthonormalBasisOneI.repr z =
          normalCoordinates d a (Completion.surfaceCore d (r θ))
            (coreNormalTransport d (r θ) (actualPositiveNormal d (r θ) hp))) →
      (A θ).mkQ (W θ u) = (A θ).mkQ (Fr (r θ : E2) (basis2 0)) →
      γ θ * z = Complex.orthonormalBasisOneI.repr.symm u := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro a side t p s v col γ Fr g W r A θ z u hgood hf hq
  have h := the_seam_rim_reads_the_actual_disk_normal_coordinates d a side θ
  have hp : d.map (r θ : E2) ∉ doubleImages d.map := h.1
  have hy : Completion.surfaceCore d (r θ) ∈ localBaseSet d a := by
    rw [← (surfaceChart_spec d a).1]
    exact hgood
  have hvec : normalVector d a (Completion.surfaceCore d (r θ))
      (Complex.orthonormalBasisOneI.repr z) =
      coreNormalTransport d (r θ) (actualPositiveNormal d (r θ) hp) := by
    rw [hf hp]
    exact (normalCoordinates_spec d a _ hy).2.1 _
  have hval := (the_physical_normal_reads_as_the_complex_rim_product d a side θ hgood).2.2.2
    hp z hvec
  exact hval.symm.trans (h.2 hgood hp u hq)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool),
    let t := fun h : ℝ => if hh : -globalCollarWidth d < h then
        (⟨h,hh⟩ : Completion.SeamTime d)
      else ⟨0,neg_lt_zero.mpr (globalCollarWidth_properties d).1⟩
    let p := fun z : ℝ × ℝ => (Circle.exp z.1,t z.2)
    let s := fun z => CompletionNormalMetricSeam.seamSurface d side (p z)
    let v := fun z => CompletionNormalQuotientTrivialization.localQuotientCoordinate d a (s z)
      (CompletionOrientedNormalFrame.orientedNormalFrame d a 0 (s z))
    let col := fun z => normalComplexCLM
      (CompletionNormalMetricSeam.chartSeamInverse d side a (p z) (v z))
    let γ := fun θ : ℝ => col (θ,0)
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let W := fun (θ : ℝ) (v : E2) => if side then normalDirectionsCLM K (Circle.exp θ) v else
      fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
        (ambientKnot unknotRepresentative (Circle.exp θ)) (normalDirectionsCLM unknotRepresentative (Circle.exp θ) v)
    let r := properSourceBoundaryCurve d side
    let A := fun θ => LinearMap.range (fderiv ℝ d.map (r θ : E2)).toLinearMap
    ∀ (θ : ℝ) (z : ℂ) (u : E2), r θ ∈ goodCorePatch d a →
      (∀ hp : d.map (r θ : E2) ∉ doubleImages d.map,
        Complex.orthonormalBasisOneI.repr z =
          normalCoordinates d a (Completion.surfaceCore d (r θ))
            (coreNormalTransport d (r θ) (actualPositiveNormal d (r θ) hp))) →
      (A θ).mkQ (W θ u) = (A θ).mkQ (Fr (r θ : E2) (basis2 0)) →
      γ θ * z = Complex.orthonormalBasisOneI.repr.symm u := the_regular_rim_normal_has_its_native_complex_value

end KnotHolonomy.ProofExecution20261113.OriginalRegularRimNormalHasItsNativeComplexValue
