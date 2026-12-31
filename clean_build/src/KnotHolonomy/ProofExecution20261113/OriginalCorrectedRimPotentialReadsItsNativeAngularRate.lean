import KnotHolonomy.ProofExecution20261113.OriginalRegularRimNormalHasItsNativeComplexValue
import KnotHolonomy.ProofExecution20261113.OriginalSeamNativeColumnReadsItsActualRimConnection
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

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
open OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open OriginalSeamNativeColumnReadsItsActualRimConnection
open OriginalRegularRimNormalHasItsNativeComplexValue

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedRimPotentialReadsItsNativeAngularRate

open private properSourceBoundaryCurve_contMDiff from KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

private theorem local_rate {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (V P : Set S) (r : ℝ → S) (f U : S → ℂ) (w : ℝ → ℂ) (θ : ℝ)
    (ρ : ℝ) (hV : IsOpen V) (hP : IsOpen P) (hr : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 2) ∞ r)
    (hθ : r θ ∈ V ∩ P)
    (hs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (fun p => f p * U p) (V ∩ P))
    (hn : ∀ p ∈ V ∩ P, f p * U p ≠ 0)
    (γ : ℝ → ℂ)
    (hγ : ∀ h : ℝ → ℂ, DifferentiableAt ℝ h θ → h θ ≠ 0 →
      ρ + angularRate h θ = angularRate (fun t => γ t * h t) θ)
    (he : ∀ t, r t ∈ V ∩ P → γ t * f (r t) = w t) :
    ρ + angularRate ((fun p => f p * U p) ∘ r) θ =
      angularRate (fun t => w t * U (r t)) θ := by
  let F := fun p => f p * U p
  have hsm : ContDiffAt ℝ ∞ (F ∘ r) θ :=
    ((hs.contMDiffAt ((hV.inter hP).mem_nhds hθ)).comp θ (hr θ)).contDiffAt
  have hloc : (fun t => γ t * (F ∘ r) t) =ᶠ[𝓝 θ] fun t => w t * U (r t) := by
    filter_upwards [hr.continuous.continuousAt.eventually ((hV.inter hP).mem_nhds hθ)]
      with t ht
    change γ t * (f (r t) * U (r t)) = _
    rw [← mul_assoc, he t ht]
  refine (hγ (F ∘ r) (hsm.differentiableAt (by simp)) (hn _ hθ)).trans ?_
  unfold angularRate
  rw [hloc.deriv_eq]
  exact congrArg (fun z : ℂ => (z⁻¹ * deriv (fun t => w t * U (r t)) θ).im) hloc.eq_of_nhds

theorem the_corrected_rim_potential_reads_its_native_angular_rate :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool) (V : Set (PuncturedSource d))
      (f U : PuncturedSource d → ℂ) (v : ℝ → E2),
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let W := fun (θ : ℝ) (v : E2) => if side then normalDirectionsCLM K (Circle.exp θ) v else
      fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
        (ambientKnot unknotRepresentative (Circle.exp θ)) (normalDirectionsCLM unknotRepresentative (Circle.exp θ) v)
    let r := properSourceBoundaryCurve d side
    let A := fun θ => LinearMap.range (fderiv ℝ d.map (r θ : E2)).toLinearMap
    let F := fun p => f p * U p
    IsOpen V → range (outerSourceCircle d) ∪ range (innerSourceCircle d) ⊆ V →
    (∀ p ∈ V ∩ goodCorePatch d a, ∀ hp : d.map (p : E2) ∉ doubleImages d.map,
      Complex.orthonormalBasisOneI.repr (f p) =
        normalCoordinates d a (Completion.surfaceCore d p)
          (coreNormalTransport d p (actualPositiveNormal d p hp))) →
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ F (V ∩ goodCorePatch d a) →
    (∀ p ∈ V ∩ goodCorePatch d a, F p ≠ 0) →
    (∀ θ, (A θ).mkQ (W θ (v θ)) = (A θ).mkQ (Fr (r θ : E2) (basis2 0))) →
    ∀ θ : ℝ, r θ ∈ goodCorePatch d a →
      properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) side θ +
        angularRate (F ∘ r) θ =
          angularRate (fun t => Complex.orthonormalBasisOneI.repr.symm (v t) * U (r t)) θ := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro a side V f U v Fr g W r A F ho hrim hf hs hn hq θ hgood
  have hP : IsOpen (goodCorePatch d a) :=
    (surfaceChart d a).open_target.preimage G.surfaceCore_smooth.continuous
  have hr : r θ ∈ V := by
    apply hrim
    unfold r properSourceBoundaryCurve
    split
    · exact Or.inl ⟨Circle.exp θ,rfl⟩
    · exact Or.inr ⟨Circle.exp θ,rfl⟩
  obtain ⟨_,_,_,hγ⟩ := the_actual_rim_connection_is_the_native_column_angular_rate
    d a side θ hgood
  exact local_rate V (goodCorePatch d a) r f U
    (fun t => Complex.orthonormalBasisOneI.repr.symm (v t)) θ _ ho hP
    (properSourceBoundaryCurve_contMDiff d side) ⟨hr,hgood⟩ hs hn _ hγ
    (fun t ht => the_regular_rim_normal_has_its_native_complex_value d a side t
      (f (r t)) (v t) ht.2 (hf _ ht) (hq t))

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool) (V : Set (PuncturedSource d))
      (f U : PuncturedSource d → ℂ) (v : ℝ → E2),
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let W := fun (θ : ℝ) (v : E2) => if side then normalDirectionsCLM K (Circle.exp θ) v else
      fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
        (ambientKnot unknotRepresentative (Circle.exp θ)) (normalDirectionsCLM unknotRepresentative (Circle.exp θ) v)
    let r := properSourceBoundaryCurve d side
    let A := fun θ => LinearMap.range (fderiv ℝ d.map (r θ : E2)).toLinearMap
    let F := fun p => f p * U p
    IsOpen V → range (outerSourceCircle d) ∪ range (innerSourceCircle d) ⊆ V →
    (∀ p ∈ V ∩ goodCorePatch d a, ∀ hp : d.map (p : E2) ∉ doubleImages d.map,
      Complex.orthonormalBasisOneI.repr (f p) =
        normalCoordinates d a (Completion.surfaceCore d p)
          (coreNormalTransport d p (actualPositiveNormal d p hp))) →
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ F (V ∩ goodCorePatch d a) →
    (∀ p ∈ V ∩ goodCorePatch d a, F p ≠ 0) →
    (∀ θ, (A θ).mkQ (W θ (v θ)) = (A θ).mkQ (Fr (r θ : E2) (basis2 0))) →
    ∀ θ : ℝ, r θ ∈ goodCorePatch d a →
      properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) side θ +
        angularRate (F ∘ r) θ =
          angularRate (fun t => Complex.orthonormalBasisOneI.repr.symm (v t) * U (r t)) θ := the_corrected_rim_potential_reads_its_native_angular_rate

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedRimPotentialReadsItsNativeAngularRate
