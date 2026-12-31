import KnotHolonomy.ProofExecution20261113.OriginalSameBaselinePullsBackOnItsActualSeamTubes
import KnotHolonomy.ProofExecution20261113.OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold Bundle MeasureTheory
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
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

open OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux
open OriginalSameBaselinePullsBackOnItsActualSeamTubes

namespace KnotHolonomy.ProofExecution20261113.OriginalSameSeamTubeCovectorRetainsItsPhysicalAngularCorrection

universe u


local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IS" => 𝓡 2
local notation "IA" => 𝓡 4
local notation "IE" => Completion.surfaceEndModel
local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)
local notation "seam" => CompletionNormalMetricSeam.seamSurface

private def baseCLM : Model 4 →L[ℝ] Model 2 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 0)).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 1)).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem baseCLM_apply (z : Model 4) : baseCLM z = ASDGeometry.baseCoordinates z := by
  have hi (i : Fin 4) : ⟪EuclideanSpace.basisFun (Fin 4) ℝ i,z⟫_ℝ = z i := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp
  simp only [baseCLM, ASDGeometry.baseCoordinates, add_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hi]

/-- This is the actual normal coefficient on the actual metric chart, not the
    flat coefficient of another trivialization. It extends smoothly to the axis.
    In the cutoff-one part it is precisely the correction which must be retained
    before subtracting the same singular angular form. -/
theorem the_actual_metric_chart_carries_its_own_smooth_angular_correction :
    ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {freq : ℝ}
      (S : ASDSetup.Raw.{u} d ν freq), S.GeometryConditions →
      ∀ s : Completion.Surface d,
        let C := S.metricData.normalCharts s
        ∃ α : Model 4 → Model 4 →L[ℝ] ℝ,
          ContDiff ℝ ∞ α ∧
          (∀ z v, α z v = S.metricData.normalConnections s (ASDGeometry.baseCoordinates z)
            (ASDGeometry.baseCoordinates v)) ∧
          ∀ (z : Model 4) (hz : z ∈ C.chart.source)
            (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
            let q := ASDGeometry.normalChartPoint S.completion C z hz hn
            (∀ v, S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
              S.cutoff (ASDGeometry.normalRadius z) * (ASDGeometry.angularCoefficient z v + α z v)) ∧
            (S.cutoff (ASDGeometry.normalRadius z) = 1 →
              ∀ (b₀ : ℝ) (v : Model 4),
                (b₀ + freq * α z v) -
                  freq * S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                  b₀ - freq * ASDGeometry.angularCoefficient z v) := by
  intro K d ν freq S hGeom s C
  let Q := (ContinuousLinearMap.compL ℝ (Model 4) (Model 2) ℝ).flip baseCLM
  let α := Q ∘ S.metricData.normalConnections s ∘ baseCLM
  have hα (z v : Model 4) :
      α z v = S.metricData.normalConnections s (ASDGeometry.baseCoordinates z)
        (ASDGeometry.baseCoordinates v) := by
    change S.metricData.normalConnections s (baseCLM z) (baseCLM v) = _
    rw [baseCLM_apply, baseCLM_apply]
  refine ⟨α, Q.contDiff.comp ((hGeom.metric.2.1.2.1 s).comp baseCLM.contDiff), hα, ?_⟩
  intro z hz hn q
  have hEta (v : Model 4) :
      S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
        S.cutoff (ASDGeometry.normalRadius z) * (ASDGeometry.angularCoefficient z v + α z v) := by
    rw [hα]
    exact hGeom.angular.2.2.2.2.2 s z hz hn v
  refine ⟨hEta, ?_⟩
  intro hχ b₀ v
  rw [hEta, hχ, one_mul]
  ring

/-- Independent flux witness: the same selected B and b enter the seam pullback without re-selection. The actual raw chart correction is kept separately, not identified with the seam angular coordinate. -/
theorem the_same_signed_flux_baseline_has_its_actual_seam_tube_pullback_and_metric_chart_correction :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        ∀ d : ImmersedDisk K,
          letI := (CompletionGeometryAssembly.geometryData d).ambientCharts
          letI := (CompletionGeometryAssembly.geometryData d).ambientManifold
          letI := (CompletionGeometryAssembly.geometryData d).surfaceCharts
          letI := (CompletionGeometryAssembly.geometryData d).surfaceManifold
          ∃ b : (s : Completion.Surface d) → TangentSpace (𝓡 2) s →L[ℝ] ℝ,
            ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle (𝓡 2) (Completion.Surface d) => b z.proj z.2) ∧
            (∀ e (p : Circle × Completion.EndTime)
                (v : TangentSpace Completion.surfaceEndModel (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d))),
              b (CompletionNormalMetricSeam.seamSurface d e (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)))
                (mfderiv Completion.surfaceEndModel (𝓡 2)
                  (CompletionNormalMetricSeam.seamSurface d e) (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)) v) =
                β e p.1 v.1) ∧
            (∀ s ∉ CompletionNormalMetricSeam.seamDomain d, b s = 0) ∧
            (∃ (Ω : ∀ q : Completion.Surface d,
                  TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
                (N : ProperSourceTwoForm d),
              readsActualCurvature d Ω N ∧ ProperSourceFormIntegrable d N ∧
              let A : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
                fun p => (b (Completion.surfaceCore d p)).comp
                  (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p)
              let Db := properSourceIntrinsicExteriorDerivative d A
              let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
                (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
              let flux := fun p : PuncturedSource d =>
                properSourceFormRatio d p (Db p) - x.val * properSourceFormRatio d p (N p)
              (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
              Integrable flux (properSourceAreaMeasure d) ∧
              (∫ p, flux p ∂properSourceAreaMeasure d) =
                (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
                (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
                x.val * properSourceIntrinsicIntegral d N) ∧
            (∃ (U : Bool → Set (Completion.Ambient d))
              (projTube : Bool → Completion.Ambient d → Completion.Surface d)
              (A : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p →L[ℝ] ℝ),
              (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
              ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => A z.proj z.2)
                (Bundle.TotalSpace.proj ⁻¹' (U true ∪ U false)) ∧
              (∀ e, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projTube e) (U e) ∧
                ∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv (𝓡 4) (𝓡 2) (projTube e) p)) ∧
              ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
                ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
                let k := ASDGeometry.endKnot (K := K) e
                let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
                let w := nativeTubeSourceDerivativeEquiv k p v
                (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z ∈ U e ∧
                projTube e ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z) = CompletionNormalMetricSeam.seamSurface d e (p.1.1, seamClock d t) ∧
                A ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z)
                  (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z (w, a)) =
                    (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
                      x.val * sourceAngularForm (p : Source) w) ∧
            ∀ S : ASDSetup.Raw.{u} d ν x.val, S.boundary = bd → S.GeometryConditions →
              ∀ s : Completion.Surface d,
                let C := S.metricData.normalCharts s
                ∃ α : Model 4 → Model 4 →L[ℝ] ℝ,
                  ContDiff ℝ ∞ α ∧
                  (∀ z v, α z v = S.metricData.normalConnections s (ASDGeometry.baseCoordinates z)
                    (ASDGeometry.baseCoordinates v)) ∧
                  ∀ (z : Model 4) (hz : z ∈ C.chart.source)
                    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
                    let q := ASDGeometry.normalChartPoint S.completion C z hz hn
                    (∀ v, S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                      S.cutoff (ASDGeometry.normalRadius z) * (ASDGeometry.angularCoefficient z v + α z v)) ∧
                    (S.cutoff (ASDGeometry.normalRadius z) = 1 →
                      ∀ (b₀ : ℝ) (v : Model 4),
                        (b₀ + x.val * α z v) -
                          x.val * S.angularForm q (ASDGeometry.normalChartVector S.completion C z hz hn v) =
                          b₀ - x.val * ASDGeometry.angularCoefficient z v) := by
  intro m hm x hx ν ell hν hc K
  obtain ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, hD⟩ :=
    the_same_original_collared_baseline_has_its_signed_proper_source_scalar_flux.{u}
      m hm x hx ν ell hν hc
  refine ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, ?_⟩
  intro d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨b, hb, hRim, hOff, hFlux⟩ := hD d
  obtain ⟨U, projTube, A, hU, hdis, hA, hπ⟩ :=
    (the_original_parameter_supplies_actual_seam_pullback_and_its_same_diagonal_baseline.{u} m hm x hx ν ell hν hc).1 d b hb
  refine ⟨b, hb, hRim, hOff, hFlux, ?_, ?_⟩
  · refine ⟨U, projTube, A, hU, hdis, hA, (fun e => ⟨(hπ e).1, (hπ e).2.1⟩), ?_⟩
    intro e p hp v t a k z w
    have hr := (((hβ e).2.2.1.trans_lt (innerRadius_lt_outerRadius k)).trans
      (outerRadius_lt_tubeRadius k))
    have hz : ‖z.1.2‖ < tubeRadius k := hp.trans hr
    obtain ⟨hUz, hPz, hrow⟩ := (hπ e).2.2 z hz
    refine ⟨hUz, hPz, (hrow (w,a)).trans ?_⟩
    have hβRim := hRim e (p.1.1, t) (w.1, a)
    have hCartan := the_native_collared_matrix_plus_its_own_angular_residue_reads_the_actual_longitude
      (B e).val.val x.val (β e) (r e) ((hβ e).2.2.2) p hp v
    exact hβRim.trans hCartan.symm
  · intro S _hSameB hGeom
    exact the_actual_metric_chart_carries_its_own_smooth_angular_correction S hGeom

end KnotHolonomy.ProofExecution20261113.OriginalSameSeamTubeCovectorRetainsItsPhysicalAngularCorrection
