import KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularRepresentativeCarriesEveryLocalScalarPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalWeakTestGivesAllSevenPuncturedMoments
import KnotHolonomy.ProofExecution20261113.OriginalACompactProbeOnTheOffAxisCoverSufficesForAllFourTrueScalarRows

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.Dots.Development.SingularAnalysis
  KnotHolonomy.Analysis.SU2AngularConnection
  KnotHolonomy.ProofExecution20261113
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
open scoped Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCartanScalarAlreadyHasEverySmoothAxisRead

universe u

theorem the_actual_cartan_scalar_already_has_every_smooth_axis_read :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  0 < ν →
  ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
  Integrable (fun q => ∑ k : Fin 4, β q (e q k) ^ 2) μ →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
        let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
        Integrable T μ ∧ (∫ q, T q ∂μ) = 0) →
  (∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let row := fun (i : Fin 4) (z : Model 4) =>
      β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i)
    let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
    ((∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
        ∀ i, MemLp (row i) 2 (volume.restrict K₀)) ∧
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4, Integrable (fun z => row j z * fderiv ℝ ψ z (e₀ i)) ∧
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j)))) →
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball c r₁
      Metric.closedBall c r₁ ⊆ U ∧
      ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
        (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
          H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ e hGeom hFrame hν β hF htest hchart
  obtain ⟨α, he, hsmooth, hloc⟩ :=
    OriginalTheSameRegularRepresentativeCarriesEveryLocalScalarPrimitive.the_same_regular_representative_carries_every_local_scalar_primitive.{u}
      S hGeom hFrame β htest hchart
  have hmom :=
    OriginalThePhysicalWeakTestGivesAllSevenPuncturedMoments.the_physical_weak_test_gives_all_seven_punctured_moments.{u}
      S α hsmooth hloc hν hGeom β he hF htest
  exact OriginalACompactProbeOnTheOffAxisCoverSufficesForAllFourTrueScalarRows.a_compact_probe_on_the_off_axis_cover_suffices_for_all_four_true_scalar_rows.{u}
    S α hsmooth hloc hν hGeom β he hF hmom

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  0 < ν →
  ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
  Integrable (fun q => ∑ k : Fin 4, β q (e q k) ^ 2) μ →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
        let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
        Integrable T μ ∧ (∫ q, T q ∂μ) = 0) →
  (∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let row := fun (i : Fin 4) (z : Model 4) =>
      β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i)
    let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
    ((∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
        ∀ i, MemLp (row i) 2 (volume.restrict K₀)) ∧
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4, Integrable (fun z => row j z * fderiv ℝ ψ z (e₀ i)) ∧
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j)))) →
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      ∃ r₁ : ℝ, 0 < r₁ ∧
      let W := Metric.ball c r₁
      Metric.closedBall c r₁ ⊆ U ∧
      ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
        (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
          H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (EuclideanSpace.basisFun (Fin 4) ℝ i))) := the_actual_cartan_scalar_already_has_every_smooth_axis_read.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCartanScalarAlreadyHasEverySmoothAxisRead
