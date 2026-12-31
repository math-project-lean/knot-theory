import KnotHolonomy.ProofExecution20261113.OriginalEveryOffAxisScalarReadAlreadyAgreesWithTheSamePhysicalCovectorAlmostEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalAllOrdinaryScalarTestsUseTheSamePhysicalDualVectorOnTheCover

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

open scoped Matrix
open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalAllTheScalarPairingsOfTheOneInverseDualAreContinuousOffAxis

universe u

private theorem inverse_entries (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hg : Continuous g) (hp : ∀ z, (g z).PosDef) (i j : Fin 4) :
    Continuous (fun x => (g x)⁻¹ i j) := by
  have hi : Continuous (fun x => (g x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (g x).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hp x).det_pos.ne'
    exact (continuousAt_matrix_inv (g x) hReal).comp (hg.continuousAt)
  exact (continuous_id.matrix_elem i j).comp hi

private theorem scalar_sum (D : Set (Model 4))
    (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hg : Continuous g) (hp : ∀ z, (g z).PosDef)
    (a : Model 4 → Model 4 →L[ℝ] ℝ) (ha : ContinuousOn a D)
    (b : Fin 4 → Model 4) (f : Model 4 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (fun x => ∑ r : Fin 4, ∑ i : Fin 4,
      (g x)⁻¹ r i * a x (b i) * fderiv ℝ f x (b r)) D := by
  apply continuousOn_finsetSum
  intro r _
  apply continuousOn_finsetSum
  intro i _
  have hx : ContinuousOn (fun x => a x (b i)) D := ha.clm_apply continuousOn_const
  have hd : Continuous (fun x => fderiv ℝ f x (b r)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (((inverse_entries g hg hp r i).continuousOn).mul hx).mul hd.continuousOn

theorem all_the_scalar_pairings_of_the_one_inverse_dual_are_continuous_off_axis :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let chart := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((chart p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (chart p).symm z)) (chart p).target) →
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
    ∀ (hG : S.GeometryConditions) (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
    let F := fun q => ∑ k : Fin 4, β q (CovariantSobolev.metricFrame S.metricData.metric q k) ^ 2;
    Integrable F S.measure →
    ∀ (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let X := fun (x : E) (i : Fin 4) => a x (b i);
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let _Ω := Metric.ball c R;
      0 < R → Metric.closedBall c R ⊆ U →
        let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
        let u := fun q : P => ∑ k : Fin 4, α q (e q k) • e q k;
        let V := fun x : E => if h : x ∈ D then
          (actualOriginalCoverNativeFrameEquiv S hG s ⟨x, h⟩).symm (u (φ ⟨x, h⟩)) else 0;
        IsOpen (D : Set E) ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f →
          ContinuousOn (fun z => fderiv ℝ f z (V z)) D ∧
          ∀ x ∈ D, fderiv ℝ f x (V x) =
            ∑ r : Fin 4, ∑ i : Fin 4, (g x)⁻¹ r i * X x i * fderiv ℝ f x (b r) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro chart α hα hlocal hν hG β hβ F hF
    s R C D φ j E a b X gc g c U Ω hR hU e u V
  have hreg := OriginalEveryOffAxisScalarReadAlreadyAgreesWithTheSamePhysicalCovectorAlmostEverywhere.every_off_axis_scalar_read_already_agrees_with_the_same_physical_covector_almost_everywhere
    S α hα hlocal hν hG β hβ s R hR hU
  have ha : ContDiffOn ℝ ∞ a D := hreg.2.2.2.1
  refine ⟨hreg.2.2.1, ?_⟩
  have hg : Continuous g := by
    change Continuous (fun z i j => g z i j)
    apply continuous_pi
    intro i
    apply continuous_pi
    intro t
    let d := S4StereographicMetric.basis
    have he : (fun z => CovariantSobolev.metricGram gc z i t) = (fun z => gc.tensor z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (d i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (d t))) := by
      funext z
      exact (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i t)
        (cover_gram_is_metric_gram gc z)).symm
    change Continuous (fun z => CovariantSobolev.metricGram gc z i t)
    rw [he]
    exact (original_cover_metric_pairing_smooth gc (d i) (d t)).continuous
  have hp : ∀ z, (g z).PosDef := fun z => CFCMetricReadout.metricGram_posDef gc z
  have hdual := OriginalAllOrdinaryScalarTestsUseTheSamePhysicalDualVectorOnTheCover.all_ordinary_scalar_tests_use_the_same_physical_dual_vector_on_the_cover
    S hG s hν α
  intro f hf
  have heq : ∀ x ∈ D, fderiv ℝ f x (V x) =
      ∑ r : Fin 4, ∑ i : Fin 4, (g x)⁻¹ r i * X x i * fderiv ℝ f x (b r) := by
    intro x hx
    refine (hdual.2.2.1 f x hx).trans ?_
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    have hX : (if h : x ∈ D then α (φ ⟨x,h⟩) (j ⟨x,h⟩ (b i)) else 0) = X x i := by
      simp only [X, a, dite_eq_left hx, ContinuousLinearMap.comp_apply]
      rfl
    exact congrArg (fun t => (g x)⁻¹ r i * t * fderiv ℝ f x (b r)) hX
  exact ⟨(scalar_sum D g hg hp a ha.continuousOn b f hf).congr (fun _ hx => heq _ hx), heq⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let chart := fun p : P => extChartAt (𝓡 4) p;
    ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((chart p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (chart p).symm z)) (chart p).target) →
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) →
    0 < ν →
    ∀ (hG : S.GeometryConditions) (β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ᵐ q ∂S.measure, ∀ v, α q v = β q v) →
    let F := fun q => ∑ k : Fin 4, β q (CovariantSobolev.metricFrame S.metricData.metric q k) ^ 2;
    Integrable F S.measure →
    ∀ (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let E := Model 4;
      let a := fun x : E => if h : x ∈ D then (α (φ ⟨x,h⟩)).comp (j ⟨x,h⟩) else 0;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let X := fun (x : E) (i : Fin 4) => a x (b i);
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let _Ω := Metric.ball c R;
      0 < R → Metric.closedBall c R ⊆ U →
        let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
        let u := fun q : P => ∑ k : Fin 4, α q (e q k) • e q k;
        let V := fun x : E => if h : x ∈ D then
          (actualOriginalCoverNativeFrameEquiv S hG s ⟨x, h⟩).symm (u (φ ⟨x, h⟩)) else 0;
        IsOpen (D : Set E) ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f →
          ContinuousOn (fun z => fderiv ℝ f z (V z)) D ∧
          ∀ x ∈ D, fderiv ℝ f x (V x) =
            ∑ r : Fin 4, ∑ i : Fin 4, (g x)⁻¹ r i * X x i * fderiv ℝ f x (b r) := all_the_scalar_pairings_of_the_one_inverse_dual_are_continuous_off_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllTheScalarPairingsOfTheOneInverseDualAreContinuousOffAxis
