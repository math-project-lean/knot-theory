import KnotHolonomy.ProofExecution20261113.OriginalTheInversePhysicalVectorIsTheExactScalarDivergenceVector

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
open scoped Matrix InnerProductSpace
open scoped Classical
open KnotHolonomy.ProofExecution20261113.OriginalTheInversePhysicalVectorIsTheExactScalarDivergenceVector

namespace KnotHolonomy.ProofExecution20261113.OriginalAllOrdinaryScalarTestsUseTheSamePhysicalDualVectorOnTheCover

universe u

theorem all_ordinary_scalar_tests_use_the_same_physical_dual_vector_on_the_cover :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      0 < ν →
      ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
        let E := Model 4;
        let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
        let u := fun q : P => ∑ k : Fin 4, α q (e q k) • e q k;
        let V := fun x : E => if h : x ∈ D then
          (actualOriginalCoverNativeFrameEquiv S hG s ⟨x, h⟩).symm (u (φ ⟨x, h⟩)) else 0;
        let X := fun (x : E) (i : Fin 4) =>
          if h : x ∈ D then α (φ ⟨x, h⟩) (j ⟨x, h⟩ (b i)) else 0;
        (∀ z : D, j z (V z.val) = u (φ z)) ∧
          (∀ L : E ≃ₗᵢ[ℝ] E,
            (∀ z : D, ∃ w : D, w.val = L z.val ∧ φ w = φ z) →
            ∀ x ∈ D, V (L x) = L (V x)) ∧
          (∀ f : E → ℝ, ∀ x ∈ D,
            fderiv ℝ f x (V x) = ∑ r : Fin 4, ∑ i : Fin 4,
              (g x)⁻¹ r i * X x i * fderiv ℝ f x (b r)) ∧
          ∀ (χ : P → ℝ) (F : E → ℝ),
            (∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v) →
            ∀ z : D, (∑ k : Fin 4,
              mvfderiv (𝓡 4) χ (φ z) (e (φ z) k) * α (φ z) (e (φ z) k)) =
                fderiv ℝ F z.val (V z.val) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s C D φ j b gc g hν α E e u V X
  have h := the_inverse_physical_vector_is_the_exact_scalar_divergence_vector S hG s hν α
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro f x hx
    exact h.2.2.1 ⟨x, hx⟩ (fderiv ℝ f x)
  · intro χ F hF z
    exact (h.2.2.2 z (mvfderiv (𝓡 4) χ (φ z))).symm.trans (hF z (V z.val))

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
      let C := (S.atlas.charts s).chart;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let j := ASDAdjoint.coverTangent ν C;
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
      let g := CovariantSobolev.metricGram gc;
      0 < ν →
      ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
        let E := Model 4;
        let e := fun q : P => CovariantSobolev.metricFrame S.metricData.metric q;
        let u := fun q : P => ∑ k : Fin 4, α q (e q k) • e q k;
        let V := fun x : E => if h : x ∈ D then
          (actualOriginalCoverNativeFrameEquiv S hG s ⟨x, h⟩).symm (u (φ ⟨x, h⟩)) else 0;
        let X := fun (x : E) (i : Fin 4) =>
          if h : x ∈ D then α (φ ⟨x, h⟩) (j ⟨x, h⟩ (b i)) else 0;
        (∀ z : D, j z (V z.val) = u (φ z)) ∧
          (∀ L : E ≃ₗᵢ[ℝ] E,
            (∀ z : D, ∃ w : D, w.val = L z.val ∧ φ w = φ z) →
            ∀ x ∈ D, V (L x) = L (V x)) ∧
          (∀ f : E → ℝ, ∀ x ∈ D,
            fderiv ℝ f x (V x) = ∑ r : Fin 4, ∑ i : Fin 4,
              (g x)⁻¹ r i * X x i * fderiv ℝ f x (b r)) ∧
          ∀ (χ : P → ℝ) (F : E → ℝ),
            (∀ z : D, ∀ v : E, mvfderiv (𝓡 4) χ (φ z) (j z v) = fderiv ℝ F z.val v) →
            ∀ z : D, (∑ k : Fin 4,
              mvfderiv (𝓡 4) χ (φ z) (e (φ z) k) * α (φ z) (e (φ z) k)) =
                fderiv ℝ F z.val (V z.val) := all_ordinary_scalar_tests_use_the_same_physical_dual_vector_on_the_cover.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllOrdinaryScalarTestsUseTheSamePhysicalDualVectorOnTheCover
