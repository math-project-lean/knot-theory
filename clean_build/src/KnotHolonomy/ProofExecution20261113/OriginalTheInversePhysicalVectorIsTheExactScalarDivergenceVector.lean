import KnotHolonomy.ProofExecution20261113.OriginalEveryOffAxisCoverVectorGivesBothThePhysicalSquareAndTheDivergencePair
import KnotHolonomy.ProofExecution20261113.OriginalTheInverseLiftOfAnyActualPhysicalVectorIsEquivariantOnTheSameDeckOrbit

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
open KnotHolonomy.ProofExecution20261113.OriginalEveryOffAxisCoverVectorGivesBothThePhysicalSquareAndTheDivergencePair
open KnotHolonomy.ProofExecution20261113.OriginalTheInverseLiftOfAnyActualPhysicalVectorIsEquivariantOnTheSameDeckOrbit

namespace KnotHolonomy.ProofExecution20261113.OriginalTheInversePhysicalVectorIsTheExactScalarDivergenceVector

universe u

theorem the_inverse_physical_vector_is_the_exact_scalar_divergence_vector :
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
          (∀ z : D, ∀ d : E →L[ℝ] ℝ,
            d (V z.val) = ∑ r : Fin 4, ∑ i : Fin 4,
              (g z.val)⁻¹ r i * X z.val i * d (b r)) ∧
          ∀ z : D, ∀ htest : TangentSpace (𝓡 4) (φ z) →L[ℝ] ℝ,
            htest (j z (V z.val)) =
              ∑ k : Fin 4, htest (e (φ z) k) * α (φ z) (e (φ z) k) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s C D φ j b gc g hν α E e u V X
  have hlift := the_inverse_lift_of_any_actual_physical_vector_is_equivariant_on_the_same_deck_orbit
    S hν s hG u
  have hread : ∀ z : D, j z (V z.val) = u (φ z) := hlift.1
  have hdual (z : D) (t : TangentSpace (𝓡 4) (φ z) →L[ℝ] ℝ) :
      t (j z (V z.val)) = ∑ k : Fin 4, t (e (φ z) k) * α (φ z) (e (φ z) k) := by
    rw [hread]
    dsimp only [u]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨hread, hlift.2, ?_, hdual⟩
  intro z d
  let T : E ≃L[ℝ] TangentSpace (𝓡 4) (φ z) := actualOriginalCoverNativeFrameEquiv S hG s z
  let t := d.comp T.symm.toContinuousLinearMap
  have ht (v : E) : t (j z v) = d v := by
    change d (T.symm (T v)) = d v
    rw [T.symm_apply_apply]
  have hX (i : Fin 4) : X z.val i = α (φ z) (j z (b i)) := by
    dsimp only [X]
    rw [dite_eq_left z.property]
  have hpair := (every_off_axis_cover_vector_gives_both_the_physical_square_and_the_divergence_pair
    S hG s z (α (φ z))).2 t
  refine (ht (V z.val)).symm.trans ((hdual z t).trans (hpair.trans ?_))
  refine Finset.sum_congr rfl ?_
  intro r _
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hX, ht]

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
          (∀ z : D, ∀ d : E →L[ℝ] ℝ,
            d (V z.val) = ∑ r : Fin 4, ∑ i : Fin 4,
              (g z.val)⁻¹ r i * X z.val i * d (b r)) ∧
          ∀ z : D, ∀ htest : TangentSpace (𝓡 4) (φ z) →L[ℝ] ℝ,
            htest (j z (V z.val)) =
              ∑ k : Fin 4, htest (e (φ z) k) * α (φ z) (e (φ z) k) := the_inverse_physical_vector_is_the_exact_scalar_divergence_vector.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheInversePhysicalVectorIsTheExactScalarDivergenceVector
