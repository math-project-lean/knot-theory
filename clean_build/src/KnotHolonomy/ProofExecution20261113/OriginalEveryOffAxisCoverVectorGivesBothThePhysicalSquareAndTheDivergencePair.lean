import KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings
import KnotHolonomy.ProofExecution20261113.OriginalOneOrthonormalCoverScaleNormalizesAllAffineRowsEvenAtTheAxis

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
open private coordinate_sum affine_pairing from
  KnotHolonomy.ProofExecution20261113.OriginalOneOrthonormalCoverScaleNormalizesAllAffineRowsEvenAtTheAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOffAxisCoverVectorGivesBothThePhysicalSquareAndTheDivergencePair

universe u

private theorem read_columns (L : Model 4 ≃L[ℝ] Model 4)
    (A : Matrix (Fin 4) (Fin 4) ℝ) :
    let F := fun i : Fin 4 => L (EuclideanSpace.single i (1 : ℝ));
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * A * D = OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows.affineCoverGram A L := by
  intro F D
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc,
    D, F, OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows.affineCoverGram]

private theorem read_covector (F : Fin 4 → Model 4)
    (A : Matrix (Fin 4) (Fin 4) ℝ) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let D : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (F k).ofLp i;
    Dᵀ * A * D = 1 →
    ∀ B : Model 4 →L[ℝ] ℝ,
      let X := fun i : Fin 4 => B (b i);
      (∀ i, X i ^ 2 ≤ A i i * (∑ k : Fin 4, B (F k) ^ 2)) ∧
      ∀ H : Model 4 →L[ℝ] ℝ,
        (∑ k : Fin 4, H (F k) * B (F k)) =
          ∑ i : Fin 4, ∑ l : Fin 4, A⁻¹ i l * X l * H (b i) := by
  intro b D hGram B X
  let y : Model 4 := WithLp.toLp 2 (fun k => B (F k))
  have hy (k : Fin 4) : y k = ∑ i : Fin 4, D i k * X i := by
    have h := congrArg B (coordinate_sum (F k))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change B (F k) = ∑ i : Fin 4, (F k).ofLp i * B (EuclideanSpace.basisFun (Fin 4) ℝ i)
    simp only [EuclideanSpace.basisFun_apply]
    exact h.symm
  have hX : (fun i => ∑ k : Fin 4, D⁻¹ k i * y k) = X := by
    have hleft : D⁻¹ * D = 1 := by
      rw [Matrix.inv_eq_left_inv hGram, hGram]
    have hright : D * D⁻¹ = 1 := mul_eq_one_comm.mp hleft
    have htranspose : (D⁻¹)ᵀ * Dᵀ = 1 := by
      rw [← Matrix.transpose_mul, hright, Matrix.transpose_one]
    have hvec : y.ofLp = Dᵀ *ᵥ X := funext hy
    change (D⁻¹)ᵀ *ᵥ y.ofLp = X
    rw [hvec, Matrix.mulVec_mulVec, htranspose, Matrix.one_mulVec]
  obtain ⟨_, _, _, hbound, hpair, _⟩ :=
    OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings.a_regular_metric_frame_has_one_coordinate_covector_and_three_pairings
      F A hGram y
  constructor
  · intro i
    have hn : ‖y‖ ^ 2 = ∑ k : Fin 4, B (F k) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y
    rw [← hn, ← hX]
    exact hbound i
  · intro H
    calc
      _ = ⟪y, (WithLp.toLp 2 (fun k => H (F k)) : Model 4)⟫_ℝ := by
        have hinner (v : Model 4) : ⟪y, v⟫_ℝ = ∑ k : Fin 4, y k * v k := by
          simp only [PiLp.inner_apply, Real.inner_apply]
        rw [hinner]
        apply Finset.sum_congr rfl
        intro k _
        exact mul_comm (H (F k)) (B (F k))
      _ = _ := by
        rw [← hX]
        exact hpair H

theorem every_off_axis_cover_vector_gives_both_the_physical_square_and_the_divergence_pair :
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
      ∀ z : D,
        let q := φ z;
        let e := CovariantSobolev.metricFrame S.metricData.metric q;
        ∀ β : TangentSpace (𝓡 4) q →L[ℝ] ℝ,
          let X := fun i : Fin 4 => β (j z (b i));
          (∀ i, X i ^ 2 ≤ g z.val i i * (∑ k : Fin 4, β (e k) ^ 2)) ∧
          ∀ htest : TangentSpace (𝓡 4) q →L[ℝ] ℝ,
            (∑ k : Fin 4, htest (e k) * β (e k)) =
              ∑ i : Fin 4, ∑ l : Fin 4, (g z.val)⁻¹ i l * X l * htest (j z (b i)) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s C D φ j b gc g z q e β X
  let T := actualOriginalCoverNativeFrameEquiv S hG s z
  let o := CFCMetricReadout.originalMetricONB S.metricData.metric q
  let tn := PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q
  let E : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q :=
    (o.repr.symm.toLinearEquiv.trans tn).toContinuousLinearEquiv
  let L : Model 4 ≃L[ℝ] Model 4 := E.trans T.symm
  let F := fun k : Fin 4 => L (EuclideanSpace.single k (1 : ℝ))
  have hT (v : Model 4) : T v = j z v := rfl
  have hF (k : Fin 4) : T (F k) = tn (o k) := by
    change T (T.symm (E (EuclideanSpace.single k (1 : ℝ)))) = _
    rw [T.apply_symm_apply]
    change tn (o.repr.symm (EuclideanSpace.single k (1 : ℝ))) = _
    rw [OrthonormalBasis.repr_symm_single]
  have he (k : Fin 4) : T (F k) = e k := by
    rw [hF]
    change tn (CFCMetricReadout.originalMetricONB S.metricData.metric q k) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value S.metricData.metric q) k]
    exact tn.apply_symm_apply _
  have hunit : OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows.affineCoverGram (g z.val) L = 1 := by
    ext i l
    change OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows.affineCoverGram (CovariantSobolev.metricGram gc z.val) L i l = _
    rw [affine_pairing, original_cover_metric_linear_value, Matrix.one_apply]
    calc
      _ = S.metricData.metric.tensor q (T (F i)) (T (F l)) :=
        (actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z (F i) (F l)).symm
      _ = _ := by
        rw [hF, hF]
        have hij := orthonormal_iff_ite.mp o.orthonormal i l
        rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g] at hij
        exact hij
  let A := g z.val
  let B := β.comp T.toContinuousLinearMap
  have hGram := (read_columns L A).trans hunit
  obtain ⟨hsq, hpair⟩ := read_covector F A hGram B
  have hread (H : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (k : Fin 4) :
      (H.comp T.toContinuousLinearMap) (F k) = H (e k) :=
    congrArg H (he k)
  have haxis (H : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (i : Fin 4) :
      (H.comp T.toContinuousLinearMap) (b i) = H (j z (b i)) :=
    congrArg H (hT (b i))
  constructor
  · intro i
    change B (b i) ^ 2 ≤ A i i * (∑ k : Fin 4, β (e k) ^ 2)
    simp only [← hread β]
    exact hsq i
  · intro htest
    simp only [← hread htest, ← hread β, ← haxis htest]
    exact hpair (htest.comp T.toContinuousLinearMap)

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
      ∀ z : D,
        let q := φ z;
        let e := CovariantSobolev.metricFrame S.metricData.metric q;
        ∀ β : TangentSpace (𝓡 4) q →L[ℝ] ℝ,
          let X := fun i : Fin 4 => β (j z (b i));
          (∀ i, X i ^ 2 ≤ g z.val i i * (∑ k : Fin 4, β (e k) ^ 2)) ∧
          ∀ htest : TangentSpace (𝓡 4) q →L[ℝ] ℝ,
            (∑ k : Fin 4, htest (e k) * β (e k)) =
              ∑ i : Fin 4, ∑ l : Fin 4, (g z.val)⁻¹ i l * X l * htest (j z (b i)) := every_off_axis_cover_vector_gives_both_the_physical_square_and_the_divergence_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryOffAxisCoverVectorGivesBothThePhysicalSquareAndTheDivergencePair
