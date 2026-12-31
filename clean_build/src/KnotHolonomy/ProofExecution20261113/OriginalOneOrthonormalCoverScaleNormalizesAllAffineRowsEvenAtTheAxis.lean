import Pro002V004.OriginalActualBodyHigherAssembly

noncomputable section
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 300000
local notation "V" => Model 4

namespace KnotHolonomy.ProofExecution20261113.OriginalOneOrthonormalCoverScaleNormalizesAllAffineRowsEvenAtTheAxis

open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

private theorem coordinate_sum (v : V) :
    (∑ i : Fin 4, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

/-- Expand both columns in the original chart axes. This computation takes place
in the cover itself and uses no representative of a point in the complement. -/
private theorem affine_pairing (g : SmoothMetric (n := 4) V) (p : V)
    (L : V ≃L[ℝ] V) (i j : Fin 4) :
    affineCoverGram (CovariantSobolev.metricGram g p) L i j =
      originalCoverMetricLinear g p
        (L (EuclideanSpace.single i (1 : ℝ))) (L (EuclideanSpace.single j (1 : ℝ))) := by
  let e := fun k : Fin 4 => EuclideanSpace.single k (1 : ℝ)
  let M := originalCoverMetricLinear g p
  have hAxes (a b : Fin 4) : M (e a) (e b) = CovariantSobolev.metricGram g p a b := by
    rw [← cover_gram_is_metric_gram]
    rfl
  symm
  change M (L (e i)) (L (e j)) = _
  rw [← coordinate_sum (L (e i)), ← coordinate_sum (L (e j))]
  simp only [map_sum, sum_apply, map_smul, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ a : Fin 4, ∑ b : Fin 4,
    (L (e j)).ofLp b * ((L (e i)).ofLp a * M (e a) (e b))) = _
  simp only [hAxes]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (L (e j)).ofLp b * ((L (e i)).ofLp a * CovariantSobolev.metricGram g p a b) =
    (L (e i)).ofLp a * CovariantSobolev.metricGram g p a b * (L (e j)).ofLp b
  ring

private theorem affine_positive (g : SmoothMetric (n := 4) V) (p : V)
    (L : V ≃L[ℝ] V) :
    (affineCoverGram (CovariantSobolev.metricGram g p) L).PosDef := by
  let E := L.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
  have hG : affineCoverGram (CovariantSobolev.metricGram g p) L =
      (fun i j : Fin 4 => g.tensor p
        (E (EuclideanSpace.single i (1 : ℝ))) (E (EuclideanSpace.single j (1 : ℝ)))) := by
    funext i j
    exact affine_pairing g p L i j
  rw [hG]
  exact same_actual_tangent_basis_has_its_positive_physical_gram g p E

/-- Choose the columns at the center once. The physical inner product here
is the one obtained from the input tensor at this exact center. -/
private theorem normalized_columns (g : SmoothMetric (n := 4) V) (c : V) :
    ∃ L : V ≃L[ℝ] V, affineCoverGram (CovariantSobolev.metricGram g c) L = 1 := by
  let o := CFCMetricReadout.originalMetricONB g c
  let tn := PhysicalTangentMetric.PhysicalTangent.toNative g c
  let E : V ≃L[ℝ] TangentSpace (𝓡 4) c :=
    (o.repr.symm.toLinearEquiv.trans tn).toContinuousLinearEquiv
  let F := NormedSpace.fromTangentSpace (𝕜 := ℝ) c
  let L : V ≃L[ℝ] V := E.trans F
  have he (i : Fin 4) : E (EuclideanSpace.single i (1 : ℝ)) = tn (o i) := by
    change tn (o.repr.symm (EuclideanSpace.single i (1 : ℝ))) = _
    rw [OrthonormalBasis.repr_symm_single]
  refine ⟨L, ?_⟩
  ext i j
  rw [affine_pairing, original_cover_metric_linear_value, Matrix.one_apply]
  change g.tensor c (F.symm (F (E (EuclideanSpace.single i (1 : ℝ)))))
    (F.symm (F (E (EuclideanSpace.single j (1 : ℝ))))) = _
  rw [F.symm_apply_apply, F.symm_apply_apply, he, he]
  have hij := orthonormal_iff_ite.mp o.orthonormal i j
  rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g] at hij
  exact hij

private theorem smooth_det (G : V → Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) :
    ContDiff ℝ ∞ (fun x => (G x).det) := by
  rw [← contDiffOn_univ]
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.mul contDiffOn_const
  apply contDiffOn_prod
  intro k _
  exact (h (σ k) k).contDiffOn

private theorem smooth_inverse (G : V → Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (hp : ∀ x, (G x).PosDef) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun x => (G x)⁻¹ i j) := by
  have ha : ContDiff ℝ ∞ (fun x => (G x).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    apply smooth_det
    intro k l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simpa only [Matrix.updateRow_ne hk] using h k l
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((smooth_det G h).inv (fun x => (hp x).det_pos.ne')).mul ha

/-- The affine normalization at any center retains the full metric and its
smooth inverse on the entire model, including the normal axis. -/
theorem one_orthonormal_cover_scale_normalizes_all_affine_rows_even_at_the_axis :
  ∀ (g : SmoothMetric (n := 4) V) (c : V),
    ∃ L : V ≃L[ℝ] V,
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let z := fun x : V => c + L x
      let G := fun x : V => affineCoverGram (CovariantSobolev.metricGram g (z x)) L
      G 0 = 1 ∧
      (∀ x, (G x).PosDef) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
      (∀ x i j, G x i j = originalCoverMetricLinear g (z x) (L (e i)) (L (e j))) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => (G x)⁻¹ i j)) := by
  intro g c
  obtain ⟨L, hL⟩ := normalized_columns g c
  refine ⟨L, ?_⟩
  intro e z G
  have h0 : z 0 = c := by simp [z]
  have hz : ContDiff ℝ ∞ z :=
    contDiff_const.add L.toContinuousLinearMap.contDiff
  have hEntry (x : V) (i j : Fin 4) :
      G x i j = originalCoverMetricLinear g (z x) (L (e i)) (L (e j)) :=
    affine_pairing g (z x) L i j
  have hPos (x : V) : (G x).PosDef := affine_positive g (z x) L
  have hSmooth (i j : Fin 4) : ContDiff ℝ ∞ (fun x => G x i j) := by
    simp_rw [hEntry]
    exact (original_cover_metric_pairing_smooth g (L (e i)) (L (e j))).comp hz
  refine ⟨?_, hPos, hSmooth, hEntry, smooth_inverse G hSmooth hPos⟩
  change affineCoverGram (CovariantSobolev.metricGram g (z 0)) L = 1
  rw [h0]
  exact hL

private theorem checkedExpected :
  ∀ (g : SmoothMetric (n := 4) V) (c : V),
    ∃ L : V ≃L[ℝ] V,
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let z := fun x : V => c + L x
      let G := fun x : V => affineCoverGram (CovariantSobolev.metricGram g (z x)) L
      G 0 = 1 ∧
      (∀ x, (G x).PosDef) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
      (∀ x i j, G x i j = originalCoverMetricLinear g (z x) (L (e i)) (L (e j))) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => (G x)⁻¹ i j)) := one_orthonormal_cover_scale_normalizes_all_affine_rows_even_at_the_axis

end KnotHolonomy.ProofExecution20261113.OriginalOneOrthonormalCoverScaleNormalizesAllAffineRowsEvenAtTheAxis
