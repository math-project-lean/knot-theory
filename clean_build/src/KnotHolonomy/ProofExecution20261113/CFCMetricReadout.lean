import KnotHolonomy.FullContracts20261013.CovariantSobolev
import KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

noncomputable section
open Bundle Manifold InnerProductSpace
open scoped Manifold Topology ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "CFC_METRIC_READOUT:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open PhysicalTangent
universe u v w
private theorem cfc_normalized_orthonormal {m : ℕ} {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : Module.Basis (Fin m) ℝ E) :
    Orthonormal ℝ (fun i => ∑ j : Fin m, ((CFC.sqrt (Matrix.gram ℝ B))⁻¹ j i) • B j) := by
  classical
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.gram ℝ B
  let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt G
  let R : Matrix (Fin m) (Fin m) ℝ := S⁻¹
  have hg : G.PosDef := Matrix.posDef_gram_of_linearIndependent B.linearIndependent
  have hn : 0 ≤ G := hg.posSemidef.nonneg
  have hsym : Sᵀ = S := by
    have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have hsq : S * S = G := CFC.sqrt_mul_sqrt_self G hn
  have hu : IsUnit S := (CFC.isUnit_sqrt_iff G hn).2 hg.isUnit
  have hd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hu
  have hr : Rᵀ = R := by simp [R, Matrix.transpose_nonsing_inv, hsym]
  have hi : R * S = 1 := Matrix.nonsing_inv_mul S hd
  have hi' : S * R = 1 := Matrix.mul_nonsing_inv S hd
  have hprod : Rᵀ * G * R = 1 := by
    rw [hr, ← hsq, ← Matrix.mul_assoc, hi, Matrix.one_mul, hi']
  apply Matrix.gram_eq_one_iff_orthonormal.mp
  have hgram : Matrix.gram ℝ (fun i => ∑ j : Fin m, R j i • B j) = Rᵀ * G * R := by
    ext i j
    simp only [Matrix.gram_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, G]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  change Matrix.gram ℝ (fun i => ∑ j : Fin m, R j i • B j) = 1
  exact hgram.trans hprod

private theorem cfc_coefficient_norm_sq {m : ℕ} {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : Module.Basis (Fin m) ℝ E) (x : E) :
    (∑ i : Fin m, (∑ j : Fin m, (CFC.sqrt (Matrix.gram ℝ B)) i j * B.repr x j) ^ 2) = ‖x‖ ^ 2 := by
  classical
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.gram ℝ B
  let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt G
  let c : Fin m → ℝ := fun i => B.repr x i
  have hn : 0 ≤ G := (Matrix.posSemidef_gram ℝ B).nonneg
  have hsym : Sᵀ = S := by
    have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have hsq : S * S = G := CFC.sqrt_mul_sqrt_self G hn
  have hquad : c ⬝ᵥ (G *ᵥ c) = ‖x‖ ^ 2 := by
    have hh := Matrix.star_dotProduct_gram_mulVec B c c
    have hx : (∑ i : Fin m, c i • B i) = x := B.sum_repr x
    simpa [G, hx, real_inner_self_eq_norm_sq] using hh
  change (∑ i : Fin m, (∑ j : Fin m, S i j * c j) ^ 2) = ‖x‖ ^ 2
  calc
    _ = (S *ᵥ c) ⬝ᵥ (S *ᵥ c) := by simp [dotProduct, Matrix.mulVec, pow_two]
    _ = c ⬝ᵥ (S *ᵥ (S *ᵥ c)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    _ = c ⬝ᵥ (G *ᵥ c) := by rw [Matrix.mulVec_mulVec, hsq]
    _ = ‖x‖ ^ 2 := hquad

variable {n r p : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [hm : IsManifold (𝓡 n) ∞ M]
include hm
section Tangent
variable (g : SmoothMetric (n := n) M) (q : M)

theorem metricGram_posDef : (metricGram g q).PosDef := by
  let B : Module.Basis (Fin n) ℝ (PhysicalTangent g q) :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
      (tangentCoordinates q).symm.toLinearEquiv).map (toNative g q).symm
  have h : metricGram g q = Matrix.gram ℝ B := by
    ext i j
    simp [metricGram, tangentFrame, Matrix.gram, B]
  rw [h]
  exact Matrix.posDef_gram_of_linearIndependent B.linearIndependent

def originalMetricONB : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q) := by
  classical
  let B : Module.Basis (Fin n) ℝ (PhysicalTangent g q) :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
      (tangentCoordinates q).symm.toLinearEquiv).map (toNative g q).symm
  have hgram : Matrix.gram ℝ B = metricGram g q := by
    ext i j
    simp [metricGram, tangentFrame, Matrix.gram, B]
  have hon : Orthonormal ℝ (fun i => (toNative g q).symm (metricFrame g q i)) := by
    have h := cfc_normalized_orthonormal B
    rw [hgram] at h
    convert h using 1 <;> funext i <;> simp [metricFrame, tangentFrame, B]
  exact OrthonormalBasis.mk hon
    ((hon.linearIndependent.span_eq_top_of_card_eq_finrank'
      (KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout.physical_finrank g q).symm).ge)

theorem originalMetricONB_full_value :
    ⇑(originalMetricONB g q) = fun i => (toNative g q).symm (metricFrame g q i) := by
  simp [originalMetricONB]

end Tangent

variable (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type w} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [hcont : ContMDiffVectorBundle ∞ F V (𝓡 n)]
include hcont
variable (g : SmoothMetric (n := n) M) (q : M)
variable (b : Module.Basis (Fin r) ℝ F)

theorem fiberGram_posDef : (fiberGram F (V := V) b q).PosDef := by
  let B : Module.Basis (Fin r) ℝ (V q) :=
    b.map (fiberCoordinates F (V := V) q).symm.toLinearEquiv
  have h : fiberGram F (V := V) b q = Matrix.gram ℝ B := by
    ext i j
    simp [fiberGram, Matrix.gram, B]
  rw [h]
  exact Matrix.posDef_gram_of_linearIndependent B.linearIndependent

def originalFiberIsometry : V q →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := by
  classical
  refine {
    toFun := fun x => WithLp.toLp 2 (metricFiberCoefficient F (V := V) b q x)
    map_add' := ?_
    map_smul' := ?_
    norm_map' := ?_ }
  · intro x y
    ext i
    simp [metricFiberCoefficient, mul_add, Finset.sum_add_distrib]
  · intro c x
    ext i
    simp [metricFiberCoefficient, Finset.mul_sum, mul_left_comm]
  · intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    let B : Module.Basis (Fin r) ℝ (V q) :=
      b.map (fiberCoordinates F (V := V) q).symm.toLinearEquiv
    have h := cfc_coefficient_norm_sq B x
    have hgram : Matrix.gram ℝ B = fiberGram F (V := V) b q := by
      ext i j
      simp [fiberGram, Matrix.gram, B]
    rw [hgram] at h
    simpa [metricFiberCoefficient, B] using h

theorem originalFiberIsometry_full_value :
    ⇑(originalFiberIsometry (V := V) F q b) =
      fun x => WithLp.toLp 2 (metricFiberCoefficient F (V := V) b q x) := by
  rfl

def originalTensorReadout :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q) →ₗ[ℝ]
      EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) := by
  classical
  exact {
    toFun := fun T => WithLp.toLp 2 (fun a => metricFiberCoefficient F (V := V) b q
      (T (fun j => metricFrame g q (a.1 j))) a.2)
    map_add' := by
      intro T U
      ext a
      simp [metricFiberCoefficient, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c T
      ext a
      simp [metricFiberCoefficient, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
  }

theorem originalTensorReadout_full_value :
    ⇑(originalTensorReadout (V := V) (p := p) F g q b) =
      fun T => WithLp.toLp 2 (fun a => metricFiberCoefficient F (V := V) b q
        (T (fun j => metricFrame g q (a.1 j))) a.2) := by
  rfl

theorem originalTensorReadout_norm_sq
    (bE : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q)) :
    ‖originalTensorReadout (V := V) F g q b T‖ ^ 2 =
      ∑ a : Fin p → Fin n, ‖physicalTensor g q T (fun j => bE (a j))‖ ^ 2 := by
  classical
  let B : Module.Basis (Fin r) ℝ (V q) :=
    b.map (fiberCoordinates F (V := V) q).symm.toLinearEquiv
  letI : FiniteDimensional ℝ (V q) := B.finiteDimensional_of_finite
  let bF : OrthonormalBasis (Fin r) ℝ (V q) :=
    gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis B) B
  have hsum (x : V q) : ∑ i : Fin r, (metricFiberCoefficient F (V := V) b q x i) ^ 2 = ‖x‖ ^ 2 := by
    have hv := congrFun (originalFiberIsometry_full_value (n := n) (V := V) F q b) x
    have hn : ‖WithLp.toLp 2 (metricFiberCoefficient F (V := V) b q x)‖ = ‖x‖ := by
      rw [← hv]
      exact (originalFiberIsometry (V := V) F q b).norm_map x
    have hh := congrArg (fun z : ℝ => z ^ 2) hn
    rw [EuclideanSpace.real_norm_sq_eq] at hh
    exact hh
  have hchange :
      (∑ a : Fin p → Fin n, ‖physicalTensor g q T (fun j => originalMetricONB g q (a j))‖ ^ 2) =
      ∑ a : Fin p → Fin n, ‖physicalTensor g q T (fun j => bE (a j))‖ ^ 2 := by
    have h := KnotHolonomy.ProofExecution20261113.TensorHSBasisChange.coord_norm_basis_independent
      (originalMetricONB g q) bE bF bF (physicalTensor g q T)
    have h' := congrArg (fun z : ℝ => z ^ 2) h
    simpa only [KnotHolonomy.ProofExecution20261113.TensorHSReadout.coord_norm_sq] using h'
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  change (∑ a : Fin p → Fin n, ∑ i : Fin r, (metricFiberCoefficient F (V := V) b q
    (T (fun j => metricFrame g q (a j))) i) ^ 2) = _
  calc
    _ = ∑ a : Fin p → Fin n, ‖T (fun j => metricFrame g q (a j))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      exact hsum _
    _ = ∑ a : Fin p → Fin n, ‖physicalTensor g q T (fun j => originalMetricONB g q (a j))‖ ^ 2 := by
      simp [originalMetricONB_full_value, physicalTensor_apply]
    _ = _ := hchange

run_cmd Lean.logInfo "CFC_METRIC_READOUT:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.CFCMetricReadout
