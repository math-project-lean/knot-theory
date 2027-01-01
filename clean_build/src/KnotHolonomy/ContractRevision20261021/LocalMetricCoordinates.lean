import KnotHolonomy.ContractRevision20261020.NativeAllTensorIntrinsicNorm
import KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates

/-!
E21 fixed-chart metric coefficients on the original tangent and coefficient
fibers.  The tangent basis is normalized by the inverse square root of its
actual metric Gram matrix.  The coefficient-fiber coordinates are normalized
by the square root of their actual fiber-inner-product Gram matrix.

The scalar tensor norm is proved to equal the original intrinsic norm in every
rank.  Consequently two joint Borel selections give the same pointwise norm.
There is deliberately no claim that their coordinate vectors equal the old
possibly nonmeasurable preferred-coordinate vectors, or that a Fredholm/index
theorem follows from these algebraic identities alone.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates

section FiberAlgebra
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ W)

def fiberInnerBilinear : LinearMap.BilinForm ℝ W :=
  LinearMap.mk₂ ℝ (fun v w : W => inner ℝ v w)
    (by intro x y z; exact inner_add_left _ _ _)
    (by intro c x y; exact real_inner_smul_left _ _ _)
    (by intro x y z; exact inner_add_right _ _ _)
    (by intro c x y; exact inner_smul_right _ _ _)

def basisFiberGram : Matrix (Fin r) (Fin r) ℝ :=
  (fiberInnerBilinear (W := W)).toMatrix b

theorem basisFiberGram_posDef : (basisFiberGram b).PosDef := by
  have hs : (fiberInnerBilinear (W := W)).IsSymm := by
    apply LinearMap.BilinForm.isSymm_def.mpr
    intro v w
    exact (real_inner_comm v w).symm
  have hp : (fiberInnerBilinear (W := W)).toQuadraticMap.PosDef := by
    intro v hv
    exact real_inner_self_pos.mpr hv
  exact ((fiberInnerBilinear (W := W)).posDef_toQuadraticMap_iff_matrix b hs).mp hp

/-- Coordinates of an actual vector in an actual basis, normalized by its
actual Gram matrix. This is not an independent abstract vector. -/
def normalizedFiberCoefficient (v : W) : Fin r → ℝ :=
  CFC.sqrt (basisFiberGram b) *ᵥ (fun i => b.repr v i)

def normalizedFiberCoefficientLinear : W →ₗ[ℝ] (Fin r → ℝ) where
  toFun := normalizedFiberCoefficient b
  map_add' := by
    intro v w
    ext i
    simp [normalizedFiberCoefficient, Matrix.mulVec, dotProduct, mul_add,
      Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    ext i
    simp only [normalizedFiberCoefficient, Matrix.mulVec, dotProduct, map_smul,
      Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem normalizedFiberCoefficient_inner (v w : W) :
    (∑ i : Fin r, normalizedFiberCoefficient b v i *
      normalizedFiberCoefficient b w i) = inner ℝ v w := by
  change (CFC.sqrt (basisFiberGram b) *ᵥ (fun i => b.repr v i)) ⬝ᵥ
    (CFC.sqrt (basisFiberGram b) *ᵥ (fun i => b.repr w i)) = _
  rw [actualSqrtGram_dotProduct _ (basisFiberGram_posDef b).posSemidef]
  exact ((fiberInnerBilinear (W := W)).apply_eq_dotProduct_toMatrix_mulVec b v w).symm

theorem normalizedFiberCoefficient_norm_sq (v : W) :
    (∑ i : Fin r, (normalizedFiberCoefficient b v i)^2) = ‖v‖^2 := by
  simpa only [pow_two, real_inner_self_eq_norm_sq] using
    normalizedFiberCoefficient_inner b v v
end FiberAlgebra

section TangentAlgebra
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : SmoothMetric (n := n) M) (q : M)
  (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))

def basisTangentGram : Matrix (Fin n) (Fin n) ℝ :=
  (actualMetricBilinear g q).toMatrix b

theorem basisTangentGram_posDef : (basisTangentGram g q b).PosDef := by
  have hp : (actualMetricBilinear g q).toQuadraticMap.PosDef := by
    intro v hv
    exact g.positive q v hv
  exact ((actualMetricBilinear g q).posDef_toQuadraticMap_iff_matrix b
    (actualMetricBilinear_symmetric g q)).mp hp

theorem basisTangentGram_sqrt_isUnit :
    IsUnit (CFC.sqrt (basisTangentGram g q b)) :=
  (CFC.isUnit_sqrt_iff _ (basisTangentGram_posDef g q b).posSemidef.nonneg).mpr
    (basisTangentGram_posDef g q b).isUnit

theorem basisTangentGram_inverseSqrt_congruence :
    ((CFC.sqrt (basisTangentGram g q b))⁻¹)ᵀ * basisTangentGram g q b *
      (CFC.sqrt (basisTangentGram g q b))⁻¹ = 1 := by
  let A := CFC.sqrt (basisTangentGram g q b)
  have hs : Aᵀ = A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.isSymm
  have hu : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (basisTangentGram_sqrt_isUnit g q b)
  have hsq : A * A = basisTangentGram g q b :=
    CFC.sqrt_mul_sqrt_self _ (basisTangentGram_posDef g q b).posSemidef.nonneg
  change (A⁻¹)ᵀ * basisTangentGram g q b * A⁻¹ = 1
  calc
    _ = A⁻¹ * (A * A) * A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs, hsq]
    _ = (A⁻¹ * A) * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul A hu, Matrix.mul_nonsing_inv A hu, Matrix.one_mul]

def normalizedTangentFrame (i : Fin n) : TangentSpace (𝓡 n) q :=
  ∑ j : Fin n, (CFC.sqrt (basisTangentGram g q b))⁻¹ j i • b j

def normalizedTangentBasis : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
  b.map (Matrix.toLinearEquiv b (CFC.sqrt (basisTangentGram g q b))⁻¹
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_nonsing_inv_iff.mpr (basisTangentGram_sqrt_isUnit g q b))))

theorem normalizedTangentBasis_apply (i : Fin n) :
    normalizedTangentBasis g q b i = normalizedTangentFrame g q b i := by
  unfold normalizedTangentBasis
  rw [Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]
  rfl

theorem normalizedTangentBasis_changeMatrix :
    b.toMatrix (normalizedTangentBasis g q b) =
      (CFC.sqrt (basisTangentGram g q b))⁻¹ := by
  ext i j
  change b.repr (normalizedTangentBasis g q b j) i = _
  rw [normalizedTangentBasis_apply]
  simp only [normalizedTangentFrame, map_sum, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

theorem normalizedTangentBasis_gram :
    (actualMetricBilinear g q).toMatrix (normalizedTangentBasis g q b) = 1 := by
  have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix
    b (normalizedTangentBasis g q b) (actualMetricBilinear g q)
  rw [normalizedTangentBasis_changeMatrix] at h
  exact h.symm.trans (basisTangentGram_inverseSqrt_congruence g q b)

theorem normalizedTangentFrame_orthonormal (i j : Fin n) :
    g.tensor q (normalizedTangentFrame g q b i) (normalizedTangentFrame g q b j) =
      if i = j then 1 else 0 := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j)
    (normalizedTangentBasis_gram g q b)
  simp only [LinearMap.BilinForm.toMatrix_apply, normalizedTangentBasis_apply,
    Matrix.one_apply] at h
  exact h
end TangentAlgebra

section TensorNorm
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

/-- The finite coefficient array keeps every ordered tangent slot and the
original fiber inner product; there is no exterior-form renormalization. -/
def normalizedTensorCoefficient (q : M)
    (bt : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (bf : Module.Basis (Fin r) ℝ (V q)) {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q)) :
    EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  WithLp.toLp 2 (fun index => normalizedFiberCoefficient bf
    (T (fun j => normalizedTangentFrame g q bt (index.1 j))) index.2)

theorem normalizedTensorCoefficient_norm_sq (q : M)
    (bt : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (bf : Module.Basis (Fin r) ℝ (V q)) {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q)) :
    ‖normalizedTensorCoefficient g q bt bf T‖^2 =
      ∑ index : Fin p → Fin n, ‖T (fun j => normalizedTangentFrame g q bt (index j))‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [normalizedTensorCoefficient, PiLp.toLp_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro index _
  exact normalizedFiberCoefficient_norm_sq bf _

theorem normalizedTensorCoefficient_expansion (q : M)
    (bt : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (bf : Module.Basis (Fin r) ℝ (V q)) {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q))
    (index : Fin p → Fin n) (out : Fin r) :
    normalizedTensorCoefficient g q bt bf T (index,out) =
      ∑ input : Fin p → Fin n,
        (∏ j : Fin p, (CFC.sqrt (basisTangentGram g q bt))⁻¹ (input j) (index j)) *
          normalizedFiberCoefficient bf (T (fun j => bt (input j))) out := by
  have hexp : T (fun j => normalizedTangentFrame g q bt (index j)) =
      ∑ input : Fin p → Fin n,
        (∏ j : Fin p, (CFC.sqrt (basisTangentGram g q bt))⁻¹ (input j) (index j)) •
          T (fun j => bt (input j)) := by
    change T.toMultilinearMap (fun j => ∑ k : Fin n,
      (CFC.sqrt (basisTangentGram g q bt))⁻¹ k (index j) • bt k) = _
    rw [MultilinearMap.map_sum]
    simp only [MultilinearMap.map_smul_univ, ContinuousMultilinearMap.coe_coe]
  change normalizedFiberCoefficientLinear bf
    (T (fun j => normalizedTangentFrame g q bt (index j))) out = _
  rw [hexp, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

private theorem deltaProduct {p : ℕ} (i k : Fin p → Fin n) :
    (∏ j : Fin p, (if i j = k j then (1 : ℝ) else 0)) =
      if i = k then 1 else 0 := by
  classical
  by_cases h : i = k
  · subst k
    simp
  · rw [if_neg h]
    have hj : ∃ j, i j ≠ k j := by
      by_contra hn
      apply h
      funext j
      by_contra hj
      exact hn ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hj
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- Exact equality to the scalar intrinsic norm from the old definitions.
Only the scalar norm is compared: the coordinate vectors need not agree. -/
theorem normalizedTensorCoefficient_norm_eq_original {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (q : M)
    (bt : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (bf : Module.Basis (Fin r) ℝ (V q)) :
    ‖normalizedTensorCoefficient g q bt bf (T q)‖ =
      ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normalizedTensorCoefficient_norm_sq,
    actualWeightedTensor_norm_sq_in_basis F g basis T q (normalizedTangentBasis g q bt),
    normalizedTangentBasis_gram]
  simp [inv_one, Matrix.one_apply, deltaProduct,
    real_inner_self_eq_norm_sq, normalizedTangentBasis_apply]

end TensorNorm

section FixedChart
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

def fixedTangentBasis (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) :
    Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a).continuousLinearEquivAt ℝ x
      (nativeTensorChartBase_tangent F a x hx)).symm.toLinearEquiv

def fixedFiberBasis (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) :
    Module.Basis (Fin r) ℝ (V x) :=
  basis.map ((trivializationAt F V a).continuousLinearEquivAt ℝ x hx.2).symm.toLinearEquiv

theorem fixedTangentBasis_apply (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) (i : Fin n) :
    fixedTangentBasis F a x hx i =
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ x
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  unfold fixedTangentBasis
  rw [Module.Basis.map_apply]
  change ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a).continuousLinearEquivAt
    ℝ x _).symm (EuclideanSpace.basisFun (Fin n) ℝ i) = _
  rw [Trivialization.symm_continuousLinearEquivAt_eq]

theorem fixedFiberBasis_repr (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) (v : V x) :
    (fixedFiberBasis F basis a x hx).repr v =
      basis.repr ((trivializationAt F V a).continuousLinearEquivAt ℝ x hx.2 v) := rfl

theorem fixedTangentBasis_gram (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) :
    basisTangentGram g x (fixedTangentBasis F a x hx) =
      chartMetric g a (extChartAt (𝓡 n) a x) := by
  have hz := (extChartAt (𝓡 n) a).map_source hx.1
  have hframe (i : Fin n) :=
    KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus.chartFrame_eq_native_symmL
      a (extChartAt (𝓡 n) a x) hz i
  ext i j
  simp only [basisTangentGram, LinearMap.BilinForm.toMatrix_apply, fixedTangentBasis_apply]
  unfold chartMetric
  simp only [hframe]
  rw [(extChartAt (𝓡 n) a).left_inv hx.1]
  rfl

theorem fixedTensorCoefficient_eq_actual {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a)
    (index : Fin p → Fin n) (out : Fin r) :
    (fixedFiberBasis F basis a x hx).repr
      (T x (fun j => fixedTangentBasis F a x hx (index j))) out =
        CovariantWeakSobolev.tensorCoefficient F basis T a index out
          (extChartAt (𝓡 n) a x) := by
  have h := nativeFixedChartModelTensor_scalarCoefficient F basis a T
    (extChartAt (𝓡 n) a x) (nativeTensorChartBase_chart_mem F a x hx) index out
  rw [(extChartAt (𝓡 n) a).left_inv hx.1] at h
  rw [fixedFiberBasis_repr]
  simp only [fixedTangentBasis_apply]
  change basis.repr ((trivializationAt F V a).continuousLinearMapAt ℝ x
    (T x (fun j => (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ x
      (EuclideanSpace.basisFun (Fin n) ℝ (index j))))) out = _ at h
  rw [(trivializationAt F V a).continuousLinearMapAt_apply_of_mem ℝ hx.2] at h
  simpa only [Trivialization.continuousLinearEquivAt_apply] using h

/-- Actual pointwise metric coordinates in one fixed genuine tangent/fiber
chart. Both bases come from that chart at the same physical point. -/
def fixedMetricTensorCoefficient {p : ℕ} (T : Tensor (n := n) (V := V) p)
    (a x : M) (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) :
    EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  normalizedTensorCoefficient g x (fixedTangentBasis F a x hx)
    (fixedFiberBasis F basis a x hx) (T x)

theorem fixedMetricTensorCoefficient_norm_eq_original {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (a x : M)
    (hx : x ∈ nativeTensorChartBase (n := n) F (V := V) a) :
    ‖fixedMetricTensorCoefficient F g basis T a x hx‖ =
      ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T x‖ :=
  normalizedTensorCoefficient_norm_eq_original F g basis T x _ _

/-- The same coefficient array using a supplied joint countable Borel cover.
The cover is internally constructible by countableJointCover_exists. -/
def selectedMetricTensorCoefficient {p : ℕ}
    (C : CountableJointCover (n := n) F (V := V))
    (T : Tensor (n := n) (V := V) p) (x : M) :
    EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  fixedMetricTensorCoefficient F g basis T (selectedAnchor F C x) x
    (selectedAnchor_mem F C x)

theorem selectedMetricTensorCoefficient_norm_eq_original {p : ℕ}
    (C : CountableJointCover (n := n) F (V := V))
    (T : Tensor (n := n) (V := V) p) (x : M) :
    ‖selectedMetricTensorCoefficient F g basis C T x‖ =
      ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T x‖ :=
  fixedMetricTensorCoefficient_norm_eq_original F g basis T _ x _

/-- Two Borel choices preserve the scalar norm of the SAME physical tensor.
This is a pointwise frame-independence theorem, not a completed-space or
closed-graph equivalence assertion. -/
theorem selectedMetricTensorCoefficient_norm_independent {p : ℕ}
    (C D : CountableJointCover (n := n) F (V := V))
    (T : Tensor (n := n) (V := V) p) (x : M) :
    ‖selectedMetricTensorCoefficient F g basis C T x‖ =
      ‖selectedMetricTensorCoefficient F g basis D T x‖ := by
  rw [selectedMetricTensorCoefficient_norm_eq_original,
    selectedMetricTensorCoefficient_norm_eq_original]

/-- Rescale the same physical tensor by the original scalar weight. -/
def selectedWeightedTensorCoefficient {p : ℕ}
    (C : CountableJointCover (n := n) F (V := V)) (weight : M → ℝ)
    (T : Tensor (n := n) (V := V) p) (x : M) :
    EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  weight x • selectedMetricTensorCoefficient F g basis C T x

theorem selectedWeightedTensorCoefficient_norm_eq_original {p : ℕ}
    (C : CountableJointCover (n := n) F (V := V)) (weight : M → ℝ)
    (T : Tensor (n := n) (V := V) p) (x : M) :
    ‖selectedWeightedTensorCoefficient F g basis C weight T x‖ =
      ‖CovariantWeakSobolev.weightedTensor F g basis weight T x‖ := by
  have hw : CovariantWeakSobolev.weightedTensor F g basis weight T x =
      weight x • CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T x := by
    ext index
    simp [CovariantWeakSobolev.weightedTensor]
  rw [hw, selectedWeightedTensorCoefficient, norm_smul, norm_smul,
    selectedMetricTensorCoefficient_norm_eq_original]

theorem selectedWeightedTensorCoefficient_norm_independent {p : ℕ}
    (C D : CountableJointCover (n := n) F (V := V)) (weight : M → ℝ)
    (T : Tensor (n := n) (V := V) p) (x : M) :
    ‖selectedWeightedTensorCoefficient F g basis C weight T x‖ =
      ‖selectedWeightedTensorCoefficient F g basis D weight T x‖ := by
  rw [selectedWeightedTensorCoefficient_norm_eq_original,
    selectedWeightedTensorCoefficient_norm_eq_original]

end FixedChart

section ActualAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ AdjointModel)

/-- The actual adjoint Gram matrix in ANY fixed joint chart is the same
model Gram matrix. The unitary-conjugation field of the unchanged adjoint
geometry supplies this fact; no fiber-metric continuity hypothesis is added. -/
theorem fixedAdjointFiberGram_constant (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hq : q ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a),
      basisFiberGram (fixedFiberBasis AdjointModel basis a q hq) =
        basisFiberGram basis := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hq
  ext i j
  simp only [basisFiberGram, LinearMap.BilinForm.toMatrix_apply,
    fixedFiberBasis, Module.Basis.map_apply]
  change inner ℝ
      (((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq.2).symm
        (basis i))
      (((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq.2).symm
        (basis j)) = inner ℝ (basis i) (basis j)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (continuousLinearEquivAt_inner E J a q hq.2
      (((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq.2).symm
        (basis i))
      (((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq.2).symm
        (basis j))).symm

theorem fixedAdjointFiberCoefficient_eq_model (a q : ASDGeometry.Complement G)
    (v : Fiber E q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hq : q ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a),
      normalizedFiberCoefficient (fixedFiberBasis AdjointModel basis a q hq) v =
        normalizedFiberCoefficient basis
          ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq.2 v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hq
  unfold normalizedFiberCoefficient
  rw [fixedAdjointFiberGram_constant E J basis a q hq,
    fixedFiberBasis_repr AdjointModel basis a q hq v]

end ActualAdjoint

#print axioms normalizedFiberCoefficient_inner
#print axioms normalizedTangentFrame_orthonormal
#print axioms normalizedTensorCoefficient_norm_eq_original
#print axioms selectedMetricTensorCoefficient_norm_independent
#print axioms selectedWeightedTensorCoefficient_norm_independent
#print axioms fixedAdjointFiberGram_constant
#print axioms fixedAdjointFiberCoefficient_eq_model

end KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
