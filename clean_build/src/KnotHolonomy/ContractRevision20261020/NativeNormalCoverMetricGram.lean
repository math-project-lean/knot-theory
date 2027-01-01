import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
import KnotHolonomy.ContractRevision20261020.NativeChristoffelSmoothness

/-! The canonical Euclidean Gram matrix of the actual smooth normal-
cover metric. Its inverse is smooth on the entire original covering
model, including the axis; positivity comes from the same already
identified pullback metric. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricGram
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeNormalCoverMetricRegularity NativeCovariantCalculus

def actualCoverMetricGram (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => actualCoverMetricTensor nu b a z
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

def actualCoverMetricBilinear (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : LinearMap.BilinForm ℝ (Model 4) :=
  LinearMap.mk₂ ℝ (fun u v => actualCoverMetricTensor nu b a z u v)
    (by intro x y v; simp only [map_add,ContinuousLinearMap.add_apply])
    (by intro c x v; simp only [map_smul,ContinuousLinearMap.smul_apply])
    (by intro x u v; exact map_add _ _ _)
    (by intro c x v; exact map_smul _ _ _)

theorem actualCoverMetricGram_posDef (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    (actualCoverMetricGram nu b a z).PosDef := by
  have hs : (actualCoverMetricBilinear nu b a z).IsSymm := by
    apply LinearMap.BilinForm.isSymm_def.mpr
    intro u v
    exact actualCoverMetricTensor_symmetric nu b a z u v
  have hp : (actualCoverMetricBilinear nu b a z).toQuadraticMap.PosDef := by
    intro v hv
    exact actualCoverMetricTensor_positive nu b a z v hv
  have h := ((actualCoverMetricBilinear nu b a z).posDef_toQuadraticMap_iff_matrix
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis hs).mp hp
  have he : (actualCoverMetricBilinear nu b a z).toMatrix
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis = actualCoverMetricGram nu b a z := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rwa [he] at h

theorem actualCoverMetricGram_det_pos (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    0 < (actualCoverMetricGram nu b a z).det := (actualCoverMetricGram_posDef nu b a z).det_pos

theorem actualCoverMetricGram_coefficient_contDiff (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun z => actualCoverMetricGram nu b a z i j) := by
  exact ((actualCoverMetricTensor_contDiff nu b a ha).clm_apply
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => EuclideanSpace.basisFun (Fin 4) ℝ i))).clm_apply
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => EuclideanSpace.basisFun (Fin 4) ℝ j))

theorem actualCoverMetricGram_det_contDiff (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun z => (actualCoverMetricGram nu b a z).det) := by
  apply contDiffOn_univ.mp
  exact nativeDet_contDiffOn_of_coefficients _ _
    (fun i j => (actualCoverMetricGram_coefficient_contDiff nu b a ha i j).contDiffOn)

theorem actualCoverMetricGram_adjugate_contDiff (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun z => (actualCoverMetricGram nu b a z).adjugate i j) := by
  apply contDiffOn_univ.mp
  simp_rw [Matrix.adjugate_apply]
  apply nativeDet_contDiffOn_of_coefficients (dim := 4) (size := 4)
  intro k l
  by_cases hk : k = j
  · simp only [Matrix.updateRow_apply,ite_eq_left hk]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_apply,ite_eq_right hk]
    exact (actualCoverMetricGram_coefficient_contDiff nu b a ha k l).contDiffOn

theorem actualCoverInverseMetric_coefficient_contDiff (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun z => (actualCoverMetricGram nu b a z)⁻¹ i j) := by
  have hd := (actualCoverMetricGram_det_contDiff nu b a ha).inv
    (fun z => (actualCoverMetricGram_det_pos nu b a z).ne')
  have h := hd.mul (actualCoverMetricGram_adjugate_contDiff nu b a ha i j)
  simpa only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv',Pi.inv_apply] using h

/-- A finite upper bound on the SAME full covering tensor, used to
control scalar pullback derivatives by the original physical gradient. -/
theorem actualCoverMetricTensor_compact_opNorm_bound (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ Q, ‖actualCoverMetricTensor nu b a z‖ ≤ B := by
  letI : NormedAddCommGroup (Model 4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hcont : Continuous (actualCoverMetricTensor nu b a) :=
    (actualCoverMetricTensor_contDiff nu b a ha).continuous
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn
    (f := actualCoverMetricTensor nu b a) hcont.continuousOn
  exact ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun z hz => (hM z hz).trans (le_max_right _ _)⟩

#print axioms actualCoverMetricGram_posDef
#print axioms actualCoverInverseMetric_coefficient_contDiff
#print axioms actualCoverMetricTensor_compact_opNorm_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricGram
