import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection

noncomputable section
open Bundle Manifold Module InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Manifold ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsActualPositiveOrderedNormalFrame

def ExpectedWholeB2516 : Prop :=
  ∀ p : ↥RoundS4CyclicGeometry.axis,
    ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (p : S4)),
      b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
      (∀ i j, roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
      S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = EuclideanSpace.single 3 (1 : ℝ) ∧
      S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = EuclideanSpace.single 4 (1 : ℝ) ∧
      (∀ i : Fin 2,
        let v := S4OutwardNativeOrientation.ambientColumn (p : S4) (b (Fin.castAdd 2 i))
        v 3 = 0 ∧ v 4 = 0) ∧
      b 2 = S4NativeProjectedConnection.tangentProjection (p : S4) (EuclideanSpace.single 3 (1 : ℝ)) ∧
      b 3 = S4NativeProjectedConnection.tangentProjection (p : S4) (EuclideanSpace.single 4 (1 : ℝ))

private theorem round_inner_ambient (p : S4) (u v : TangentSpace (𝓡 4) p) :
    roundInner p u v = inner ℝ (S4OutwardNativeOrientation.ambientColumn p u) (S4OutwardNativeOrientation.ambientColumn p v) :=
  rfl

private theorem round_inner_orthogonal (p : S4) (u v : TangentSpace (𝓡 4) p) :
    roundInner p u v = inner ℝ (S4NativeProjectedConnection.ambientTangentEquiv p u) (S4NativeProjectedConnection.ambientTangentEquiv p v) :=
  rfl

private def unitNormal (p : S4) (k : Fin 5) (h : (p : E5) k = 0) :
    S4NativeProjectedConnection.OrthogonalTangent p :=
  ⟨EuclideanSpace.single k 1,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      simp [EuclideanSpace.inner_single_right, h])⟩

private theorem exists_normal_basis (p : ↥RoundS4CyclicGeometry.axis) :
    ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (p : S4)),
      (∀ i j, roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
      S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = EuclideanSpace.single 3 (1 : ℝ) ∧
      S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = EuclideanSpace.single 4 (1 : ℝ) := by
  let A := S4NativeProjectedConnection.ambientTangentEquiv (p : S4)
  let n₃ := unitNormal (p : S4) 3 p.property.1
  let n₄ := unitNormal (p : S4) 4 p.property.2
  let v : Fin 4 → S4NativeProjectedConnection.OrthogonalTangent (p : S4) := fun i => if i = 2 then n₃ else n₄
  let s : Set (Fin 4) := {i | i = 2 ∨ i = 3}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change i = 2 ∨ i = 3 at hi
    change j = 2 ∨ j = 3 at hj
    change inner ℝ (v i : E5) (v j : E5) = _
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      norm_num [v, n₃, n₄, unitNormal, EuclideanSpace.inner_single_left,
        PiLp.single_apply, Subtype.ext_iff]
  have hdim : finrank ℝ (S4NativeProjectedConnection.OrthogonalTangent (p : S4)) = Fintype.card (Fin 4) := by
    rw [← A.finrank_eq]
    exact finrank_euclideanSpace
  obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hdim
  let b := e.toBasis.map A.symm
  have hambient (i : Fin 4) : S4OutwardNativeOrientation.ambientColumn (p : S4) (b i) = (e i : E5) := by
    change ((A (b i) : S4NativeProjectedConnection.OrthogonalTangent (p : S4)) : E5) = _
    simp [b]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i j
    rw [round_inner_ambient, hambient, hambient]
    exact orthonormal_iff_ite.mp e.orthonormal i j
  · rw [hambient, he 2 (Or.inl rfl)]
    simp [v, n₃, unitNormal]
  · rw [hambient, he 3 (Or.inr rfl)]
    simp [v, n₄, unitNormal]

private theorem neg_first_basis_apply {p : S4}
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)) (i : Fin 4) :
    (b.unitsSMul (Function.update 1 (0 : Fin 4) (-1))) i =
      if i = 0 then -b i else b i := by
  by_cases hi : i = 0 <;> simp [Basis.unitsSMul_apply, hi]

private theorem exists_positive_normal_basis (p : ↥RoundS4CyclicGeometry.axis) :
    ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (p : S4)),
      b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
      (∀ i j, roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
      S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = EuclideanSpace.single 3 (1 : ℝ) ∧
      S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = EuclideanSpace.single 4 (1 : ℝ) := by
  obtain ⟨b, hmetric, h₂, h₃⟩ := exists_normal_basis p
  have hor := S4OutwardNativeOrientation.orientation_iff_outward_det_positive (p : S4) b
  by_cases hdet : 0 < Matrix.det (S4OutwardNativeOrientation.outwardMatrix (p : S4) b)
  · exact ⟨b, hor.mpr hdet, hmetric, h₂, h₃⟩
  · let b' := b.unitsSMul (Function.update 1 (0 : Fin 4) (-1))
    have hneg : S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) = -b.orientation :=
      (b.orientation_ne_iff_eq_neg _).mp (fun h => hdet (hor.mp h.symm))
    refine ⟨b', ?_, ?_, ?_, ?_⟩
    · change (b.unitsSMul (Function.update 1 (0 : Fin 4) (-1))).orientation = _
      rw [Basis.orientation_neg_single, ← hneg]
    · intro i j
      have h := hmetric i j
      simp only [round_inner_orthogonal] at h ⊢
      simp only [b', neg_first_basis_apply]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · rw [ite_eq_left hi, ite_eq_left hj, map_neg, map_neg, inner_neg_left,
          inner_neg_right, neg_neg]
        exact h
      · have hij : i ≠ j := fun heq => hj (heq ▸ hi)
        rw [ite_eq_left hi, ite_eq_right hj, map_neg, inner_neg_left, h,
          ite_eq_right hij, neg_zero]
      · have hij : i ≠ j := fun heq => hi (heq.symm ▸ hj)
        rw [ite_eq_right hi, ite_eq_left hj, map_neg, inner_neg_right, h,
          ite_eq_right hij, neg_zero]
      · rw [ite_eq_right hi, ite_eq_right hj]
        exact h
    · simpa only [b', neg_first_basis_apply, ite_eq_right (by decide : (2 : Fin 4) ≠ 0)] using h₂
    · simpa only [b', neg_first_basis_apply, ite_eq_right (by decide : (3 : Fin 4) ≠ 0)] using h₃

/-- At every point of the original axis, the two ambient ordered normals extend to
an outward-oriented round orthonormal frame in the actual native tangent space. -/
theorem the_original_fixed_axis_has_its_actual_positive_ordered_normal_frame :
    ExpectedWholeB2516 := by
  intro p
  obtain ⟨b, hor, hmetric, h₂, h₃⟩ := exists_positive_normal_basis p
  refine ⟨b, hor, hmetric, h₂, h₃, ?_, ?_, ?_⟩
  · intro i
    let j := Fin.castAdd 2 i
    have hj₂ : j ≠ 2 := by
      intro h
      have hv : i.val = 2 := congrArg Fin.val h
      omega
    have hj₃ : j ≠ 3 := by
      intro h
      have hv : i.val = 3 := congrArg Fin.val h
      omega
    have hv₃ := hmetric j 2
    have hv₄ := hmetric j 3
    rw [round_inner_ambient, h₂, ite_eq_right hj₂] at hv₃
    rw [round_inner_ambient, h₃, ite_eq_right hj₃] at hv₄
    exact ⟨by simpa [EuclideanSpace.inner_single_right] using hv₃,
      by simpa [EuclideanSpace.inner_single_right] using hv₄⟩
  · rw [← h₂, S4NativeProjectedConnection.projection_values.2]
  · rw [← h₃, S4NativeProjectedConnection.projection_values.2]

end KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsActualPositiveOrderedNormalFrame
