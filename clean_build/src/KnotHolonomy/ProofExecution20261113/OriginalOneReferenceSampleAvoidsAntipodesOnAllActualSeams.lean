import KnotHolonomy.ProofExecution20261113.OriginalTwoGivenPhysicalFramesHaveTheirExactNonAntipodalChord

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalTwoGivenPhysicalFramesHaveTheirExactNonAntipodalChord
set_option maxHeartbeats 380000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneReferenceSampleAvoidsAntipodesOnAllActualSeams

universe u

/-- The two left corrections must refer to the very same sample. -/
private theorem ratio_after_correction (K₀ H₀ K₁ H₁ : SU2) :
    (H₀⁻¹ * H₁) * (K₀⁻¹ * K₁)⁻¹ =
      H₀⁻¹ * ((H₁ * K₁⁻¹) * (H₀ * K₀⁻¹)⁻¹) * H₀ := by
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

private theorem matrix_product (X Y : SU2) :
    ((X * Y : SU2) : Matrix2) = (X : Matrix2) * (Y : Matrix2) := rfl

private theorem cancel_right (X : SU2) :
    (X : Matrix2) * ((X⁻¹ : SU2) : Matrix2) = 1 := by
  rw [← matrix_product, mul_inv_cancel]
  rfl

private theorem cancel_left (X : SU2) :
    ((X⁻¹ : SU2) : Matrix2) * (X : Matrix2) = 1 := by
  rw [← matrix_product, inv_mul_cancel]
  rfl

/-- Read a single diagonal entry of the unitary equation. The sum
has two nonnegative real terms, even for the elementwise norm. -/
private theorem unitary_row (X : SU2) (i : Fin 2) :
    Complex.normSq ((X : Matrix2) i 0) + Complex.normSq ((X : Matrix2) i 1) = 1 := by
  have hu : (X : Matrix2) * star (X : Matrix2) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp X.property).1
  have he := congrArg (fun A : Matrix2 => (A i i).re) hu
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Complex.star_def, Complex.mul_conj, Complex.add_re, Complex.ofReal_re,
    Matrix.one_apply_eq, Complex.one_re] using he

private theorem unitary_entry (X : SU2) (i j : Fin 2) :
    ‖(X : Matrix2) i j‖ ≤ 1 := by
  have he := unitary_row X i
  have hsq : Complex.normSq ((X : Matrix2) i j) ≤ 1 := by
    rw [← he]
    fin_cases j
    · exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
    · exact le_add_of_nonneg_left (Complex.normSq_nonneg _)
  exact le_of_not_gt (fun h => (not_lt_of_ge hsq) (Complex.one_lt_normSq_iff.mpr h))

private theorem right_term_bound (A : Matrix2) (U : SU2) (i j k : Fin 2) :
    ‖A i k * (U : Matrix2) k j‖ ≤ ‖A‖ := by
  rw [norm_mul]
  calc
    _ ≤ ‖A i k‖ * 1 :=
      mul_le_mul_of_nonneg_left (unitary_entry U k j) (norm_nonneg _)
    _ = ‖A i k‖ := mul_one _
    _ ≤ ‖A‖ := Matrix.norm_entry_le_entrywise_sup_norm A

/-- The factor two comes from the actual number of columns.
No submultiplicative matrix norm is used. -/
private theorem right_frame_bound (A : Matrix2) (U : SU2) :
    ‖A * (U : Matrix2)‖ ≤ 2 * ‖A‖ := by
  apply (Matrix.norm_le_iff (by positivity : 0 ≤ 2 * ‖A‖)).mpr
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (right_term_bound A U i j 0) (right_term_bound A U i j 1))

private theorem ratio_distance (X Y : SU2) :
    dist ((X * Y⁻¹ : SU2) : Matrix2) 1 ≤ 2 * ‖(X : Matrix2) - (Y : Matrix2)‖ := by
  have he : ((X : Matrix2) - (Y : Matrix2)) * ((Y⁻¹ : SU2) : Matrix2) =
      ((X * Y⁻¹ : SU2) : Matrix2) - 1 := by
    rw [sub_mul, cancel_right Y, matrix_product X Y⁻¹]
  rw [dist_eq_norm, ← he]
  exact right_frame_bound _ Y⁻¹

private theorem ratio_cauchy_of_actual_differences {ι : Type u} (q : ℕ → ι → SU2)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      ‖(q n i : Matrix2) - (q m i : Matrix2)‖ < ε) :
    ∀ U ∈ 𝓝 (1 : Matrix2), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      ((q n i * (q m i)⁻¹ : SU2) : Matrix2) ∈ U := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro m hm n hn i
  apply hball
  apply Metric.mem_ball.mpr
  apply lt_of_le_of_lt (ratio_distance (q n i) (q m i))
  linarith only [hN m hm n hn i]

private theorem unchanged_det_on_right (A : Matrix2) (X : SU2) :
    (A * (X : Matrix2)).det = A.det := by
  have hX : (X : Matrix2).det = 1 := X.property.2
  rw [Matrix.det_mul, hX, mul_one]

private theorem unchanged_det_on_left (X : SU2) (A : Matrix2) :
    ((X : Matrix2) * A).det = A.det := by
  have hX : (X : Matrix2).det = 1 := X.property.2
  rw [Matrix.det_mul, hX, one_mul]

/-- Right translation by the inverse of the body reading. -/
private theorem det_sum_ratio (X Y : SU2) :
    ((X : Matrix2) + (Y : Matrix2)).det =
      (1 + ((Y * X⁻¹ : SU2) : Matrix2)).det := by
  calc
    _ = (((X : Matrix2) + (Y : Matrix2)) * ((X⁻¹ : SU2) : Matrix2)).det :=
      (unchanged_det_on_right _ X⁻¹).symm
    _ = _ := by
      rw [add_mul, cancel_right X, matrix_product Y X⁻¹]

/-- Remove the conjugating frame before taking a neighborhood.
No uniformity of the frames themselves is required. -/
private theorem det_one_add_conjugate (U Z : SU2) :
    (1 + ((U⁻¹ * Z * U : SU2) : Matrix2)).det =
      (1 + (Z : Matrix2)).det := by
  have he : ((U⁻¹ : SU2) : Matrix2) * (1 + (Z : Matrix2)) * (U : Matrix2) =
      1 + ((U⁻¹ * Z * U : SU2) : Matrix2) := by
    rw [mul_add, mul_one, add_mul, cancel_left U, matrix_product (U⁻¹ * Z) U,
      matrix_product U⁻¹ Z]
  rw [← he, unchanged_det_on_right, unchanged_det_on_left]

private theorem det_at_identity :
    ((1 : Matrix2) + 1).det.re = 4 := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply]
  norm_num [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im]

private theorem det_neighborhood :
    {A : Matrix2 | 2 < (1 + A).det.re} ∈ 𝓝 (1 : Matrix2) := by
  have hc : Continuous (fun A : Matrix2 => A.det.re) :=
    (two_given_physical_frames_have_their_exact_non_antipodal_chord 1 1).2.2.1.continuous
  have hd : Continuous (fun A : Matrix2 => (1 + A).det.re) :=
    hc.comp ((continuous_const (y := (1 : Matrix2))).add continuous_id)
  have h : (2 : ℝ) < ((1 : Matrix2) + 1).det.re := by
    rw [det_at_identity]
    norm_num
  exact hd.continuousAt.eventually (lt_mem_nhds h)

private theorem uniform_sum_test {ι : Type u} (K H : ℕ → ι → SU2)
    (hc : ∀ U ∈ 𝓝 (1 : Matrix2), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      (((H n i * (K n i)⁻¹) * (H m i * (K m i)⁻¹)⁻¹ : SU2) : Matrix2) ∈ U) :
    let q := fun n i => H n i * (K n i)⁻¹
    let k := fun m n i => (K m i)⁻¹ * K n i
    let h := fun m n i => (H m i)⁻¹ * H n i
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      h m n i * (k m n i)⁻¹ =
        (H m i)⁻¹ * (q n i * (q m i)⁻¹) * H m i ∧
      ((k m n i : Matrix2) + (h m n i : Matrix2)).det =
        (1 + ((q n i * (q m i)⁻¹ : SU2) : Matrix2)).det ∧
      2 < ((k m n i : Matrix2) + (h m n i : Matrix2)).det.re := by
  intro q k h
  obtain ⟨N, hN⟩ := hc _ det_neighborhood
  refine ⟨N, ?_⟩
  intro m hm n hn i
  have hr : h m n i * (k m n i)⁻¹ =
      (H m i)⁻¹ * (q n i * (q m i)⁻¹) * H m i :=
    ratio_after_correction (K m i) (H m i) (K n i) (H n i)
  have hd : ((k m n i : Matrix2) + (h m n i : Matrix2)).det =
      (1 + ((q n i * (q m i)⁻¹ : SU2) : Matrix2)).det := by
    rw [det_sum_ratio, hr, det_one_add_conjugate]
  refine ⟨hr, hd, ?_⟩
  rw [hd]
  exact hN m hm n hn i

private theorem half_lower_bound (d : ℝ) (hd : 2 < d) :
    (1 : ℝ) / 2 ≤ min 1 (d / 4) := by
  apply le_min
  · norm_num
  · linarith only [hd]

private theorem interpolate_one_pair (X Y : SU2)
    (hd : 2 < ((X : Matrix2) + (Y : Matrix2)).det.re) :
    let Q := fun (A B : Matrix2) (t : ℝ) => (1 - t) • A + t • B
    let W := fun A : Matrix2 => (Real.sqrt A.det.re)⁻¹ • A
    (Y : Matrix2) ≠ -(X : Matrix2) ∧
    W (Q X Y 0) = (X : Matrix2) ∧
    W (Q X Y 1) = (Y : Matrix2) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      let A := Q X Y t
      1 / 2 ≤ A.det.re ∧
      W A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ContDiffAt ℝ ∞ (fun s => W (Q X Y s)) t ∧
      ∀ L R : SU2,
        let B := Q (L * X * R : SU2) (L * Y * R : SU2) t
        B = (L : Matrix2) * A * (R : Matrix2) ∧
        B.det = A.det ∧ W B = (L : Matrix2) * W A * (R : Matrix2) := by
  intro Q W
  obtain ⟨_, hzero, hleft, hright, hchord⟩ :=
    (two_given_physical_frames_have_their_exact_non_antipodal_chord X Y).2.2.2.1
  have hne : (Y : Matrix2) ≠ -(X : Matrix2) := by
    intro he
    have hz := hzero.mpr he
    linarith only [hd, hz]
  refine ⟨hne, hleft, hright, ?_⟩
  intro t ht A
  obtain ⟨_, hb, hw⟩ := hchord t
  have hl : 1 / 2 ≤ A.det.re :=
    (half_lower_bound _ hd).trans (hb ht).1
  exact ⟨hl, hw (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hl)⟩

/-- The normalized chord itself is the left correction times the
body frame. This keeps the order of the action in the seam formula. -/
private theorem left_correction_path (X Y : SU2) (t : ℝ) :
    let W := fun A : Matrix2 => (Real.sqrt A.det.re)⁻¹ • A
    let D := (1 - t) • (1 : Matrix2) + t • ((Y * X⁻¹ : SU2) : Matrix2)
    let A := (1 - t) • (X : Matrix2) + t • (Y : Matrix2)
    D.det = A.det ∧ W A = W D * (X : Matrix2) := by
  intro W D A
  have hr : D = A * ((X⁻¹ : SU2) : Matrix2) := by
    dsimp only [D, A]
    rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, cancel_right X,
      matrix_product Y X⁻¹]
  have hd : D.det = A.det := by rw [hr, unchanged_det_on_right]
  have hx : D * (X : Matrix2) = A := by
    rw [hr, mul_assoc, cancel_left X, mul_one]
  have hnorm : W D * (X : Matrix2) = W A := by
    dsimp only [W]
    rw [Matrix.smul_mul, hx, hd]
  exact ⟨hd, hnorm.symm⟩

/-- A single threshold for all ends, windows, points and readings.
In particular the reference can be the actual sample at the threshold. -/
theorem one_reference_sample_avoids_antipodes_on_all_actual_seams :
    ∀ {ι : Type u} (K H : ℕ → ι → SU2),
    let q := fun n i => H n i * (K n i)⁻¹
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      ‖(q n i : Matrix2) - (q m i : Matrix2)‖ < ε) →
    let k := fun m n i => (K m i)⁻¹ * K n i
    let h := fun m n i => (H m i)⁻¹ * H n i
    let Q := fun (A B : Matrix2) (t : ℝ) => (1 - t) • A + t • B
    let W := fun A : Matrix2 => (Real.sqrt A.det.re)⁻¹ • A
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      let X := k m n i
      let Y := h m n i
      Y * X⁻¹ = (H m i)⁻¹ * (q n i * (q m i)⁻¹) * H m i ∧
      ((X : Matrix2) + (Y : Matrix2)).det =
        (1 + ((q n i * (q m i)⁻¹ : SU2) : Matrix2)).det ∧
      2 < ((X : Matrix2) + (Y : Matrix2)).det.re ∧
      (Y : Matrix2) ≠ -(X : Matrix2) ∧
      W (Q X Y 0) = (X : Matrix2) ∧ W (Q X Y 1) = (Y : Matrix2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        let A := Q X Y t
        let D := Q 1 (Y * X⁻¹ : SU2) t
        1 / 2 ≤ A.det.re ∧
        W A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ContDiffAt ℝ ∞ (fun s => W (Q X Y s)) t ∧
        D.det = A.det ∧ W A = W D * (X : Matrix2) ∧
        ∀ L R : SU2,
          let B := Q (L * X * R : SU2) (L * Y * R : SU2) t
          B = (L : Matrix2) * A * (R : Matrix2) ∧
          B.det = A.det ∧ W B = (L : Matrix2) * W A * (R : Matrix2) := by
  intro ι K H q hc k h Q W
  obtain ⟨N, hN⟩ := uniform_sum_test K H (ratio_cauchy_of_actual_differences q hc)
  refine ⟨N, ?_⟩
  intro m hm n hn i X Y
  obtain ⟨hr, hd, hgt⟩ := hN m hm n hn i
  obtain ⟨hne, h₀, h₁, hall⟩ := interpolate_one_pair X Y hgt
  refine ⟨hr, hd, hgt, hne, h₀, h₁, ?_⟩
  intro t ht A D
  obtain ⟨hl, hsu, hdiff, hcov⟩ := hall t ht
  obtain ⟨hdet, hcorr⟩ := left_correction_path X Y t
  exact ⟨hl, hsu, hdiff, hdet, hcorr, hcov⟩

private theorem checkedExpected :
  ∀ {ι : Type u} (K H : ℕ → ι → SU2),
    let q := fun n i => H n i * (K n i)⁻¹
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      ‖(q n i : Matrix2) - (q m i : Matrix2)‖ < ε) →
    let k := fun m n i => (K m i)⁻¹ * K n i
    let h := fun m n i => (H m i)⁻¹ * H n i
    let Q := fun (A B : Matrix2) (t : ℝ) => (1 - t) • A + t • B
    let W := fun A : Matrix2 => (Real.sqrt A.det.re)⁻¹ • A
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      let X := k m n i
      let Y := h m n i
      Y * X⁻¹ = (H m i)⁻¹ * (q n i * (q m i)⁻¹) * H m i ∧
      ((X : Matrix2) + (Y : Matrix2)).det =
        (1 + ((q n i * (q m i)⁻¹ : SU2) : Matrix2)).det ∧
      2 < ((X : Matrix2) + (Y : Matrix2)).det.re ∧
      (Y : Matrix2) ≠ -(X : Matrix2) ∧
      W (Q X Y 0) = (X : Matrix2) ∧ W (Q X Y 1) = (Y : Matrix2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        let A := Q X Y t
        let D := Q 1 (Y * X⁻¹ : SU2) t
        1 / 2 ≤ A.det.re ∧
        W A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ContDiffAt ℝ ∞ (fun s => W (Q X Y s)) t ∧
        D.det = A.det ∧ W A = W D * (X : Matrix2) ∧
        ∀ L R : SU2,
          let B := Q (L * X * R : SU2) (L * Y * R : SU2) t
          B = (L : Matrix2) * A * (R : Matrix2) ∧
          B.det = A.det ∧ W B = (L : Matrix2) * W A * (R : Matrix2) := one_reference_sample_avoids_antipodes_on_all_actual_seams.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneReferenceSampleAvoidsAntipodesOnAllActualSeams
