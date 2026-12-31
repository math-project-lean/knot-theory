import KnotHolonomy.ProofExecution20261113.OriginalWeightedComparisonsHaveTheSameEquivariantSpecialUnitaryNormalization
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeightedComparisonsHaveTheSameEquivariantSpecialUnitaryNormalization
open private quaternionicCoefficients quaternionic_coefficients_su2 quaternionic_coefficients_shape
  quaternionMatrix quaternionic_det_shape normalizeQuaternionic normalizeQuaternionic_smooth_at
  real_det_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoGivenPhysicalFramesHaveTheirExactNonAntipodalChord

private def chord (F G : Matrix2) (s : ℝ) : Matrix2 :=
  (1 - s) • F + s • G

/-- The first row supplies two independent nonnegative squares. Its
vanishing also determines the entire second row. -/
private theorem quaternionic_zero_test (A : Matrix2) (hA : A ∈ quaternionicCoefficients) :
    0 ≤ A.det.re ∧ (A.det.re = 0 ↔ A = 0) := by
  let a := A 0 0
  let b := A 0 1
  have hshape : A = quaternionMatrix a b := quaternionic_coefficients_shape A hA
  have hdet : A.det.re = Complex.normSq a + Complex.normSq b := by
    rw [hshape, quaternionic_det_shape, Complex.ofReal_re]
  have ha := Complex.normSq_nonneg a
  have hb := Complex.normSq_nonneg b
  have hnonneg : 0 ≤ A.det.re := by
    rw [hdet]
    exact add_nonneg ha hb
  refine ⟨hnonneg, ?_⟩
  constructor
  · intro h
    have haz : a = 0 := Complex.normSq_eq_zero.mp (by linarith only [hdet, h, ha, hb])
    have hbz : b = 0 := Complex.normSq_eq_zero.mp (by linarith only [hdet, h, ha, hb])
    rw [hshape, haz, hbz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionMatrix]
  · intro h
    rw [h]
    simp

private theorem sum_test (F G : SU2) :
    let d := ((F : Matrix2) + (G : Matrix2)).det.re
    0 ≤ d ∧ (d = 0 ↔ (G : Matrix2) = -(F : Matrix2)) := by
  intro d
  obtain ⟨h, hz⟩ := quaternionic_zero_test ((F : Matrix2) + (G : Matrix2))
    (quaternionicCoefficients.add_mem (quaternionic_coefficients_su2 F)
      (quaternionic_coefficients_su2 G))
  refine ⟨h, hz.trans ?_⟩
  constructor
  · intro he
    calc
      (G : Matrix2) = -(F : Matrix2) + ((F : Matrix2) + (G : Matrix2)) := by
        rw [← add_assoc, neg_add_cancel, zero_add]
      _ = -(F : Matrix2) := by rw [he, add_zero]
  · intro he
    rw [he, add_neg_cancel]

/-- Polarization of the real part is valid for all complex matrices of
size two, even when the two determinants are not real. -/
private theorem polarization (A B : Matrix2) (t u : ℝ) :
    (t • A + u • B).det.re =
      t ^ 2 * A.det.re + u ^ 2 * B.det.re +
      t * u * ((A + B).det.re - A.det.re - B.det.re) := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem frame_chord_det (F G : SU2) (s : ℝ) :
    (chord F G s).det.re =
      (1 - 2 * s) ^ 2 + s * (1 - s) * ((F : Matrix2) + (G : Matrix2)).det.re := by
  have hF : (F : Matrix2).det = 1 := F.property.2
  have hG : (G : Matrix2).det = 1 := G.property.2
  unfold chord
  rw [polarization, hF, hG, Complex.one_re]
  ring

/-- At the midpoint only the sum contributes. Everywhere else the
first square is strictly positive on its own. -/
private theorem scalar_chord_test (s d : ℝ) (hd : 0 ≤ d) (hs : s ∈ Icc (0 : ℝ) 1) :
    let q := (1 - 2 * s) ^ 2 + s * (1 - s) * d
    min 1 (d / 4) ≤ q ∧ (0 < q ↔ s ≠ 1 / 2 ∨ d ≠ 0) := by
  intro q
  have ht : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hsq := sq_nonneg (1 - 2 * s)
  constructor
  · by_cases h : d ≤ 4
    · apply le_trans (min_le_right _ _)
      dsimp only [q]
      linarith only [mul_nonneg (sub_nonneg.mpr h) hsq]
    · apply le_trans (min_le_left _ _)
      dsimp only [q]
      linarith only [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge h))]
  · by_cases he : s = 1 / 2
    · have hq : q = d / 4 := by
        dsimp only [q]
        rw [he]
        ring
      rw [hq, he]
      constructor
      · intro h
        exact Or.inr (by linarith only [h])
      · rintro (h | h)
        · exact (h rfl).elim
        · exact div_pos (lt_of_le_of_ne hd (Ne.symm h)) (by norm_num)
    · have hn : 1 - 2 * s ≠ 0 := by
        intro h
        apply he
        linarith only [h]
      exact ⟨fun _ => Or.inl he, fun _ =>
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (mul_nonneg ht hd)⟩

private theorem chord_bounds (F G : SU2) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    let d := ((F : Matrix2) + (G : Matrix2)).det.re
    min 1 (d / 4) ≤ (chord F G s).det.re ∧
    (0 < (chord F G s).det.re ↔ s ≠ 1 / 2 ∨ (G : Matrix2) ≠ -(F : Matrix2)) := by
  intro d
  obtain ⟨hd, hz⟩ := sum_test F G
  rw [frame_chord_det]
  obtain ⟨hl, he⟩ := scalar_chord_test s d hd hs
  exact ⟨hl, he.trans (or_congr Iff.rfl (not_congr hz))⟩

private theorem normalize_fixed (F : SU2) :
    normalizeQuaternionic (F : Matrix2) = (F : Matrix2) := by
  have hd : (F : Matrix2).det = 1 := F.property.2
  simp [normalizeQuaternionic, hd]

private theorem endpoints (F G : SU2) :
    normalizeQuaternionic (chord F G 0) = (F : Matrix2) ∧
    normalizeQuaternionic (chord F G 1) = (G : Matrix2) := by
  have hz : chord F G 0 = (F : Matrix2) := by simp [chord]
  have ho : chord F G 1 = (G : Matrix2) := by simp [chord]
  rw [hz, ho]
  exact ⟨normalize_fixed F, normalize_fixed G⟩

/-- Both weights and both frames are supplied to the finite theorem.
Its transport formula keeps the unnormalized matrix as well. -/
private theorem normalize_chord (F G : SU2) (s : ℝ) (hp : 0 < (chord F G s).det.re) :
    normalizeQuaternionic (chord F G s) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    ∀ L R : SU2,
      let A := chord (L * F * R : SU2) (L * G * R : SU2) s
      A = (L : Matrix2) * chord F G s * (R : Matrix2) ∧
      A.det = (chord F G s).det ∧
      normalizeQuaternionic A =
        (L : Matrix2) * normalizeQuaternionic (chord F G s) * (R : Matrix2) := by
  let w : Fin 2 → ℝ := ![1 - s, s]
  let U : Fin 2 → SU2 := ![F, G]
  have he : (∑ i, w i • (U i : Matrix2)) = chord F G s := by
    exact Fin.sum_univ_two (fun i => w i • (U i : Matrix2))
  have hsum : 0 < (∑ i, w i • (U i : Matrix2)).det.re := by rwa [he]
  obtain ⟨hmem, htrans⟩ :=
    a_finite_real_blend_normalizes_in_both_frames_with_arbitrarily_small_value_and_first_row_errors.{0}.2.1
      w U hsum
  rw [he] at hmem
  refine ⟨hmem, ?_⟩
  intro L R A
  have ha : (∑ i, w i • ((L * U i * R : SU2) : Matrix2)) = A := by
    exact Fin.sum_univ_two (fun i => w i • ((L * U i * R : SU2) : Matrix2))
  obtain ⟨ht, hd, hn⟩ := htrans L R
  rw [ha, he] at ht hd hn
  exact ⟨ht, hd, hn⟩

/-- A single lower bound works simultaneously for all cut values and
for all nearby first frames. The neighborhood uses the ambient norm. -/
private theorem stable_chord (F G : SU2) (hne : (G : Matrix2) ≠ -(F : Matrix2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ A in 𝓝 (F : Matrix2),
      ∀ H : SU2, (H : Matrix2) = A →
        ∀ s ∈ Icc (0 : ℝ) 1, δ ≤ (chord H G s).det.re := by
  let D := fun A : Matrix2 => (A + (G : Matrix2)).det.re
  have hc : Continuous D := real_det_smooth.continuous.comp
    (continuous_id.add (continuous_const (y := (G : Matrix2))))
  obtain ⟨hd, hz⟩ := sum_test F G
  have hp : 0 < D (F : Matrix2) := lt_of_le_of_ne hd (fun h => hne (hz.mp h.symm))
  have hh : D (F : Matrix2) / 2 < D (F : Matrix2) := half_lt_self hp
  have hneigh : ∀ᶠ A in 𝓝 (F : Matrix2), D (F : Matrix2) / 2 < D A :=
    hc.continuousAt.eventually (lt_mem_nhds hh)
  refine ⟨min 1 (D (F : Matrix2) / 8), lt_min zero_lt_one (by positivity), ?_⟩
  filter_upwards [hneigh] with A hA
  intro H he s hs
  rw [← he] at hA
  apply le_trans _ (chord_bounds H G s hs).1
  apply min_le_min le_rfl
  change D (F : Matrix2) / 8 ≤ D (H : Matrix2) / 4
  linarith only [hA]

private theorem choose_pole (F : SU2) :
    ∃ G : SU2, ((G : Matrix2) = 1 ∨ (G : Matrix2) = -1) ∧
      (G : Matrix2) ≠ -(F : Matrix2) := by
  by_cases h : (1 : Matrix2) = -(F : Matrix2)
  · have hm : (-1 : Matrix2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      apply Matrix.mem_specialUnitaryGroup_iff.mpr
      constructor
      · apply Matrix.mem_unitaryGroup_iff.mpr
        simp
      · simp [Matrix.det_fin_two]
    refine ⟨⟨-1, hm⟩, Or.inr rfl, ?_⟩
    change (-1 : Matrix2) ≠ -(F : Matrix2)
    rw [← h]
    intro he
    have he00 := congrArg (fun A : Matrix2 => A 0 0) he
    norm_num at he00
  · exact ⟨1, Or.inl rfl, h⟩

private theorem path_smooth_at (F G : SU2) (s : ℝ)
    (hp : 0 < (chord F G s).det.re) :
    ContDiffAt ℝ ∞ (fun t => normalizeQuaternionic (chord F G t)) s := by
  have hi : ContDiffAt ℝ ∞ (fun t : ℝ => t) s := contDiffAt_id
  have hw : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t) s := contDiffAt_const.sub hi
  have hq : ContDiffAt ℝ ∞ (chord F G) s :=
    (hw.smul contDiffAt_const).add (hi.smul contDiffAt_const)
  exact (normalizeQuaternionic_smooth_at _ hp).comp s hq

theorem two_given_physical_frames_have_their_exact_non_antipodal_chord :
  ∀ F G : SU2,
    let N := fun A : Matrix2 => (Real.sqrt A.det.re)⁻¹ • A;
    let Q := fun (A B : Matrix2) (s : ℝ) => (1 - s) • A + s • B
    N 1 = 1 ∧
    (∀ A : Matrix2, 0 < A.det.re → ContDiffAt ℝ ∞ N A) ∧
    ContDiff ℝ ∞ (fun A : Matrix2 => A.det.re) ∧
    (let d := ((F : Matrix2) + (G : Matrix2)).det.re;
      0 ≤ d ∧ (d = 0 ↔ (G : Matrix2) = -(F : Matrix2)) ∧
      N (Q F G 0) = (F : Matrix2) ∧ N (Q F G 1) = (G : Matrix2) ∧
      ∀ s : ℝ,
        let A := Q F G s
        A.det.re = (1 - 2 * s) ^ 2 + s * (1 - s) * d ∧
        (s ∈ Icc (0 : ℝ) 1 → min 1 (d / 4) ≤ A.det.re ∧
          (0 < A.det.re ↔ s ≠ 1 / 2 ∨ (G : Matrix2) ≠ -(F : Matrix2))) ∧
        (0 < A.det.re → N A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          ContDiffAt ℝ ∞ (fun t => N (Q F G t)) s ∧
          ∀ L R : SU2,
            let B := Q (L * F * R : SU2) (L * G * R : SU2) s
            B = (L : Matrix2) * A * (R : Matrix2) ∧ B.det = A.det ∧
            N B = (L : Matrix2) * N A * (R : Matrix2))) ∧
    ((G : Matrix2) ≠ -(F : Matrix2) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ A in 𝓝 (F : Matrix2),
        ∀ H : SU2, (H : Matrix2) = A → ∀ s ∈ Icc (0 : ℝ) 1, δ ≤ (Q H G s).det.re) ∧
    (∃ G' : SU2,
      ((G' : Matrix2) = 1 ∨ (G' : Matrix2) = -1) ∧ (G' : Matrix2) ≠ -(F : Matrix2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ A in 𝓝 (F : Matrix2),
        ∀ H : SU2, (H : Matrix2) = A → ∀ s ∈ Icc (0 : ℝ) 1, δ ≤ (Q H G' s).det.re) := by
  intro F G N Q
  refine ⟨by simp [N], fun A hp => normalizeQuaternionic_smooth_at A hp, real_det_smooth, ?_,
    stable_chord F G, ?_⟩
  · intro d
    obtain ⟨hd, hz⟩ := sum_test F G
    obtain ⟨h0, h1⟩ := endpoints F G
    refine ⟨hd, hz, h0, h1, ?_⟩
    intro s A
    refine ⟨frame_chord_det F G s, chord_bounds F G s, ?_⟩
    intro hp
    obtain ⟨hm, ht⟩ := normalize_chord F G s hp
    exact ⟨hm, path_smooth_at F G s hp, ht⟩
  · obtain ⟨G', hsign, hne⟩ := choose_pole F
    exact ⟨G', hsign, hne, stable_chord F G' hne⟩

private theorem checkedExpected :
  ∀ F G : SU2,
    let N := fun A : Matrix2 => (Real.sqrt A.det.re)⁻¹ • A;
    let Q := fun (A B : Matrix2) (s : ℝ) => (1 - s) • A + s • B
    N 1 = 1 ∧
    (∀ A : Matrix2, 0 < A.det.re → ContDiffAt ℝ ∞ N A) ∧
    ContDiff ℝ ∞ (fun A : Matrix2 => A.det.re) ∧
    (let d := ((F : Matrix2) + (G : Matrix2)).det.re;
      0 ≤ d ∧ (d = 0 ↔ (G : Matrix2) = -(F : Matrix2)) ∧
      N (Q F G 0) = (F : Matrix2) ∧ N (Q F G 1) = (G : Matrix2) ∧
      ∀ s : ℝ,
        let A := Q F G s
        A.det.re = (1 - 2 * s) ^ 2 + s * (1 - s) * d ∧
        (s ∈ Icc (0 : ℝ) 1 → min 1 (d / 4) ≤ A.det.re ∧
          (0 < A.det.re ↔ s ≠ 1 / 2 ∨ (G : Matrix2) ≠ -(F : Matrix2))) ∧
        (0 < A.det.re → N A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          ContDiffAt ℝ ∞ (fun t => N (Q F G t)) s ∧
          ∀ L R : SU2,
            let B := Q (L * F * R : SU2) (L * G * R : SU2) s
            B = (L : Matrix2) * A * (R : Matrix2) ∧ B.det = A.det ∧
            N B = (L : Matrix2) * N A * (R : Matrix2))) ∧
    ((G : Matrix2) ≠ -(F : Matrix2) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ A in 𝓝 (F : Matrix2),
        ∀ H : SU2, (H : Matrix2) = A → ∀ s ∈ Icc (0 : ℝ) 1, δ ≤ (Q H G s).det.re) ∧
    (∃ G' : SU2,
      ((G' : Matrix2) = 1 ∨ (G' : Matrix2) = -1) ∧ (G' : Matrix2) ≠ -(F : Matrix2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ A in 𝓝 (F : Matrix2),
        ∀ H : SU2, (H : Matrix2) = A → ∀ s ∈ Icc (0 : ℝ) 1, δ ≤ (Q H G' s).det.re) := two_given_physical_frames_have_their_exact_non_antipodal_chord

end KnotHolonomy.ProofExecution20261113.OriginalTwoGivenPhysicalFramesHaveTheirExactNonAntipodalChord
