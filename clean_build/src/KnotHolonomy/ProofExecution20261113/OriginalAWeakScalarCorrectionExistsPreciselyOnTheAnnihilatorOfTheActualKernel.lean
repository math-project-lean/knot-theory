import KnotHolonomy.ProofExecution20261113.OriginalTheActualCompactRestrictionControlsTheGraphModuloItsEntireKernel

noncomputable section
open Set
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAWeakScalarCorrectionExistsPreciselyOnTheAnnihilatorOfTheActualKernel

universe u

private theorem minimum_of_orthogonal_difference
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (y z : V) (h : ⟪y - z, z⟫_ℝ = 0) :
    ‖y‖ ^ 2 = ‖z‖ ^ 2 + ‖y - z‖ ^ 2 ∧
    ‖z‖ ≤ ‖y‖ ∧ (‖y‖ = ‖z‖ ↔ y = z) := by
  have he : ‖y‖ ^ 2 = ‖z‖ ^ 2 + ‖y - z‖ ^ 2 := by
    calc
      _ = ‖y - z + z‖ ^ 2 := by rw [sub_add_cancel]
      _ = ‖y - z‖ ^ 2 + ‖z‖ ^ 2 := by
        simpa only [h, mul_zero, add_zero] using norm_add_sq_real (y - z) z
      _ = _ := add_comm _ _
  have hl : ‖z‖ ≤ ‖y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨he, hl, ?_⟩
  constructor
  · intro heq
    rw [heq] at he
    have hzero : ‖y - z‖ ^ 2 = 0 :=
      add_left_cancel (he.symm.trans (add_zero _).symm)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · rintro rfl
    rfl

private theorem annihilator_of_a_row
    {H L Y : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (f : L) (y : Y)
    (h : ∀ x, ⟪y, D x⟫_ℝ = ⟪f, J x⟫_ℝ) :
    ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0 := by
  intro k hk
  rw [← h, hk, inner_zero_right]

private theorem energy_of_projected_row
    {H L Y : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (P : H →L[ℝ] H)
    (solve : L →L[ℝ] H) (c : ℝ) (hc : 0 < c)
    (hb : ∀ x, c * ‖x - P x‖ ^ 2 ≤ ‖D x‖ ^ 2)
    (hnull : ∀ f, P (solve f) = 0)
    (hw : ∀ f x, ⟪D (solve f), D x⟫_ℝ = ⟪f, J (x - P x)⟫_ℝ) :
    (∀ f, ‖D (solve f)‖ ^ 2 = ⟪f, J (solve f)⟫_ℝ) ∧
    ∀ f g, c * ‖D (solve f) - D (solve g)‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖f - g‖ ^ 2 := by
  have he (f : L) : ‖D (solve f)‖ ^ 2 = ⟪f, J (solve f)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hw, hnull, sub_zero]
  have henergy (f : L) : c * ‖D (solve f)‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖f‖ ^ 2 := by
    have hlow : c * ‖solve f‖ ^ 2 ≤ ‖D (solve f)‖ ^ 2 := by
      simpa only [hnull, sub_zero] using hb (solve f)
    have hu : ‖D (solve f)‖ ^ 2 ≤ ‖f‖ * (‖J‖ * ‖solve f‖) :=
      (he f).le.trans ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (J.le_opNorm _) (norm_nonneg f)))
    rcases (sq_nonneg ‖D (solve f)‖).eq_or_lt with hz | hp
    · rw [← hz, mul_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = c * (‖D (solve f)‖ ^ 2) ^ 2 := by ring
      _ ≤ c * (‖f‖ * (‖J‖ * ‖solve f‖)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hu 2) hc.le
      _ = (‖J‖ ^ 2 * ‖f‖ ^ 2) * (c * ‖solve f‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨he, ?_⟩
  intro f g
  simpa only [map_sub] using henergy (f - g)

theorem a_weak_scalar_correction_exists_precisely_on_the_annihilator_of_the_actual_kernel :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Type u) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : Type u) [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (restriction : H →L[ℝ] K) (E C : ℝ),
    0 < E → 0 < C →
    IsCompactOperator (fun h : H => restriction h) →
    (∀ h, ‖h‖ ^ 2 ≤ E * (‖D h‖ ^ 2 + ‖J h‖ ^ 2)) →
    (∀ h, ‖J h‖ ^ 2 ≤ C * (‖D h‖ ^ 2 + ‖restriction h‖ ^ 2)) →
    ∃ (P : H →L[ℝ] H) (c : ℝ) (solve : L →L[ℝ] H),
      FiniteDimensional ℝ D.ker ∧ IsClosed (D.range : Set Y) ∧
      (∀ x, D (P x) = 0) ∧
      (∀ x, P x = x ↔ D x = 0) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ x k, D k = 0 → ⟪x - P x, k⟫_ℝ = 0) ∧
      (∀ x, D (x - P x) = D x) ∧
      0 < c ∧
      (∀ x, c * ‖x - P x‖ ^ 2 ≤ ‖D x‖ ^ 2) ∧
      (∀ x y, c * ‖(x - P x) - (y - P y)‖ ^ 2 ≤ ‖D x - D y‖ ^ 2) ∧
      ‖solve‖ ≤ ‖J‖ / c ∧
      (∀ f, P (solve f) = 0) ∧
      (∀ f k, D k = 0 → ⟪solve f, k⟫_ℝ = 0) ∧
      (∀ f x, ⟪D (solve f), D x⟫_ℝ = ⟪f, J (x - P x)⟫_ℝ) ∧
      FiniteDimensional ℝ (D.ker.map J.toLinearMap) ∧
      (∀ f, f ∈ (D.ker.map J.toLinearMap)ᗮ ↔
        ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) ∧
      (∀ f, (∃ u, ∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) ↔
        ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) ∧
      (∀ f, (∃ y : Y, ∀ x, ⟪y, D x⟫_ℝ = ⟪f, J x⟫_ℝ) ↔
        ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) ∧
      (∀ f, (∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) →
        ∀ x, ⟪D (solve f), D x⟫_ℝ = ⟪f, J x⟫_ℝ) ∧
      (∀ f u, (∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) →
        D u = D (solve f) ∧ u - P u = solve f ∧
        ‖u‖ ^ 2 = ‖solve f‖ ^ 2 + ‖u - solve f‖ ^ 2 ∧
        ‖solve f‖ ≤ ‖u‖ ∧ (‖u‖ = ‖solve f‖ ↔ u = solve f)) ∧
      (∀ f u v, (∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) →
        (∀ x, ⟪D v, D x⟫_ℝ = ⟪f, J x⟫_ℝ) → D u = D v) ∧
      (∀ f (y : Y), (∀ x, ⟪y, D x⟫_ℝ = ⟪f, J x⟫_ℝ) →
        ‖y‖ ^ 2 = ‖D (solve f)‖ ^ 2 + ‖y - D (solve f)‖ ^ 2 ∧
        ‖D (solve f)‖ ≤ ‖y‖ ∧ (‖y‖ = ‖D (solve f)‖ ↔ y = D (solve f))) ∧
      (∀ f, ‖D (solve f)‖ ^ 2 = ⟪f, J (solve f)⟫_ℝ) ∧
      (∀ f g, c * ‖D (solve f) - D (solve g)‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖f - g‖ ^ 2) ∧
      ∃ correct : L →L[ℝ] Y,
        correct = -(D.comp solve) ∧ ‖correct‖ ≤ ‖D‖ * (‖J‖ / c) ∧
        (∀ f x, ⟪correct f, D x⟫_ℝ = -⟪f, J (x - P x)⟫_ℝ) ∧
        (∀ f, (∃ y : Y, ∀ x, ⟪y, D x⟫_ℝ = -⟪f, J x⟫_ℝ) ↔
          ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) ∧
        (∀ f, (∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) →
          ∀ x, ⟪correct f, D x⟫_ℝ = -⟪f, J x⟫_ℝ) ∧
        (∀ f (y : Y), (∀ x, ⟪y, D x⟫_ℝ = -⟪f, J x⟫_ℝ) →
          ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
          ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
        (∀ f (y : Y), y ∈ Set.range D →
          (∀ x, ⟪y, D x⟫_ℝ = -⟪f, J x⟫_ℝ) → y = correct f) ∧
        ∀ f g, c * ‖correct f - correct g‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖f - g‖ ^ 2 := by
  intro H _ _ _ L _ _ Y _ _ K _ _ J D restriction E C hEpos hCpos hcompact hE hC
  obtain ⟨P, c, solve, hfinite, hclosed, hP, hfix, hidem, hperp, hproj, hc, hbound, hdiff,
      hs, hnull, horth, hw, _, _, _, _, _, _, _, _, huq⟩ :=
    OriginalTheActualCompactRestrictionControlsTheGraphModuloItsEntireKernel.the_actual_compact_restriction_controls_the_graph_modulo_its_entire_kernel.{u}
      H L Y K J D restriction E C hEpos hCpos hcompact hE hC
  have hdim : FiniteDimensional ℝ (D.ker.map J.toLinearMap) := by
    let : FiniteDimensional ℝ D.ker := hfinite
    infer_instance
  have hmem (f : L) : f ∈ (D.ker.map J.toLinearMap)ᗮ ↔
      ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0 := by
    rw [Submodule.mem_orthogonal']
    constructor
    · intro h k hk
      exact h (J k) ⟨k, hk, rfl⟩
    · intro h y hy
      obtain ⟨k, hk, rfl⟩ := Submodule.mem_map.mp hy
      exact h k hk
  have hrow (f : L) (hf : ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) (x : H) :
      ⟪D (solve f), D x⟫_ℝ = ⟪f, J x⟫_ℝ := by
    rw [hw, map_sub, inner_sub_right, hf (P x) (hP x), sub_zero]
  have hex (f : L) : (∃ u, ∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) ↔
      ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0 := by
    constructor
    · rintro ⟨u, hu⟩
      exact annihilator_of_a_row J D f (D u) hu
    · intro hf
      exact ⟨solve f, hrow f hf⟩
  have hexY (f : L) : (∃ y : Y, ∀ x, ⟪y, D x⟫_ℝ = ⟪f, J x⟫_ℝ) ↔
      ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0 := by
    constructor
    · rintro ⟨y, hy⟩
      exact annihilator_of_a_row J D f y hy
    · intro hf
      exact ⟨D (solve f), hrow f hf⟩
  have hrepresent (f : L) (u : H) (hu : ∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) :
      u - P u = solve f := by
    apply (huq f u).mp
    intro x
    rw [← hu (x - P x), hproj]
  have hvalue (f : L) (u : H) (hu : ∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) :
      D u = D (solve f) := by
    rw [← hrepresent f u hu, hproj]
  have hminH (f : L) (u : H) (hu : ∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) :
      D u = D (solve f) ∧ u - P u = solve f ∧
      ‖u‖ ^ 2 = ‖solve f‖ ^ 2 + ‖u - solve f‖ ^ 2 ∧
      ‖solve f‖ ≤ ‖u‖ ∧ (‖u‖ = ‖solve f‖ ↔ u = solve f) := by
    refine ⟨hvalue f u hu, hrepresent f u hu, minimum_of_orthogonal_difference _ _ ?_⟩
    have hk : D (u - solve f) = 0 := by rw [map_sub, hvalue f u hu, sub_self]
    rw [real_inner_comm]
    exact horth f _ hk
  have hunique (f : L) (u v : H)
      (hu : ∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ)
      (hv : ∀ x, ⟪D v, D x⟫_ℝ = ⟪f, J x⟫_ℝ) : D u = D v :=
    (hvalue f u hu).trans (hvalue f v hv).symm
  have hminY (f : L) (y : Y) (hy : ∀ x, ⟪y, D x⟫_ℝ = ⟪f, J x⟫_ℝ) :
      ‖y‖ ^ 2 = ‖D (solve f)‖ ^ 2 + ‖y - D (solve f)‖ ^ 2 ∧
      ‖D (solve f)‖ ≤ ‖y‖ ∧ (‖y‖ = ‖D (solve f)‖ ↔ y = D (solve f)) := by
    apply minimum_of_orthogonal_difference
    have hf := (hexY f).mp ⟨y, hy⟩
    rw [inner_sub_left, hy, hrow f hf, sub_self]
  obtain ⟨hen, hstable⟩ := energy_of_projected_row J D P solve c hc hbound hnull hw
  refine ⟨P, c, solve, hfinite, hclosed, hP, hfix, hidem, hperp, hproj, hc, hbound, hdiff,
    hs, hnull, horth, hw, hdim, hmem, hex, hexY, hrow, hminH, hunique, hminY,
    hen, hstable, ?_⟩
  let correct : L →L[ℝ] Y := -(D.comp solve)
  have hval (f : L) : correct f = -D (solve f) := rfl
  have hnorm : ‖correct‖ ≤ ‖D‖ * (‖J‖ / c) := by
    change ‖-(D.comp solve)‖ ≤ ‖D‖ * (‖J‖ / c)
    rw [norm_neg]
    exact (D.opNorm_comp_le solve).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg D))
  have hnegative (f : L) (x : H) :
      ⟪correct f, D x⟫_ℝ = -⟪f, J (x - P x)⟫_ℝ := by
    rw [hval, inner_neg_left, hw]
  have hfull (f : L) (hf : ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) (x : H) :
      ⟪correct f, D x⟫_ℝ = -⟪f, J x⟫_ℝ := by
    rw [hval, inner_neg_left, hrow f hf]
  have hnegex (f : L) : (∃ y : Y, ∀ x, ⟪y, D x⟫_ℝ = -⟪f, J x⟫_ℝ) ↔
      ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0 := by
    constructor
    · rintro ⟨y, hy⟩
      apply (hexY f).mp
      refine ⟨-y, ?_⟩
      intro x
      rw [inner_neg_left, hy, neg_neg]
    · intro hf
      exact ⟨correct f, hfull f hf⟩
  refine ⟨correct, rfl, hnorm, hnegative, hnegex, hfull, ?_, ?_, ?_⟩
  · intro f y hy
    apply minimum_of_orthogonal_difference
    have hf := (hnegex f).mp ⟨y, hy⟩
    have hz : ⟪y - correct f, D (solve f)⟫_ℝ = 0 := by
      rw [inner_sub_left, hy, hfull f hf, sub_self]
    calc
      _ = ⟪y - correct f, -D (solve f)⟫_ℝ :=
        congrArg (fun z : Y => ⟪y - correct f, z⟫_ℝ) (hval f)
      _ = 0 := by rw [inner_neg_right, hz, neg_zero]
  · intro f y hy hrow'
    obtain ⟨u, rfl⟩ := hy
    have hu : ∀ x, ⟪D (-u), D x⟫_ℝ = ⟪f, J x⟫_ℝ := by
      intro x
      rw [map_neg, inner_neg_left, hrow', neg_neg]
    calc
      D u = -D (-u) := by rw [map_neg, neg_neg]
      _ = -D (solve f) := by rw [hvalue f (-u) hu]
      _ = correct f := (hval f).symm
  · intro f g
    rw [← map_sub, hval, norm_neg, map_sub, map_sub]
    exact hstable f g

private theorem checkedExpected :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Type u) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : Type u) [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (restriction : H →L[ℝ] K) (E C : ℝ),
    0 < E → 0 < C →
    IsCompactOperator (fun h : H => restriction h) →
    (∀ h, ‖h‖ ^ 2 ≤ E * (‖D h‖ ^ 2 + ‖J h‖ ^ 2)) →
    (∀ h, ‖J h‖ ^ 2 ≤ C * (‖D h‖ ^ 2 + ‖restriction h‖ ^ 2)) →
    ∃ (P : H →L[ℝ] H) (c : ℝ) (solve : L →L[ℝ] H),
      FiniteDimensional ℝ D.ker ∧ IsClosed (D.range : Set Y) ∧
      (∀ x, D (P x) = 0) ∧
      (∀ x, P x = x ↔ D x = 0) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ x k, D k = 0 → ⟪x - P x, k⟫_ℝ = 0) ∧
      (∀ x, D (x - P x) = D x) ∧
      0 < c ∧
      (∀ x, c * ‖x - P x‖ ^ 2 ≤ ‖D x‖ ^ 2) ∧
      (∀ x y, c * ‖(x - P x) - (y - P y)‖ ^ 2 ≤ ‖D x - D y‖ ^ 2) ∧
      ‖solve‖ ≤ ‖J‖ / c ∧
      (∀ f, P (solve f) = 0) ∧
      (∀ f k, D k = 0 → ⟪solve f, k⟫_ℝ = 0) ∧
      (∀ f x, ⟪D (solve f), D x⟫_ℝ = ⟪f, J (x - P x)⟫_ℝ) ∧
      FiniteDimensional ℝ (D.ker.map J.toLinearMap) ∧
      (∀ f, f ∈ (D.ker.map J.toLinearMap)ᗮ ↔
        ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) ∧
      (∀ f, (∃ u, ∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) ↔
        ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) ∧
      (∀ f, (∃ y : Y, ∀ x, ⟪y, D x⟫_ℝ = ⟪f, J x⟫_ℝ) ↔
        ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) ∧
      (∀ f, (∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) →
        ∀ x, ⟪D (solve f), D x⟫_ℝ = ⟪f, J x⟫_ℝ) ∧
      (∀ f u, (∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) →
        D u = D (solve f) ∧ u - P u = solve f ∧
        ‖u‖ ^ 2 = ‖solve f‖ ^ 2 + ‖u - solve f‖ ^ 2 ∧
        ‖solve f‖ ≤ ‖u‖ ∧ (‖u‖ = ‖solve f‖ ↔ u = solve f)) ∧
      (∀ f u v, (∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J x⟫_ℝ) →
        (∀ x, ⟪D v, D x⟫_ℝ = ⟪f, J x⟫_ℝ) → D u = D v) ∧
      (∀ f (y : Y), (∀ x, ⟪y, D x⟫_ℝ = ⟪f, J x⟫_ℝ) →
        ‖y‖ ^ 2 = ‖D (solve f)‖ ^ 2 + ‖y - D (solve f)‖ ^ 2 ∧
        ‖D (solve f)‖ ≤ ‖y‖ ∧ (‖y‖ = ‖D (solve f)‖ ↔ y = D (solve f))) ∧
      (∀ f, ‖D (solve f)‖ ^ 2 = ⟪f, J (solve f)⟫_ℝ) ∧
      (∀ f g, c * ‖D (solve f) - D (solve g)‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖f - g‖ ^ 2) ∧
      ∃ correct : L →L[ℝ] Y,
        correct = -(D.comp solve) ∧ ‖correct‖ ≤ ‖D‖ * (‖J‖ / c) ∧
        (∀ f x, ⟪correct f, D x⟫_ℝ = -⟪f, J (x - P x)⟫_ℝ) ∧
        (∀ f, (∃ y : Y, ∀ x, ⟪y, D x⟫_ℝ = -⟪f, J x⟫_ℝ) ↔
          ∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) ∧
        (∀ f, (∀ k, D k = 0 → ⟪f, J k⟫_ℝ = 0) →
          ∀ x, ⟪correct f, D x⟫_ℝ = -⟪f, J x⟫_ℝ) ∧
        (∀ f (y : Y), (∀ x, ⟪y, D x⟫_ℝ = -⟪f, J x⟫_ℝ) →
          ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
          ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
        (∀ f (y : Y), y ∈ Set.range D →
          (∀ x, ⟪y, D x⟫_ℝ = -⟪f, J x⟫_ℝ) → y = correct f) ∧
        ∀ f g, c * ‖correct f - correct g‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖f - g‖ ^ 2 := a_weak_scalar_correction_exists_precisely_on_the_annihilator_of_the_actual_kernel.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAWeakScalarCorrectionExistsPreciselyOnTheAnnihilatorOfTheActualKernel
