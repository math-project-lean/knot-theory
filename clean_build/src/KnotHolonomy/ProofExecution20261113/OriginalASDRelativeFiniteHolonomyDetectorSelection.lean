import KnotHolonomy.ProofExecution20261113.OriginalASDRelativePhysicalPairingAndSliceIndependence

noncomputable section
open Set Function
open scoped _root_.Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeFiniteHolonomyDetectorSelection

universe u v

private theorem finite_separating_rows
    {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Index : Type v} (k : ℕ)
    (slice : EuclideanSpace ℝ (Fin k) →L[ℝ] H)
    (read : Index → H →L[ℝ] ℝ)
    (hSep : ∀ x : EuclideanSpace ℝ (Fin k), (∀ a : Index, read a (slice x) = 0) → x = 0) :
    ∃ (n : ℕ) (chosen : Fin n → Index),
      ∀ x : EuclideanSpace ℝ (Fin k),
        (∀ i : Fin n, read (chosen i) (slice x) = 0) → x = 0 := by
  let U : Index → Set (EuclideanSpace ℝ (Fin k)) :=
    fun a => {x : EuclideanSpace ℝ (Fin k) | read a (slice x) ≠ 0}
  have hOpen : ∀ a : Index, IsOpen (U a) := fun a =>
    isOpen_compl_singleton.preimage ((read a).comp slice).continuous
  have hCover : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ⊆ ⋃ a : Index, U a := by
    intro x hx
    have hxNe : x ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, h0, dist_self] at hx
      norm_num at hx
    by_contra hNot
    apply hxNe
    apply hSep
    intro a
    by_contra ha
    exact hNot (mem_iUnion.mpr ⟨a, ha⟩)
  obtain ⟨s, hs⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).elim_finite_subcover U hOpen hCover
  let e : s ≃ Fin s.card := s.equivFin
  refine ⟨s.card, fun i => (e.symm i).1, ?_⟩
  intro x hx
  by_contra hxNe
  have hNormPos : 0 < ‖x‖ := norm_pos_iff.mpr hxNe
  let y : EuclideanSpace ℝ (Fin k) := (‖x‖⁻¹) • x
  have hySphere : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hNormPos.le), inv_mul_cancel₀ hNormPos.ne']
  rcases mem_iUnion₂.mp (hs hySphere) with ⟨a, ha, haNe⟩
  have hZero : read a (slice x) = 0 := by
    have hEq : (e.symm (e ⟨a, ha⟩)).1 = a := by simp
    simpa [hEq] using hx (e ⟨a, ha⟩)
  apply haNe
  change read a (slice ((‖x‖⁻¹) • x)) = 0
  rw [map_smul, map_smul, hZero, smul_zero]

private theorem stable_left_inverse_perturbation
    {k n : ℕ}
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hDA : D.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) :
    ∃ ε > (0 : ℝ), ∀ A' : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ‖A' - A‖ < ε →
      ∃ D' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k),
        D'.comp A' = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) ∧
        ‖D'‖ ≤ 2 * ‖D‖ := by
  by_cases hD0 : ‖D‖ = 0
  · have hDzero : D = 0 := norm_eq_zero.mp hD0
    refine ⟨1, by norm_num, ?_⟩
    intro A' _
    refine ⟨D, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro x
      have hx : x = 0 := by
        have h1 : D (A x) = x := DFunLike.congr_fun hDA x
        simpa [hDzero] using h1.symm
      simp [hDzero, hx]
    · rw [hD0]
      norm_num
  · have hDpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD0)
    refine ⟨(2 * ‖D‖)⁻¹, inv_pos.mpr (by positivity), ?_⟩
    intro A' hClose
    let M : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) := D.comp A'
    let R : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) - M
    have hR : R = D.comp (A - A') := by
      dsimp [R, M]
      rw [← hDA, ContinuousLinearMap.comp_sub]
    have hRnorm : ‖R‖ < 1 / 2 := by
      calc
        ‖R‖ = ‖D.comp (A - A')‖ := by rw [hR]
        _ ≤ ‖D‖ * ‖A - A'‖ := ContinuousLinearMap.opNorm_comp_le D (A - A')
        _ = ‖D‖ * ‖A' - A‖ := by rw [norm_sub_rev]
        _ < ‖D‖ * (2 * ‖D‖)⁻¹ := mul_lt_mul_of_pos_left hClose hDpos
        _ = 1 / 2 := by field_simp [hDpos.ne']
    have hKerM : LinearMap.ker M.toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have hMx : M x = 0 := hx
      have hRx : R x = x := by
        dsimp [R]
        simp [hMx]
      have hNormLe : ‖x‖ ≤ ‖R‖ * ‖x‖ := by
        calc
          ‖x‖ = ‖R x‖ := by rw [hRx]
          _ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x
      have hNormZero : ‖x‖ = 0 := by
        nlinarith [norm_nonneg x, hRnorm, hNormLe]
      exact norm_eq_zero.mp hNormZero
    obtain ⟨U_lin, hU_lin⟩ := LinearMap.exists_leftInverse_of_injective M.toLinearMap hKerM
    let U : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      U_lin.toContinuousLinearMap
    have hUM : U.comp M = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) :=
      ContinuousLinearMap.ext fun x => LinearMap.congr_fun hU_lin x
    have hUeq : U = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) + U.comp R := by
      have hMR : M + R = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
        dsimp [R]
        exact add_sub_cancel M _
      calc
        U = U.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) := by simp
        _ = U.comp (M + R) := by rw [hMR]
        _ = U.comp M + U.comp R := ContinuousLinearMap.comp_add U M R
        _ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) + U.comp R := by rw [hUM]
    have hUnorm : ‖U‖ ≤ 2 := by
      have h1 : ‖U‖ ≤ 1 + ‖U‖ * ‖R‖ := by
        calc
          ‖U‖ = ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) + U.comp R‖ :=
            congrArg norm hUeq
          _ ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))‖ + ‖U.comp R‖ := norm_add_le _ _
          _ ≤ 1 + ‖U‖ * ‖R‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le U R)
      nlinarith [norm_nonneg U, hRnorm, h1]
    refine ⟨U.comp D, ?_, ?_⟩
    · calc
        (U.comp D).comp A' = U.comp (D.comp A') := ContinuousLinearMap.comp_assoc U D A'
        _ = U.comp M := rfl
        _ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := hUM
    · calc
        ‖U.comp D‖ ≤ ‖U‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le U D
        _ ≤ 2 * ‖D‖ := mul_le_mul_of_nonneg_right hUnorm (norm_nonneg D)

theorem actual_separating_holonomy_rows_admit_stable_finite_slice_dual :
    ∀ (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H]
        (Index : Type v) (k : ℕ)
        (slice : EuclideanSpace ℝ (Fin k) →L[ℝ] H)
        (read : Index → H →L[ℝ] ℝ),
      (∀ x : EuclideanSpace ℝ (Fin k), (∀ a : Index, read a (slice x) = 0) → x = 0) →
      ∃ (n : ℕ) (chosen : Fin n → Index)
        (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)),
        (∀ x i, A x i = read (chosen i) (slice x)) ∧
        D.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) ∧
        (∀ x, ‖x‖ ≤ ‖D‖ * ‖A x‖) ∧
        ∃ ε > (0 : ℝ), ∀ A' : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n),
          ‖A' - A‖ < ε →
          ∃ D' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k),
            D'.comp A' = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) ∧
            ‖D'‖ ≤ 2 * ‖D‖ := by
  intro H _ _ Index k slice read hSep
  obtain ⟨n, chosen, hFinSep⟩ := finite_separating_rows k slice read hSep
  let A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i : Fin n => (read (chosen i)).comp slice))
  have hA : ∀ x i, A x i = read (chosen i) (slice x) := fun _ _ => rfl
  have hKerA : LinearMap.ker A.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply hFinSep
    intro i
    rw [← hA x i]
    have hAx : A x = 0 := hx
    rw [hAx]
    rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.toLinearMap hKerA
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    g.toContinuousLinearMap
  have hDA : D.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) :=
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun hg x
  have hLower : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ ‖D‖ * ‖A x‖ := by
    intro x
    have hx : D (A x) = x := DFunLike.congr_fun hDA x
    calc
      ‖x‖ = ‖D (A x)‖ := by rw [hx]
      _ ≤ ‖D‖ * ‖A x‖ := D.le_opNorm (A x)
  exact ⟨n, chosen, A, D, hA, hDA, hLower, stable_left_inverse_perturbation A D hDA⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeFiniteHolonomyDetectorSelection
