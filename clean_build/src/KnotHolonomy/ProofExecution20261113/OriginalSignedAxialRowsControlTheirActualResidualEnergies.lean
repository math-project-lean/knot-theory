import KnotHolonomy.ProofExecution20261113.OriginalSymmetricAxialPairingsCancelTheirActualTemporalCrossTerm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice
open OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive
open OriginalSymmetricAxialPairingsCancelTheirActualTemporalCrossTerm

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedAxialRowsControlTheirActualResidualEnergies

universe u

section Helpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type} [Fintype ι]

omit [InnerProductSpace ℝ H] in
private theorem square_integrable (W : Lp H 2 AxialLength) :
    Integrable (fun t => ‖W t‖ ^ 2) AxialLength :=
  (Lp.memLp W).norm.integrable_sq

private theorem integral_square (W : Lp H 2 AxialLength) :
    (∫ t, ‖W t‖ ^ 2 ∂AxialLength) = ‖W‖ ^ 2 := by
  calc
    _ = ∫ t, ⟪W t, W t⟫_ℝ ∂AxialLength := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => (real_inner_self_eq_norm_sq (W t)).symm
    _ = ⟪W, W⟫_ℝ := (L2.inner_def W W).symm
    _ = _ := real_inner_self_eq_norm_sq W

omit [InnerProductSpace ℝ H] in
private theorem squares_integrable (X : ι → Lp H 2 AxialLength) :
    Integrable (fun t => ∑ i, ‖X i t‖ ^ 2) AxialLength :=
  integrable_finsetSum Finset.univ (f := fun i t => ‖X i t‖ ^ 2)
    (fun i _ => square_integrable (X i))

private theorem integral_squares (X : ι → Lp H 2 AxialLength) :
    (∫ t, ∑ i, ‖X i t‖ ^ 2 ∂AxialLength) = ∑ i, ‖X i‖ ^ 2 := by
  rw [integral_finsetSum Finset.univ (f := fun i t => ‖X i t‖ ^ 2)
    (fun i _ => square_integrable (X i))]
  exact Finset.sum_congr rfl fun i _ => integral_square (X i)

omit [InnerProductSpace ℝ H] in
private theorem squares_nonnegative (X : ι → Lp H 2 AxialLength) :
    0 ≤ ∑ i, ‖X i‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem integral_source
    (R : Fin 3 → Lp H 2 AxialLength) (W : Lp H 2 AxialLength) :
    (∫ t, (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) =
      (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 := by
  rw [integral_add (squares_integrable R) (square_integrable W),
    integral_squares, integral_square]

private theorem integrate_gap
    (U R : Fin 3 → Lp H 2 AxialLength) (W : Lp H 2 AxialLength) (δ : ℝ)
    (hgap : ∀ᵐ t ∂AxialLength,
      δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) :
    δ * (∑ i, ‖U i‖ ^ 2) ≤ (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 := by
  have hleft : Integrable (fun t => δ * (∑ i, ‖U i t‖ ^ 2)) AxialLength :=
    (squares_integrable U).const_mul δ
  have hright : Integrable (fun t => (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) AxialLength :=
    (squares_integrable R).add (square_integrable W)
  have hle := integral_mono_ae hleft hright hgap
  rw [integral_const_mul, integral_squares, integral_source] at hle
  exact hle

private theorem integrate_spatial_estimate
    (U R : Fin 3 → Lp H 2 AxialLength)
    (Y : Fin 3 × Fin 3 → Lp H 2 AxialLength)
    (W : Lp H 2 AxialLength) (D : ℝ)
    (hcontrol : ∀ᵐ t ∂AxialLength,
      (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
        D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) :
    (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖Y ij‖ ^ 2) ≤
      D ^ 2 * ((∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2) := by
  have hleft : Integrable
      (fun t => (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2)) AxialLength :=
    (squares_integrable U).add (squares_integrable Y)
  have hright : Integrable
      (fun t => D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) AxialLength :=
    ((squares_integrable R).add (square_integrable W)).const_mul _
  have hle := integral_mono_ae hleft hright hcontrol
  rw [integral_add (squares_integrable U) (squares_integrable Y),
    integral_squares, integral_squares, integral_const_mul, integral_source] at hle
  exact hle

private theorem residual_integral
    (J R : Fin 3 → Lp H 2 AxialLength) (W : Lp H 2 AxialLength) :
    (∫ t, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) =
      (∑ i, ‖J i - R i‖ ^ 2) + ‖W‖ ^ 2 := by
  let X : Fin 3 → Lp H 2 AxialLength := fun i => J i - R i
  have hrow : ∀ i, ∀ᵐ t ∂AxialLength, X i t = J i t - R i t :=
    fun i => Lp.coeFn_sub (J i) (R i)
  refine Eq.trans ?_ (integral_source X W)
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hrow] with t ht
  simp only [ht]

private theorem axial_integral (U : Fin 3 → Lp H 2 AxialLength) :
    (∫ t, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength) = 2 * (∑ i, ‖U i‖ ^ 2) := by
  rw [integral_const_mul, integral_squares]

private theorem connection_integral
    (J : Fin 3 → Lp H 2 AxialLength) (Y : Fin 3 × Fin 3 → Lp H 2 AxialLength) :
    (∫ t, 4 * ((∑ i, ‖J i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2)) ∂AxialLength) =
      4 * ((∑ i, ‖J i‖ ^ 2) + ∑ ij, ‖Y ij‖ ^ 2) := by
  rw [integral_const_mul, integral_add (squares_integrable J) (squares_integrable Y),
    integral_squares, integral_squares]


omit [InnerProductSpace ℝ H] in
private theorem residual_integrable
    (J R : Fin 3 → Lp H 2 AxialLength) (W : Lp H 2 AxialLength) :
    Integrable (fun t => (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2) AxialLength := by
  have hdiff : ∀ i, MemLp (fun t => J i t - R i t) 2 AxialLength :=
    fun i => (Lp.memLp (J i)).sub (Lp.memLp (R i))
  have hsq : ∀ i, Integrable (fun t => ‖J i t - R i t‖ ^ 2) AxialLength :=
    fun i => (hdiff i).norm.integrable_sq
  have hsum : Integrable (fun t => ∑ i, ‖J i t - R i t‖ ^ 2) AxialLength :=
    integrable_finsetSum Finset.univ (f := fun i t => ‖J i t - R i t‖ ^ 2)
      (fun i _ => hsq i)
  exact hsum.add (square_integrable W)

omit [InnerProductSpace ℝ H] in
private theorem axial_integrable (U : Fin 3 → Lp H 2 AxialLength) :
    Integrable (fun t => 2 * (∑ i, ‖U i t‖ ^ 2)) AxialLength :=
  (squares_integrable U).const_mul 2

omit [InnerProductSpace ℝ H] in
private theorem connection_integrable
    (J : Fin 3 → Lp H 2 AxialLength) (Y : Fin 3 × Fin 3 → Lp H 2 AxialLength) :
    Integrable (fun t => 4 * ((∑ i, ‖J i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2))) AxialLength :=
  ((squares_integrable J).add (squares_integrable Y)).const_mul 4

private theorem mixed_integral
    (J R : Fin 3 → Lp H 2 AxialLength)
    (hcross : (∑ i, ⟪J i, R i⟫_ℝ) = 0) :
    (∫ t, ∑ i, ⟪J i t, R i t⟫_ℝ ∂AxialLength) = 0 := by
  have hint : ∀ i, Integrable (fun t => ⟪J i t, R i t⟫_ℝ) AxialLength :=
    fun i => L2.integrable_inner (𝕜 := ℝ) (J i) (R i)
  rw [integral_finsetSum Finset.univ (f := fun i t => ⟪J i t, R i t⟫_ℝ)
    (fun i _ => hint i)]
  refine Eq.trans ?_ hcross
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (L2.inner_def (J i) (R i)).symm

private theorem signed_rows
    (V J : Fin 3 → Lp H 2 AxialLength) (σ : ℝ)
    (hsign : |σ| = 1) (hV : ∀ i, V i = σ • J i) :
    σ ^ 2 = 1 ∧
    (∀ i, σ • V i = J i) ∧
    (∑ i, ‖V i‖ ^ 2) = (∑ i, ‖J i‖ ^ 2) := by
  have hs : σ ^ 2 = 1 := by rw [← sq_abs, hsign, one_pow]
  have hinv : ∀ i, σ • V i = J i := by
    intro i
    rw [hV, smul_smul, ← sq, hs, one_smul]
  refine ⟨hs, hinv, Finset.sum_congr rfl ?_⟩
  intro i _
  rw [hV, norm_smul, Real.norm_eq_abs, hsign, one_mul]

private theorem signed_cancellation
    (V J R : Fin 3 → Lp H 2 AxialLength) (σ : ℝ)
    (hinv : ∀ i, σ • V i = J i)
    (hcancel : (∑ i, ⟪V i, R i⟫_ℝ) = 0) :
    (∑ i, ⟪J i, R i⟫_ℝ) = 0 := by
  calc
    _ = ∑ i, σ * ⟪V i, R i⟫_ℝ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← hinv i, real_inner_smul_left]
    _ = σ * (∑ i, ⟪V i, R i⟫_ℝ) := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hcancel, mul_zero]

private theorem signed_energy
    (V J R : Fin 3 → Lp H 2 AxialLength) (W : Lp H 2 AxialLength) (σ : ℝ)
    (hs : σ ^ 2 = 1) (hinv : ∀ i, σ • V i = J i)
    (hnorm : (∑ i, ‖V i‖ ^ 2) = (∑ i, ‖J i‖ ^ 2))
    (hpoly : ∀ a b : ℝ, (∑ i, ‖a • V i - b • R i‖ ^ 2) =
      a ^ 2 * (∑ i, ‖V i‖ ^ 2) + b ^ 2 * ∑ i, ‖R i‖ ^ 2) :
    (∑ i, ‖J i - R i‖ ^ 2) + ‖W‖ ^ 2 =
      (∑ i, ‖J i‖ ^ 2) + (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 := by
  have hscaled := hpoly σ 1
  simp only [hinv, one_smul, hs, one_pow, one_mul, hnorm] at hscaled
  exact congrArg (fun x : ℝ => x + ‖W‖ ^ 2) hscaled

private theorem gap_estimates
    (u j q e δ : ℝ)
    (hj : 0 ≤ j) (he : e = j + q) (hgap : δ * u ≤ q) :
    δ * u ≤ e ∧ j + δ * u ≤ e ∧ δ * (2 * u) ≤ 2 * e := by
  have hfull : j + δ * u ≤ e := by
    rw [he]
    exact add_le_add le_rfl hgap
  have hweak : δ * u ≤ e := le_trans (le_add_of_nonneg_left hj) hfull
  refine ⟨hweak, hfull, ?_⟩
  calc
    _ = 2 * (δ * u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweak (by norm_num)

private theorem spatial_estimates
    (u j y q e D : ℝ)
    (hu : 0 ≤ u) (hj : 0 ≤ j) (hq : 0 ≤ q)
    (he : e = j + q) (hcontrol : u + y ≤ D ^ 2 * q) :
    j + y ≤ (1 + D ^ 2) * e ∧
    u + y ≤ D ^ 2 * (e - j) ∧
    4 * (j + y) ≤ 4 * (1 + D ^ 2) * e ∧
    2 * (2 * u) + 4 * (j + y) ≤ 4 * max 1 (D ^ 2) * e := by
  have hjle : j ≤ e := by rw [he]; exact le_add_of_nonneg_right hq
  have hqle : q ≤ e := by rw [he]; exact le_add_of_nonneg_left hj
  have hy : y ≤ D ^ 2 * e :=
    ((le_add_of_nonneg_left hu).trans hcontrol).trans
      (mul_le_mul_of_nonneg_left hqle (sq_nonneg D))
  have hsum : j + y ≤ (1 + D ^ 2) * e := by
    rw [add_mul, one_mul]
    exact add_le_add hjle hy
  have hrest : e - j = q := by rw [he, add_sub_cancel_left]
  have hspatial : u + y ≤ D ^ 2 * (e - j) := by
    rw [hrest]
    exact hcontrol
  have hconnection : 4 * (j + y) ≤ 4 * (1 + D ^ 2) * e := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  let C := max 1 (D ^ 2)
  have hj' : j ≤ C * j := by
    calc
      _ = 1 * j := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hj
  have hq' : u + y ≤ C * q :=
    hcontrol.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
  have hcombined : j + (u + y) ≤ C * e := by
    rw [he, mul_add]
    exact add_le_add hj' hq'
  refine ⟨hsum, hspatial, hconnection, ?_⟩
  calc
    _ = 4 * (j + (u + y)) := by ring
    _ ≤ 4 * (C * e) := mul_le_mul_of_nonneg_left hcombined (by norm_num)
    _ = _ := (mul_assoc 4 C e).symm

end Helpers

theorem signed_axial_rows_control_their_actual_residual_energies :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V R : Fin 3 → Lp H 2 AxialLength) (T : Fin 3 → ClosedNativeRadius → H)
    (J : Fin 3 → Lp H 2 AxialLength) (Y : Fin 3 × Fin 3 → Lp H 2 AxialLength)
    (W : Lp H 2 AxialLength) (σ δ D : ℝ),
    (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) →
    (∀ i s t, T i t - T i s = nativeOrientedIncrement (V i) s t) →
    (∀ i, ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t) →
    (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
      ∀ t s, good t → good s →
        (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) →
    |σ| = 1 →
    (∀ i, V i = σ • J i) →
    (∀ᵐ t ∂AxialLength,
      δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) →
    (∀ᵐ t ∂AxialLength,
      (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
        D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) →
    let E := (∑ i, ‖J i - R i‖ ^ 2) + ‖W‖ ^ 2
    let Z := 2 * (∑ i, ‖U i‖ ^ 2)
    let A := 4 * ((∑ i, ‖J i‖ ^ 2) + ∑ ij, ‖Y ij‖ ^ 2)
    E = (∑ i, ‖J i‖ ^ 2) + (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
    δ * (∑ i, ‖U i‖ ^ 2) ≤ E ∧
    (∑ i, ‖J i‖ ^ 2) + (∑ ij, ‖Y ij‖ ^ 2) ≤ (1 + D ^ 2) * E ∧
    (∑ i, ⟪J i, R i⟫_ℝ) = 0 ∧
    (∑ i, ‖V i‖ ^ 2) = (∑ i, ‖J i‖ ^ 2) ∧
    (∑ i, ‖J i‖ ^ 2) + δ * (∑ i, ‖U i‖ ^ 2) ≤ E ∧
    (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖Y ij‖ ^ 2) ≤
      D ^ 2 * (E - (∑ i, ‖J i‖ ^ 2)) ∧
    δ * Z ≤ 2 * E ∧
    A ≤ 4 * (1 + D ^ 2) * E ∧
    2 * Z + A ≤ 4 * max 1 (D ^ 2) * E ∧
    0 ≤ E ∧ 0 ≤ Z ∧ 0 ≤ A ∧
    (∫ t, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) = E ∧
    (∫ t, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength) = Z ∧
    (∫ t, 4 * ((∑ i, ‖J i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2)) ∂AxialLength) = A ∧
    Integrable (fun t => (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2) AxialLength ∧
    Integrable (fun t => 2 * (∑ i, ‖U i t‖ ^ 2)) AxialLength ∧
    Integrable (fun t => 4 * ((∑ i, ‖J i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2))) AxialLength ∧
    (∫ t, ∑ i, ⟪J i t, R i t⟫_ℝ ∂AxialLength) = 0 := by
  intro H _ _ _ U V R T J Y W σ δ D hzero hinc hrep hsym hsign hV hgap hcontrol
  let u := ∑ i, ‖U i‖ ^ 2
  let j := ∑ i, ‖J i‖ ^ 2
  let y := ∑ ij, ‖Y ij‖ ^ 2
  let q := (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2
  let E := (∑ i, ‖J i - R i‖ ^ 2) + ‖W‖ ^ 2
  obtain ⟨_, _, hcancel, _, _, _, _, _, _, _, _, _, hpoly, _⟩ :=
    symmetric_axial_pairings_cancel_their_actual_temporal_cross_term
      H U V R T hzero hinc hrep hsym
  obtain ⟨hs, hinv, hnorm⟩ := signed_rows V J σ hsign hV
  have hcross := signed_cancellation V J R σ hinv hcancel
  have hsplit := signed_energy V J R W σ hs hinv hnorm hpoly
  have hE : E = j + q :=
    hsplit.trans (add_assoc _ _ _)
  have hu : 0 ≤ u := squares_nonnegative U
  have hj : 0 ≤ j := squares_nonnegative J
  have hy : 0 ≤ y := squares_nonnegative Y
  have hq : 0 ≤ q := add_nonneg (squares_nonnegative R) (sq_nonneg _)
  have hEpos : 0 ≤ E := by rw [hE]; exact add_nonneg hj hq
  have hZpos : 0 ≤ 2 * u := mul_nonneg (by norm_num) hu
  have hApos : 0 ≤ 4 * (j + y) := mul_nonneg (by norm_num) (add_nonneg hj hy)
  have hδ : δ * u ≤ q := integrate_gap U R W δ hgap
  have hD : u + y ≤ D ^ 2 * q := integrate_spatial_estimate U R Y W D hcontrol
  obtain ⟨hweak, hfull, hZ⟩ := gap_estimates u j q E δ hj hE hδ
  obtain ⟨hbound, hrest, hA, hboth⟩ := spatial_estimates u j y q E D hu hj hq hE hD
  exact ⟨hsplit, hweak, hbound, hcross, hnorm, hfull, hrest, hZ, hA, hboth,
    hEpos, hZpos, hApos, residual_integral J R W, axial_integral U, connection_integral J Y,
    residual_integrable J R W, axial_integrable U, connection_integrable J Y,
    mixed_integral J R hcross⟩

private theorem checkedExpected :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V R : Fin 3 → Lp H 2 AxialLength) (T : Fin 3 → ClosedNativeRadius → H)
    (J : Fin 3 → Lp H 2 AxialLength) (Y : Fin 3 × Fin 3 → Lp H 2 AxialLength)
    (W : Lp H 2 AxialLength) (σ δ D : ℝ),
    (∀ i, T i ⟨1, Set.mem_Ici.mpr (le_refl (1 : ℝ))⟩ = 0) →
    (∀ i s t, T i t - T i s = nativeOrientedIncrement (V i) s t) →
    (∀ i, ∀ᵐ t ∂AxialLength, T i (closedRadius t) = U i t) →
    (∃ good : ℝ → Prop, (∀ᵐ t ∂AxialLength, good t) ∧
      ∀ t s, good t → good s →
        (∑ i, ⟪U i t, R i s⟫_ℝ) = ∑ i, ⟪U i s, R i t⟫_ℝ) →
    |σ| = 1 →
    (∀ i, V i = σ • J i) →
    (∀ᵐ t ∂AxialLength,
      δ * (∑ i, ‖U i t‖ ^ 2) ≤ (∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2) →
    (∀ᵐ t ∂AxialLength,
      (∑ i, ‖U i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2) ≤
        D ^ 2 * ((∑ i, ‖R i t‖ ^ 2) + ‖W t‖ ^ 2)) →
    let E := (∑ i, ‖J i - R i‖ ^ 2) + ‖W‖ ^ 2
    let Z := 2 * (∑ i, ‖U i‖ ^ 2)
    let A := 4 * ((∑ i, ‖J i‖ ^ 2) + ∑ ij, ‖Y ij‖ ^ 2)
    E = (∑ i, ‖J i‖ ^ 2) + (∑ i, ‖R i‖ ^ 2) + ‖W‖ ^ 2 ∧
    δ * (∑ i, ‖U i‖ ^ 2) ≤ E ∧
    (∑ i, ‖J i‖ ^ 2) + (∑ ij, ‖Y ij‖ ^ 2) ≤ (1 + D ^ 2) * E ∧
    (∑ i, ⟪J i, R i⟫_ℝ) = 0 ∧
    (∑ i, ‖V i‖ ^ 2) = (∑ i, ‖J i‖ ^ 2) ∧
    (∑ i, ‖J i‖ ^ 2) + δ * (∑ i, ‖U i‖ ^ 2) ≤ E ∧
    (∑ i, ‖U i‖ ^ 2) + (∑ ij, ‖Y ij‖ ^ 2) ≤
      D ^ 2 * (E - (∑ i, ‖J i‖ ^ 2)) ∧
    δ * Z ≤ 2 * E ∧
    A ≤ 4 * (1 + D ^ 2) * E ∧
    2 * Z + A ≤ 4 * max 1 (D ^ 2) * E ∧
    0 ≤ E ∧ 0 ≤ Z ∧ 0 ≤ A ∧
    (∫ t, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) = E ∧
    (∫ t, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength) = Z ∧
    (∫ t, 4 * ((∑ i, ‖J i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2)) ∂AxialLength) = A ∧
    Integrable (fun t => (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2) AxialLength ∧
    Integrable (fun t => 2 * (∑ i, ‖U i t‖ ^ 2)) AxialLength ∧
    Integrable (fun t => 4 * ((∑ i, ‖J i t‖ ^ 2) + (∑ ij, ‖Y ij t‖ ^ 2))) AxialLength ∧
    (∫ t, ∑ i, ⟪J i t, R i t⟫_ℝ ∂AxialLength) = 0 := signed_axial_rows_control_their_actual_residual_energies.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedAxialRowsControlTheirActualResidualEnergies
