import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereCollarCoefficientsSeparateTheirNormalPowers

#eval IO.eprintln "B979:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev N : X := b n
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev t (z : X) := inner ℝ z N
private abbrev tang (z : X) := z - t z • N
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev height (z : X) := Real.sqrt (1 - ‖tang z‖ ^ 2)
private abbrev graph (z : X) := tang z + height z • N
private abbrev θ (O : OMap) (z : X) := O (graph z)
private abbrev F (O : OMap) (z : X) := (1 - t z) • θ O z
private abbrev D (O : OMap) (z : X) := fderiv ℝ (F O) z
private abbrev G (O : OMap) (z : X) : Mat :=
  fun i j => inner ℝ (D O z (b i)) (D O z (b j))
private abbrev vol (O : OMap) (z : X) := Real.sqrt (G O z).det
private abbrev A (O : OMap) (z : X) (i j : Fin 4) := vol O z * ((G O z)⁻¹) i j
private abbrev scale (a : ℝ) (i : Fin 4) := if i = n then 1 else a
private abbrev fold (z : X) := z - (t z - |t z|) • N

-- The collar derivative below uses the literal B954 calculation.
private def tL : X →L[ℝ] ℝ := innerSL ℝ N
private def tangL : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - tL.smulRight N

private theorem tL_apply (z : X) : tL z = t z :=
  real_inner_comm z N

private theorem tangL_apply (z : X) : tangL z = tang z := by
  change z - tL z • N = _
  rw [tL_apply]

private abbrev onb := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem onb_apply (i : Fin 4) : onb i = b i := by
  rw [onb, EuclideanSpace.basisFun_apply]
  rfl

private theorem inner_b (i j : Fin 4) : inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  simpa only [onb_apply] using orthonormal_iff_ite.mp onb.orthonormal i j

private theorem norm_N : ‖N‖ = 1 := by
  change ‖b n‖ = 1
  rw [← onb_apply]
  exact onb.orthonormal.norm_eq_one n

private theorem tN : t N = 1 := by
  change inner ℝ N N = 1
  rw [real_inner_self_eq_norm_sq, norm_N, one_pow]

private theorem t_smul (a : ℝ) (z : X) : t (a • z) = a * t z := real_inner_smul_left ..
private theorem t_add (z w : X) : t (z + w) = t z + t w := inner_add_left ..
private theorem t_sub (z w : X) : t (z - w) = t z - t w := inner_sub_left ..

private theorem t_tang (z : X) : t (tang z) = 0 := by
  rw [tang, t_sub, t_smul, tN, mul_one, sub_self]

private theorem tang_tang (z : X) : tang (tang z) = tang z := by
  rw [tang, t_tang, zero_smul, sub_zero]

private theorem radicand_pos {z : X} (hz : z ∈ U) : 0 < 1 - ‖tang z‖ ^ 2 := by
  have hz' : ‖tang z‖ < 1 := hz.1
  nlinarith [norm_nonneg (tang z)]

private def heightL (z : X) : X →L[ℝ] ℝ :=
  (1 / (2 * height z)) • (0 - 2 • (innerSL ℝ (tang z)).comp tangL)

private def thetaL (O : OMap) (z : X) : X →L[ℝ] X :=
  O.toLinearIsometry.toContinuousLinearMap.comp (tangL + (heightL z).smulRight N)

private theorem has_tang (z : X) : HasFDerivAt tang tangL z := by
  rw [show tang = (tangL : X → X) from funext fun z => (tangL_apply z).symm]
  exact tangL.hasFDerivAt

private theorem has_t (z : X) : HasFDerivAt t tL z := by
  rw [show t = (tL : X → ℝ) from funext fun z => (tL_apply z).symm]
  exact tL.hasFDerivAt

private theorem has_height {z : X} (hz : z ∈ U) : HasFDerivAt height (heightL z) z :=
  ((hasFDerivAt_const (1 : ℝ) z).sub (has_tang z).norm_sq).sqrt (radicand_pos hz).ne'

private theorem has_theta (O : OMap) {z : X} (hz : z ∈ U) :
    HasFDerivAt (θ O) (thetaL O z) z :=
  O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z
    ((has_tang z).add ((has_height hz).smul_const N))

private theorem has_F (O : OMap) {z : X} (hz : z ∈ U) :
    HasFDerivAt (F O) ((1 - t z) • thetaL O z + (0 - tL).smulRight (θ O z)) z :=
  ((hasFDerivAt_const (1 : ℝ) z).sub (has_t z)).fun_smul (has_theta O hz)

private theorem D_apply (O : OMap) {z : X} (hz : z ∈ U) (w : X) :
    D O z w = (1 - t z) • thetaL O z w + (-t w) • θ O z := by
  rw [D, (has_F O hz).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_sub,
    neg_apply, tL_apply]

private theorem t_off (i : Fin 4) (hi : i ≠ n) : t (b i) = 0 := by
  change inner ℝ (b i) (b n) = 0
  simp [inner_b, hi]

private theorem tang_mem_U {z : X} (hz : z ∈ U) : tang z ∈ U := by
  change ‖tang (tang z)‖ < 1 ∧ t (tang z) < 1
  rw [tang_tang, t_tang]
  exact ⟨hz.1, zero_lt_one⟩

private theorem thetaL_tang (O : OMap) (z : X) : thetaL O (tang z) = thetaL O z := by
  simp only [thetaL, heightL, height, tang_tang]

private theorem tangential_column (O : OMap) {z : X} (hz : z ∈ U)
    {i : Fin 4} (hi : i ≠ n) :
    D O z (b i) = (1 - t z) • D O (tang z) (b i) := by
  rw [D_apply O hz, D_apply O (tang_mem_U hz), t_off i hi, t_tang,
    thetaL_tang]
  simp only [neg_zero, zero_smul, add_zero, sub_zero, one_smul]

private theorem normal_gram (O : OMap) {z : X} (hz : z ∈ U) :
    G O z n n = 1 ∧ (∀ i : Fin 4, i ≠ n → G O z i n = 0 ∧ G O z n i = 0) ∧
      0 < (G O z).det := by
  have h := (OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.2.2.1 O).2.2.2.2.2.2.2.1 z hz
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private theorem scale_normal (a : ℝ) : scale a n = 1 := by simp [scale]

private theorem scale_tangent (a : ℝ) {i : Fin 4} (hi : i ≠ n) : scale a i = a := by
  simp [scale, hi]

private theorem gram_entry (O : OMap) {z : X} (hz : z ∈ U) (i j : Fin 4) :
    G O z i j = scale (1 - t z) i * scale (1 - t z) j * G O (tang z) i j := by
  have hN := normal_gram O hz
  have hT := normal_gram O (tang_mem_U hz)
  by_cases hi : i = n
  · subst i
    by_cases hj : j = n
    · subst j
      simp only [scale_normal, hN.1, hT.1, mul_one]
    · simp only [(hN.2.1 j hj).2, (hT.2.1 j hj).2, mul_zero]
  · by_cases hj : j = n
    · subst j
      simp only [(hN.2.1 i hi).1, (hT.2.1 i hi).1, mul_zero]
    · change inner ℝ (D O z (b i)) (D O z (b j)) = _
      rw [tangential_column O hz hi, tangential_column O hz hj,
        real_inner_smul_left, real_inner_smul_right, scale_tangent _ hi, scale_tangent _ hj]
      change (1 - t z) * ((1 - t z) * G O (tang z) i j) =
        (1 - t z) * (1 - t z) * G O (tang z) i j
      exact (mul_assoc _ _ _).symm

#eval IO.eprintln "B979:SAME_TANGENTIAL_COLUMNS_AND_GRAM:NOT_PASS"

private theorem scale_pos {a : ℝ} (ha : 0 < a) (i : Fin 4) : 0 < scale a i := by
  by_cases hi : i = n
  · rw [hi, scale_normal]
    exact zero_lt_one
  · rw [scale_tangent _ hi]
    exact ha

private theorem scaled_inverse {a : ℝ} (ha : 0 < a) {M C : Mat} (hM : IsUnit M.det)
    (hC : C = (Matrix.diagonal (scale a) * M) * Matrix.diagonal (scale a)) (i j : Fin 4) :
    C⁻¹ i j = (scale a i * scale a j)⁻¹ * M⁻¹ i j := by
  let S : Mat := Matrix.diagonal (scale a)
  let T : Mat := Matrix.diagonal (fun i => (scale a i)⁻¹)
  have hST : S * T = 1 := by
    dsimp only [S, T]
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => scale a i * (scale a i)⁻¹) = fun _ : Fin 4 => (1 : ℝ) :=
      funext fun i => mul_inv_cancel₀ (scale_pos ha i).ne'
    rw [h, Matrix.diagonal_one]
  have hInv : C⁻¹ = (T * M⁻¹) * T := by
    apply Matrix.inv_eq_right_inv
    have hc : C = (S * M) * S := hC
    rw [hc]
    calc
      _ = (S * (M * ((S * T) * M⁻¹))) * T := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hST, Matrix.one_mul, Matrix.mul_nonsing_inv _ hM, Matrix.mul_one, hST]
  rw [hInv]
  dsimp only [T]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_inv_rev]
  ring

private theorem det_scale (a : ℝ) : (Matrix.diagonal (scale a)).det = a^3 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  have h0 : (0 : Fin 4) ≠ n := by decide
  have h1 : (1 : Fin 4) ≠ n := by decide
  have h2 : (2 : Fin 4) ≠ n := by decide
  rw [scale_tangent _ h0, scale_tangent _ h1, scale_tangent _ h2,
    show scale a 3 = 1 from scale_normal a, mul_one]
  ring

private theorem gram_powers (O : OMap) {z : X} (hz : z ∈ U) :
    let a := 1 - t z
    tang z ∈ U ∧ 0 < a ∧
      (∀ i j : Fin 4,
        G O z i j = scale a i * scale a j * G O (tang z) i j ∧
        ((G O z)⁻¹) i j = (scale a i * scale a j)⁻¹ * ((G O (tang z))⁻¹) i j) ∧
      vol O z = a^3 * vol O (tang z) := by
  intro a
  have ha : 0 < a := sub_pos.mpr hz.2
  have hU := tang_mem_U hz
  have hGram : G O z = (Matrix.diagonal (scale a) * G O (tang z)) * Matrix.diagonal (scale a) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact (gram_entry O hz i j).trans (by ring)
  have hDet := (normal_gram O hU).2.2
  have hUnit : IsUnit (G O (tang z)).det := isUnit_iff_ne_zero.mpr hDet.ne'
  refine ⟨hU, ha, fun i j => ⟨gram_entry O hz i j, scaled_inverse ha hUnit hGram i j⟩, ?_⟩
  have hD : (G O z).det = (a^3)^2 * (G O (tang z)).det := by
    rw [hGram, Matrix.det_mul, Matrix.det_mul, det_scale]
    ring
  change Real.sqrt (G O z).det = a^3 * Real.sqrt (G O (tang z)).det
  rw [hD, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ha.le _)]

#eval IO.eprintln "B979:TRUE_NONSINGULAR_INVERSE_AND_POSITIVE_VOLUME:NOT_PASS"

private theorem inverse_normal_gram (O : OMap) {z : X} (hz : z ∈ U) :
    ((G O z)⁻¹) n n = 1 ∧
    (∀ i : Fin 4, i ≠ n → ((G O z)⁻¹) i n = 0 ∧ ((G O z)⁻¹) n i = 0) := by
  obtain ⟨hN, hMix, hDet⟩ := normal_gram O hz
  let M := G O z
  have hUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hDet.ne'
  have hRow (i : Fin 4) : M n i = (1 : Mat) n i := by
    by_cases hi : i = n
    · subst i
      simpa only [Matrix.one_apply_eq] using hN
    · rw [Matrix.one_apply_ne (Ne.symm hi)]
      exact (hMix i hi).2
  have hCol (i : Fin 4) : M i n = (1 : Mat) i n := by
    by_cases hi : i = n
    · subst i
      simpa only [Matrix.one_apply_eq] using hN
    · rw [Matrix.one_apply_ne hi]
      exact (hMix i hi).1
  have hRI (i : Fin 4) : M⁻¹ n i = (1 : Mat) n i := calc
    _ = ((1 : Mat) * M⁻¹) n i := by rw [Matrix.one_mul]
    _ = (M * M⁻¹) n i := by simp only [Matrix.mul_apply, hRow]
    _ = _ := by rw [Matrix.mul_nonsing_inv M hUnit]
  have hCI (i : Fin 4) : M⁻¹ i n = (1 : Mat) i n := calc
    _ = (M⁻¹ * (1 : Mat)) i n := by rw [Matrix.mul_one]
    _ = (M⁻¹ * M) i n := by simp only [Matrix.mul_apply, hCol]
    _ = _ := by rw [Matrix.nonsing_inv_mul M hUnit]
  refine ⟨(hRI n).trans (Matrix.one_apply_eq n), fun i hi => ?_⟩
  exact ⟨(hCI i).trans (Matrix.one_apply_ne hi), (hRI i).trans (Matrix.one_apply_ne hi.symm)⟩

private theorem t_fold (z : X) : t (fold z) = |t z| := by
  change t (z - (t z - |t z|) • N) = _
  rw [t_sub, t_smul, tN, mul_one, sub_sub_cancel]

private theorem tang_fold (z : X) : tang (fold z) = tang z := by
  change z - (t z - |t z|) • N - t (fold z) • N = z - t z • N
  rw [t_fold, sub_sub, ← add_smul, sub_add_cancel]

private theorem folded_weights (O : OMap) (z : X) (hz : fold z ∈ U) :
    let a := 1 - |t z|
    t (fold z) = |t z| ∧ tang (fold z) = tang z ∧ 0 < a ∧
    (∀ i j : Fin 4, i ≠ n → j ≠ n → A O (fold z) i j = a * A O (tang z) i j) ∧
    (∀ i : Fin 4, i ≠ n → A O (fold z) i n = 0 ∧ A O (fold z) n i = 0) ∧
    A O (fold z) n n = a^3 * vol O (tang z) := by
  intro a
  have hA : 1 - t (fold z) = a := congrArg (fun r : ℝ => 1 - r) (t_fold z)
  have ha : 0 < a := hA ▸ sub_pos.mpr hz.2
  have hV : vol O (fold z) = a^3 * vol O (tang z) := by
    have h := (gram_powers O hz).2.2.2
    change vol O (fold z) = (1 - t (fold z))^3 * vol O (tang (fold z)) at h
    simpa only [hA, tang_fold] using h
  have hInv := inverse_normal_gram O hz
  refine ⟨t_fold z, tang_fold z, ha, ?_, ?_, ?_⟩
  · intro i j hi hj
    have h := ((gram_powers O hz).2.2.1 i j).2
    change ((G O (fold z))⁻¹) i j =
      (scale (1 - t (fold z)) i * scale (1 - t (fold z)) j)⁻¹ *
        ((G O (tang (fold z)))⁻¹) i j at h
    have hInvT : ((G O (fold z))⁻¹) i j = (a * a)⁻¹ * ((G O (tang z))⁻¹) i j := by
      simpa only [hA, tang_fold, scale_tangent _ hi, scale_tangent _ hj] using h
    rw [A, hV, hInvT, A]
    field_simp [ha.ne']
  · intro i hi
    simp only [A, (hInv.2 i hi).1, (hInv.2 i hi).2, mul_zero, and_self]
  · rw [A, hInv.1, mul_one, hV]

#eval IO.eprintln "B979:ACTUAL_FOLD_WEIGHTS_AND_ZERO_MIXED_ENTRIES:NOT_PASS"

theorem the_same_original_sphere_collar_metric_inverse_and_reflection_separate_their_exact_normal_powers :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let vol := fun O z => Real.sqrt (Matrix.det (G O z));
  let inverse := fun O z => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z);
  let A := fun O z i j => vol O z * inverse O z i j;
  let indexScale := fun (a : ℝ) (i : Fin 4) => if i = n then 1 else a;
  let fold := fun z : E4 => z - (t z - |t z|) • b n;
  ∀ (O : E4 ≃ₗᵢ[ℝ] E4),
    (∀ z ∈ U,
      let a := 1-t z;
      tang z ∈ U ∧ 0 < a ∧
      (∀ i j : Fin 4,
        G O z i j = indexScale a i * indexScale a j * G O (tang z) i j ∧
        inverse O z i j = (indexScale a i * indexScale a j)⁻¹ * inverse O (tang z) i j) ∧
      vol O z = a^3 * vol O (tang z)) ∧
    (∀ z, fold z ∈ U →
      let a := 1-|t z|;
      t (fold z) = |t z| ∧ tang (fold z) = tang z ∧
      0 < a ∧
      (∀ i j : Fin 4, i ≠ n → j ≠ n → A O (fold z) i j = a * A O (tang z) i j) ∧
      (∀ i : Fin 4, i ≠ n → A O (fold z) i n = 0 ∧ A O (fold z) n i = 0) ∧
      A O (fold z) n n = a^3 * vol O (tang z))
:= by
  intro E4 b₀ n₀ t₀ tang₀ U₀ θ₀ F₀ D₀ G₀ v₀ I₀ A₀ s₀ fold₀ O
  exact ⟨fun z hz => gram_powers O hz, fun z hz => folded_weights O z hz⟩

#eval IO.eprintln "B979:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalSphereCollarCoefficientsSeparateTheirNormalPowers
