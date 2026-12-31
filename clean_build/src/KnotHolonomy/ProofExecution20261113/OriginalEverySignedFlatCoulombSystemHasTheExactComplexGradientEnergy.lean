import KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombRowsGiveTheirActualFirstJetEstimate
import KnotHolonomy.ProofExecution20261113.OriginalCoordinateReflectionsPreserveTheWeakCoulombEstimateForEverySignOfTheFlatPrincipalPart

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatSymbol)
open OriginalFlatCoulombRowsGiveTheirActualFirstJetEstimate
open private diagonal_reflection from
  KnotHolonomy.ProofExecution20261113.OriginalCoordinateReflectionsPreserveTheWeakCoulombEstimateForEverySignOfTheFlatPrincipalPart

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySignedFlatCoulombSystemHasTheExactComplexGradientEnergy

private def raw (G : Fin 4 → Fin 4 → ℂ) (k : Fin 4) : ℂ :=
  ∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal k j i • G j i

private theorem flat_coordinates (G : Fin 4 → Fin 4 → ℂ) :
    raw G 0 = -(∑ i : Fin 4, G i i) ∧
    raw G 1 = (G 0 1 - G 1 0) + (G 2 3 - G 3 2) ∧
    raw G 2 = (G 0 2 - G 2 0) + (G 3 1 - G 1 3) ∧
    raw G 3 = (G 0 3 - G 3 0) + (G 1 2 - G 2 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [raw, Fin.sum_univ_four, flatPrincipal, flatSymbol, Pi.single,
      Function.update_apply, Fin.mk.injEq, neg_smul] <;> abel

private theorem sign_pair (σ : Fin 4 → ℝ) (hσ : ∀ i, |σ i| = 1)
    (u v : Fin 4) :
    σ u * σ v * (σ u * σ v) = 1 := by
  rw [← pow_two, ← sq_abs, abs_mul, hσ, hσ, one_mul, one_pow]

private theorem complementary_pairs (σ : Fin 4 → ℝ) (hσ : ∀ i, |σ i| = 1) :
    let s := ∏ i : Fin 4, σ i
    σ 0 * σ 1 * s = σ 2 * σ 3 ∧
    σ 0 * σ 2 * s = σ 3 * σ 1 ∧
    σ 0 * σ 3 * s = σ 1 * σ 2 := by
  have cancel (u v : Fin 4) (z : ℝ) :
      σ u * σ v * (σ u * σ v * z) = z := by
    rw [← mul_assoc, sign_pair σ hσ, one_mul]
  dsimp only
  rw [Fin.prod_univ_four]
  refine ⟨?_, ?_, ?_⟩
  · convert cancel 0 1 (σ 2 * σ 3) using 1
    ring
  · convert cancel 0 2 (σ 3 * σ 1) using 1
    ring
  · convert cancel 0 3 (σ 1 * σ 2) using 1
    ring

private def twist (σ : Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℂ) (j i : Fin 4) : ℂ :=
  (σ j * σ i) • G j i

private theorem twist_row (σ : Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℂ) (k : Fin 4) :
    raw (twist σ G) k =
      ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i * σ j * σ i) • G j i := by
  unfold raw
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [twist, ← mul_smul, mul_assoc]

private theorem twist_curl (σ : Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℂ)
    (u v w : Fin 4) (s : ℝ) (hs : σ 0 * σ u * s = σ v * σ w) :
    (twist σ G 0 u - twist σ G u 0) + (twist σ G v w - twist σ G w v) =
      (σ 0 * σ u) • ((G 0 u - G u 0) + s • (G v w - G w v)) := by
  rw [smul_add, ← mul_smul, hs, smul_sub, smul_sub]
  unfold twist
  rw [mul_comm (σ u) (σ 0), mul_comm (σ w) (σ v)]

private theorem all_coordinates (σ : Fin 4 → ℝ) (hσ : ∀ i, |σ i| = 1)
    (G : Fin 4 → Fin 4 → ℂ) :
    let L := fun (k : Fin 4) =>
      ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i * σ j * σ i) • G j i
    let s := ∏ i : Fin 4, σ i
    L 0 = -(∑ i : Fin 4, G i i) ∧
    L 1 = (σ 0 * σ 1) • ((G 0 1 - G 1 0) + s • (G 2 3 - G 3 2)) ∧
    L 2 = (σ 0 * σ 2) • ((G 0 2 - G 2 0) + s • (G 3 1 - G 1 3)) ∧
    L 3 = (σ 0 * σ 3) • ((G 0 3 - G 3 0) + s • (G 1 2 - G 2 1)) := by
  obtain ⟨h0, h1, h2, h3⟩ := flat_coordinates (twist σ G)
  obtain ⟨ha, hb, hc⟩ := complementary_pairs σ hσ
  dsimp only
  rw [← twist_row, ← twist_row, ← twist_row, ← twist_row, h0, h1, h2, h3]
  refine ⟨?_, twist_curl σ G 1 2 3 _ ha, twist_curl σ G 2 3 1 _ hb,
    twist_curl σ G 3 1 2 _ hc⟩
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hii : σ i * σ i = 1 := by rw [← pow_two, ← sq_abs, hσ, one_pow]
  rw [twist, hii, one_smul]

private def reflectField (σ : Fin 4 → ℝ) (R : E4 ≃ₗᵢ[ℝ] E4)
    (f : Fin 4 → E4 → ℂ) (i : Fin 4) (x : E4) : ℂ :=
  σ i • f i (R x)

private theorem reflected_test (σ : Fin 4 → ℝ) (R : E4 ≃ₗᵢ[ℝ] E4)
    (f : Fin 4 → E4 → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) (i : Fin 4) :
    ContDiff ℝ ∞ (reflectField σ R f i) ∧ HasCompactSupport (reflectField σ R f i) := by
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiff ℝ ∞ (f i ∘ R) := (hf i).1.comp T.contDiff
  have hc : HasCompactSupport (f i ∘ R) := (hf i).2.comp_homeomorph R.toHomeomorph
  exact ⟨hd.const_smul (σ i), hc.smul_left (f := fun _ : E4 => σ i)⟩

private theorem reflected_jet (σ : Fin 4 → ℝ) (R : E4 ≃ₗᵢ[ℝ] E4)
    (hb : ∀ j, R (S4StereographicMetric.basis j) = σ j • S4StereographicMetric.basis j)
    (f : Fin 4 → E4 → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i))
    (i j : Fin 4) (x : E4) :
    D (reflectField σ R f i) j x = (σ j * σ i) • D (f i) j (R x) := by
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hOuter : HasFDerivAt (f i) (fderiv ℝ (f i) (R x)) (R x) :=
    ((hf i).1.differentiable (by simp) (R x)).hasFDerivAt
  have hInner : HasFDerivAt (fun y => R y) T x := T.hasFDerivAt
  have hChain : HasFDerivAt (reflectField σ R f i)
      (σ i • (fderiv ℝ (f i) (R x)).comp T) x :=
    (hOuter.comp x hInner).const_smul (σ i)
  unfold D
  rw [hChain.fderiv, _root_.smul_apply, ContinuousLinearMap.comp_apply]
  change σ i • fderiv ℝ (f i) (R x) (R (S4StereographicMetric.basis j)) = _
  rw [hb, map_smul, ← mul_smul, mul_comm (σ i) (σ j)]

private theorem transport_square (R : E4 ≃ₗᵢ[ℝ] E4)
    (u v : E4 → ℂ) (h : ∀ x, ‖u x‖ = ‖v (R x)‖)
    (hu : Integrable (fun x => ‖u x‖ ^ 2) volume) :
    Integrable (fun x => ‖v x‖ ^ 2) volume ∧
    (∫ x : E4, ‖u x‖ ^ 2) = ∫ x : E4, ‖v x‖ ^ 2 := by
  have hp : MeasurePreserving R volume volume := R.measurePreserving
  have he : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  let F (x : E4) := ‖v x‖ ^ 2
  have hfun : (fun x => ‖u x‖ ^ 2) = F ∘ R := by
    funext x
    exact congrArg (fun t : ℝ => t ^ 2) (h x)
  rw [hfun] at hu ⊢
  exact ⟨(hp.integrable_comp_emb he).mp hu, hp.integral_comp he F⟩

private theorem reflected_rows (σ : Fin 4 → ℝ) (R : E4 ≃ₗᵢ[ℝ] E4)
    (hb : ∀ j, R (S4StereographicMetric.basis j) = σ j • S4StereographicMetric.basis j)
    (f : Fin 4 → E4 → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i))
    (k : Fin 4) (x : E4) :
    (∑ j : Fin 4, ∑ i : Fin 4,
      (flatPrincipal k j i : ℂ) * D (reflectField σ R f i) j x) =
    ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i * σ j * σ i) • D (f i) j (R x) := by
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [reflected_jet σ R hb f hf, ← Complex.real_smul, ← mul_smul, mul_assoc]

private theorem reflected_norm (σ : Fin 4 → ℝ) (hσ : ∀ i, |σ i| = 1)
    (R : E4 ≃ₗᵢ[ℝ] E4)
    (hb : ∀ j, R (S4StereographicMetric.basis j) = σ j • S4StereographicMetric.basis j)
    (f : Fin 4 → E4 → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i))
    (i j : Fin 4) (x : E4) :
    ‖D (reflectField σ R f i) j x‖ = ‖D (f i) j (R x)‖ := by
  rw [reflected_jet σ R hb f hf, norm_smul, Real.norm_eq_abs, abs_mul, hσ, hσ,
    one_mul, one_mul]

open scoped InnerProductSpace

private def column (η : Fin 4 → ℝ) (s i : Fin 4) : ℝ :=
  ∑ j : Fin 4, flatPrincipal s j i * η j

private theorem column_gram (η : Fin 4 → ℝ) (i k : Fin 4) :
    (∑ s : Fin 4, column η s i * column η s k) =
      if i = k then ∑ j : Fin 4, η j ^ 2 else 0 := by
  let A (j l : Fin 4) := ∑ s : Fin 4, flatPrincipal s j i * flatPrincipal s l k
  let T (j l : Fin 4) := A j l * (η j * η l)
  have expand :
      (∑ s : Fin 4, column η s i * column η s k) =
        ∑ j : Fin 4, ∑ l : Fin 4, T j l := by
    simp only [column, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold T A
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  have pair (j l : Fin 4) :
      T j l + T l j = if i = k ∧ j = l then 2 * η j ^ 2 else 0 := by
    have hc : A j l + A l j = if i = k ∧ j = l then 2 else 0 := by
      simpa only [A, Finset.sum_add_distrib] using
        the_actual_flat_coulomb_has_its_symmetric_normal_coefficients i j k l
    unfold T
    rw [mul_comm (η l) (η j), ← add_mul, hc]
    split
    · rename_i h
      rw [h.2, pow_two]
    · rw [zero_mul]
  have twice :
      (∑ j : Fin 4, ∑ l : Fin 4, (T j l + T l j)) =
        2 * (∑ j : Fin 4, ∑ l : Fin 4, T j l) := by
    simp only [Finset.sum_add_distrib]
    rw [two_mul]
    exact congrArg ((∑ j : Fin 4, ∑ l : Fin 4, T j l) + ·) Finset.sum_comm
  rw [expand]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [← twice]
  by_cases hik : i = k
  · simp [pair, hik, Finset.mul_sum]
  · simp [pair, hik]

private theorem column_energy (η : Fin 4 → ℝ) (v : Fin 4 → ℂ) :
    (∑ s : Fin 4, ‖∑ i : Fin 4, column η s i • v i‖ ^ 2) =
      (∑ j : Fin 4, η j ^ 2) * ∑ i : Fin 4, ‖v i‖ ^ 2 := by
  let V (s : Fin 4) := ∑ i : Fin 4, column η s i • v i
  have expand (s : Fin 4) :
      ‖V s‖ ^ 2 = ∑ i : Fin 4, ∑ k : Fin 4,
        (column η s i * column η s k) * inner ℝ (v i) (v k) := by
    rw [← real_inner_self_eq_norm_sq]
    simp_rw [V, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      mul_assoc]
  change (∑ s : Fin 4, ‖V s‖ ^ 2) = _
  simp_rw [expand]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have collapse (k : Fin 4) :
      (∑ s : Fin 4, (column η s i * column η s k) * inner ℝ (v i) (v k)) =
        (if i = k then ∑ j : Fin 4, η j ^ 2 else 0) * inner ℝ (v i) (v k) := by
    rw [← Finset.sum_mul, column_gram]
  simp_rw [collapse]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
  · intro k _ hki
    rw [ite_eq_right (Ne.symm hki), zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem signed_energy (σ : Fin 4 → ℝ) (hσ : ∀ i, |σ i| = 1)
    (ξ : Fin 4 → ℝ) (α : Fin 4 → ℂ) :
    (∑ k : Fin 4, ‖∑ j : Fin 4, ∑ i : Fin 4,
      (flatPrincipal k j i * σ j * σ i * ξ j) • α i‖ ^ 2) =
      (∑ j : Fin 4, ξ j ^ 2) * ∑ i : Fin 4, ‖α i‖ ^ 2 := by
  let η (j : Fin 4) := σ j * ξ j
  let v (i : Fin 4) := σ i • α i
  have hη (j : Fin 4) : η j ^ 2 = ξ j ^ 2 := by
    unfold η
    rw [mul_pow, ← sq_abs (σ j), hσ, one_pow, one_mul]
  have hv (i : Fin 4) : ‖v i‖ = ‖α i‖ := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
  have row (k : Fin 4) :
      (∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i * σ j * σ i * ξ j) • α i) =
        ∑ i : Fin 4, column η k i • v i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [column, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold v η
    rw [← mul_smul]
    apply congrArg (fun r : ℝ => r • α i)
    ring
  simp_rw [row]
  rw [column_energy]
  simp_rw [hη, hv]

private theorem injective_of_symbol_bound (C : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ξ : Fin 4 → ℝ) (hξ : ξ ≠ 0) (d : ℝ)
    (h : ∀ α : Fin 4 → ℂ,
      (∑ j : Fin 4, ξ j ^ 2) * (∑ i : Fin 4, ‖α i‖ ^ 2) ≤
        d * ∑ k : Fin 4, ‖∑ j : Fin 4, ∑ i : Fin 4, (C k j i * ξ j) • α i‖ ^ 2) :
    Function.Injective (fun (α : Fin 4 → ℂ) (k : Fin 4) =>
      ∑ j : Fin 4, ∑ i : Fin 4, (C k j i * ξ j) • α i) := by
  intro α β he
  have hv (k : Fin 4) :
      (∑ j : Fin 4, ∑ i : Fin 4, (C k j i * ξ j) • (α - β) i) = 0 := by
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun he k)
  have hzero := h (α - β)
  simp only [hv, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero] at hzero
  have pos : 0 < ∑ j : Fin 4, ξ j ^ 2 := by
    have hne : ¬ ∀ j, ξ j = 0 := fun h => hξ (funext h)
    obtain ⟨j, hj⟩ := not_forall.mp hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (Finset.single_le_sum (f := fun l => ξ l ^ 2) (fun l _ => sq_nonneg _)
        (Finset.mem_univ j))
  funext i
  by_contra hi
  have hi' : (α - β) i ≠ 0 := sub_ne_zero.mpr hi
  have hpos : 0 < ∑ l : Fin 4, ‖(α - β) l‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi'))
      (Finset.single_le_sum (f := fun l => ‖(α - β) l‖ ^ 2) (fun l _ => sq_nonneg _)
        (Finset.mem_univ i))
  exact (not_lt_of_ge hzero) (mul_pos pos hpos)

theorem every_signed_flat_coulomb_system_has_the_exact_complex_gradient_energy :
    ∀ (σ : Fin 4 → ℝ), (∀ i, |σ i| = 1) →
      (∀ (f : Fin 4 → E4 → ℂ),
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      let J := fun (j i : Fin 4) (x : E4) => D (f i) j x
      let L := fun (k : Fin 4) (x : E4) =>
        ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i * σ j * σ i) • J j i x
      let s := ∏ i : Fin 4, σ i
      (∀ k, Integrable (fun x => ‖L k x‖ ^ 2) volume) ∧
      (∀ i j, Integrable (fun x => ‖J j i x‖ ^ 2) volume) ∧
      (∑ k : Fin 4, ∫ x : E4, ‖L k x‖ ^ 2) =
        (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J j i x‖ ^ 2) ∧
      ∀ x : E4,
        L 0 x = -(∑ i : Fin 4, J i i x) ∧
        L 1 x = (σ 0 * σ 1) • ((J 0 1 x - J 1 0 x) + s • (J 2 3 x - J 3 2 x)) ∧
        L 2 x = (σ 0 * σ 2) • ((J 0 2 x - J 2 0 x) + s • (J 3 1 x - J 1 3 x)) ∧
        L 3 x = (σ 0 * σ 3) • ((J 0 3 x - J 3 0 x) + s • (J 1 2 x - J 2 1 x))) ∧
      ∀ ξ : Fin 4 → ℝ,
        let S := fun (α : Fin 4 → ℂ) (k : Fin 4) =>
          ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i * σ j * σ i * ξ j) • α i
        (∀ α, (∑ k : Fin 4, ‖S α k‖ ^ 2) =
          (∑ j : Fin 4, ξ j ^ 2) * ∑ i : Fin 4, ‖α i‖ ^ 2) ∧
        (ξ ≠ 0 → Function.Injective S) := by
  intro σ hσ
  refine ⟨?_, ?_⟩
  swap
  · intro ξ S
    refine ⟨signed_energy σ hσ ξ, ?_⟩
    intro hξ
    apply injective_of_symbol_bound (fun k j i => flatPrincipal k j i * σ j * σ i)
      ξ hξ 1
    intro α
    rw [one_mul, signed_energy σ hσ ξ α]
  intro f hf J L s
  obtain ⟨R, _, hb⟩ := diagonal_reflection σ hσ
  let g := reflectField σ R f
  let F := fun (k : Fin 4) (x : E4) =>
    ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i : ℂ) * D (g i) j x
  have hg : ∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) :=
    reflected_test σ R f hf
  obtain ⟨hF, hd, henergy⟩ :=
    the_actual_complex_flat_coulomb_rows_give_every_first_jet_energy g hg
  have hrows (k : Fin 4) :
      Integrable (fun x => ‖L k x‖ ^ 2) volume ∧
      (∫ x : E4, ‖F k x‖ ^ 2) = ∫ x : E4, ‖L k x‖ ^ 2 :=
    transport_square R (F k) (L k)
      (fun x => congrArg norm (reflected_rows σ R hb f hf k x)) (hF k)
  have hjets (i j : Fin 4) :
      Integrable (fun x => ‖J j i x‖ ^ 2) volume ∧
      (∫ x : E4, ‖D (g i) j x‖ ^ 2) = ∫ x : E4, ‖J j i x‖ ^ 2 :=
    transport_square R (D (g i) j) (J j i)
      (reflected_norm σ hσ R hb f hf i j) (hd i j)
  refine ⟨fun k => (hrows k).1, fun i j => (hjets i j).1, ?_, ?_⟩
  · calc
      (∑ k : Fin 4, ∫ x : E4, ‖L k x‖ ^ 2) =
          ∑ k : Fin 4, ∫ x : E4, ‖F k x‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ => (hrows k).2.symm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖D (g i) j x‖ ^ 2 := henergy
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J j i x‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => (hjets i j).2
  · intro x
    exact all_coordinates σ hσ (fun j i => J j i x)

private theorem checkedExpected :
  ∀ (σ : Fin 4 → ℝ), (∀ i, |σ i| = 1) →
      (∀ (f : Fin 4 → E4 → ℂ),
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      let J := fun (j i : Fin 4) (x : E4) => D (f i) j x
      let L := fun (k : Fin 4) (x : E4) =>
        ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i * σ j * σ i) • J j i x
      let s := ∏ i : Fin 4, σ i
      (∀ k, Integrable (fun x => ‖L k x‖ ^ 2) volume) ∧
      (∀ i j, Integrable (fun x => ‖J j i x‖ ^ 2) volume) ∧
      (∑ k : Fin 4, ∫ x : E4, ‖L k x‖ ^ 2) =
        (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J j i x‖ ^ 2) ∧
      ∀ x : E4,
        L 0 x = -(∑ i : Fin 4, J i i x) ∧
        L 1 x = (σ 0 * σ 1) • ((J 0 1 x - J 1 0 x) + s • (J 2 3 x - J 3 2 x)) ∧
        L 2 x = (σ 0 * σ 2) • ((J 0 2 x - J 2 0 x) + s • (J 3 1 x - J 1 3 x)) ∧
        L 3 x = (σ 0 * σ 3) • ((J 0 3 x - J 3 0 x) + s • (J 1 2 x - J 2 1 x))) ∧
      ∀ ξ : Fin 4 → ℝ,
        let S := fun (α : Fin 4 → ℂ) (k : Fin 4) =>
          ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i * σ j * σ i * ξ j) • α i
        (∀ α, (∑ k : Fin 4, ‖S α k‖ ^ 2) =
          (∑ j : Fin 4, ξ j ^ 2) * ∑ i : Fin 4, ‖α i‖ ^ 2) ∧
        (ξ ≠ 0 → Function.Injective S) := every_signed_flat_coulomb_system_has_the_exact_complex_gradient_energy

end KnotHolonomy.ProofExecution20261113.OriginalEverySignedFlatCoulombSystemHasTheExactComplexGradientEnergy
