import KnotHolonomy.ProofExecution20261113.OriginalOneFiniteLiftFamilyExcludesTheBadNormalizedSeamAndBoundsItsSquare

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
open KnotHolonomy.ProofExecution20261113.OriginalOneFiniteLiftFamilyExcludesTheBadNormalizedSeamAndBoundsItsSquare

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedOpenCoverGivesAUniformSquareCostForEveryActualPair

universe u

private def residual (b : Fin 4 → E4 → Q) (j : Fin 4)
    (f : E4 → Q) (x : E4) : Q :=
  fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + b j x * f x - f x * b j x

private theorem residual_add (b : Fin 4 → E4 → Q) (j : Fin 4)
    (f g : E4 → Q) (x : E4) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    residual b j (f + g) x = residual b j f x + residual b j g x := by
  unfold residual
  rw [fderiv_add hf hg, add_apply, Pi.add_apply, mul_add, add_mul]
  abel

private theorem residual_smul (b : Fin 4 → E4 → Q) (j : Fin 4)
    (f : E4 → Q) (x : E4) (hf : DifferentiableAt ℝ f x) (r : ℝ) :
    residual b j (r • f) x = r • residual b j f x := by
  have hl : b j x * (r • f) x = r • (b j x * f x) := by
    rw [Pi.smul_apply, mul_smul_comm]
  have hr : (r • f) x * b j x = r • (f x * b j x) := by
    rw [Pi.smul_apply, smul_mul_assoc]
  unfold residual
  rw [fderiv_const_smul hf r, smul_apply, hl, hr, smul_sub, smul_add]

/-- A section is tested only through the prescribed windows. The lifts
need not satisfy any condition on the complements of those windows. -/
private def parallelSpace {X ι : Type u} (U : ι → Set E4)
    (ho : ∀ i, IsOpen (U i)) (B : ι → Fin 4 → E4 → Q)
    (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q) :
    Submodule ℝ (X → Q) where
  carrier := {p | ∃ W : ι → E4 → Q,
    ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
      (∀ j x, x ∈ U i → residual (B i) j (W i) x = 0) ∧
      ∀ x ∈ U i, W i x = A i x (p (π i x))}
  zero_mem' := by
    refine ⟨fun _ _ => 0, ?_⟩
    intro i
    refine ⟨contDiffOn_const, ?_, ?_⟩
    · intro j x _
      simp [residual, fderiv_const_apply]
    · intro x _
      simp
  add_mem' := by
    rintro p q ⟨W, hW⟩ ⟨V, hV⟩
    refine ⟨fun i => W i + V i, ?_⟩
    intro i
    obtain ⟨hw, hw0, hwp⟩ := hW i
    obtain ⟨hv, hv0, hvq⟩ := hV i
    refine ⟨hw.add hv, ?_, ?_⟩
    · intro j x hx
      have hdw : DifferentiableAt ℝ (W i) x :=
        (hw.differentiableOn (by simp)).differentiableAt ((ho i).mem_nhds hx)
      have hdv : DifferentiableAt ℝ (V i) x :=
        (hv.differentiableOn (by simp)).differentiableAt ((ho i).mem_nhds hx)
      rw [residual_add _ _ _ _ _ hdw hdv, hw0 j x hx, hv0 j x hx, add_zero]
    · intro x hx
      change W i x + V i x = A i x (p (π i x) + q (π i x))
      rw [hwp x hx, hvq x hx, map_add]
  smul_mem' := by
    rintro r p ⟨W, hW⟩
    refine ⟨fun i => r • W i, ?_⟩
    intro i
    obtain ⟨hw, hw0, hwp⟩ := hW i
    refine ⟨hw.const_smul r, ?_, ?_⟩
    · intro j x hx
      have hdw : DifferentiableAt ℝ (W i) x :=
        (hw.differentiableOn (by simp)).differentiableAt ((ho i).mem_nhds hx)
      rw [residual_smul _ _ _ _ hdw r, hw0 j x hx, smul_zero]
    · intro x hx
      change r • W i x = A i x (r • p (π i x))
      rw [hwp x hx, map_smul]

/-- The zero competitor controls the scale of any counterexample.
This argument does not require choosing a base point of X. -/
private theorem bad_scale {X : Type u} (S : Submodule ℝ (X → Q))
    (L R : X → Q) (dlt : ℝ) (n : ℕ)
    (hu : ∀ x, ‖L x‖ ≤ 2 ∧ ‖R x‖ ≤ 2)
    (hbad : ¬ ∃ p ∈ S, ∀ x,
      ‖R x * star (L x) - p x‖ ^ 2 ≤ ((n : ℝ) + 1) * dlt) :
    dlt ≤ 16 / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  apply (le_div_iff₀ hn).2
  by_contra! hlarge
  apply hbad
  refine ⟨0, S.zero_mem, ?_⟩
  intro x
  rw [Pi.zero_apply, sub_zero]
  have hb : ‖R x * star (L x)‖ ≤ 4 := by
    rw [norm_mul, Quaternion.norm_star]
    calc
      ‖R x‖ * ‖L x‖ ≤ 2 * 2 :=
        mul_le_mul (hu x).2 (hu x).1 (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  calc
    ‖R x * star (L x)‖ ^ 2 ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = 16 := by norm_num
    _ ≤ ((n : ℝ) + 1) * dlt := by rw [mul_comm]; exact hlarge.le

private theorem vanishing_scale (Δ : ℕ → ℝ)
    (hpos : ∀ n, 0 < Δ n)
    (hupper : ∀ n, Δ n ≤ 16 / ((n : ℝ) + 1)) :
    Tendsto Δ atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 16 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (16 : ℝ)
    simpa only [← mul_div_assoc, mul_one, mul_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (hpos n).le) hupper

/-- The normalization uses the actual infimum distance, only at the
indices at which the alternative gives strict positivity. -/
private theorem scaled_residual (q : Q) (C Δ d : ℝ)
    (hΔ : 0 < Δ) (hd : 0 < d) (hq : ‖q‖ ≤ C * Real.sqrt Δ) :
    ‖d⁻¹ • q‖ ≤ C * Real.sqrt (Δ / d ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  calc
    d⁻¹ * ‖q‖ ≤ d⁻¹ * (C * Real.sqrt Δ) :=
      mul_le_mul_of_nonneg_left hq (inv_pos.mpr hd).le
    _ = C * Real.sqrt (Δ / d ^ 2) := by
      rw [Real.sqrt_div hΔ.le, Real.sqrt_sq hd.le, div_eq_mul_inv]
      ring

theorem one_fixed_open_cover_gives_a_uniform_square_cost_for_every_actual_pair :
    ∀ (X ι : Type u) [Fintype ι] (U : ι → Set E4) (c : ι → E4) (D K : ι → ℝ)
      (B : ι → Fin 4 → E4 → Q),
    (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
      (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ K i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ K i) →
    ∀ (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ x : X, ∃ i, ∃ z ∈ U i, π i z = x) →
    let Rcov := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    let parallelLift := fun (p : X → Q) => ∃ W : ι → E4 → Q,
      ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
        (∀ j x, x ∈ U i → Rcov i j (W i) x = 0) ∧
        (∀ x ∈ U i, W i x = A i x (p (π i x)))
    ∀ C : ι → ℝ, (∀ i, 0 ≤ C i) →
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (L R : X → Q) (dlt : ℝ), 0 < dlt →
      (∀ x, 1 / 2 ≤ ‖L x‖ ∧ ‖L x‖ ≤ 2 ∧ 1 / 2 ≤ ‖R x‖ ∧ ‖R x‖ ≤ 2) →
      let T := fun x => R x * star (L x)
      let F := fun i z => A i z (T (π i z))
      (∀ i z, z ∈ U i → DifferentiableAt ℝ (F i) z ∧
        ∀ j, ‖Rcov i j (F i) z‖ ≤ C i * Real.sqrt dlt) →
      ∃ p : X → Q, parallelLift p ∧ ∀ x, ‖T x - p x‖ ^ 2 ≤ C₀ * dlt := by
  classical
  intro X ι inst U c D K B hwin π A hπ Rcov parallelLift C hC
  let S := parallelSpace U (fun i => (hwin i).2.1) B π A
  have hS : ∀ p, p ∈ S ↔ parallelLift p := fun _ => Iff.rfl
  let good := fun (L R : X → Q) (dlt : ℝ) =>
    let F := fun i z => A i z (R (π i z) * star (L (π i z)))
    ∀ i z, z ∈ U i → DifferentiableAt ℝ (F i) z ∧
      ∀ j, ‖Rcov i j (F i) z‖ ≤ C i * Real.sqrt dlt
  by_contra hfail
  -- Failure at each positive integer gives a sequence on the same space.
  have bad : ∀ n : ℕ, ∃ (L R : X → Q) (dlt : ℝ),
      0 < dlt ∧
      (∀ x, 1 / 2 ≤ ‖L x‖ ∧ ‖L x‖ ≤ 2 ∧ 1 / 2 ≤ ‖R x‖ ∧ ‖R x‖ ≤ 2) ∧
      good L R dlt ∧
      ¬ ∃ p ∈ S, ∀ x,
        ‖R x * star (L x) - p x‖ ^ 2 ≤ ((n : ℝ) + 1) * dlt := by
    intro n
    by_contra hnone
    apply hfail
    refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
    intro L R dlt hpos hb T F hF
    by_contra hmissing
    apply hnone
    refine ⟨L, R, dlt, hpos, hb, hF, ?_⟩
    rintro ⟨p, hp, he⟩
    exact hmissing ⟨p, (hS p).mp hp, he⟩
  choose L R Δ hseq using bad
  have hpos : ∀ n, 0 < Δ n := fun n => (hseq n).1
  have hu : ∀ n x, ‖L n x‖ ≤ 2 ∧ ‖R n x‖ ≤ 2 := by
    intro n x
    obtain ⟨_, hl, _, hr⟩ := (hseq n).2.1 x
    exact ⟨hl, hr⟩
  have hl : ∀ n x, 1 / 2 ≤ ‖L n x‖ ∧ 1 / 2 ≤ ‖R n x‖ := by
    intro n x
    obtain ⟨hl, _, hr, _⟩ := (hseq n).2.1 x
    exact ⟨hl, hr⟩
  have hlim : Tendsto Δ atTop (𝓝 0) := by
    apply vanishing_scale Δ hpos
    intro n
    exact bad_scale S (L n) (R n) (Δ n) n (hu n) (hseq n).2.2.2
  let T := fun n x => R n x * star (L n x)
  let d := fun n => sInf {r : ℝ | 0 ≤ r ∧ ∃ P ∈ S, ∀ x, ‖T n x - P x‖ ≤ r}
  -- Apply the sequential estimate directly. Its conditional input is
  -- filled below with the original charts and no sampling error.
  obtain ⟨P, hp, M, _, he, _⟩ :=
    one_finite_lift_family_excludes_the_bad_normalized_seam_and_bounds_its_square
      X S L R Δ hpos hu hl hlim (by
        intro t _ht hd hratio
        refine ⟨id, strictMono_id, ι, inst, U, c, D, K, B, hwin, U, π, A,
          fun _ => ⟨Set.Subset.rfl, subset_closure⟩, hπ, hS, ?_⟩
        let Y := fun i n z => A i z (T (t n) (π i z))
        let a := fun i n => C i * Real.sqrt (Δ (t n) / d (t n) ^ 2)
        refine ⟨Y, a, fun _ => 0, tendsto_const_nhds, fun _ => zero_le_one, ?_, ?_⟩
        · intro n i z _
          change ‖(d (t n))⁻¹ • (Y i n z - Y i n z)‖ ≤ (0 : ℝ)
          simp
        · intro i
          refine ⟨fun _ => mul_nonneg (hC i) (Real.sqrt_nonneg _), ?_, ?_⟩
          · simpa only [Real.sqrt_zero, mul_zero] using hratio.sqrt.const_mul (C i)
          · intro n x hx
            have hjet := (hseq (t n)).2.2.1 i x hx
            refine ⟨hjet.1, ?_⟩
            intro j
            exact scaled_residual (Rcov i j (Y i n) x) (C i) (Δ (t n)) (d (t n))
              (hpos (t n)) (hd n) (hjet.2 j))
  obtain ⟨n, hn⟩ := exists_nat_gt M
  apply (hseq n).2.2.2
  refine ⟨P n, (hp n).1, ?_⟩
  intro x
  have hM : M ≤ (n : ℝ) + 1 := by linarith
  exact (he n x).trans (mul_le_mul_of_nonneg_right hM (hpos n).le)

private theorem checkedExpected :
  ∀ (X ι : Type u) [Fintype ι] (U : ι → Set E4) (c : ι → E4) (D K : ι → ℝ)
      (B : ι → Fin 4 → E4 → Q),
    (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
      (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ K i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ K i) →
    ∀ (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ x : X, ∃ i, ∃ z ∈ U i, π i z = x) →
    let Rcov := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    let parallelLift := fun (p : X → Q) => ∃ W : ι → E4 → Q,
      ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
        (∀ j x, x ∈ U i → Rcov i j (W i) x = 0) ∧
        (∀ x ∈ U i, W i x = A i x (p (π i x)))
    ∀ C : ι → ℝ, (∀ i, 0 ≤ C i) →
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (L R : X → Q) (dlt : ℝ), 0 < dlt →
      (∀ x, 1 / 2 ≤ ‖L x‖ ∧ ‖L x‖ ≤ 2 ∧ 1 / 2 ≤ ‖R x‖ ∧ ‖R x‖ ≤ 2) →
      let T := fun x => R x * star (L x)
      let F := fun i z => A i z (T (π i z))
      (∀ i z, z ∈ U i → DifferentiableAt ℝ (F i) z ∧
        ∀ j, ‖Rcov i j (F i) z‖ ≤ C i * Real.sqrt dlt) →
      ∃ p : X → Q, parallelLift p ∧ ∀ x, ‖T x - p x‖ ^ 2 ≤ C₀ * dlt := one_fixed_open_cover_gives_a_uniform_square_cost_for_every_actual_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedOpenCoverGivesAUniformSquareCostForEveryActualPair
