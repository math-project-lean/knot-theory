import KnotHolonomy.ProofExecution20261113.OriginalSurjectivityOnTheScalarKernelRulesOutTheSecondHarmonic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalSurjectivityOnTheScalarKernelRulesOutTheSecondHarmonic

namespace KnotHolonomy.ProofExecution20261113.OriginalOneInvariantQuadraticRadiusControlsEveryCutoffRotation

universe u

section

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

-- The two cross terms cancel even if the moving vectors are not orthogonal.
private theorem moving_energy (v w : X) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ‖c • v + s • w‖ ^ 2 + ‖c • w - s • v‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm v w]
  calc
    _ = (c ^ 2 + s ^ 2) * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by ring
    _ = _ := by rw [h, one_mul]

private theorem invariant_radius
    (R : X →L[ℝ] X) (hfour : ∀ x, R (R (R (R x))) = x) :
    let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
    let J := R.comp P;
    let act := fun (c s : ℝ) (x : X) => x - P x + c • P x + s • J x;
    let d := fun x : X => ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 + ‖J x‖ ^ 2;
    ∀ x c s, c ^ 2 + s ^ 2 = 1 → d (act c s x) = d x := by
  intro P J act d x c s hcs
  have hP (y : X) : P y = (1 / 2 : ℝ) • (y - R (R y)) := rfl
  have hJ (y : X) : J y = R (P y) := rfl
  have hneg : R (R (P x)) = -P x := by
    rw [hP x, map_smul, map_sub, map_smul, map_sub, hfour]
    (module)
  have hpp : P (P x) = P x := by
    rw [hP (P x), hneg]
    (module)
  have hpj : P (J x) = J x := by
    rw [hJ x, hP (R (P x)), hneg, map_neg]
    (module)
  have hpa : P (act c s x) = c • P x + s • J x := by
    dsimp only [act]
    rw [map_add, map_add, map_sub, map_smul, map_smul, hpp, hpj, sub_self, zero_add]
  have hja : J (act c s x) = c • J x - s • P x := by
    rw [hJ, hpa, map_add, map_smul, map_smul, hJ x, hneg, smul_neg, sub_eq_add_neg]
  have hfixed : act c s x - P (act c s x) = x - P x := by
    rw [hpa]
    dsimp only [act]
    abel
  dsimp only [d]
  rw [hfixed, hpa, hja, add_assoc, moving_energy _ _ _ _ hcs, add_assoc]

-- The original norm is controlled without an isometry assumption on R.
private theorem smooth_radius_cutoff
    (P J : X →L[ℝ] X) (r : ℝ) (hr : 0 < r) :
    let d := fun x : X => ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 + ‖J x‖ ^ 2;
    let χ := fun x : X => Real.smoothTransition (2 - 4 * d x / r ^ 2);
    ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧ (∀ x, r ≤ ‖x‖ → χ x = 0) := by
  intro d χ
  have hd : ContDiff ℝ ∞ d := by
    have hp : ContDiff ℝ ∞ P := P.contDiff
    have hj : ContDiff ℝ ∞ J := J.contDiff
    have hf : ContDiff ℝ ∞ (fun x => x - P x) := contDiff_id.sub hp
    exact ((hf.norm_sq ℝ).add (hp.norm_sq ℝ)).add (hj.norm_sq ℝ)
  let t := fun x : X => 2 - 4 * d x / r ^ 2
  have ht : ContDiff ℝ ∞ t :=
    contDiff_const.sub ((contDiff_const.mul hd).div_const (r ^ 2))
  refine ⟨Real.smoothTransition.contDiff.comp ht, ?_, ?_, ?_⟩
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · have ht0 : 1 < t 0 := by
      norm_num [t, d]
    have he : ∀ᶠ x in 𝓝 (0 : X), 1 < t x :=
      (ht.continuous.tendsto 0).eventually (eventually_gt_nhds ht0)
    exact he.mono fun x hx => Real.smoothTransition.one_of_one_le hx.le
  · intro x hx
    have htri : ‖x‖ ≤ ‖x - P x‖ + ‖P x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - P x) (P x)
    have hs := pow_le_pow_left₀ hr.le (hx.trans htri) 2
    have hbound : 2 * r ^ 2 ≤ 4 * d x := by
      dsimp only [d]
      nlinarith [sq_nonneg (‖x - P x‖ - ‖P x‖), sq_nonneg ‖J x‖]
    exact Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((le_div_iff₀ (pow_pos hr 2)).mpr hbound))

end

theorem one_invariant_quadratic_radius_controls_every_cutoff_rotation :
∀ (X Y Z : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (Tcorr : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  Tcorr.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x, ι (Tcorr (R x)) = U (ι (Tcorr x))) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
  let K := U.comp Q;
  let rot := fun (c s : ℝ) (z : Z) => z - Q z + c • Q z + s • K z;
  let act := fun (c s : ℝ) (x : X) => x - P x + c • P x + s • J x;
  let d := fun x : X => ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 + ‖J x‖ ^ 2;
  ∀ (L : X →L[ℝ] Y), (∀ x, ι (L (R x)) = U (ι (L x))) →
  ∀ r : ℝ, 0 < r →
  ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
    (∀ x, r ≤ ‖x‖ → χ x = 0) ∧
    (∀ x c s, c ^ 2 + s ^ 2 = 1 →
      d (act c s x) = d x ∧ χ (act c s x) = χ x) ∧
    ∀ b : ℝ,
      let g := fun x => Tcorr x + b • B x x - (1 - χ x) • L x;
      ∀ x c s, c ^ 2 + s ^ 2 = 1 →
        ι (g (act c s x)) = rot c s (ι (g x)) ∧ (g x = 0 → g (act c s x) = 0) := by
  intro X Y Z _ _ _ _ _ _ R Tcorr B Λ ι U hi hfour hfix hrange hker hsym ht hb
    P J Q K rot act d L hL r hr
  let χ := fun x : X => Real.smoothTransition (2 - 4 * d x / r ^ 2)
  obtain ⟨hdiff, hmem, hone, hzero⟩ := smooth_radius_cutoff P J r hr
  have hinv : ∀ x c s, c ^ 2 + s ^ 2 = 1 →
      d (act c s x) = d x ∧ χ (act c s x) = χ x := by
    intro x c s hcs
    have hd : d (act c s x) = d x := invariant_radius R hfour x c s hcs
    refine ⟨hd, ?_⟩
    dsimp only [χ]
    rw [hd]
  refine ⟨χ, hdiff, hmem, hone, hzero, hinv, ?_⟩
  have hrot := (surjectivity_on_the_scalar_kernel_rules_out_the_second_harmonic
    X Y Z R Tcorr B Λ ι U hi hfour hfix hrange hker hsym ht hb).2.2
  have hLP (x : X) : ι (L (P x)) = Q (ι (L x)) := by
    have hp : P x = (1 / 2 : ℝ) • (x - R (R x)) := rfl
    have hq (z : Z) : Q z = (1 / 2 : ℝ) • (z - U (U z)) := rfl
    rw [hq, hp, map_smul L, map_sub L, map_smul ι, map_sub ι, hL, hL]
  have hLJ (x : X) : ι (L (J x)) = K (ι (L x)) := by
    have hj : J x = R (P x) := rfl
    have hk (z : Z) : K z = U (Q z) := rfl
    rw [hk, hj, hL, hLP]
  intro b g x c s hcs
  let A : Z →ₗ[ℝ] Z := (LinearMap.id : Z →ₗ[ℝ] Z) - Q + c • Q + s • K
  have hpair : ι (Tcorr (act c s x)) = A (ι (Tcorr x)) ∧
      ι (B (act c s x) (act c s x)) = A (ι (B x x)) := hrot x c s hcs
  have hlin : ι (L (act c s x)) = A (ι (L x)) := by
    have ha (z : Z) : A z = z - Q z + c • Q z + s • K z := rfl
    dsimp only [act]
    rw [ha, map_add L, map_add L, map_sub L, map_smul L, map_smul L,
      map_add ι, map_add ι, map_sub ι, map_smul ι, map_smul ι, hLP, hLJ]
  have hg : ι (g (act c s x)) = A (ι (g x)) := by
    dsimp only [g]
    rw [(hinv x c s hcs).2, map_sub ι, map_add ι, map_smul ι, map_smul ι,
      hpair.1, hpair.2, hlin, map_sub ι, map_add ι, map_smul ι, map_smul ι,
      map_sub A, map_add A, map_smul A, map_smul A]
  refine ⟨hg, ?_⟩
  intro hx
  apply hi
  rw [hg, hx, map_zero, map_zero]

private theorem checkedExpected :
  ∀ (X Y Z : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (Tcorr : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  Tcorr.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x, ι (Tcorr (R x)) = U (ι (Tcorr x))) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
  let K := U.comp Q;
  let rot := fun (c s : ℝ) (z : Z) => z - Q z + c • Q z + s • K z;
  let act := fun (c s : ℝ) (x : X) => x - P x + c • P x + s • J x;
  let d := fun x : X => ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 + ‖J x‖ ^ 2;
  ∀ (L : X →L[ℝ] Y), (∀ x, ι (L (R x)) = U (ι (L x))) →
  ∀ r : ℝ, 0 < r →
  ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
    (∀ x, r ≤ ‖x‖ → χ x = 0) ∧
    (∀ x c s, c ^ 2 + s ^ 2 = 1 →
      d (act c s x) = d x ∧ χ (act c s x) = χ x) ∧
    ∀ b : ℝ,
      let g := fun x => Tcorr x + b • B x x - (1 - χ x) • L x;
      ∀ x c s, c ^ 2 + s ^ 2 = 1 →
        ι (g (act c s x)) = rot c s (ι (g x)) ∧ (g x = 0 → g (act c s x) = 0) := one_invariant_quadratic_radius_controls_every_cutoff_rotation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneInvariantQuadraticRadiusControlsEveryCutoffRotation
