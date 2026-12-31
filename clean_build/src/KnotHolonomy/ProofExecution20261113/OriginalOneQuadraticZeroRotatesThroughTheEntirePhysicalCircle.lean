import KnotHolonomy.ProofExecution20261113.OriginalSurjectivityOnTheScalarKernelRulesOutTheSecondHarmonic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.ProofExecution20261113.OriginalSurjectivityOnTheScalarKernelRulesOutTheSecondHarmonic

namespace KnotHolonomy.ProofExecution20261113.OriginalOneQuadraticZeroRotatesThroughTheEntirePhysicalCircle

universe u

private theorem diagonal_at_zero
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X →L[ℝ] X →L[ℝ] Y) :
    HasFDerivAt (fun x => B x x) (0 : X →L[ℝ] Y) 0 := by
  have hid : HasFDerivAt (fun x : X => x) (ContinuousLinearMap.id ℝ X) 0 :=
    (ContinuousLinearMap.id ℝ X).hasFDerivAt
  refine ((B.hasFDerivAt (x := 0)).clm_apply hid).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change B 0 x + B x 0 = 0
  rw [map_zero B, map_zero, _root_.zero_apply, add_zero]

theorem one_quadratic_zero_rotates_through_the_entire_physical_circle :
∀ (X Y Z : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  T.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x, ι (T (R x)) = U (ι (T x))) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  ∀ b : ℝ,
    let F := fun x => T x + b • B x x;
    F 0 = 0 ∧ (∀ x, Λ (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F T 0 ∧
    ∀ x, F x = 0 → ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      F (x - P x + c • P x + s • J x) = 0 := by
  intro X Y Z _ _ _ _ _ _ R T B Λ ι U hi hfour hfix hrange hker hsym ht hb P J b F
  have hrot := (surjectivity_on_the_scalar_kernel_rules_out_the_second_harmonic
    X Y Z R T B Λ ι U hi hfour hfix hrange hker hsym ht hb).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [F, map_zero, smul_zero, add_zero]
  · intro x
    have hmem : T x ∈ T.range := ⟨x, rfl⟩
    rw [hrange] at hmem
    have hx : Λ (T x) = 0 := hmem
    dsimp only [F]
    rw [map_add, hx, map_smul, hker, smul_zero, add_zero]
  · have hd : ContDiffAt ℝ 1 (fun x => B x x) 0 :=
      B.contDiff.contDiffAt.clm_apply contDiffAt_id
    exact T.contDiff.contDiffAt.add (hd.const_smul b)
  · have hd : HasFDerivAt (fun x => b • B x x) (0 : X →L[ℝ] Y) 0 := by
      refine ((diagonal_at_zero B).const_smul b).congr_fderiv ?_
      exact smul_zero b
    exact (T.hasFDerivAt.add hd).congr_fderiv (add_zero T)
  · intro x hx c s hcs
    let Q := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
    let K := U.comp Q
    let rot : Z →ₗ[ℝ] Z := (LinearMap.id : Z →ₗ[ℝ] Z) - Q + c • Q + s • K
    let a := x - P x + c • P x + s • J x
    have h : ι (T a) = rot (ι (T x)) ∧ ι (B a a) = rot (ι (B x x)) :=
      hrot x c s hcs
    apply hi
    calc
      ι (F a) = rot (ι (F x)) := by
        dsimp only [F]
        rw [map_add, map_smul, h.1, h.2, map_add ι, map_smul ι, map_add rot, map_smul rot]
      _ = ι 0 := by rw [hx, map_zero, map_zero]

private theorem checkedExpected :
  ∀ (X Y Z : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  T.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x, ι (T (R x)) = U (ι (T x))) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  ∀ b : ℝ,
    let F := fun x => T x + b • B x x;
    F 0 = 0 ∧ (∀ x, Λ (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F T 0 ∧
    ∀ x, F x = 0 → ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      F (x - P x + c • P x + s • J x) = 0 := one_quadratic_zero_rotates_through_the_entire_physical_circle.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneQuadraticZeroRotatesThroughTheEntirePhysicalCircle
