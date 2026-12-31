import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedLoadAndCorrectionFixTheWholeZeroSlice
import KnotHolonomy.ProofExecution20261113.OriginalOneQuadraticZeroRotatesThroughTheEntirePhysicalCircle

noncomputable section
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSurjectiveCorrectedSliceRotatesItsWholeQuadraticDisk

universe u

private theorem source_projection
    {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (R : A →L[ℝ] A)
    (hfour : ∀ x, R (R (R (R x))) = x)
    (hfix : ∀ x, R (R x) = x → R x = x) :
    let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ A - R.comp R);
    let J := R.comp P;
    ∀ x, P (P x) = P x ∧ P (R x) = J x := by
  intro P J x
  have hp (v : A) : P v = (1 / 2 : ℝ) • (v - R (R v)) := rfl
  have hneg : R (R (P x)) = -P x := by
    rw [hp, map_smul, map_sub, map_smul, map_sub, hfour]
    (module)
  have hres : R (x - P x) = x - P x := by
    apply hfix
    rw [map_sub, map_sub, hneg, hp]
    (module)
  have hzero : P (x - P x) = 0 := by
    rw [hp (x - P x), hres, hres, sub_self, smul_zero]
  have hid : P (P x) = P x := by
    rw [map_sub] at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hmove : R x - R (P x) = x - P x := by
    rw [← map_sub, hres]
  have hcomm : P (R (P x)) = R (P x) := by
    rw [hp (R (P x)), hneg, map_neg]
    (module)
  refine ⟨hid, ?_⟩
  have hz : P (R x - R (P x)) = 0 := by rw [hmove, hzero]
  rw [map_sub, hcomm] at hz
  exact sub_eq_zero.mp hz

private theorem correction_on_slice
    {A B S Z : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [AddCommGroup Z] [Module ℝ Z]
    (i : A → S) (L : S →L[ℝ] B) (P' J' : S →L[ℝ] S)
    (R P J : A →L[ℝ] A) (ι : B →ₗ[ℝ] Z) (U Q : Z →ₗ[ℝ] Z)
    (hs : ∀ x, P (P x) = P x ∧ P (R x) = J x)
    (hp : ∀ x, P' (i x) = i (P x))
    (hj : ∀ x, J' (i x) = i (J x))
    (hkill : ∀ v, P' v = 0 → L v = 0)
    (hq : ∀ v, ι (L (P' v)) = Q (ι (L v)))
    (hk : ∀ v, ι (L (J' v)) = (U.comp Q) (ι (L v))) :
    ∀ x, ι (L (i (R x))) = U (ι (L (i x))) := by
  have hfactor (a : A) : L (i a) = L (i (P a)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hkill
    rw [map_sub, hp, hp, (hs a).1, sub_self]
  intro x
  have hfull : Q (ι (L (i x))) = ι (L (i x)) := by
    rw [← hq, hp, ← hfactor x]
  calc
    ι (L (i (R x))) = ι (L (i (P (R x)))) := by rw [hfactor (R x)]
    _ = ι (L (J' (i x))) := by rw [(hs x).2, hj]
    _ = U (Q (ι (L (i x)))) := hk (i x)
    _ = U (ι (L (i x))) := by rw [hfull]

private theorem doubled_angle_unit (w : ℂ) (hw : ‖w‖ = 1) :
    (w*w).re ^ 2 + (w*w).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (w * w)
  rw [norm_mul, hw, one_mul, one_pow] at h
  simpa only [Complex.normSq_apply, pow_two] using h

theorem the_surjective_corrected_slice_rotates_its_whole_quadratic_disk :
∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
  let V := WithLp 2 (A × ℝ);
  let i := fun a : A => WithLp.toLp 2 (a, (0 : ℝ));
  ∀ (T₀ : A →L[ℝ] B) (D L : V →L[ℝ] B) (P' J' : V →L[ℝ] V)
    (R : A →L[ℝ] A) (Λ : B →L[ℝ] ℝ) (c : B),
    let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ A - R.comp R);
    let J := R.comp P;
    0 < Λ c → (∀ x, Λ (T₀ x) = 0) →
    (∀ v, D v = T₀ (WithLp.ofLp v).1 + (WithLp.ofLp v).2 • c) →
    (∀ v, Λ (L v) = 0) →
    (∀ v, P' v = i (P (WithLp.ofLp v).1)) →
    (∀ v, J' v = i (J (WithLp.ofLp v).1)) →
    (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) →
    Function.Surjective (D + L) → Module.finrank ℝ (D + L).ker = 2 →
    ∀ (Z : Type u) [AddCommGroup Z] [Module ℝ Z] (ι : B →ₗ[ℝ] Z)
      (U : Z →ₗ[ℝ] Z) (B₂ : A →L[ℝ] A →L[ℝ] B),
    let Q := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    Function.Injective ι →
    (∀ x, R (R (R (R x))) = x) →
    (∀ x, R (R x) = x → R x = x) →
    (∀ x z, Λ (B₂ x z) = 0) →
    (∀ x z, B₂ x z = B₂ z x) →
    (∀ x, ι (T₀ (R x)) = U (ι (T₀ x))) →
    (∀ x z, ι (B₂ (R x) (R z)) = U (ι (B₂ x z))) →
    (∀ v, P' v = 0 → L v = 0) →
    (∀ v, ι (L (P' v)) = Q (ι (L v))) →
    (∀ v, ι (L (J' v)) = K (ι (L v))) →
    ∃ T : A →L[ℝ] B, (∀ a, T a = (D + L) (i a)) ∧
    (∀ a, T a = T₀ a + L (i a)) ∧
    T.range = Λ.ker ∧ Module.finrank ℝ T.ker = 2 ∧
    (∀ a, T a = 0 → P a = a ∧ T (J a) = 0) ∧
    (∃ e : T.ker ≃ₗ[ℝ] (D + L).ker, ∀ a, (e a).val = i a.val) ∧
    ∀ (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    ∀ b : ℝ,
    let F := fun x => T x + b • B₂ x x;
    F 0 = 0 ∧ (∀ x, Λ (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F T 0 ∧
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, F x = 0 → F (ρ w x) = 0) ∧
    ∀ (U₀ : Set A), IsOpen U₀ → 0 ∈ U₀ →
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set A) (ε : NNReal) (ξ : ℂ → A), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) := by
  intro A B _ _ _ _ _ _ V i T₀ D L P' J' R Λ c P J hpos h₀ hD hL hP hJ hstable hsur hdim
    Z _ _ ι U B₂ Q K hi hfour hfix hker hsym ht₀ hb hkill hq hk
  obtain ⟨T, hT, hsum, hrange, hdimT, hstableT, he, hdisk⟩ :=
    OriginalTheSelectedLoadAndCorrectionFixTheWholeZeroSlice.the_selected_load_and_correction_fix_the_whole_zero_slice
      A B T₀ D L P' J' P J Λ c hpos h₀ hD hL hP hJ hstable hsur hdim
  have hc : ∀ x, ι (L (i (R x))) = U (ι (L (i x))) :=
    correction_on_slice i L P' J' R P J ι U Q (source_projection R hfour hfix)
      (fun x => hP (i x)) (fun x => hJ (i x)) hkill hq hk
  have ht (x : A) : ι (T (R x)) = U (ι (T x)) := by
    rw [hsum, hsum, map_add ι, map_add ι, map_add U, ht₀, hc]
  refine ⟨T, hT, hsum, hrange, hdimT, hstableT, he, ?_⟩
  intro ρ hcont hmul hform b F
  obtain ⟨hzero, hscalar, hdiff, hderiv, hrot⟩ :=
    OriginalOneQuadraticZeroRotatesThroughTheEntirePhysicalCircle.one_quadratic_zero_rotates_through_the_entire_physical_circle
      A B Z R T B₂ Λ ι U hi hfour hfix hrange hker hsym ht hb b
  have horbit (w : ℂ) (hw : ‖w‖ = 1) (x : A) (hx : F x = 0) : F (ρ w x) = 0 := by
    rw [hform w hw x]
    exact hrot x hx _ _ (doubled_angle_unit w hw)
  refine ⟨hzero, hscalar, hdiff, hderiv, horbit, ?_⟩
  intro U₀ hopen hmem
  exact hdisk ρ hcont hmul hform F hscalar hzero hdiff hderiv U₀ hopen hmem
    (fun w hw x _ hx _ => horbit w hw x hx)

private theorem checkedExpected :
  ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
  let V := WithLp 2 (A × ℝ);
  let i := fun a : A => WithLp.toLp 2 (a, (0 : ℝ));
  ∀ (T₀ : A →L[ℝ] B) (D L : V →L[ℝ] B) (P' J' : V →L[ℝ] V)
    (R : A →L[ℝ] A) (Λ : B →L[ℝ] ℝ) (c : B),
    let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ A - R.comp R);
    let J := R.comp P;
    0 < Λ c → (∀ x, Λ (T₀ x) = 0) →
    (∀ v, D v = T₀ (WithLp.ofLp v).1 + (WithLp.ofLp v).2 • c) →
    (∀ v, Λ (L v) = 0) →
    (∀ v, P' v = i (P (WithLp.ofLp v).1)) →
    (∀ v, J' v = i (J (WithLp.ofLp v).1)) →
    (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) →
    Function.Surjective (D + L) → Module.finrank ℝ (D + L).ker = 2 →
    ∀ (Z : Type u) [AddCommGroup Z] [Module ℝ Z] (ι : B →ₗ[ℝ] Z)
      (U : Z →ₗ[ℝ] Z) (B₂ : A →L[ℝ] A →L[ℝ] B),
    let Q := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    Function.Injective ι →
    (∀ x, R (R (R (R x))) = x) →
    (∀ x, R (R x) = x → R x = x) →
    (∀ x z, Λ (B₂ x z) = 0) →
    (∀ x z, B₂ x z = B₂ z x) →
    (∀ x, ι (T₀ (R x)) = U (ι (T₀ x))) →
    (∀ x z, ι (B₂ (R x) (R z)) = U (ι (B₂ x z))) →
    (∀ v, P' v = 0 → L v = 0) →
    (∀ v, ι (L (P' v)) = Q (ι (L v))) →
    (∀ v, ι (L (J' v)) = K (ι (L v))) →
    ∃ T : A →L[ℝ] B, (∀ a, T a = (D + L) (i a)) ∧
    (∀ a, T a = T₀ a + L (i a)) ∧
    T.range = Λ.ker ∧ Module.finrank ℝ T.ker = 2 ∧
    (∀ a, T a = 0 → P a = a ∧ T (J a) = 0) ∧
    (∃ e : T.ker ≃ₗ[ℝ] (D + L).ker, ∀ a, (e a).val = i a.val) ∧
    ∀ (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    ∀ b : ℝ,
    let F := fun x => T x + b • B₂ x x;
    F 0 = 0 ∧ (∀ x, Λ (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F T 0 ∧
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, F x = 0 → F (ρ w x) = 0) ∧
    ∀ (U₀ : Set A), IsOpen U₀ → 0 ∈ U₀ →
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set A) (ε : NNReal) (ξ : ℂ → A), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) := the_surjective_corrected_slice_rotates_its_whole_quadratic_disk.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSurjectiveCorrectedSliceRotatesItsWholeQuadraticDisk
