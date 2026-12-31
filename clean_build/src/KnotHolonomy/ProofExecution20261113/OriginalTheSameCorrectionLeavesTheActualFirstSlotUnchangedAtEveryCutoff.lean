import KnotHolonomy.ProofExecution20261113.OriginalTheTimeZeroCorrectionHasOneCompactCutoffBandAndOneZeroDisk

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCorrectionLeavesTheActualFirstSlotUnchangedAtEveryCutoff

universe u

theorem the_same_correction_leaves_the_actual_first_slot_unchanged_at_every_cutoff :
∀ (X Y Z : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [AddCommGroup Z] [Module ℝ Z]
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
  ∀ (ρ : ℂ → X →L[ℝ] X),
    Continuous (fun p : Circle × X => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ Tcorr.ker = 2 →
    (∀ x, Tcorr x = 0 → P x = x ∧ Tcorr (J x) = 0) →
    Module.finrank ℝ (Y ⧸ Tcorr.range) = 1 →
    ∀ (T : X →L[ℝ] Y) (L : WithLp 2 (X × ℝ) →L[ℝ] Y),
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ x, Tcorr x = T x + L (WithLp.toLp 2 (x, (0 : ℝ)))) →
    ∀ (V₀ : Type u) [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] (q : Y →L[ℝ] V₀),
    (∀ x z, q (B x z) = 0) → (∀ v, q (L v) = 0) →
    ∀ b : ℝ,
    let F := fun x => Tcorr x + b • B x x;
    F 0 = 0 ∧ (∀ x, Λ (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F Tcorr 0 ∧
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, F x = 0 → F (ρ w x) = 0) ∧
    ∃ e : Tcorr.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : X →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set X) (ε : NNReal) (ξ : ℂ → X), IsOpen V ∧ 0 ∈ V ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) ∧
          ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : X) r ⊆ V ∧
            ∀ χ : X → ℝ, Continuous χ → (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
              let g := fun x => T x + b • B x x + χ x • L (WithLp.toLp 2 (x, (0 : ℝ)));
              (∀ x, q (g x) = q (T x)) ∧ (∀ x, g x = 0 → q (T x) = 0) ∧
              IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = T x + b • B x x) := by
  intro X Y Z _ _ _ _ _ _ _ _ R Tcorr B Λ ι U hi hfour hfix hrange hker hsym ht hb P J
    ρ hcont hmul hform hdim hstable hcodim T L hL hsum V₀ _ _ q hqB hqL b F
  obtain ⟨hzero, hscalar, hdiff, hderiv, horbit, e, he, κ, hk, hκ, V, ε, ξ, ho, hv, hε,
      hξ, hξ0, hgraph, hinv, heq, r, hr, hsub, hband⟩ :=
    OriginalTheTimeZeroCorrectionHasOneCompactCutoffBandAndOneZeroDisk.the_time_zero_correction_has_one_compact_cutoff_band_and_one_zero_disk
      X Y Z R Tcorr B Λ ι U hi hfour hfix hrange hker hsym ht hb
      ρ hcont hmul hform hdim hstable hcodim T L hL hsum b
  refine ⟨hzero, hscalar, hdiff, hderiv, horbit, e, he, κ, hk, hκ, V, ε, ξ, ho, hv, hε,
    hξ, hξ0, hgraph, hinv, heq, r, hr, hsub, ?_⟩
  intro χ hχ hI g
  have hfirst (x : X) : q (g x) = q (T x) := by
    simp only [g, map_add, map_smul, hqB, hqL, smul_zero, add_zero]
  refine ⟨hfirst, ?_, hband χ hχ hI⟩
  intro x hx
  rw [← hfirst x, hx, map_zero]

private theorem checkedExpected :
  ∀ (X Y Z : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [AddCommGroup Z] [Module ℝ Z]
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
  ∀ (ρ : ℂ → X →L[ℝ] X),
    Continuous (fun p : Circle × X => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ Tcorr.ker = 2 →
    (∀ x, Tcorr x = 0 → P x = x ∧ Tcorr (J x) = 0) →
    Module.finrank ℝ (Y ⧸ Tcorr.range) = 1 →
    ∀ (T : X →L[ℝ] Y) (L : WithLp 2 (X × ℝ) →L[ℝ] Y),
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ x, Tcorr x = T x + L (WithLp.toLp 2 (x, (0 : ℝ)))) →
    ∀ (V₀ : Type u) [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] (q : Y →L[ℝ] V₀),
    (∀ x z, q (B x z) = 0) → (∀ v, q (L v) = 0) →
    ∀ b : ℝ,
    let F := fun x => Tcorr x + b • B x x;
    F 0 = 0 ∧ (∀ x, Λ (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F Tcorr 0 ∧
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, F x = 0 → F (ρ w x) = 0) ∧
    ∃ e : Tcorr.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : X →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set X) (ε : NNReal) (ξ : ℂ → X), IsOpen V ∧ 0 ∈ V ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) ∧
          ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : X) r ⊆ V ∧
            ∀ χ : X → ℝ, Continuous χ → (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
              let g := fun x => T x + b • B x x + χ x • L (WithLp.toLp 2 (x, (0 : ℝ)));
              (∀ x, q (g x) = q (T x)) ∧ (∀ x, g x = 0 → q (T x) = 0) ∧
              IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = T x + b • B x x) := the_same_correction_leaves_the_actual_first_slot_unchanged_at_every_cutoff.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCorrectionLeavesTheActualFirstSlotUnchangedAtEveryCutoff
