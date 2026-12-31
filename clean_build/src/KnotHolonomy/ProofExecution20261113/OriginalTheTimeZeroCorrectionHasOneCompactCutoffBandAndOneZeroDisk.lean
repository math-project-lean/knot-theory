import KnotHolonomy.ProofExecution20261113.OriginalOneCompactCorrectionControlsTheWholeCutoffBand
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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTimeZeroCorrectionHasOneCompactCutoffBandAndOneZeroDisk

universe u

private theorem positive_load_of_codimension_one
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : X →L[ℝ] Y) (Λ : Y →L[ℝ] ℝ)
    (hrange : S.range = Λ.ker) (hcodim : Module.finrank ℝ (Y ⧸ S.range) = 1) :
    ∃ c : Y, 0 < Λ c := by
  have : Nontrivial (Y ⧸ S.range) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) hcodim
  obtain ⟨z, hz⟩ := exists_ne (0 : Y ⧸ S.range)
  obtain ⟨y, rfl⟩ := S.range.mkQ_surjective z
  have hy : Λ y ≠ 0 := by
    intro h
    apply hz
    apply (Submodule.Quotient.mk_eq_zero S.range).mpr
    rw [hrange]
    exact h
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · exact ⟨-y, by rw [map_neg]; exact neg_pos.mpr hneg⟩
  · exact ⟨y, hpos⟩

private theorem doubled_angle_unit (w : ℂ) (hw : ‖w‖ = 1) :
    (w*w).re ^ 2 + (w*w).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (w * w)
  rw [norm_mul, hw, one_mul, one_pow] at h
  simpa only [Complex.normSq_apply, pow_two] using h

theorem the_time_zero_correction_has_one_compact_cutoff_band_and_one_zero_disk :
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
              IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = T x + b • B x x) := by
  intro X Y Z _ _ _ _ _ _ _ _ R Tcorr B Λ ι U hi hfour hfix hrange hker hsym ht hb P J
    ρ hcont hmul hform hdim hstable hcodim T L hL hsum b F
  obtain ⟨hzero, hscalar, hdiff, hderiv, hrot⟩ :=
    OriginalOneQuadraticZeroRotatesThroughTheEntirePhysicalCircle.one_quadratic_zero_rotates_through_the_entire_physical_circle
      X Y Z R Tcorr B Λ ι U hi hfour hfix hrange hker hsym ht hb b
  have horbit (w : ℂ) (hw : ‖w‖ = 1) (x : X) (hx : F x = 0) : F (ρ w x) = 0 := by
    rw [hform w hw x]
    exact hrot x hx _ _ (doubled_angle_unit w hw)
  obtain ⟨c, hpos⟩ := positive_load_of_codimension_one Tcorr Λ hrange hcodim
  obtain ⟨e, he, κ, hk, hκ, V, ε, ξ, ho, hv, _, hε, hξ, hξ0, hgraph, hinv, heq,
      r, hr, hsub, hband⟩ :=
    OriginalOneCompactCorrectionControlsTheWholeCutoffBand.one_compact_correction_controls_the_whole_cutoff_band
      X Y Tcorr P J ρ hcont hmul hform hdim hstable F Λ c hpos hrange
      hscalar hzero hdiff hderiv Set.univ isOpen_univ (Set.mem_univ _)
      (fun w hw x _ hx _ => horbit w hw x hx)
  refine ⟨hzero, hscalar, hdiff, hderiv, horbit, e, he, κ, hk, hκ, V, ε, ξ, ho, hv, hε,
    hξ, hξ0, hgraph, hinv, heq, r, hr, hsub, ?_⟩
  intro χ hχ hI g
  let j : X →L[ℝ] WithLp 2 (X × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ X ℝ)
  have hcompact : IsCompactOperator (L.comp j : X → Y) := hL.comp_clm j
  have hg : g = fun x => F x - (1 - χ x) • (L.comp j) x := by
    funext x
    change T x + b • B x x + χ x • L (j x) =
      Tcorr x + b • B x x - (1 - χ x) • L (j x)
    have hx : Tcorr x = T x + L (j x) := hsum x
    rw [hx, sub_smul, one_smul]
    abel
  obtain ⟨hc, hd, _⟩ := hband (L.comp j) hcompact χ hχ hI
  refine ⟨?_, ?_, ?_⟩
  · rw [hg]
    exact hc
  · rw [hg]
    exact hd
  · intro x hx
    dsimp only [g]
    rw [hx, zero_smul, add_zero]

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
              IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = T x + b • B x x) := the_time_zero_correction_has_one_compact_cutoff_band_and_one_zero_disk.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTimeZeroCorrectionHasOneCompactCutoffBandAndOneZeroDisk
