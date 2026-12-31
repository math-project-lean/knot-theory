import KnotHolonomy.ProofExecution20261113.OriginalTheSameCorrectionLeavesTheActualFirstSlotUnchangedAtEveryCutoff
import KnotHolonomy.ProofExecution20261113.OriginalTheCutoffNeedsOnlyTheOriginalAndCorrectedQuarterTurn
import KnotHolonomy.ProofExecution20261113.OriginalTheSurjectiveCorrectedSliceRotatesItsWholeQuadraticDisk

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

open Filter
open scoped Topology ContDiff
open private source_projection correction_on_slice doubled_angle_unit from
  KnotHolonomy.ProofExecution20261113.OriginalTheSurjectiveCorrectedSliceRotatesItsWholeQuadraticDisk

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuarterTurnCorrectionSufficesForTheEntireCutoff

universe u

private theorem quotient_dimension_of_positive_load
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : Submodule ℝ Y) (ψ : Y →L[ℝ] ℝ) (f : Y)
    (hr : H = ψ.ker) (hf : 0 < ψ f) :
    Module.finrank ℝ (Y ⧸ H) = 1 := by
  have hs : Function.Surjective ψ.toLinearMap := by
    intro y
    refine ⟨(y / ψ f) • f, ?_⟩
    change ψ ((y / ψ f) • f) = y
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hf.ne']
  let e : (Y ⧸ H) ≃ₗ[ℝ] ℝ :=
    (Submodule.quotEquivOfEq H ψ.ker hr).trans
      (ψ.toLinearMap.quotKerEquivOfSurjective hs)
  exact e.finrank_eq.trans (Module.finrank_self ℝ)

theorem one_compact_quarter_turn_correction_suffices_for_the_entire_cutoff :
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
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  ∀ (ρ : ℂ → X →L[ℝ] X),
    Continuous (fun p : Circle × X => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ Tcorr.ker = 2 →
    (∀ x, Tcorr x = 0 → P x = x ∧ Tcorr (J x) = 0) →
    ∀ f : Y, 0 < Λ f →
    ∀ (T : X →L[ℝ] Y) (L : WithLp 2 (X × ℝ) →L[ℝ] Y),
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ x, Tcorr x = T x + L (WithLp.toLp 2 (x, (0 : ℝ)))) →
    (∀ x, ι (T (R x)) = U (ι (T x))) →
    let V₁ := WithLp 2 (X × ℝ);
    let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    ∀ (P' J' : V₁ →L[ℝ] V₁),
      (∀ v : V₁, P' v = WithLp.toLp 2 (P (WithLp.ofLp v).1, 0)) →
      (∀ v : V₁, J' v = WithLp.toLp 2 (J (WithLp.ofLp v).1, 0)) →
      (∀ v, P' v = 0 → L v = 0) →
      (∀ v, ι (L (P' v)) = Q (ι (L v))) →
      (∀ v, ι (L (J' v)) = K (ι (L v))) →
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
            ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
              (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
              (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
              (∀ x, r ≤ ‖x‖ → χ x = 0) ∧
              (∀ w : ℂ, ‖w‖ = 1 → ∀ x, χ (ρ w x) = χ x) ∧
              let g := fun x => T x + b • B x x + χ x • L (WithLp.toLp 2 (x, (0 : ℝ)));
              (∀ x, q (g x) = q (T x)) ∧ (∀ x, g x = 0 → q (T x) = 0) ∧
              IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = T x + b • B x x) ∧
              (∀ w : ℂ, ‖w‖ = 1 → ∀ x, g x = 0 → g (ρ w x) = 0) ∧
              (∀ x, P x = 0 → g x = T x + b • B x x) := by
  intro X Y Z _ _ _ _ _ _ _ _ R Tcorr B Λ ι U hi hfour hfix hrange hker hsym hb P J
    ρ hcont hmul hform hdim hstable f hf T L hL hsum ht V₁ Q K P' J' hP hJ hkill hQ hK
    V₀ _ _ q hqB hqL b F
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  have hc : ∀ x, ι (L (i (R x))) = U (ι (L (i x))) :=
    correction_on_slice i L P' J' R P J ι U Q (source_projection R hfour hfix)
      (fun x => hP (i x)) (fun x => hJ (i x)) hkill hQ hK
  have hTc (x : X) : ι (Tcorr (R x)) = U (ι (Tcorr x)) := by
    rw [hsum, hsum, map_add ι, map_add ι, map_add U, ht, hc]
  have hcodim : Module.finrank ℝ (Y ⧸ Tcorr.range) = 1 :=
    quotient_dimension_of_positive_load Tcorr.range Λ f hrange hf
  obtain ⟨hzero, hscalar, hdiff, hderiv, horbit, e, he, κ, hk, hκ, V, ε, ξ, ho, hv, hε,
      hξ, hξ0, hgraph, hinv, heq, r, hr, hsub, hband⟩ :=
    OriginalTheSameCorrectionLeavesTheActualFirstSlotUnchangedAtEveryCutoff.the_same_correction_leaves_the_actual_first_slot_unchanged_at_every_cutoff
      X Y Z R Tcorr B Λ ι U hi hfour hfix hrange hker hsym hTc hb
      ρ hcont hmul hform hdim hstable hcodim T L hL hsum V₀ q hqB hqL b
  obtain ⟨χ, hsmooth, hI, hone, hout, hinvariant, hrot⟩ :=
    OriginalTheCutoffNeedsOnlyTheOriginalAndCorrectedQuarterTurn.the_cutoff_needs_only_the_original_and_corrected_quarter_turn
      X Y Z R Tcorr B Λ ι U hi hfour hfix hrange hker hsym hTc hb T ht r hr
  have hχ (w : ℂ) (hw : ‖w‖ = 1) (x : X) : χ (ρ w x) = χ x := by
    rw [hform w hw x]
    exact (hinvariant x _ _ (doubled_angle_unit w hw)).2
  refine ⟨hzero, hscalar, hdiff, hderiv, horbit, e, he, κ, hk, hκ, V, ε, ξ, ho, hv, hε,
    hξ, hξ0, hgraph, hinv, heq, r, hr, hsub, χ, hsmooth, hI, hone, hout, hχ, ?_⟩
  intro g
  obtain ⟨hfirst, hvanish, hcompact, hcore, hext⟩ := hband χ hsmooth.continuous hI
  refine ⟨hfirst, hvanish, hcompact, hcore, hext, ?_, ?_⟩
  · have hg : g = fun x => T x + b • B x x + χ x • (Tcorr x - T x) := by
      funext x
      dsimp only [g]
      rw [hsum, add_sub_cancel_left]
    intro w hw x hx
    rw [hg] at hx
    rw [hg, hform w hw x]
    exact ((hrot b).2.2.2 x _ _ (doubled_angle_unit w hw)).2 hx
  · intro x hx
    have hp : P' (i x) = 0 := by
      have hpi : P' (i x) = i (P x) := hP (i x)
      rw [hpi, hx]
      rfl
    have hz : L (WithLp.toLp 2 (x, (0 : ℝ))) = 0 := hkill (i x) hp
    dsimp only [g]
    rw [hz, smul_zero, add_zero]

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
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  ∀ (ρ : ℂ → X →L[ℝ] X),
    Continuous (fun p : Circle × X => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ Tcorr.ker = 2 →
    (∀ x, Tcorr x = 0 → P x = x ∧ Tcorr (J x) = 0) →
    ∀ f : Y, 0 < Λ f →
    ∀ (T : X →L[ℝ] Y) (L : WithLp 2 (X × ℝ) →L[ℝ] Y),
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ x, Tcorr x = T x + L (WithLp.toLp 2 (x, (0 : ℝ)))) →
    (∀ x, ι (T (R x)) = U (ι (T x))) →
    let V₁ := WithLp 2 (X × ℝ);
    let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    ∀ (P' J' : V₁ →L[ℝ] V₁),
      (∀ v : V₁, P' v = WithLp.toLp 2 (P (WithLp.ofLp v).1, 0)) →
      (∀ v : V₁, J' v = WithLp.toLp 2 (J (WithLp.ofLp v).1, 0)) →
      (∀ v, P' v = 0 → L v = 0) →
      (∀ v, ι (L (P' v)) = Q (ι (L v))) →
      (∀ v, ι (L (J' v)) = K (ι (L v))) →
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
            ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
              (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
              (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
              (∀ x, r ≤ ‖x‖ → χ x = 0) ∧
              (∀ w : ℂ, ‖w‖ = 1 → ∀ x, χ (ρ w x) = χ x) ∧
              let g := fun x => T x + b • B x x + χ x • L (WithLp.toLp 2 (x, (0 : ℝ)));
              (∀ x, q (g x) = q (T x)) ∧ (∀ x, g x = 0 → q (T x) = 0) ∧
              IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = T x + b • B x x) ∧
              (∀ w : ℂ, ‖w‖ = 1 → ∀ x, g x = 0 → g (ρ w x) = 0) ∧
              (∀ x, P x = 0 → g x = T x + b • B x x) := one_compact_quarter_turn_correction_suffices_for_the_entire_cutoff.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuarterTurnCorrectionSufficesForTheEntireCutoff
