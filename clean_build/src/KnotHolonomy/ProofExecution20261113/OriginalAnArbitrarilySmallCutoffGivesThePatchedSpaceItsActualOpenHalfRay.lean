import KnotHolonomy.ProofExecution20261113.OriginalTheSameCorrectionLeavesTheActualFirstSlotUnchangedAtEveryCutoff
import KnotHolonomy.ProofExecution20261113.OriginalTheCutoffNeedsOnlyTheOriginalAndCorrectedQuarterTurn
import KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuarterTurnCorrectionSufficesForTheEntireCutoff
import KnotHolonomy.ProofExecution20261113.OriginalTheActualCentralDiskHasAnOpenHalfRayInThePatchedZeroSet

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

open private quotient_dimension_of_positive_load from
  KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuarterTurnCorrectionSufficesForTheEntireCutoff

namespace KnotHolonomy.ProofExecution20261113.OriginalAnArbitrarilySmallCutoffGivesThePatchedSpaceItsActualOpenHalfRay

universe u

private theorem restrict_compact_zeros
    {X Y : Type u} [NormedAddCommGroup X] [Zero Y]
    (g : X → Y) {r r₀ : ℝ} (hle : r ≤ r₀)
    (hc : IsCompact {x | x ∈ Metric.closedBall (0 : X) r₀ ∧ g x = 0}) :
    IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} := by
  have he :
      {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} =
        {x | x ∈ Metric.closedBall (0 : X) r₀ ∧ g x = 0} ∩ Metric.closedBall (0 : X) r := by
    apply Set.ext
    intro x
    exact ⟨fun hx => ⟨⟨Metric.closedBall_subset_closedBall hle hx.1, hx.2⟩, hx.1⟩,
      fun hx => ⟨hx.2, hx.1.2⟩⟩
  rw [he]
  exact hc.inter_right Metric.isClosed_closedBall

private theorem patched_disk
    {X Y V₀ : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (ρ : ℂ → X →L[ℝ] X) (T : X →L[ℝ] Y) (q : Y →L[ℝ] V₀)
    (g : X → Y) (κ : X →L[ℝ] ℂ) (ξ : ℂ → X) (χ : X → ℝ)
    (r : ℝ) (ε : NNReal) (hr : 0 < r) (hε : 0 < ε)
    (hκ : ∀ w : ℂ, ‖w‖ = 1 → ∀ x, κ (ρ w x) = w ^ 2 * κ x)
    (hone : ∀ᶠ x in 𝓝 (0 : X), χ x = 1)
    (hvanish : ∀ x, g x = 0 → q (T x) = 0)
    (hc : IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0}) :
    let D := {k : ℂ | ‖k‖₊ < ε}
    ContinuousOn ξ D → ξ 0 = 0 →
    (∀ z ∈ D, κ (ξ z) = z) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ z ∈ D, ρ w (ξ z) = ξ (w ^ 2 * z)) →
    (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 →
      (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) →
    ∀ (Q₀ : Type u) [TopologicalSpace Q₀] [T2Space Q₀] (π₀ : X → Q₀) (Old W : Set Q₀),
      Continuous π₀ → IsCompact Old → IsOpen W → π₀ 0 ∈ W →
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x, π₀ (ρ w x) = π₀ x) →
      (∀ x ∈ Metric.closedBall (0 : X) r, q (T x) = 0 →
        ∀ y ∈ Metric.closedBall (0 : X) r, q (T y) = 0 →
        π₀ x = π₀ y → ∃ w : ℂ, ‖w‖ = 1 ∧ ρ w x = y) →
      let K₀ := {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0}
      let s := fun t : NNReal => ξ ((t : ℝ) : ℂ)
      let Z := (Old \ W) ∪ π₀ '' K₀
      IsCompact Z ∧ π₀ 0 ∈ Z ∧
      ∃ d : NNReal, 0 < d ∧ Set.MapsTo (π₀ ∘ s) (Set.Iic d) Z ∧
        Set.InjOn (π₀ ∘ s) (Set.Iic d) ∧
        IsOpen {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d} ∧
        ∃ e : Set.Iio d ≃ₜ {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d},
          ∀ t, (e t).val.val = π₀ (s t.val) := by
  intro D hξ hξ0 hsection hrotate hcore Q₀ _ _ π₀ Old W hp hold hw hmem hpi harrow K₀
  have hD : D ∈ 𝓝 (0 : ℂ) := by
    have hn : Continuous (fun z : ℂ => ‖z‖₊) :=
      (continuous_id : Continuous (fun z : ℂ => z)).nnnorm
    have ho : IsOpen D := isOpen_lt hn (continuous_const (y := ε))
    exact ho.mem_nhds (by simpa [D] using hε)
  have hlim : Tendsto ξ (𝓝 0) (𝓝 0) := by
    have h := (hξ.continuousAt hD).tendsto
    rwa [hξ0] at h
  have hball : ∀ᶠ x in 𝓝 (0 : X), x ∈ Metric.closedBall (0 : X) r :=
    Metric.closedBall_mem_nhds _ hr
  have hsec : ∀ᶠ z in 𝓝 (0 : ℂ), ξ z ∈ K₀ ∧ κ (ξ z) = z := by
    filter_upwards [hD, hlim.eventually hball,
      hlim.eventually hone] with z hz hb hχ
    have hk := hsection z hz
    refine ⟨⟨hb, (hcore (ξ z) hb hχ).mpr ?_⟩, hk⟩
    rw [hk]
    exact ⟨hz, rfl⟩
  have hinv : ∀ᶠ x in 𝓝 (0 : X), x ∈ K₀ → κ x ∈ D ∧ ξ (κ x) = x :=
    hone.mono fun x hχ hx => (hcore x hx.1 hχ).mp hx.2
  have hz : (0 : X) ∈ K₀ := by
    have h := hsec.self_of_nhds.1
    rwa [hξ0] at h
  have arrows (x : X) (hx : x ∈ K₀) (y : X) (hy : y ∈ K₀) (he : π₀ x = π₀ y) :
      ∃ w : ℂ, ‖w‖ = 1 ∧ ρ w x = y :=
    harrow x hx.1 (hvanish x hx.2) y hy.1 (hvanish y hy.2) he
  have hcenter (x : X) (hx : x ∈ K₀) (he : π₀ x = π₀ 0) : x = 0 := by
    obtain ⟨w, _, hwx⟩ := arrows 0 hz x hx he.symm
    exact hwx.symm.trans (map_zero (ρ w))
  have hrot (z : ℂ) (hzD : z ∈ D) (w : ℂ) (hu : ‖w‖ = 1) :
      π₀ (ξ (w ^ 2 * z)) = π₀ (ξ z) := by
    rw [← hrotate w hu z hzD]
    exact hpi w hu (ξ z)
  have hnorm (x : X) (hx : x ∈ K₀) (y : X) (hy : y ∈ K₀) (he : π₀ x = π₀ y) :
      ‖κ x‖ = ‖κ y‖ := by
    obtain ⟨w, hu, hwx⟩ := arrows x hx y hy he
    rw [← hwx, hκ w hu, norm_mul, norm_pow, hu, one_pow, one_mul]
  exact OriginalTheActualCentralDiskHasAnOpenHalfRayInThePatchedZeroSet.the_actual_central_disk_has_an_open_half_ray_in_the_patched_zero_set
    X Q₀ π₀ K₀ (Old \ W) κ ξ ε hp hc (hold.diff hw) (fun hx => hx.2 hmem)
    κ.continuous (map_zero κ) hε hξ hξ0 hsec hinv hcenter hrot hnorm

theorem an_arbitrarily_small_cutoff_gives_the_patched_space_its_actual_open_half_ray :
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
          ∀ a : ℝ, 0 < a →
          ∃ r : ℝ, 0 < r ∧ r < a ∧ Metric.closedBall (0 : X) r ⊆ V ∧
            ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
              (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
              (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
              (∀ x, r / 2 ≤ ‖x‖ → χ x = 0) ∧
              (∀ w : ℂ, ‖w‖ = 1 → ∀ x, χ (ρ w x) = χ x) ∧
              let g := fun x => T x + b • B x x + χ x • L (WithLp.toLp 2 (x, (0 : ℝ)));
              (∀ x, q (g x) = q (T x)) ∧ (∀ x, g x = 0 → q (T x) = 0) ∧
              IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = T x + b • B x x) ∧
              (∀ w : ℂ, ‖w‖ = 1 → ∀ x, g x = 0 → g (ρ w x) = 0) ∧
              (∀ x, P x = 0 → g x = T x + b • B x x) ∧
              ∀ (Q₀ : Type u) [TopologicalSpace Q₀] [T2Space Q₀] (π₀ : X → Q₀) (Old W : Set Q₀),
                Continuous π₀ → IsCompact Old → IsOpen W → π₀ 0 ∈ W →
                (∀ w : ℂ, ‖w‖ = 1 → ∀ x, π₀ (ρ w x) = π₀ x) →
                (∀ x ∈ Metric.closedBall (0 : X) r, q (T x) = 0 →
                  ∀ y ∈ Metric.closedBall (0 : X) r, q (T y) = 0 →
                  π₀ x = π₀ y → ∃ w : ℂ, ‖w‖ = 1 ∧ ρ w x = y) →
                let K₀ := {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0}
                let s := fun t : NNReal => ξ ((t : ℝ) : ℂ)
                let Z := (Old \ W) ∪ π₀ '' K₀
                IsCompact Z ∧ π₀ 0 ∈ Z ∧
                ∃ d : NNReal, 0 < d ∧ Set.MapsTo (π₀ ∘ s) (Set.Iic d) Z ∧
                  Set.InjOn (π₀ ∘ s) (Set.Iic d) ∧
                  IsOpen {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d} ∧
                  ∃ e : Set.Iio d ≃ₜ {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d},
                    ∀ t, (e t).val.val = π₀ (s t.val) := by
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
      hξ, hξ0, hgraph, hinv, heq, r₀, hr₀, hsub₀, hband⟩ :=
    OriginalTheSameCorrectionLeavesTheActualFirstSlotUnchangedAtEveryCutoff.the_same_correction_leaves_the_actual_first_slot_unchanged_at_every_cutoff
      X Y Z R Tcorr B Λ ι U hi hfour hfix hrange hker hsym hTc hb
      ρ hcont hmul hform hdim hstable hcodim T L hL hsum V₀ q hqB hqL b
  refine ⟨hzero, hscalar, hdiff, hderiv, horbit, e, he, κ, hk, hκ, V, ε, ξ, ho, hv, hε,
    hξ, hξ0, hgraph, hinv, heq, ?_⟩
  intro a ha
  let r := min (a / 2) r₀
  have hr : 0 < r := lt_min (half_pos ha) hr₀
  have hlt : r < a := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha)
  have hle : r ≤ r₀ := min_le_right _ _
  have hinc : Metric.closedBall (0 : X) r ⊆ Metric.closedBall (0 : X) r₀ :=
    Metric.closedBall_subset_closedBall hle
  have hsub : Metric.closedBall (0 : X) r ⊆ V := hinc.trans hsub₀
  obtain ⟨χ, hsmooth, hI, hone, hout, hinvariant, hrot⟩ :=
    OriginalTheCutoffNeedsOnlyTheOriginalAndCorrectedQuarterTurn.the_cutoff_needs_only_the_original_and_corrected_quarter_turn
      X Y Z R Tcorr B Λ ι U hi hfour hfix hrange hker hsym hTc hb T ht (r / 2) (half_pos hr)
  have hχ (w : ℂ) (hw : ‖w‖ = 1) (x : X) : χ (ρ w x) = χ x := by
    rw [hform w hw x]
    exact (hinvariant x _ _ (doubled_angle_unit w hw)).2
  refine ⟨r, hr, hlt, hsub, χ, hsmooth, hI, hone, hout, hχ, ?_⟩
  intro g
  obtain ⟨hfirst, hvanish, hcompact, hcore, hext⟩ := hband χ hsmooth.continuous hI
  have hsmall := restrict_compact_zeros g hle hcompact
  have hlocal (x : X) (hx : x ∈ Metric.closedBall (0 : X) r) := hcore x (hinc hx)
  refine ⟨hfirst, hvanish, hsmall, hlocal, hext, ?_, ?_, ?_⟩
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
  · exact patched_disk ρ T q g κ ξ χ r ε hr hε hκ hone hvanish hsmall
      hξ hξ0 (fun z hz => (hgraph z hz).2.2) heq hlocal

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
          ∀ a : ℝ, 0 < a →
          ∃ r : ℝ, 0 < r ∧ r < a ∧ Metric.closedBall (0 : X) r ⊆ V ∧
            ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
              (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
              (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
              (∀ x, r / 2 ≤ ‖x‖ → χ x = 0) ∧
              (∀ w : ℂ, ‖w‖ = 1 → ∀ x, χ (ρ w x) = χ x) ∧
              let g := fun x => T x + b • B x x + χ x • L (WithLp.toLp 2 (x, (0 : ℝ)));
              (∀ x, q (g x) = q (T x)) ∧ (∀ x, g x = 0 → q (T x) = 0) ∧
              IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = T x + b • B x x) ∧
              (∀ w : ℂ, ‖w‖ = 1 → ∀ x, g x = 0 → g (ρ w x) = 0) ∧
              (∀ x, P x = 0 → g x = T x + b • B x x) ∧
              ∀ (Q₀ : Type u) [TopologicalSpace Q₀] [T2Space Q₀] (π₀ : X → Q₀) (Old W : Set Q₀),
                Continuous π₀ → IsCompact Old → IsOpen W → π₀ 0 ∈ W →
                (∀ w : ℂ, ‖w‖ = 1 → ∀ x, π₀ (ρ w x) = π₀ x) →
                (∀ x ∈ Metric.closedBall (0 : X) r, q (T x) = 0 →
                  ∀ y ∈ Metric.closedBall (0 : X) r, q (T y) = 0 →
                  π₀ x = π₀ y → ∃ w : ℂ, ‖w‖ = 1 ∧ ρ w x = y) →
                let K₀ := {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0}
                let s := fun t : NNReal => ξ ((t : ℝ) : ℂ)
                let Z := (Old \ W) ∪ π₀ '' K₀
                IsCompact Z ∧ π₀ 0 ∈ Z ∧
                ∃ d : NNReal, 0 < d ∧ Set.MapsTo (π₀ ∘ s) (Set.Iic d) Z ∧
                  Set.InjOn (π₀ ∘ s) (Set.Iic d) ∧
                  IsOpen {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d} ∧
                  ∃ e : Set.Iio d ≃ₜ {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d},
                    ∀ t, (e t).val.val = π₀ (s t.val) := an_arbitrarily_small_cutoff_gives_the_patched_space_its_actual_open_half_ray.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnArbitrarilySmallCutoffGivesThePatchedSpaceItsActualOpenHalfRay
