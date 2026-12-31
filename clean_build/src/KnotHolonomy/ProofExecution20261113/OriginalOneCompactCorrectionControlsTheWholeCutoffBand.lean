import KnotHolonomy.ProofExecution20261113.OriginalTheSameStabilizedDiskIsProperOverCompactErrorsNearZero

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalTheSameStabilizedDiskIsProperOverCompactErrorsNearZero
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactCorrectionControlsTheWholeCutoffBand

universe u

theorem one_compact_correction_controls_the_whole_cutoff_band :
    ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      (T : A →L[ℝ] B) (P J : A →L[ℝ] A) (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ T.ker = 2 →
    (∀ x, T x = 0 → P x = x ∧ T (J x) = 0) →
    ∀ (F : A → B) (Λ : B →L[ℝ] ℝ) (c : B), 0 < Λ c → T.range = Λ.ker →
    (∀ a, Λ (F a) = 0) → F 0 = 0 → ContDiffAt ℝ 1 F 0 → HasFDerivAt F T 0 →
    ∀ (U₀ : Set A), IsOpen U₀ → 0 ∈ U₀ →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ a ∈ U₀, F a = 0 → ρ w a ∈ U₀ → F (ρ w a) = 0) →
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set A) (ε : NNReal) (ξ : ℂ → A), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) ∧
          ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : A) r ⊆ V ∧
            ∀ (L : A →L[ℝ] B), IsCompactOperator (L : A → B) →
            ∀ (χ : A → ℝ), Continuous χ → (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
              let g := fun x => F x - (1 - χ x) • L x
              IsCompact {x | x ∈ Metric.closedBall (0 : A) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : A) r, χ x = 1 →
                (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = F x - L x) := by
  intro A B _ _ _ _ _ _ T P J ρ hc hm hρ hdim hK F Λ c hpos hr hF h0 hf hd U₀ ho hz hinv
  obtain ⟨e, he, κ, hk, heq, V, ε, ξ, hv, hv0, hsub, hε, hξ⟩ :=
    the_same_stabilized_disk_is_proper_over_compact_errors_near_zero
      A B T P J ρ hc hm hρ hdim hK F Λ c hpos hr hF h0 hf hd U₀ ho hz hinv
  obtain ⟨hcont, hξ0, hparam, hrec, hrot, R, hR, hV, hproper⟩ := hξ
  have hall : ∀ᶠ x in 𝓝 (0 : A), x ∈ Metric.closedBall (0 : A) R ∧ ContinuousAt F x := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : A) hR, hf.eventually (by simp)] with x hx hfx
    exact ⟨hx,hfx.continuousAt⟩
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  have hrv : Metric.closedBall (0 : A) r ⊆ V := fun _ hx => hV (hs hx).1
  have hfc : ContinuousOn F (Metric.closedBall (0 : A) r) :=
    fun _ hx => (hs hx).2.continuousWithinAt
  refine ⟨e, he, κ, hk, heq, V, ε, ξ, hv, hv0, hsub, hε, hcont, hξ0, hparam, hrec,
    hrot, r, hr, hrv, ?_⟩
  intro L hL χ hχ hb g
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K,hKc,himg⟩ :=
      IsCompactOperator.image_closedBall_subset_compact (f := L.toLinearMap) hL r
    let C := (fun p : ℝ × B => p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ K)
    have hC : IsCompact C :=
      (isCompact_Icc.prod hKc).image (continuous_fst.smul continuous_snd)
    have hweight : Continuous (fun x => (1 : ℝ) - χ x) := continuous_const.sub hχ
    have hg : ContinuousOn g (Metric.closedBall (0 : A) r) :=
      hfc.sub (hweight.smul L.continuous).continuousOn
    have hclosed : IsClosed {x | x ∈ Metric.closedBall (0 : A) r ∧ g x = 0} :=
      hg.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
        (isClosed_singleton (x := (0 : B)))
    apply (hproper C hC).of_isClosed_subset hclosed
    rintro x ⟨hx,hgx⟩
    have hEq : F x = (1 - χ x) • L x := sub_eq_zero.mp hgx
    have hmemb : 1 - χ x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (hb x).2, sub_le_self _ (hb x).1⟩
    exact ⟨(hs hx).1, (1 - χ x,L x), ⟨hmemb,himg ⟨x,hx,rfl⟩⟩, hEq.symm⟩
  · intro x hx hχx
    have hg : g x = F x := by
      dsimp only [g]
      rw [hχx,sub_self,zero_smul,sub_zero]
    rw [hg]
    refine ⟨hrec x (hrv hx), ?_⟩
    rintro ⟨hkx,heqx⟩
    exact (congrArg F heqx.symm).trans (hparam (κ x) hkx).2.1
  · intro x hχx
    dsimp only [g]
    rw [hχx,sub_zero,one_smul]

private theorem checkedExpected :
  ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      (T : A →L[ℝ] B) (P J : A →L[ℝ] A) (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ T.ker = 2 →
    (∀ x, T x = 0 → P x = x ∧ T (J x) = 0) →
    ∀ (F : A → B) (Λ : B →L[ℝ] ℝ) (c : B), 0 < Λ c → T.range = Λ.ker →
    (∀ a, Λ (F a) = 0) → F 0 = 0 → ContDiffAt ℝ 1 F 0 → HasFDerivAt F T 0 →
    ∀ (U₀ : Set A), IsOpen U₀ → 0 ∈ U₀ →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ a ∈ U₀, F a = 0 → ρ w a ∈ U₀ → F (ρ w a) = 0) →
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
        ∃ (V : Set A) (ε : NNReal) (ξ : ℂ → A), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U₀ ∧ 0 < ε ∧
          let D := {k : ℂ | ‖k‖₊ < ε}
          ContinuousOn ξ D ∧ ξ 0 = 0 ∧
          (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
          (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) ∧
          ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : A) r ⊆ V ∧
            ∀ (L : A →L[ℝ] B), IsCompactOperator (L : A → B) →
            ∀ (χ : A → ℝ), Continuous χ → (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
              let g := fun x => F x - (1 - χ x) • L x
              IsCompact {x | x ∈ Metric.closedBall (0 : A) r ∧ g x = 0} ∧
              (∀ x ∈ Metric.closedBall (0 : A) r, χ x = 1 →
                (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
              (∀ x, χ x = 0 → g x = F x - L x) := one_compact_correction_controls_the_whole_cutoff_band.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactCorrectionControlsTheWholeCutoffBand
