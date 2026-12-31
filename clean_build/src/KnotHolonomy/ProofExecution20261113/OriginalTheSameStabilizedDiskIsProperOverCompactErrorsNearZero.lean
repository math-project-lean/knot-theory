import KnotHolonomy.ProofExecution20261113.OriginalThePerturbedPhysicalDiskUsesOnlyItsTrueScalarRow
import KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalThePerturbedPhysicalDiskUsesOnlyItsTrueScalarRow
open private positiveStabilization from KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameStabilizedDiskIsProperOverCompactErrorsNearZero

universe u

private theorem compactSlice {A B : Type u}
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    (F : A → B) (κ : A → ℂ) (E : OpenPartialHomeomorph (A × ℝ) (ℂ × B))
    (hgraph : ∀ x, E (x,0) = (κ x, F x))
    (S : Set A) (hS : IsClosed S) (hf : ContinuousOn F S)
    (hsrc : ∀ x ∈ S, (x,(0 : ℝ)) ∈ E.source)
    (hbound : ∀ x ∈ S, κ x ∈ Metric.closedBall (κ 0) 1)
    (D : Set (ℂ × B)) (hD : IsClosed D) (ht : D ⊆ E.target)
    (him : ∀ x ∈ S, (κ x,F x) ∈ D) :
    ∀ K : Set B, IsCompact K → IsCompact (S ∩ F ⁻¹' K) := by
  intro K hK
  let C := (Metric.closedBall (κ 0) 1 ×ˢ K) ∩ D
  have hc : IsCompact C := ((isCompact_closedBall _ _).prod hK).inter_right hD
  have hinv : ContinuousOn (fun p : ℂ × B => (E.symm p).1) C :=
    (E.continuousOn_symm.mono (show C ⊆ E.target from fun _ hp => ht hp.2)).fst
  apply (hc.image_of_continuousOn hinv).of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hS hK.isClosed)
  rintro x ⟨hx,hfx⟩
  refine ⟨(κ x,F x), ⟨⟨hbound x hx,hfx⟩,him x hx⟩, ?_⟩
  exact congrArg Prod.fst ((congrArg E.symm (hgraph x).symm).trans (E.left_inv (hsrc x hx)))

private theorem properOnSlice {A B : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : A → B) (κ : A →L[ℝ] ℂ) (c : B)
    (V : Set A) (hv : IsOpen V) (hv0 : 0 ∈ V)
    (hf : ContDiffAt ℝ 1 F 0)
    (T : (A × ℝ) ≃L[ℝ] (ℂ × B))
    (hder : HasFDerivAt (fun p : A × ℝ => (κ p.1, F p.1 + p.2 • c))
      T.toContinuousLinearMap (0,0)) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : A) r ⊆ V ∧
      ∀ K : Set B, IsCompact K → IsCompact (Metric.closedBall (0 : A) r ∩ F ⁻¹' K) := by
  let Γ : A × ℝ → ℂ × B := fun p => (κ p.1, F p.1 + p.2 • c)
  let fst := ContinuousLinearMap.fst ℝ A ℝ
  let ins := (ContinuousLinearMap.snd ℝ A ℝ).smulRight c
  have hΓ : ContDiffAt ℝ 1 Γ (0,0) :=
    (κ.comp fst).contDiff.contDiffAt.prodMk
      ((hf.comp (0,0) fst.contDiff.contDiffAt).add ins.contDiff.contDiffAt)
  let E := hΓ.toOpenPartialHomeomorph Γ (f' := T) hder one_ne_zero
  have hE : ((0 : A),(0 : ℝ)) ∈ E.source :=
    hΓ.mem_toOpenPartialHomeomorph_source (f' := T) hder one_ne_zero
  have hgraph (x : A) : E (x,0) = (κ x,F x) := by
    change (κ x,F x + (0 : ℝ) • c) = (κ x,F x)
    rw [zero_smul,add_zero]
  have ht : (κ 0,F 0) ∈ E.target := hgraph 0 ▸ E.map_source hE
  obtain ⟨d,hd,hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (E.open_target.mem_nhds ht)
  let D := Metric.closedBall (κ 0,F 0) d
  have him : ∀ᶠ x in 𝓝 (0 : A), (κ x,F x) ∈ D :=
    (κ.continuous.continuousAt.prodMk hf.continuousAt).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hd)
  have hsrc : ∀ᶠ x in 𝓝 (0 : A), (x,(0 : ℝ)) ∈ E.source :=
    (show Continuous (fun x : A => (x,(0 : ℝ))) from
      continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (E.open_source.mem_nhds hE)
  have hb : ∀ᶠ x in 𝓝 (0 : A), κ x ∈ Metric.closedBall (κ 0) 1 :=
    κ.continuous.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one)
  have hall : ∀ᶠ x in 𝓝 (0 : A), x ∈ V ∧ ContinuousAt F x ∧
      (x,(0 : ℝ)) ∈ E.source ∧ κ x ∈ Metric.closedBall (κ 0) 1 ∧ (κ x,F x) ∈ D := by
    filter_upwards [hv.mem_nhds hv0, hf.eventually (by simp), hsrc, hb, him]
      with x hx hfx hs hk hi
    exact ⟨hx,hfx.continuousAt,hs,hk,hi⟩
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  refine ⟨r,hr,fun _ hx => (hs hx).1, ?_⟩
  exact compactSlice F κ E hgraph _ Metric.isClosed_closedBall
    (fun _ hx => (hs hx).2.1.continuousWithinAt)
    (fun _ hx => (hs hx).2.2.1) (fun _ hx => (hs hx).2.2.2.1)
    D Metric.isClosed_closedBall hD (fun _ hx => (hs hx).2.2.2.2)

theorem the_same_stabilized_disk_is_proper_over_compact_errors_near_zero :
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
            ∀ K : Set B, IsCompact K → IsCompact (Metric.closedBall (0 : A) r ∩ F ⁻¹' K) := by
  intro A B _ _ _ _ _ _ T P J ρ hc hm hρ hdim hK F Λ c hpos hr hF h0 hf hd U₀ ho hz hinv
  obtain ⟨e, he, κ, hk, heq, V, ε, ξ, hv, hv0, hsub, hε, hξ⟩ :=
    the_perturbed_physical_disk_uses_only_its_true_scalar_row
      A B T P J ρ hc hm hρ hdim hK F Λ c hpos hr hF h0 hf hd U₀ ho hz hinv
  obtain ⟨hcont, hξ0, hparam, hrec, hrot⟩ := hξ
  refine ⟨e, he, κ, hk, heq, V, ε, ξ, hv, hv0, hsub, hε, hcont, hξ0, hparam, hrec, hrot, ?_⟩
  let c₁ := (Λ c)⁻¹ • c
  have hc₁ : Λ c₁ = 1 := by
    dsimp only [c₁]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  have hT (a : A) : Λ (T a) = 0 := by
    have ha : T a ∈ T.range := ⟨a,rfl⟩
    rw [hr] at ha
    exact ha
  obtain ⟨E, _, hder⟩ := positiveStabilization F T Λ c₁ κ e hk hc₁ hT hr hd
  exact properOnSlice F κ c₁ V hv hv0 hf E hder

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
            ∀ K : Set B, IsCompact K → IsCompact (Metric.closedBall (0 : A) r ∩ F ⁻¹' K) := the_same_stabilized_disk_is_proper_over_compact_errors_near_zero.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameStabilizedDiskIsProperOverCompactErrorsNearZero
