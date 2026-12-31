import KnotHolonomy.ProofExecution20261113.OriginalAllInteriorOrdersOfTheFullLinearAndQuadraticSignedColorForcing
import KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalHodgeRowsWithZerothReadAndForcingConvergeInEveryHigherInteriorSlot
import KnotHolonomy.ProofExecution20261113.OriginalAlmostEverywhereBoundedColorLimitsGiveStrongConvergenceOfTheQuadraticSignedForcing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
  (the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core)
set_option maxHeartbeats 132000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalAllInteriorOrdersOfTheFullLinearAndQuadraticSignedColorForcing OriginalSignedPhysicalHodgeRowsWithZerothReadAndForcingConvergeInEveryHigherInteriorSlot OriginalAlmostEverywhereBoundedColorLimitsGiveStrongConvergenceOfTheQuadraticSignedForcing
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedPrincipal)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 310000000
set_option maxRecDepth 65500

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongInteriorOrdersForTheActualSemilinearSignedColorSystemOnOneSequence

private theorem zero_order_forcing
    (O : Set V) (hcO : IsCompact (closure O)) (hO : IsOpen O)
    (u p : ℕ → Slots O)
    (A : V → C →L[ℝ] C) (T : V → C →L[ℝ] C →L[ℝ] C)
    (hA : ContinuousOn A (closure O)) (hT : ContinuousOn T (closure O))
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume : Measure V).restrict O,
       (∀ n, ‖u n [] x‖ ≤ M) ∧ CauchySeq (fun n => u n [] x))
    (hp : CauchySeq (fun n => p n [])) :
    CauchySeq (fun n => u n []) ∧
    ∃ F : ℕ → Slots O, (∀ n, OrderedWeakJets O 0 (F n)) ∧
      (∀ n, (fun x => F n [] x) =ᵐ[(volume : Measure V).restrict O]
        fun x => p n [] x + A x (u n [] x) + T x (u n [] x) (u n [] x)) ∧
      ∀ w : List (Fin 4), w.length ≤ 0 → CauchySeq (fun n => F n w) := by
  obtain ⟨hzero, f, hf, hread⟩ :=
    bounded_pointwise_limits_of_the_actual_color_read_give_l2_convergence_of_the_whole_semilinear_row
      O u (fun n => p n []) A T hO hcO hA hT hb hp
  let F : ℕ → Slots O := fun n w =>
    match w with
    | [] => f n
    | _ :: _ => 0
  refine ⟨hzero, F, ?_, hread, ?_⟩
  · intro n w i hi
    exact (Nat.not_lt_zero _ hi).elim
  · intro w hw
    have hempty : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact hf

private theorem bounded_read_on_the_intermediate_ball
    (O P : Set V) (hPO : P ⊆ O) (u : ℕ → Slots O) (v : ℕ → Slots P)
    (hv : ∀ n, (fun x => v n [] x) =ᵐ[(volume : Measure V).restrict P]
      fun x => u n [] x)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume : Measure V).restrict O,
       (∀ n, ‖u n [] x‖ ≤ M) ∧ CauchySeq (fun n => u n [] x)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume : Measure V).restrict P,
       (∀ n, ‖v n [] x‖ ≤ M) ∧ CauchySeq (fun n => v n [] x) := by
  obtain ⟨M, hM, hpoint⟩ := hb
  refine ⟨M, hM, ?_⟩
  have hpointP : ∀ᵐ x ∂(volume : Measure V).restrict P,
      (∀ n, ‖u n [] x‖ ≤ M) ∧ CauchySeq (fun n => u n [] x) :=
    ae_mono (Measure.restrict_mono hPO le_rfl) hpoint
  have hall : ∀ᵐ x ∂(volume : Measure V).restrict P, ∀ n, v n [] x = u n [] x :=
    ae_all_iff.mpr hv
  filter_upwards [hall, hpointP] with x he hx
  have heq : (fun n => v n [] x) = (fun n => u n [] x) := funext he
  refine ⟨?_, ?_⟩
  · intro n
    rw [he n]
    exact hx.1 n
  · rw [heq]
    exact hx.2

private theorem forcing_on_the_inner_ball
    (O U : Set V) (x₀ : V) (R₁ R₂ : ℝ)
    (h₁ : 0 < R₁) (h₂ : 0 < R₂) (h₂₁ : R₂ < R₁)
    (hU : IsOpen U)
    (hbox : U ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (h₁U : Metric.closedBall x₀ R₁ ⊆ U)
    (h₁unit : Metric.closedBall x₀ R₁ ⊆ Metric.ball (0 : V) 1)
    (h₁O : Metric.ball x₀ R₁ ⊆ O) :
    let P := Metric.ball x₀ R₁
    let Q := Metric.ball x₀ R₂
    ∀ (m : ℕ) (u p : ℕ → Slots O) (v : ℕ → Slots P)
    (A : V → C →L[ℝ] C) (T : V → C →L[ℝ] C →L[ℝ] C),
    ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ T U →
    (∀ n, OrderedWeakJets O m (p n)) →
    (∀ w : List (Fin 4), w.length ≤ m → CauchySeq (fun n => p n w)) →
    (∀ n, OrderedWeakJets P m (v n)) →
    (∀ w : List (Fin 4), w.length ≤ m → CauchySeq (fun n => v n w)) →
    (∀ n, (fun x => v n [] x) =ᵐ[(volume : Measure V).restrict P]
      fun x => u n [] x) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume : Measure V).restrict O,
       (∀ n, ‖u n [] x‖ ≤ M) ∧ CauchySeq (fun n => u n [] x)) →
    ∃ F : ℕ → Slots Q, (∀ n, OrderedWeakJets Q m (F n)) ∧
      (∀ n, (fun x => F n [] x) =ᵐ[(volume : Measure V).restrict Q]
        fun x => p n [] x + A x (u n [] x) + T x (u n [] x) (u n [] x)) ∧
      ∀ w : List (Fin 4), w.length ≤ m → CauchySeq (fun n => F n w) := by
  intro P Q m u p v A T hA hT hp hpc hv hvc hread hb
  have hPU : closure P ⊆ U := by
    change closure (Metric.ball x₀ R₁) ⊆ U
    rw [closure_ball x₀ h₁.ne']
    exact h₁U
  have hQP : Q ⊆ P := Metric.ball_subset_ball h₂₁.le
  let p₁ : ℕ → Slots P := fun n w => physicalRestriction O P h₁O (p n w)
  have hp₁ (n : ℕ) : OrderedWeakJets P m (p₁ n) :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch O P h₁O m (p n) (hp n)
  have hpc₁ (w : List (Fin 4)) (hw : w.length ≤ m) :
      CauchySeq (fun n => p₁ n w) :=
    (physicalRestriction O P h₁O).uniformContinuous.comp_cauchySeq (hpc w hw)
  have hb₁ := bounded_read_on_the_intermediate_ball O P h₁O u v hread hb
  obtain ⟨F, hF, hFc⟩ :=
    the_same_linear_and_quadratic_corrections_preserve_every_actual_strong_order_of_the_projected_color_row
      x₀ R₁ h₁ (h₁U.trans hbox) h₁unit R₂ h₂ h₂₁ m v p₁
      (fun n => ⟨hv n, hp₁ n⟩)
      (fun w hw => ⟨hvc w hw, hpc₁ w hw⟩)
      hb₁ U hU hPU A T hA hT
  refine ⟨F, fun n => (hF n).1, ?_, hFc⟩
  intro n
  have hpP : (fun x => p₁ n [] x) =ᵐ[(volume : Measure V).restrict P]
      fun x => p n [] x :=
    same_physical_restriction_has_the_literal_read O P h₁O (p n [])
  have hpQ : (fun x => p₁ n [] x) =ᵐ[(volume : Measure V).restrict Q]
      fun x => p n [] x :=
    ae_mono (Measure.restrict_mono hQP le_rfl) hpP
  have hvQ : (fun x => v n [] x) =ᵐ[(volume : Measure V).restrict Q]
      fun x => u n [] x :=
    ae_mono (Measure.restrict_mono hQP le_rfl) (hread n)
  filter_upwards [(hF n).2, hpQ, hvQ] with x hx hpx hvx
  change F n [] x = p₁ n [] x + A x (v n [] x) + T x (v n [] x) (v n [] x) at hx
  change p₁ n [] x = p n [] x at hpx
  change v n [] x = u n [] x at hvx
  rw [hpx, hvx] at hx
  exact hx

private theorem restrict_original_signed_row
    (O Q : Set V) (hQO : Q ⊆ O)
    (g : V → G4) (ε : ℝ) (u p : ℕ → Slots O)
    (A : V → C →L[ℝ] C) (T : V → C →L[ℝ] C →L[ℝ] C)
    (hu : ∀ n, OrderedWeakJets O 1 (u n))
    (hzero : CauchySeq (fun n => u n []))
    (hrow : ∀ n, (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (u n [j] x))
      =ᵐ[(volume : Measure V).restrict O]
      fun x => p n [] x + A x (u n [] x) + T x (u n [] x) (u n [] x))
    (F : ℕ → Slots Q)
    (hF : ∀ n, (fun x => F n [] x) =ᵐ[(volume : Measure V).restrict Q]
      fun x => p n [] x + A x (u n [] x) + T x (u n [] x) (u n [] x)) :
    ∃ t : ℕ → Slots Q, (∀ n, OrderedWeakJets Q 1 (t n)) ∧
      (∀ n, (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (t n [j] x))
        =ᵐ[(volume : Measure V).restrict Q] fun x => F n [] x) ∧
      CauchySeq (fun n => t n []) ∧
      ∀ n, ∀ w : List (Fin 4),
        (fun x => t n w x) =ᵐ[(volume : Measure V).restrict Q] fun x => u n w x := by
  let t : ℕ → Slots Q := fun n w => physicalRestriction O Q hQO (u n w)
  have ht (n : ℕ) : OrderedWeakJets Q 1 (t n) :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch O Q hQO 1 (u n) (hu n)
  have htc : CauchySeq (fun n => t n []) :=
    (physicalRestriction O Q hQO).uniformContinuous.comp_cauchySeq hzero
  have hread (n : ℕ) (w : List (Fin 4)) :
      (fun x => t n w x) =ᵐ[(volume : Measure V).restrict Q] fun x => u n w x :=
    same_physical_restriction_has_the_literal_read O Q hQO (u n w)
  refine ⟨t, ht, ?_, htc, hread⟩
  intro n
  have hrowQ : (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (u n [j] x))
      =ᵐ[(volume : Measure V).restrict Q]
      fun x => p n [] x + A x (u n [] x) + T x (u n [] x) (u n [] x) :=
    ae_mono (Measure.restrict_mono hQO le_rfl) (hrow n)
  have hfirst : ∀ᵐ x ∂(volume : Measure V).restrict Q,
      ∀ j : Fin 4, t n [j] x = u n [j] x :=
    ae_all_iff.mpr (fun j => hread n [j])
  refine Filter.EventuallyEq.trans ?_ (hrowQ.trans (hF n).symm)
  filter_upwards [hfirst] with x hx
  change (∑ j : Fin 4, signedPrincipal (g x) ε j (t n [j] x)) =
    ∑ j : Fin 4, signedPrincipal (g x) ε j (u n [j] x)
  apply Finset.sum_congr rfl
  intro j _
  rw [hx j]

private theorem nested_balls_for_the_gain
    (x₀ : V) (R r : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R ∧ 0 < R₂ ∧ R₂ < R₁ ∧
      Metric.closedBall x₀ R₁ ⊆ Metric.closedBall x₀ R ∧
      Metric.ball x₀ R₁ ⊆ Metric.ball x₀ R ∧
      Metric.ball x₀ R₂ ⊆ Metric.ball x₀ R ∧
      IsCompact (closure (Metric.ball x₀ R₂)) ∧
      closure (Metric.ball x₀ R₂) ⊆ Metric.closedBall x₀ R ∧
      closure (Metric.ball x₀ r) ⊆ Metric.ball x₀ R₂ := by
  obtain ⟨R₁, hr₁, h₁R⟩ := exists_between hrR
  obtain ⟨R₂, hr₂, h₂₁⟩ := exists_between hr₁
  have h₁ := hr.trans hr₁
  have h₂ := hr.trans hr₂
  have h₂R := h₂₁.trans h₁R
  have hc₁ : Metric.closedBall x₀ R₁ ⊆ Metric.closedBall x₀ R :=
    Metric.closedBall_subset_closedBall h₁R.le
  have hb₁ : Metric.ball x₀ R₁ ⊆ Metric.ball x₀ R :=
    Metric.ball_subset_ball h₁R.le
  have hb₂ : Metric.ball x₀ R₂ ⊆ Metric.ball x₀ R :=
    Metric.ball_subset_ball h₂R.le
  refine ⟨R₁, R₂, h₁, h₁R, h₂, h₂₁, hc₁, hb₁, hb₂, ?_, ?_, ?_⟩
  · rw [closure_ball x₀ h₂.ne']
    exact isCompact_closedBall x₀ R₂
  · rw [closure_ball x₀ h₂.ne']
    exact Metric.closedBall_subset_closedBall h₂R.le
  · rw [closure_ball x₀ hr.ne']
    exact Metric.closedBall_subset_ball hr₂

theorem bounded_pointwise_color_convergence_and_the_actual_projected_orders_force_one_more_strong_interior_order :
  ∃ δ : ℝ, 0 < δ ∧ δ < 1/16 ∧
    ∀ (U : Set V) (g : V → G4) (ε : ℝ),
    IsOpen U → U ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    (ε = 1 ∨ ε = -1) → ContDiffOn ℝ ∞ g U →
    (∀ x ∈ U, (g x).PosDef ∧ ∀ i j : Fin 4, |(1 : G4) i j - (g x)⁻¹ i j| ≤ δ) →
    ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ U → Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ (k : ℕ) (u p : ℕ → Slots O),
    ∀ (A : V → C →L[ℝ] C) (T : V → C →L[ℝ] C →L[ℝ] C),
    ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ T U →
    (∀ n, OrderedWeakJets O 1 (u n)) →
    (∀ n, OrderedWeakJets O k (p n)) →
    (∀ n, (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (u n [j] x)) =ᵐ[muO]
      fun x => p n [] x + A x (u n [] x) + T x (u n [] x) (u n [] x)) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂muO,
       (∀ n, ‖u n [] x‖ ≤ M) ∧ CauchySeq (fun n => u n [] x)) →
    (∀ w : List (Fin 4), w.length ≤ k → CauchySeq (fun n => p n w)) →
    ∀ (r : ℝ), 0 < r → r < R →
    let D := Metric.ball x₀ r
    let muD := (volume : Measure V).restrict D
    ∃ v : ℕ → Slots D, (∀ n, OrderedWeakJets D (k+1) (v n)) ∧
      (∀ n, ∀ w : List (Fin 4), w.length ≤ 1 →
        (fun x => v n w x) =ᵐ[muD] fun x => u n w x) ∧
      ∃ q : Slots D, ∀ w : List (Fin 4), w.length ≤ k+1 →
        CauchySeq (fun n => v n w) ∧ Tendsto (fun n => v n w) atTop (𝓝 (q w)) := by
  obtain ⟨δ, hδ, hsmall, hgain⟩ :=
    the_actual_signed_metric_row_gives_strong_local_convergence_from_the_original_zeroth_and_forcing_words
  refine ⟨δ, hδ, hsmall, ?_⟩
  intro U g ε hU hbox hε hg hmetric x₀ R hR hRU hunit O μO
  intro k u p A T hA hT hu hp hrow hb hpc
  have hO : IsOpen O := Metric.isOpen_ball
  have hclO : closure O = Metric.closedBall x₀ R := closure_ball x₀ hR.ne'
  have hcO : IsCompact (closure O) := by
    rw [hclO]
    exact isCompact_closedBall x₀ R
  have hOU : closure O ⊆ U := by
    rw [hclO]
    exact hRU
  have hA₀ : ContinuousOn A (closure O) := hA.continuousOn.mono hOU
  have hT₀ : ContinuousOn T (closure O) := hT.continuousOn.mono hOU
  have hp₀ : CauchySeq (fun n => p n []) := hpc [] (Nat.zero_le k)
  obtain ⟨hzero, F₀, hweak₀, hread₀, hforcing₀⟩ :=
    zero_order_forcing O hcO hO u p A T hA₀ hT₀ hb hp₀
  have hsigned₀ (n : ℕ) :
      (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (u n [j] x))
        =ᵐ[μO] fun x => F₀ n [] x :=
    (hrow n).trans (hread₀ n).symm
  -- The original solution, its zeroth convergence, and both coefficients
  -- stay fixed while only the available order of the projection varies.
  revert hp hpc
  induction k with
  | zero =>
    intro _ _ r hr hrR D μD
    have hD : IsOpen D := Metric.isOpen_ball
    have hDO : closure D ⊆ O := by
      change closure (Metric.ball x₀ r) ⊆ Metric.ball x₀ R
      rw [closure_ball x₀ hr.ne']
      exact Metric.closedBall_subset_ball hrR
    exact hgain U O D g ε hU hbox hε hg hmetric hO hcO hOU hD hDO
      0 u F₀ hu hweak₀ hsigned₀ hzero hforcing₀
  | succ k ih =>
    intro hp' hpc' r hr hrR D μD
    obtain ⟨R₁, R₂, h₁, h₁R, h₂, h₂₁, hc₁, hb₁, hb₂, hcQ, hclQ, hDQ⟩ :=
      nested_balls_for_the_gain x₀ R r hr hrR
    let P := Metric.ball x₀ R₁
    let Q := Metric.ball x₀ R₂
    have hP₁ : P ⊆ O := hb₁
    have hQO : Q ⊆ O := hb₂
    have h₁U : Metric.closedBall x₀ R₁ ⊆ U := hc₁.trans hRU
    have h₁unit : Metric.closedBall x₀ R₁ ⊆ Metric.ball (0 : V) 1 :=
      hc₁.trans hunit
    have hQU : closure Q ⊆ U := hclQ.trans hRU
    have hQ : IsOpen Q := Metric.isOpen_ball
    have hD : IsOpen D := Metric.isOpen_ball
    -- The lower-order hypothesis uses exactly the same p on O.
    have hpLower (n : ℕ) : OrderedWeakJets O k (p n) :=
      same_original_ordered_weak_jets_restrict_in_order O k (k + 1)
        (Nat.le_succ k) (p n) (hp' n)
    have hpcLower (w : List (Fin 4)) (hw : w.length ≤ k) :
        CauchySeq (fun n => p n w) :=
      hpc' w (hw.trans (Nat.le_succ k))
    obtain ⟨v, hv, hsame, q, hlim⟩ := ih hpLower hpcLower R₁ h₁ h₁R
    have hvc (w : List (Fin 4)) (hw : w.length ≤ k + 1) :
        CauchySeq (fun n => v n w) :=
      (hlim w hw).1
    have hv₀ (n : ℕ) :
        (fun x => v n [] x) =ᵐ[(volume : Measure V).restrict P] fun x => u n [] x :=
      hsame n [] (Nat.zero_le 1)
    -- The product theorem consumes the recovered derivatives on P.
    -- It supplies forcing on Q with the literal original pointwise read.
    obtain ⟨F, hweak, hread, hforcing⟩ :=
      forcing_on_the_inner_ball O U x₀ R₁ R₂ h₁ h₂ h₂₁ hU hbox h₁U h₁unit hP₁
        (k + 1) u p v A T hA hT hp' hpc' hv hvc hv₀ hb
    -- Recover the first words directly from u, independently of the chosen
    -- representative of the higher-order jet obtained by induction.
    obtain ⟨t, ht, hsigned, htc, htread⟩ :=
      restrict_original_signed_row O Q hQO g ε u p A T hu hzero hrow F hread
    obtain ⟨z, hz, hzsame, zlim, hzlim⟩ :=
      hgain U Q D g ε hU hbox hε hg hmetric hQ hcQ hQU hD hDQ
        (k + 1) t F ht hweak hsigned htc hforcing
    refine ⟨z, hz, ?_, zlim, hzlim⟩
    intro n w hw
    have hsub : D ⊆ Q := subset_closure.trans hDQ
    have htD : (fun x => t n w x) =ᵐ[μD] fun x => u n w x :=
      ae_mono (Measure.restrict_mono hsub le_rfl) (htread n w)
    exact (hzsame n w hw).trans htD

end KnotHolonomy.ProofExecution20261113.OriginalStrongInteriorOrdersForTheActualSemilinearSignedColorSystemOnOneSequence
