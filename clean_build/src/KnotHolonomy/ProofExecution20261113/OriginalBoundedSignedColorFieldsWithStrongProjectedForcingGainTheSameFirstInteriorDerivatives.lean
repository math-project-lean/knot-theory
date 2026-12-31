import KnotHolonomy.ProofExecution20261113.OriginalAlmostEverywhereBoundedColorLimitsGiveStrongConvergenceOfTheQuadraticSignedForcing
import KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalHodgeRowsWithZerothReadAndForcingConvergeInEveryHigherInteriorSlot

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (End signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain (Words)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDMeasuredPRO002SignedLocalSmoothGain (same_actual_signed_periodic_coefficients_raise_their_original_local_weak_order)
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option maxHeartbeats 78000000
set_option synthInstance.maxHeartbeats 1600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 125000000
set_option maxRecDepth 40000
open OriginalAlmostEverywhereBoundedColorLimitsGiveStrongConvergenceOfTheQuadraticSignedForcing OriginalSignedPhysicalHodgeRowsWithZerothReadAndForcingConvergeInEveryHigherInteriorSlot
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 161000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundedSignedColorFieldsWithStrongProjectedForcingGainTheSameFirstInteriorDerivatives

private theorem test_pairing_as_inner
    {μ : Measure V} (z : Lp C 2 μ) (v : V → C) (hv : MemLp v 2 μ) :
    (∫ x, inner ℝ (z x) (v x) ∂μ) =
      inner ℝ z (hv.toLp v) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  change (hv.toLp v) x = v x at hx
  rw [hx]

private theorem convergence_against_fixed_test
    {μ : Measure V} (z : ℕ → Lp C 2 μ) (y : Lp C 2 μ)
    (hz : Tendsto z atTop (𝓝 y))
    (v : V → C) (hv : MemLp v 2 μ) :
    Tendsto (fun n => ∫ x, inner ℝ (z n x) (v x) ∂μ)
      atTop (𝓝 (∫ x, inner ℝ (y x) (v x) ∂μ)) := by
  have hconst : Tendsto (fun _ : ℕ => hv.toLp v) atTop (𝓝 (hv.toLp v)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun n => inner ℝ (z n) (hv.toLp v))
      atTop (𝓝 (inner ℝ y (hv.toLp v))) :=
    hz.inner hconst
  rw [test_pairing_as_inner y v hv]
  refine hlim.congr fun n => ?_
  exact (test_pairing_as_inner (z n) v hv).symm

-- Pass each test identity to the limit with the original directional
-- derivative of the test. No pointwise choice for the limiting slots is used.
private theorem closed_first_order_test_identities
    (P : Set V) (z : ℕ → Slots P) (q : Slots P)
    (hz : ∀ n, OrderedWeakJets P 1 (z n))
    (hlim : ∀ w : List (Fin 4), w.length ≤ 1 →
      Tendsto (fun n => z n w) atTop (𝓝 (q w))) :
    OrderedWeakJets P 1 q := by
  intro w i hi v hv hvc hvP
  let μ := (volume : Measure V).restrict P
  let d : V := EuclideanSpace.single i (1 : ℝ)
  let dv : V → C := fun x => fderiv ℝ v x d
  have hv₂ : MemLp v 2 μ :=
    hv.continuous.memLp_of_hasCompactSupport hvc
  have hdv : Continuous dv :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdvc : HasCompactSupport dv :=
    HasCompactSupport.fderiv_apply ℝ hvc d
  have hdv₂ : MemLp dv 2 μ :=
    hdv.memLp_of_hasCompactSupport hdvc
  have hlength : (i :: w).length ≤ 1 := by
    rw [List.length_cons]
    exact hi
  have hleft := convergence_against_fixed_test
    (μ := μ) (fun n => z n (i :: w)) (q (i :: w))
    (hlim (i :: w) hlength) v hv₂
  have hright := convergence_against_fixed_test
    (μ := μ) (fun n => z n w) (q w) (hlim w hi.le) dv hdv₂
  have hident (n : ℕ) :
      (∫ x, inner ℝ (z n (i :: w) x) (v x) ∂μ) =
      -(∫ x, inner ℝ (z n w x) (dv x) ∂μ) :=
    hz n w i hi v hv hvc hvP
  have hleft' : Tendsto
      (fun n => -(∫ x, inner ℝ (z n w x) (dv x) ∂μ))
      atTop (𝓝 (∫ x, inner ℝ (q (i :: w) x) (v x) ∂μ)) :=
    hleft.congr hident
  exact tendsto_nhds_unique hleft' hright.neg

-- At order zero the empty word is the only constrained read.  Filling
-- the remaining slots by zero requires no weak derivative of the forcing.
private theorem zero_order_forcing_slots
    (O : Set V) (f : ℕ → Lp C 2 ((volume : Measure V).restrict O))
    (hf : CauchySeq f) :
    ∃ F : ℕ → Slots O, (∀ n, F n [] = f n) ∧
      (∀ n, OrderedWeakJets O 0 (F n)) ∧
      ∀ w : List (Fin 4), w.length ≤ 0 → CauchySeq (fun n => F n w) := by
  let F : ℕ → Slots O := fun n w =>
    match w with
    | [] => f n
    | _ :: _ => 0
  have hread (n : ℕ) : F n [] = f n := rfl
  refine ⟨F, hread, ?_, ?_⟩
  · intro n w i hi
    exact (Nat.not_lt_zero _ hi).elim
  · intro w hw
    have hempty : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact hf

theorem bounded_pointwise_color_limits_and_the_strong_projected_term_give_the_actual_first_order_interior_convergence :
  ∃ δ : ℝ, 0 < δ ∧ δ < 1/16 ∧
    ∀ (U O P : Set V) (g : V → G4) (ε : ℝ),
    IsOpen U → U ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    (ε = 1 ∨ ε = -1) → ContDiffOn ℝ ∞ g U →
    (∀ x ∈ U, (g x).PosDef ∧ ∀ i j : Fin 4, |(1 : G4) i j - (g x)⁻¹ i j| ≤ δ) →
    IsOpen O → IsCompact (closure O) → closure O ⊆ U →
    IsOpen P → closure P ⊆ O →
    ∀ (u : ℕ → Slots O) (p : ℕ → Lp C 2 ((volume : Measure V).restrict O))
    (A : V → C →L[ℝ] C) (T : V → C →L[ℝ] C →L[ℝ] C),
    (∀ n, OrderedWeakJets O 1 (u n)) →
    (∀ n, (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (u n [j] x)) =ᵐ[(volume : Measure V).restrict O]
      fun x => p n x + A x (u n [] x) + T x (u n [] x) (u n [] x)) →
    ContinuousOn A (closure O) → ContinuousOn T (closure O) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂(volume : Measure V).restrict O,
      (∀ n, ‖u n [] x‖ ≤ D) ∧ CauchySeq (fun n => u n [] x)) →
    CauchySeq p →
    ∃ v : ℕ → Slots P, (∀ n, OrderedWeakJets P 1 (v n)) ∧
      (∀ n, ∀ w : List (Fin 4), w.length ≤ 1 →
        (fun x => v n w x) =ᵐ[(volume : Measure V).restrict P] fun x => u n w x) ∧
      ∃ q : Slots P, OrderedWeakJets P 1 q ∧ ∀ w : List (Fin 4), w.length ≤ 1 →
        CauchySeq (fun n => v n w) ∧ Tendsto (fun n => v n w) atTop (𝓝 (q w)) := by
  obtain ⟨δ, hδ, hsmall, hgain⟩ :=
    the_actual_signed_metric_row_gives_strong_local_convergence_from_the_original_zeroth_and_forcing_words
  refine ⟨δ, hδ, hsmall, ?_⟩
  intro U O P g ε hU hbox hε hg hmetric hO hcO hOU hP hPO
  intro u p A T hu hrow hA hT hbounded hp
  obtain ⟨hzero, f, hf, hread⟩ :=
    bounded_pointwise_limits_of_the_actual_color_read_give_l2_convergence_of_the_whole_semilinear_row
      O u p A T hO hcO hA hT hbounded hp
  obtain ⟨F, hF, hweak, hforcing⟩ :=
    zero_order_forcing_slots O f hf
  have hsigned (n : ℕ) :
      (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (u n [j] x))
        =ᵐ[(volume : Measure V).restrict O] fun x => F n [] x := by
    rw [hF n]
    exact (hrow n).trans (hread n).symm
  obtain ⟨v, hv, hsame, q, hlim⟩ :=
    hgain U O P g ε hU hbox hε hg hmetric hO hcO hOU hP hPO
      0 u F hu hweak hsigned hzero hforcing
  have hq : OrderedWeakJets P 1 q :=
    closed_first_order_test_identities P v q hv (fun w hw => (hlim w hw).2)
  exact ⟨v, hv, hsame, q, hq, hlim⟩

end KnotHolonomy.ProofExecution20261113.OriginalBoundedSignedColorFieldsWithStrongProjectedForcingGainTheSameFirstInteriorDerivatives
