import KnotHolonomy.ProofExecution20261113.OriginalSmoothBilinearRowsPassThroughTwoStrongPhysicalFirstJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound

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
set_option maxHeartbeats 200000000
set_option maxRecDepth 66000
open OriginalSmoothBilinearRowsPassThroughTwoStrongPhysicalFirstJetLimits OriginalAllTwelveOrderedPhysicalSlotsShareOneSupportedSmoothApproximationAndLocalBound

namespace KnotHolonomy.ProofExecution20261113.OriginalAllAvailableOrderedColorDerivativesObeyTheLocalVariableBilinearWeakIdentity

theorem the_actual_bilinear_product_of_any_two_available_weak_color_words_has_the_ordered_distributional_derivative :
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    let O := Metric.ball x₀ R
    ∀ (i : Fin 4) (T : V → C →L[ℝ] C →L[ℝ] C),
    let d := EuclideanSpace.single i (1 : ℝ)
    let muO := (volume : Measure V).restrict O
    let dx := fun (f : V → C) (x : V) => fderiv ℝ f x d
    let dT := fun x => fderiv ℝ T x d
    ContDiffOn ℝ ∞ T O → ContinuousOn T (closure O) → ContinuousOn dT (closure O) →
    ∀ (k m : ℕ) (a b : Slots O), OrderedWeakJets O k a → OrderedWeakJets O m b →
    ∀ l s : List (Fin 4), l.length < k → s.length < m →
    let u := a l
    let v := b s
    let du := a (i::l)
    let dv := b (i::s)
    ∀ φ : V → C, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x, inner ℝ (dT x (u x) (v x) + T x (du x) (v x) + T x (u x) (dv x)) (φ x) ∂muO) =
        -(∫ x, inner ℝ (T x (u x) (v x)) (dx φ x) ∂muO) := by
  intro x₀ R hR hbox O i T d muO dx dT ht hT hdT k m a b ha hb l s hl hS
    u v du dv φ hφ hc hs
  let K := tsupport φ
  have hk : IsCompact K := hc
  have hm : MeasurableSet K := hk.measurableSet
  have ho : IsOpen O := Metric.isOpen_ball
  have hcl : IsCompact (closure O) := by
    unfold O
    rw [closure_ball x₀ hR.ne']
    exact isCompact_closedBall x₀ R
  let A : Slots O := fun w => a (w ++ l)
  let B : Slots O := fun w => b (w ++ s)
  have hA : OrderedWeakJets O 1 A := by
    intro w j hw
    have he : w.length = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hw)
    exact ha (w ++ l) j (by simpa [List.length_append, he] using hl)
  have hB : OrderedWeakJets O 1 B := by
    intro w j hw
    have he : w.length = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hw)
    exact hb (w ++ s) j (by simpa [List.length_append, he] using hS)
  obtain ⟨_, _, core⟩ :=
    each_order_of_the_actual_twelve_color_weak_field_has_one_bounded_smooth_approximation_on_the_smaller_compact_set
      x₀ R hR hbox K hk hs 1
  obtain ⟨U, f, P, hf, hP⟩ := core A hA
  obtain ⟨W, g, Q, hg, hQ⟩ := core B hB
  obtain ⟨eu, ef, tf, _⟩ := hP [] (by simp)
  obtain ⟨ev, eg, tg, _⟩ := hQ [] (by simp)
  obtain ⟨edu, edf, tdf, _⟩ := hP [i] (by simp)
  obtain ⟨edv, edg, tdg, _⟩ := hQ [i] (by simp)
  have hid :=
    the_actual_variable_bilinear_product_rule_passes_to_two_local_strong_first_jet_limits
      O i T ho hcl ht hT hdT f g
      (fun n => P n []) (fun n => Q n []) (fun n => P n [i]) (fun n => Q n [i])
      (U []) (W []) (U [i]) (W [i])
      (fun n => ⟨(hf n).1, (hf n).2.1, (hf n).2.2,
        (hg n).1, (hg n).2.1, (hg n).2.2, ef n, eg n, edf n, edg n⟩)
      tf tg tdf tdg φ hφ hc hs
  have he : ∀ᵐ x ∂muO, x ∈ K →
      U [] x = u x ∧ W [] x = v x ∧ U [i] x = du x ∧ W [i] x = dv x := by
    apply ae_mono (Measure.restrict_le_self (μ := (volume : Measure V)) (s := O))
    apply (ae_restrict_iff' hm).mp
    filter_upwards [eu, ev, edu, edv] with x h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  refine Eq.trans ?_ (hid.trans ?_)
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases h : x ∈ K
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx h
      rw [h₁, h₂, h₃, h₄]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport h
      simp only [hz, inner_zero_right]
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases h : x ∈ K
    · obtain ⟨h₁, h₂, _, _⟩ := hx h
      rw [h₁, h₂]
    · have hz : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ h
      simp [dx, hz]

end KnotHolonomy.ProofExecution20261113.OriginalAllAvailableOrderedColorDerivativesObeyTheLocalVariableBilinearWeakIdentity
