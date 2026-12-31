import KnotHolonomy.ProofExecution20261113.OriginalVanishingOrderedThirdJetsHaveOneStrongContinuousValue

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (E4 Flat OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (Ball)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (C Slots)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousThirdJetValueAllowsEveryChosenScalarRescaling

open OriginalVanishingOrderedThirdJetsHaveOneStrongContinuousValue

private theorem scaled_weak {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {O : Set E4} (a : List (Fin 4) → Lp F 2 (Flat O))
    (ha : OrderedWeakJets O 3 a) (t : ℝ) :
    OrderedWeakJets O 3 (fun w => t • a w) := by
  let T : F →L[ℝ] F := t • ContinuousLinearMap.id ℝ F
  have he : (fun w => t • a w) = (fun w => T.compLpL 2 (Flat O) (a w)) := by
    funext w
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul t (a w), T.coeFn_compLpL (a w)] with z hz hT
    exact hz.trans hT.symm
  rw [he]
  exact same_fixed_linear_read_preserves_every_actual_ordered_weak_jet T O 3 a ha

private theorem identify_scaled {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E4} {r : ℝ} (G H f : E4 → F) (t : ℝ)
    (hg : Continuous G ∧ G =ᵐ[Flat (Metric.closedBall x r)] f)
    (hh : Continuous H ∧ H =ᵐ[Flat (Metric.closedBall x r)] fun z => t • f z) :
    EqOn H (fun z => t • G z) (Metric.ball x r) := by
  have he : H =ᵐ[Flat (Metric.closedBall x r)] fun z => t • G z := by
    filter_upwards [hg.2, hh.2] with z hG hH
    exact hH.trans (congrArg (fun u : F => t • u) hG.symm)
  have hu : H =ᵐ[Flat (Metric.ball x r)] fun z => t • G z :=
    ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall he
  exact Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) hu Metric.isOpen_ball
    hh.1.continuousOn (continuous_const.smul hg.1).continuousOn

theorem the_same_continuous_third_jet_value_allows_every_chosen_scalar_rescaling :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [FiniteDimensional ℝ F] (x : E4) (R : ℝ),
      0 < R → Metric.closedBall x R ⊆ Ball →
      let O := Metric.ball x R
      ∀ (a : ℕ → List (Fin 4) → Lp F 2 (Flat O)) (f : ℕ → E4 → F),
        (∀ n, OrderedWeakJets O 3 (a n) ∧ ⇑(a n []) =ᵐ[Flat O] f n) →
        ∀ t : ℕ → ℝ,
        (∀ w : List (Fin 4), w.length ≤ 3 →
          Tendsto (fun n => ‖a n w‖) atTop (𝓝 0) ∧
          Tendsto (fun n => |t n| * ‖a n w‖) atTop (𝓝 0)) →
        ∃ G : ℕ → E4 → F,
          (∀ n, Continuous (G n) ∧ G n =ᵐ[Flat (Metric.closedBall x (R / 2))] f n) ∧
          TendstoUniformly G (fun _ => 0) atTop ∧ StrongReadAt 3 x G ∧
          StrongReadAt 3 x (fun n z => t n • G n z) ∧
          TendstoUniformlyOn (fun n z => t n • G n z) (fun _ => 0)
            atTop (Metric.ball x (R / 2)) := by
  intro F _ _ _ _ x R hr hball O a f ha t ht
  obtain ⟨G, hg, hu, hs⟩ :=
    vanishing_ordered_third_jets_have_one_strong_continuous_value
      F x R hr hball a f ha (fun w hw => (ht w hw).1)
  let b (n : ℕ) (w : List (Fin 4)) := t n • a n w
  let g (n : ℕ) (z : E4) := t n • f n z
  have hb (n : ℕ) : OrderedWeakJets O 3 (b n) ∧ ⇑(b n []) =ᵐ[Flat O] g n := by
    refine ⟨scaled_weak (a n) (ha n).1 (t n), ?_⟩
    filter_upwards [Lp.coeFn_smul (t n) (a n []), (ha n).2] with z hz he
    exact hz.trans (congrArg (fun v : F => t n • v) he)
  have hbt (w : List (Fin 4)) (hw : w.length ≤ 3) :
      Tendsto (fun n => ‖b n w‖) atTop (𝓝 0) := by
    simpa only [b, norm_smul, Real.norm_eq_abs] using (ht w hw).2
  obtain ⟨H, hh, huH, hsH⟩ :=
    vanishing_ordered_third_jets_have_one_strong_continuous_value
      F x R hr hball b g hb hbt
  have he (n : ℕ) : EqOn (H n) (fun z => t n • G n z) (Metric.ball x (R / 2)) :=
    identify_scaled (G n) (H n) (f n) (t n) (hg n) (hh n)
  refine ⟨G, hg, hu, hs, ?_, ?_⟩
  · have hx : x ∈ Ball := hball (Metric.mem_closedBall_self hr.le)
    apply (local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx).1 H _ hsH
    filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with z hz
    exact fun n => he n hz
  · exact huH.tendstoUniformlyOn.congr (Eventually.of_forall he)

private theorem checkedExpected :
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [FiniteDimensional ℝ F] (x : E4) (R : ℝ),
      0 < R → Metric.closedBall x R ⊆ Ball →
      let O := Metric.ball x R
      ∀ (a : ℕ → List (Fin 4) → Lp F 2 (Flat O)) (f : ℕ → E4 → F),
        (∀ n, OrderedWeakJets O 3 (a n) ∧ ⇑(a n []) =ᵐ[Flat O] f n) →
        ∀ t : ℕ → ℝ,
        (∀ w : List (Fin 4), w.length ≤ 3 →
          Tendsto (fun n => ‖a n w‖) atTop (𝓝 0) ∧
          Tendsto (fun n => |t n| * ‖a n w‖) atTop (𝓝 0)) →
        ∃ G : ℕ → E4 → F,
          (∀ n, Continuous (G n) ∧ G n =ᵐ[Flat (Metric.closedBall x (R / 2))] f n) ∧
          TendstoUniformly G (fun _ => 0) atTop ∧ StrongReadAt 3 x G ∧
          StrongReadAt 3 x (fun n z => t n • G n z) ∧
          TendstoUniformlyOn (fun n z => t n • G n z) (fun _ => 0)
            atTop (Metric.ball x (R / 2)) := the_same_continuous_third_jet_value_allows_every_chosen_scalar_rescaling

end KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousThirdJetValueAllowsEveryChosenScalarRescaling
