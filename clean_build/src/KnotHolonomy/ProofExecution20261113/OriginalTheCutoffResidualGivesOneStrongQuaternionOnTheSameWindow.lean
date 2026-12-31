import KnotHolonomy.ProofExecution20261113.OriginalFourComplexReadingsGiveOneQuaternionAtBothScales
import KnotHolonomy.ProofExecution20261113.OriginalOneComplexResidualRowAndItsRescalingUseTheSameOrderedJets
import KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousThirdJetValueAllowsEveryChosenScalarRescaling

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped _root_.Topology InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (Flat OrderedWeakJets)
open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (Ball)
open OriginalFourComplexReadingsGiveOneQuaternionAtBothScales
open OriginalOneComplexResidualRowAndItsRescalingUseTheSameOrderedJets
open OriginalTheSameContinuousThirdJetValueAllowsEveryChosenScalarRescaling

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCutoffResidualGivesOneStrongQuaternionOnTheSameWindow

private theorem remove_cutoff
    (x : E4) (r : ℝ) (hr : 0 < r)
    (θ : E4 → ℝ) (hθ : EqOn θ 1 (Metric.closedBall x r))
    (g v : E4 → C4)
    (he : g =ᵐ[Flat (Metric.closedBall x (r / 2))] (fun z => θ z • v z)) :
    g =ᵐ[Flat (Metric.ball x (r / 2))] v := by
  have he' : g =ᵐ[Flat (Metric.ball x (r / 2))] (fun z => θ z • v z) :=
    ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall he
  filter_upwards [he', ae_restrict_mem (μ := (volume : Measure E4))
    Metric.isOpen_ball.measurableSet] with z hz hm
  have hz' : z ∈ Metric.closedBall x r :=
    Metric.closedBall_subset_closedBall (half_le_self hr.le)
      (Metric.ball_subset_closedBall hm)
  have hu : θ z = 1 := hθ hz'
  change g z = θ z • v z at hz
  rw [hz, hu, one_smul]

theorem the_cutoff_residual_gives_one_strong_quaternion_on_the_same_window :
  ∀ (x : E4) (r : ℝ), 0 < r → Metric.closedBall x r ⊆ Ball →
  ∀ (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (t : ℕ → ℝ)
    (R : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (θ : E4 → ℝ), EqOn θ 1 (Metric.closedBall x r) →
  ∀ v : Fin 4 → ℕ → E4 → C4,
    (∀ l n z i, v l n z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ)) →
  ∀ B : ℕ → ℝ, (∀ n, 0 ≤ B n) →
    Tendsto B atTop (𝓝 0) →
    Tendsto (fun n => |t n| * B n) atTop (𝓝 0) →
    (∀ n l,
      ∃ (U : Fin 4 → E4 → C4)
        (D : Fin 4 → Fin 4 → E4 → C4)
        (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
        (MemLp (fun z => θ z • v l n z) 2 volume ∧
          (eLpNorm (fun z => θ z • v l n z) 2 volume).toReal ≤ B n) ∧
        (∀ j, MemLp (U j) 2 volume ∧
          firstWeakJet (fun z => θ z • v l n z) (U j) j ∧
          (eLpNorm (U j) 2 volume).toReal ≤ B n) ∧
        (∀ j k, MemLp (D j k) 2 volume ∧ firstWeakJet (U j) (D j k) k ∧
          (eLpNorm (D j k) 2 volume).toReal ≤ B n) ∧
        (∀ j k i, MemLp (Q j k i) 2 volume ∧ firstWeakJet (D j k) (Q j k i) i ∧
          (eLpNorm (Q j k i) 2 volume).toReal ≤ B n)) →
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x (r / 2)), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x (T j)) ∧
      ∀ j, StrongReadAt 3 x (fun n z => t n • T j n z) := by
  intro x r hr hball b coord t R θ hθ v hv B hB hlim hscaled hjets
  let _ : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
  let O := Metric.ball x r
  let f := fun (l : Fin 4) (n : ℕ) (z : E4) => θ z • v l n z
  have hrow (l : Fin 4) :
      ∃ G : ℕ → E4 → C4,
        (∀ n, Continuous (G n) ∧ G n =ᵐ[Flat (Metric.ball x (r / 2))] v l n) ∧
        StrongReadAt 3 x G ∧ StrongReadAt 3 x (fun n z => t n • G n z) := by
    have hex (n : ℕ) :
        ∃ a : List (Fin 4) → Lp C4 2 (Flat O),
          (OrderedWeakJets O 3 a ∧ ⇑(a []) =ᵐ[Flat O] f l n) ∧
          ∀ w : List (Fin 4), w.length ≤ 3 →
            ‖a w‖ ≤ B n ∧ |t n| * ‖a w‖ ≤ |t n| * B n := by
      obtain ⟨U, D, Q, h0, h1, h2, h3⟩ := hjets n l
      obtain ⟨a, hw, _, he, _, hn⟩ :=
        one_complex_residual_row_and_its_rescaling_use_the_same_ordered_jets
          O Metric.isOpen_ball (f l n) U D Q (B n) (hB n) h0 h1 h2 h3 (t n)
      refine ⟨a, ⟨hw, he⟩, ?_⟩
      intro w hlen
      refine ⟨(hn w hlen).1, ?_⟩
      have hs : ‖t n • a w‖ ≤ |t n| * B n := (hn w hlen).2
      rwa [norm_smul, Real.norm_eq_abs] at hs
    let a := fun n => Classical.choose (hex n)
    have ha (n : ℕ) : OrderedWeakJets O 3 (a n) ∧ ⇑(a n []) =ᵐ[Flat O] f l n :=
      (Classical.choose_spec (hex n)).1
    have ht (w : List (Fin 4)) (hw : w.length ≤ 3) :
        Tendsto (fun n => ‖a n w‖) atTop (𝓝 0) ∧
        Tendsto (fun n => |t n| * ‖a n w‖) atTop (𝓝 0) := by
      have hbounds (n : ℕ) :
          ‖a n w‖ ≤ B n ∧ |t n| * ‖a n w‖ ≤ |t n| * B n :=
        (Classical.choose_spec (hex n)).2 w hw
      constructor
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun _ => norm_nonneg _) (fun n => (hbounds n).1)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
          (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) (fun n => (hbounds n).2)
    obtain ⟨G, hg, _, hs, htG, _⟩ :=
      the_same_continuous_third_jet_value_allows_every_chosen_scalar_rescaling
        C4 x r hr hball a (f l) ha t ht
    refine ⟨G, ?_, hs, htG⟩
    intro n
    exact ⟨(hg n).1, remove_cutoff x r hr θ hθ (G n) (v l n) (hg n).2⟩
  let G := fun l => Classical.choose (hrow l)
  have hc (l : Fin 4) (n : ℕ) : Continuous (G l n) :=
    ((Classical.choose_spec (hrow l)).1 n).1
  have hs (l : Fin 4) : StrongReadAt 3 x (G l) :=
    (Classical.choose_spec (hrow l)).2.1
  have ht (l : Fin 4) : StrongReadAt 3 x (fun n z => t n • G l n z) :=
    (Classical.choose_spec (hrow l)).2.2
  have he (n : ℕ) : ∀ᵐ z ∂volume.restrict (Metric.ball x (r / 2)),
      ∀ l i, G l n z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ) := by
    apply ae_all_iff.mpr
    intro l
    have hvG : G l n =ᵐ[Flat (Metric.ball x (r / 2))] v l n :=
      ((Classical.choose_spec (hrow l)).1 n).2
    filter_upwards [hvG] with z hz
    intro i
    rw [hz]
    exact hv l n z i
  have hx : x ∈ Ball := hball (Metric.mem_closedBall_self hr.le)
  obtain ⟨ha, hcont, hstrong, hscale, _⟩ :=
    four_complex_readings_give_one_quaternion_at_both_scales
      x hx (r / 2) (half_pos hr) b coord t R G hc hs ht he
  exact ⟨fun j n z => ∑ l : Fin 4, (G l n z (coord.symm j)).re • b l,
    ha, hcont, hstrong, hscale⟩

private theorem checkedExpected :
  ∀ (x : E4) (r : ℝ), 0 < r → Metric.closedBall x r ⊆ Ball →
  ∀ (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (t : ℕ → ℝ)
    (R : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (θ : E4 → ℝ), EqOn θ 1 (Metric.closedBall x r) →
  ∀ v : Fin 4 → ℕ → E4 → C4,
    (∀ l n z i, v l n z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ)) →
  ∀ B : ℕ → ℝ, (∀ n, 0 ≤ B n) →
    Tendsto B atTop (𝓝 0) →
    Tendsto (fun n => |t n| * B n) atTop (𝓝 0) →
    (∀ n l,
      ∃ (U : Fin 4 → E4 → C4)
        (D : Fin 4 → Fin 4 → E4 → C4)
        (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
        (MemLp (fun z => θ z • v l n z) 2 volume ∧
          (eLpNorm (fun z => θ z • v l n z) 2 volume).toReal ≤ B n) ∧
        (∀ j, MemLp (U j) 2 volume ∧
          firstWeakJet (fun z => θ z • v l n z) (U j) j ∧
          (eLpNorm (U j) 2 volume).toReal ≤ B n) ∧
        (∀ j k, MemLp (D j k) 2 volume ∧ firstWeakJet (U j) (D j k) k ∧
          (eLpNorm (D j k) 2 volume).toReal ≤ B n) ∧
        (∀ j k i, MemLp (Q j k i) 2 volume ∧ firstWeakJet (D j k) (Q j k i) i ∧
          (eLpNorm (Q j k i) 2 volume).toReal ≤ B n)) →
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x (r / 2)), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x (T j)) ∧
      ∀ j, StrongReadAt 3 x (fun n z => t n • T j n z) := the_cutoff_residual_gives_one_strong_quaternion_on_the_same_window

end KnotHolonomy.ProofExecution20261113.OriginalTheCutoffResidualGivesOneStrongQuaternionOnTheSameWindow
