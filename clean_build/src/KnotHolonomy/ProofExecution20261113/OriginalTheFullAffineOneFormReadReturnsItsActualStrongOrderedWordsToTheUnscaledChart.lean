import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors oneReadTwelve)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients affineTensorSlotRead)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open private modelActualEquiv from KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
set_option maxHeartbeats 924000000
set_option maxRecDepth 170000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFullAffineOneFormReadReturnsItsActualStrongOrderedWordsToTheUnscaledChart

private abbrev flat (O : Set V) := (volume : Measure V).restrict O
private abbrev Word := List (Fin 4)
private abbrev Jets (O : Set V) := Word → Lp (FullRead 1) 2 (flat O)
private abbrev Form := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel

open scoped Matrix Matrix.Norms.Elementwise in
private theorem colorCount : Colors = 3 := by
  let f : ASDAdjoint.AdjointModel ≃ₗ[ℝ] (ℝ × ℂ) :=
    modelActualEquiv.trans SU2Coordinates.coordinates.toLinearEquiv
  change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
  rw [f.finrank_eq, Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]

private def readC : FullRead 1 →L[ℝ] C :=
  (oneReadTwelve colorCount).toContinuousLinearEquiv.toContinuousLinearMap

private theorem smaller (U O : Set V) (h : O ⊆ U) (k : ℕ) (u : Jets U)
    (hu : OrderedWeakJets U k u) :
    ∃ v : Jets O, OrderedWeakJets O k v ∧ ∀ l, (fun z => v l z) =ᵐ[flat O] fun z => u l z := by
  let A := (oneReadTwelve colorCount).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let w : Slots U := fun l => readC.compLpL 2 (flat U) (u l)
  let q : Slots O := fun l => physicalRestriction U O h (w l)
  have hw := same_fixed_linear_read_preserves_every_actual_ordered_weak_jet readC U k u hu
  have hq := same_actual_ordered_weak_jets_restrict_to_the_smaller_patch U O h k w hw
  refine ⟨_, same_fixed_linear_read_preserves_every_actual_ordered_weak_jet A O k q hq, ?_⟩
  intro l
  have hr : (fun z => w l z) =ᵐ[flat O] fun z => readC (u l z) :=
    ae_mono (Measure.restrict_mono h le_rfl) (readC.coeFn_compLpL (u l))
  filter_upwards [A.coeFn_compLpL (q l),
    same_physical_restriction_has_the_literal_read U O h (w l), hr] with z ha hb hc
  change A.compLpL 2 (flat O) (q l) z = u l z
  rw [ha]
  change A (physicalRestriction U O h (w l) z) = _
  rw [hb, hc]
  exact (oneReadTwelve colorCount).symm_apply_apply _

private theorem agree (O : Set V) (ho : IsOpen O) (hc : IsCompact (closure O))
    (k : ℕ) (u v : Jets O) (hu : OrderedWeakJets O k u) (hv : OrderedWeakJets O k v)
    (hz : u [] = v []) (l : Word) (hl : l.length ≤ k) : u l = v l := by
  have he := same_original_zero_read_determines_every_available_physical_weak_word O ho hc k _ _
    (same_fixed_linear_read_preserves_every_actual_ordered_weak_jet readC O k u hu)
    (same_fixed_linear_read_preserves_every_actual_ordered_weak_jet readC O k v hv)
    (congrArg (readC.compLpL 2 (flat O)) hz) l hl
  change readC.compLpL 2 (flat O) (u l) = readC.compLpL 2 (flat O) (v l) at he
  apply Lp.ext
  filter_upwards [readC.coeFn_compLpL (u l), readC.coeFn_compLpL (v l)] with z ha hb
  apply (oneReadTwelve colorCount).injective
  change readC (u l z) = readC (v l z)
  exact ha.symm.trans ((congrArg (fun f : Lp C 2 (flat O) => f z) he).trans hb)

private def liftForm (c : V) (L : V ≃L[ℝ] V) (T : V → Form) (z : V) : Form :=
  (T (c + L z)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap)

private theorem transport (U : Set V) (hu : IsOpen U) (c : V) (L : V ≃L[ℝ] V)
    (k : ℕ) (T : ℕ → V → Form) (u : ℕ → Jets U)
    (hw : ∀ n, OrderedWeakJets U k (u n))
    (hz : ∀ n, (fun z => u n [] z) =ᵐ[flat U] fun z => fullTensorCoefficients 1 (T n z)) :
    let O := (fun z => c + L z) ⁻¹' U
    ∃ v : ℕ → Jets O, (∀ n, OrderedWeakJets O k (v n)) ∧
      (∀ n, (fun z => v n [] z) =ᵐ[flat O] fun z => fullTensorCoefficients 1 (liftForm c L (T n) z)) ∧
      ((∀ l : Word, l.length ≤ k → CauchySeq (fun n => u n l)) →
        ∀ l : Word, l.length ≤ k → CauchySeq (fun n => v n l)) := by
  intro O
  obtain ⟨P, hp, hall⟩ :=
    same_actual_affine_normalization_reads_all_ordered_tensor_jets 1 c L U hu
  let S := (affineTensorSlotRead 1 L.toContinuousLinearMap).compLpL 2 (flat O)
  let coeff (l : Word) (a : Fin l.length → Fin 4) :=
    ∏ j : Fin l.length, (L (EuclideanSpace.single (l.get j) (1 : ℝ))).ofLp (a j)
  let v : ℕ → Jets O := fun n l =>
    S (∑ a : Fin l.length → Fin 4, coeff l a • P (u n (List.ofFn a)))
  refine ⟨v, fun n => (hall k (u n) (hw n)).1, ?_, ?_⟩
  · intro n
    have he : v n [] = S (P (u n [])) := (hall k (u n) (hw n)).2
    rw [he]
    exact same_affine_completed_read_has_all_literal_tensor_slots 1 c L U
      (u n []) _ (hp _) (T n) (hz n)
  · intro h l hl
    have hh (a : Fin l.length → Fin 4) :=
      cauchySeq_tendsto_of_complete (h (List.ofFn a) (by simpa using hl))
    choose b hb using hh
    have ht : Tendsto (fun n => ∑ a : Fin l.length → Fin 4, coeff l a • P (u n (List.ofFn a)))
        atTop (𝓝 (∑ a : Fin l.length → Fin 4, coeff l a • P (b a))) :=
      tendsto_finsetSum Finset.univ fun a _ =>
        ((P.continuous.tendsto _).comp (hb a)).const_smul (coeff l a)
    exact ((S.continuous.tendsto _).comp ht).cauchySeq

theorem the_same_affine_one_form_read_and_every_ordered_word_return_from_small_balls_to_the_actual_native_open_set :
  ∀ (k : ℕ) (x center : V) (L : V ≃L[ℝ] V) (U : Set V),
    let α := fun z => center + L z
    let μ := (volume : Measure V).restrict U
    let E := ASDAdjoint.AdjointModel
    IsOpen U → α x ∈ U →
    ∀ (T : ℕ → V → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) E)
      (J : ℕ → List (Fin 4) → Lp (FullRead 1) 2 μ),
      (∀ n, OrderedWeakJets U k (J n)) →
      (∀ n, (fun z => J n [] z) =ᵐ[μ] fun z => fullTensorCoefficients 1 (T n z)) →
      (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        let O := Metric.ball x r
        let ν := (volume : Measure V).restrict O
        ∀ d : ℕ → List (Fin 4) → Lp (FullRead 1) 2 ν,
          (∀ n, OrderedWeakJets O k (d n)) →
          (∀ n, (fun z => d n [] z) =ᵐ[ν] fun z =>
            fullTensorCoefficients 1 ((T n (α z)).compContinuousLinearMap
              (fun _ => L.toContinuousLinearMap))) →
          ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => d n l)) →
      ∃ W : Set V, IsOpen W ∧ α x ∈ W ∧ W ⊆ U ∧
        ∀ l : List (Fin 4), l.length ≤ k → ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            eLpNorm (fun z => J m l z - J n l z) 2 (μ.restrict W) < ENNReal.ofReal ε := by
  intro k x center L U α μ E hU hx T J hJ hzero hsmall
  let D := α ⁻¹' U
  have ha : Continuous α := continuous_const.add L.continuous
  have hD : IsOpen D := hU.preimage ha
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD x hx
  obtain ⟨r, hr, hpos, hlt⟩ := (hsmall.and
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hδ)))).exists
  let O := Metric.ball x r
  have hOD : O ⊆ D := (Metric.ball_subset_ball (le_of_lt hlt)).trans hball
  obtain ⟨u, hw, hz, _⟩ := transport U hU center L k T J hJ hzero
  choose d hd hdval using fun n => smaller D O hOD k (u n) (hw n)
  let R := fun n => liftForm center L (T n)
  have hd0 (n : ℕ) : (fun z => d n [] z) =ᵐ[flat O] fun z => fullTensorCoefficients 1 (R n z) :=
    (hdval n []).trans (ae_mono (Measure.restrict_mono hOD le_rfl) (hz n))
  have hseq := hr d hd hd0
  let c := -L.symm center
  let β := fun z => c + L.symm z
  have hleft (z : V) : β (α z) = z := by
    simp [β, c, α]
  have hright (z : V) : α (β z) = z := by
    simp [β, c, α]
  let W := β ⁻¹' O
  have hW : IsOpen W := Metric.isOpen_ball.preimage (continuous_const.add L.symm.continuous)
  have hxW : α x ∈ W := by
    change β (α x) ∈ Metric.ball x r
    rw [hleft]
    exact Metric.mem_ball_self hpos
  have hWU : W ⊆ U := by
    intro z h
    have hh : α (β z) ∈ U := hOD h
    rwa [hright] at hh
  have hcompact : IsCompact (closure W) := by
    have hc := (isCompact_closedBall x r).image ha
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hc.isClosed
    intro z hz'
    exact ⟨β z, Metric.ball_subset_closedBall hz', hright z⟩
  obtain ⟨v, hv, hv0, hvseq⟩ := transport O Metric.isOpen_ball c L.symm k R d hd hd0
  have hform (n : ℕ) (z : V) : liftForm c L.symm (R n) z = T n z := by
    apply ContinuousMultilinearMap.ext
    intro y
    change T n (α (β z)) (fun i => L (L.symm (y i))) = T n z y
    simp only [hright, ContinuousLinearEquiv.apply_symm_apply]
  have hval (n : ℕ) (l : Word) (hl : l.length ≤ k) :
      (fun z => v n l z) =ᵐ[flat W] fun z => J n l z := by
    obtain ⟨w, hw', he⟩ := smaller U W hWU k (J n) (hJ n)
    have he0 : v n [] = w [] := by
      apply Lp.ext
      have hj : (fun z => J n [] z) =ᵐ[flat W] fun z => fullTensorCoefficients 1 (T n z) :=
        ae_mono (Measure.restrict_mono hWU le_rfl) (hzero n)
      refine (hv0 n).trans ?_
      simp only [hform]
      exact (he []).trans hj |>.symm
    rw [agree W hW hcompact k (v n) w (hv n) hw' he0 l hl]
    exact he l
  refine ⟨W, hW, hxW, hWU, ?_⟩
  intro l hl ε hε
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp (hvseq hseq l hl)
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hh := hN m hm n hn
  rw [Lp.edist_def] at hh
  have hmW : μ.restrict W = flat W := Measure.restrict_restrict_of_subset hWU
  rw [hmW]
  exact lt_of_eq_of_lt (eLpNorm_congr_ae ((hval m l hl).sub (hval n l hl)).symm) hh

end KnotHolonomy.ProofExecution20261113.OriginalTheFullAffineOneFormReadReturnsItsActualStrongOrderedWordsToTheUnscaledChart
