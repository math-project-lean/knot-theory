import KnotHolonomy.ProofExecution20261113.OriginalTheFullAffineOneFormReadReturnsItsActualStrongOrderedWordsToTheUnscaledChart
import KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousThirdJetValueAllowsEveryChosenScalarRescaling

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 924000000
set_option maxRecDepth 170000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
  (fullTensorCoefficients affineTensorSlotRead)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (Ball)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheSameContinuousThirdJetValueAllowsEveryChosenScalarRescaling
open private smaller from
  KnotHolonomy.ProofExecution20261113.OriginalTheFullAffineOneFormReadReturnsItsActualStrongOrderedWordsToTheUnscaledChart

local notation "Word₄" => List (Fin 4)
local notation "Form₄" => ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
local notation "flat₄" => Measure.restrict (volume : Measure V)

namespace KnotHolonomy.ProofExecution20261113.OriginalAllAffineWordsAndScalesShareOneContinuousRead

universe u

private abbrev Read (W : Set V) := Lp (FullRead 1) 2 (flat₄ W)

/- Restrict the entire vector valued L² class. The smaller-patch weak-jet
   lemma is stated existentially, so identify every one of its words with
   this fixed continuous linear operation before varying the input. -/
private def cut (D O : Set V) (h : O ⊆ D) : Read D →L[ℝ] Read O :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      (Measure.restrict_mono h le_rfl : flat₄ O ≤ flat₄ D))

private theorem cut_value (D O : Set V) (h : O ⊆ D) (v : Read D) :
    (fun z => cut D O h v z) =ᵐ[flat₄ O] fun z => v z := by
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      (Measure.restrict_mono h le_rfl : flat₄ O ≤ flat₄ D)) v

private theorem cut_weak (D O : Set V) (h : O ⊆ D) (k : ℕ)
    (v : Word₄ → Read D) (hv : OrderedWeakJets D k v) :
    OrderedWeakJets O k (fun l => cut D O h (v l)) := by
  obtain ⟨w, hw, hval⟩ := smaller D O h k v hv
  have he : (fun l => cut D O h (v l)) = w := by
    funext l
    apply Lp.ext
    exact (cut_value D O h (v l)).trans (hval l).symm
  rw [he]
  exact hw

private theorem cut_tensor (D O : Set V) (h : O ⊆ D)
    (v : Read D) (T : V → Form₄)
    (hv : (fun z => v z) =ᵐ[flat₄ D] fun z => fullTensorCoefficients 1 (T z)) :
    (fun z => cut D O h v z) =ᵐ[flat₄ O] fun z => fullTensorCoefficients 1 (T z) := by
  exact (cut_value D O h v).trans (ae_mono (Measure.restrict_mono h le_rfl) hv)

/- Each input derivative word is read on W. Its pullback is taken on the
   entire affine preimage D. In particular, all summands are L² classes
   for the same restricted measure before taking any finite sums. -/
private def weight (L : V ≃L[ℝ] V) (l : Word₄) (a : Fin l.length → Fin 4) : ℝ :=
  ∏ j : Fin l.length, (L (EuclideanSpace.single (l.get j) (1 : ℝ))).ofLp (a j)

private def slots (D : Set V) (L : V ≃L[ℝ] V) : Read D →L[ℝ] Read D :=
  (affineTensorSlotRead 1 L.toContinuousLinearMap).compLpL 2 (flat₄ D)

private def collectWords {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W D : Set V} (L : V ≃L[ℝ] V) (P : Read W →L[ℝ] Read D)
    (R : Word₄ → X →L[ℝ] Read W) (l : Word₄) : X →L[ℝ] Read D :=
  ∑ a : Fin l.length → Fin 4, weight L l a • P.comp (R (List.ofFn a))

private theorem collectWords_apply {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W D : Set V} (L : V ≃L[ℝ] V) (P : Read W →L[ℝ] Read D)
    (R : Word₄ → X →L[ℝ] Read W) (l : Word₄) (y : X) :
    collectWords L P R l y =
      ∑ a : Fin l.length → Fin 4, weight L l a • P (R (List.ofFn a) y) := by
  simp only [collectWords, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply]

private def affineWords {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W D : Set V} (L : V ≃L[ℝ] V) (P : Read W →L[ℝ] Read D)
    (R : Word₄ → X →L[ℝ] Read W) (l : Word₄) : X →L[ℝ] Read D :=
  (slots D L).comp (collectWords L P R l)

private theorem affineWords_apply {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W D : Set V} (L : V ≃L[ℝ] V) (P : Read W →L[ℝ] Read D)
    (R : Word₄ → X →L[ℝ] Read W) (y : X) :
    (fun l => affineWords L P R l y) = fun l : Word₄ =>
      slots D L (∑ a : Fin l.length → Fin 4, weight L l a • P (R (List.ofFn a) y)) := by
  funext l
  exact congrArg (slots D L) (collectWords_apply L P R l y)

/- The affine weak chain rule and the empty-word identity must hold for
   the same family of operators. The form T is supplied only after the
   family is constructed and after its argument y is fixed. -/
private theorem on_preimage {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Set V) (c : V) (L : V ≃L[ℝ] V) (hW : IsOpen W)
    (R : Word₄ → X →L[ℝ] Read W)
    (hR : ∀ y : X, OrderedWeakJets W 3 (fun l => R l y)) :
    let D := (fun z => c + L z) ⁻¹' W
    ∃ A : Word₄ → X →L[ℝ] Read D,
      (∀ y : X, OrderedWeakJets D 3 (fun l => A l y)) ∧
      ∀ (y : X) (T : V → Form₄),
        (fun z => R [] y z) =ᵐ[flat₄ W] (fun z => fullTensorCoefficients 1 (T z)) →
        (fun z => A [] y z) =ᵐ[flat₄ D] fun z =>
          fullTensorCoefficients 1 ((T (c + L z)).compContinuousLinearMap
            (fun _ => L.toContinuousLinearMap)) := by
  intro D
  obtain ⟨P, hp, hall⟩ :=
    same_actual_affine_normalization_reads_all_ordered_tensor_jets 1 c L W hW
  let A := affineWords L P R
  have hA (y : X) :
      OrderedWeakJets D 3 (fun l => A l y) ∧ A [] y = slots D L (P (R [] y)) := by
    have he := affineWords_apply L P R y
    have hw := hall 3 (fun l => R l y) (hR y)
    constructor
    · change OrderedWeakJets D 3 (fun l => affineWords L P R l y)
      rw [he]
      exact hw.1
    · exact (congrFun he []).trans hw.2
  refine ⟨A, fun y => (hA y).1, ?_⟩
  intro y T hT
  rw [(hA y).2]
  exact same_affine_completed_read_has_all_literal_tensor_slots 1 c L W
    (R [] y) _ (hp _) T hT

/- Keep the inclusion O ⊆ D explicit. In particular the continuous
   operators do not rely on compact containment or boundary regularity. -/
private theorem on_subset {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Set V) (c : V) (L : V ≃L[ℝ] V) (hW : IsOpen W)
    (O : Set V) (hO : O ⊆ (fun z => c + L z) ⁻¹' W)
    (R : Word₄ → X →L[ℝ] Read W)
    (hR : ∀ y : X, OrderedWeakJets W 3 (fun l => R l y)) :
    ∃ Λ : Word₄ → X →L[ℝ] Read O,
      (∀ y : X, OrderedWeakJets O 3 (fun l => Λ l y)) ∧
      ∀ (y : X) (T : V → Form₄),
        (fun z => R [] y z) =ᵐ[flat₄ W] (fun z => fullTensorCoefficients 1 (T z)) →
        (fun z => Λ [] y z) =ᵐ[flat₄ O] fun z =>
          fullTensorCoefficients 1 ((T (c + L z)).compContinuousLinearMap
            (fun _ => L.toContinuousLinearMap)) := by
  let D := (fun z => c + L z) ⁻¹' W
  obtain ⟨A, hA, hzero⟩ := on_preimage W c L hW R hR
  let Λ : Word₄ → X →L[ℝ] Read O := fun l => (cut D O hO).comp (A l)
  refine ⟨Λ, ?_, ?_⟩
  · intro y
    exact cut_weak D O hO 3 (fun l => A l y) (hA y)
  · intro y T hT
    let B : V → Form₄ := fun z =>
      (T (c + L z)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap)
    exact cut_tensor D O hO (A [] y) B (hzero y T hT)

/- No bound or sign condition on t is used. Apply the same continuous
   linear operator twice, first to u and then to its actual rescaling. -/
private theorem vanishing_norm {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set V} (A : X →L[ℝ] Read O) (u : ℕ → X)
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => ‖A (u n)‖) atTop (𝓝 0) := by
  have h : Tendsto (fun n => A (u n)) atTop (𝓝 (A 0)) :=
    (A.continuous.tendsto 0).comp hu
  rw [map_zero] at h
  simpa only [norm_zero] using h.norm

private theorem both_norms {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set V} (A : X →L[ℝ] Read O) (u : ℕ → X) (t : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0))
    (ht : Tendsto (fun n => t n • u n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖A (u n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => |t n| * ‖A (u n)‖) atTop (𝓝 0) := by
  refine ⟨vanishing_norm A u hu, ?_⟩
  have h := vanishing_norm A (fun n => t n • u n) ht
  simpa only [map_smul, norm_smul, Real.norm_eq_abs] using h

private theorem continuous_values {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    let O := Metric.ball (0 : V) (1 / 2)
    ∀ Λ : Word₄ → X →L[ℝ] Read O,
      (∀ y : X, OrderedWeakJets O 3 (fun l => Λ l y)) →
      ∀ (u : ℕ → X) (t : ℕ → ℝ),
        Tendsto u atTop (𝓝 0) →
        Tendsto (fun n => t n • u n) atTop (𝓝 0) →
        ∃ G : ℕ → V → FullRead 1,
          (∀ n, Continuous (G n) ∧
            G n =ᵐ[flat₄ (Metric.closedBall (0 : V) ((1 / 2) / 2))]
              (fun z => Λ [] (u n) z)) ∧
          TendstoUniformly G (fun _ => 0) atTop ∧
          StrongReadAt 3 (0 : V) G ∧
          StrongReadAt 3 (0 : V) (fun n z => t n • G n z) ∧
          TendstoUniformlyOn (fun n z => t n • G n z) (fun _ => 0)
            atTop (Metric.ball (0 : V) ((1 / 2) / 2)) := by
  intro O Λ hΛ u t hu ht
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : Metric.closedBall (0 : V) (1 / 2) ⊆ Ball :=
    Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)
  let a : ℕ → Word₄ → Read O := fun n l => Λ l (u n)
  let f : ℕ → V → FullRead 1 := fun n z => Λ [] (u n) z
  have ha (n : ℕ) :
      OrderedWeakJets O 3 (a n) ∧ ⇑(a n []) =ᵐ[flat₄ O] f n :=
    ⟨hΛ (u n), Filter.EventuallyEq.rfl⟩
  have hlim (l : Word₄) (_hl : l.length ≤ 3) :
      Tendsto (fun n => ‖a n l‖) atTop (𝓝 0) ∧
      Tendsto (fun n => |t n| * ‖a n l‖) atTop (𝓝 0) :=
    both_norms (Λ l) u t hu ht
  exact the_same_continuous_third_jet_value_allows_every_chosen_scalar_rescaling
    (FullRead 1) (0 : V) (1 / 2) hr hb a f ha t hlim

theorem all_affine_words_and_scales_share_one_continuous_read :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Set V) (c : V) (L : V ≃L[ℝ] V), IsOpen W →
    let O := Metric.ball (0 : V) (1 / 2)
    O ⊆ (fun z => c + L z) ⁻¹' W →
    ∀ R₀ : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ W),
    (∀ u : X, OrderedWeakJets W 3 (fun l => R₀ l u)) →
    ∃ Λ : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ O),
      (∀ u : X, OrderedWeakJets O 3 (fun l => Λ l u)) ∧
      (∀ (u : X) (T : V → Form₄),
        (fun z => R₀ [] u z) =ᵐ[flat₄ W] (fun z => fullTensorCoefficients 1 (T z)) →
        (fun z => Λ [] u z) =ᵐ[flat₄ O] fun z =>
          fullTensorCoefficients 1 ((T (c + L z)).compContinuousLinearMap
            (fun _ => L.toContinuousLinearMap))) ∧
      ∀ (u : ℕ → X) (t : ℕ → ℝ),
        Tendsto u atTop (𝓝 0) →
        Tendsto (fun n => t n • u n) atTop (𝓝 0) →
        ∃ G : ℕ → V → FullRead 1,
          (∀ n, Continuous (G n) ∧
            G n =ᵐ[flat₄ (Metric.closedBall (0 : V) ((1 / 2) / 2))]
              (fun z => Λ [] (u n) z)) ∧
          TendstoUniformly G (fun _ => 0) atTop ∧
          StrongReadAt 3 (0 : V) G ∧
          StrongReadAt 3 (0 : V) (fun n z => t n • G n z) ∧
          TendstoUniformlyOn (fun n z => t n • G n z) (fun _ => 0)
            atTop (Metric.ball (0 : V) ((1 / 2) / 2)) := by
  intro X _ _ W c L hW O hO R₀ hR
  obtain ⟨Λ, hw, hz⟩ := on_subset W c L hW O hO R₀ hR
  exact ⟨Λ, hw, hz, continuous_values Λ hw⟩

private theorem checkedExpected :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Set V) (c : V) (L : V ≃L[ℝ] V), IsOpen W →
    let O := Metric.ball (0 : V) (1 / 2)
    O ⊆ (fun z => c + L z) ⁻¹' W →
    ∀ R₀ : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ W),
    (∀ u : X, OrderedWeakJets W 3 (fun l => R₀ l u)) →
    ∃ Λ : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ O),
      (∀ u : X, OrderedWeakJets O 3 (fun l => Λ l u)) ∧
      (∀ (u : X) (T : V → Form₄),
        (fun z => R₀ [] u z) =ᵐ[flat₄ W] (fun z => fullTensorCoefficients 1 (T z)) →
        (fun z => Λ [] u z) =ᵐ[flat₄ O] fun z =>
          fullTensorCoefficients 1 ((T (c + L z)).compContinuousLinearMap
            (fun _ => L.toContinuousLinearMap))) ∧
      ∀ (u : ℕ → X) (t : ℕ → ℝ),
        Tendsto u atTop (𝓝 0) →
        Tendsto (fun n => t n • u n) atTop (𝓝 0) →
        ∃ G : ℕ → V → FullRead 1,
          (∀ n, Continuous (G n) ∧
            G n =ᵐ[flat₄ (Metric.closedBall (0 : V) ((1 / 2) / 2))]
              (fun z => Λ [] (u n) z)) ∧
          TendstoUniformly G (fun _ => 0) atTop ∧
          StrongReadAt 3 (0 : V) G ∧
          StrongReadAt 3 (0 : V) (fun n z => t n • G n z) ∧
          TendstoUniformlyOn (fun n z => t n • G n z) (fun _ => 0)
            atTop (Metric.ball (0 : V) ((1 / 2) / 2)) := all_affine_words_and_scales_share_one_continuous_read.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllAffineWordsAndScalesShareOneContinuousRead
