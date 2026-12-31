import KnotHolonomy.ProofExecution20261113.OriginalASDStrictWindowsGiveItsActualExtractionBasis
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAlignedExtractionWindowsUseTheirActualProductJets

universe u v w z

export OriginalASDStrictWindowsGiveItsActualExtractionBasis (originalRankedStrictWindow)

def shiftMap {Y : Type u} [TopologicalSpace Y] (s : ℝ) : C(ℝ × Y, ℝ × Y) :=
  ⟨fun x => (x.1 + s, x.2), (continuous_fst.add continuous_const).prodMk continuous_snd⟩

theorem the_actual_product_time_shift_preserves_the_same_measure :
∀ (Y : Type u) [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    (σ : Measure Y) [SigmaFinite σ],
    (∀ s : ℝ, MeasurePreserving (shiftMap (Y := Y) s) ((volume : Measure ℝ).prod σ) ((volume : Measure ℝ).prod σ)) ∧
    Continuous (shiftMap (Y := Y)) := by
  intro Y _ _ _ σ _
  refine ⟨fun s => ?_, ?_⟩
  · exact (measurePreserving_add_right (volume : Measure ℝ) s).prod (MeasurePreserving.id σ)
  · exact ContinuousMap.continuous_of_continuous_uncurry (shiftMap (Y := Y)) <|
      ((continuous_fst.comp continuous_snd).add continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)

private theorem continuous_setIntegral_lp_two_norm_sq
    {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [NormedAddCommGroup E]
    {X : Type w} [TopologicalSpace X]
    (μ : Measure Ω) (W : Set Ω) (hW : MeasurableSet W)
    (f : X → Lp E 2 μ) (hf : Continuous f) :
    Continuous (fun x => ∫ t in W, ‖f x t‖ ^ 2 ∂μ) := by
  let time : Ω → ℝ := W.indicator (fun _ => (1 : ℝ))
  have hTimeMeas : Measurable time := measurable_const.indicator hW
  have hSetEq : {q : Ω | (1 : ℝ) ≤ time q} = W := by
    ext q
    by_cases hq : q ∈ W
    · simp [time, hq]
    · simp [time, hq]
  have hTailEq : ∀ b : Lp E 2 μ,
      OriginalASDStrictWindowsGiveItsActualExtractionBasis.actualTemporalTail time b 1 =
        ∫ t in W, ‖b t‖ ^ 2 ∂μ := by
    intro b
    unfold OriginalASDStrictWindowsGiveItsActualExtractionBasis.actualTemporalTail
    rw [hSetEq]
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let g : X → ℝ := fun x => (‖f x‖ + ‖f x₀‖) * ‖f x - f x₀‖
  have hgCont : Continuous g :=
    (hf.norm.add continuous_const).mul (hf.sub continuous_const).norm
  have hg0 : g x₀ < ε := by
    have h0 : g x₀ = 0 := by simp [g]
    rw [h0]
    exact hε
  refine Filter.mem_of_superset ((isOpen_Iio.preimage hgCont).mem_nhds hg0) ?_
  intro x hx
  have hDiff :=
    (OriginalASDStrictWindowsGiveItsActualExtractionBasis.the_actual_temporal_tail_and_middle_preserve_energy_and_the_l2_difference
      Ω E μ time hTimeMeas (f x) (f x₀) 1 1).2.2.2.1
  rw [hTailEq (f x), hTailEq (f x₀)] at hDiff
  have hxLt : g x < ε := hx
  change dist (∫ t in W, ‖f x t‖ ^ 2 ∂μ) (∫ t in W, ‖f x₀ t‖ ^ 2 ∂μ) < ε
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hDiff hxLt

theorem the_same_ordered_product_jets_have_joint_aligned_window_energy :
∀ (Y : Type u) [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [R1Space Y]
    (σ : Measure Y) [SigmaFinite σ]
    [((volume : Measure ℝ).prod σ).InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ((volume : Measure ℝ).prod σ)]
    (E : Type v) [NormedAddCommGroup E] (m : ℕ)
    (X : Type w) [TopologicalSpace X] (L : X → ℝ)
    (jet : X → Fin m → Lp E 2 ((volume : Measure ℝ).prod σ)) (ref : Fin m → Lp E 2 ((volume : Measure ℝ).prod σ))
    (W : Fin m → Set (ℝ × Y)),
    Continuous L → Continuous jet → (∀ i, MeasurableSet (W i)) →
    ∃ hShift : ∀ s : ℝ, MeasurePreserving (shiftMap (Y := Y) s) ((volume : Measure ℝ).prod σ) ((volume : Measure ℝ).prod σ),
      let d : X → Fin m → Lp E 2 ((volume : Measure ℝ).prod σ) := fun x i =>
        Lp.compMeasurePreserving (shiftMap (L x)) (hShift (L x)) (jet x i) - ref i
      (∀ i, Continuous (fun x => d x i)) ∧
      (∀ i, Continuous (fun x => (∫ t in W i, ‖d x i t‖ ^ 2 ∂((volume : Measure ℝ).prod σ)))) ∧
      Continuous (fun x => ∑ i : Fin m, ∫ t in W i, ‖d x i t‖ ^ 2 ∂((volume : Measure ℝ).prod σ)) := by
  intro Y _ _ _ _ σ _ _ _ E _ m X _ L jet ref W hL hJet hW
  obtain ⟨hShift, hShiftCont⟩ :=
    the_actual_product_time_shift_preserves_the_same_measure Y σ
  refine ⟨hShift, ?_⟩
  dsimp only
  let d : X → Fin m → Lp E 2 ((volume : Measure ℝ).prod σ) := fun x i =>
    Lp.compMeasurePreserving (shiftMap (L x)) (hShift (L x)) (jet x i) - ref i
  have hdCont : ∀ i : Fin m, Continuous (fun x => d x i) := by
    intro i
    have hJetI : Continuous (fun x => jet x i) := (continuous_apply i).comp hJet
    have hShiftL : Continuous (fun x => shiftMap (Y := Y) (L x)) := hShiftCont.comp hL
    have hComp : Continuous (fun x =>
        Lp.compMeasurePreserving (shiftMap (Y := Y) (L x)) (hShift (L x)) (jet x i)) :=
      hJetI.compMeasurePreservingLp hShiftL (fun x => hShift (L x)) ENNReal.ofNat_ne_top
    exact hComp.sub continuous_const
  have hEnergyCont :
      ∀ i : Fin m, Continuous (fun x => ∫ t in W i, ‖d x i t‖ ^ 2 ∂((volume : Measure ℝ).prod σ)) :=
    fun i => continuous_setIntegral_lp_two_norm_sq ((volume : Measure ℝ).prod σ)
      (W i) (hW i) (fun x => d x i) (hdCont i)
  refine ⟨hdCont, hEnergyCont, ?_⟩
  exact continuous_finsetSum Finset.univ fun i _ => hEnergyCont i

private theorem isOpen_forall_lt_two_upper
    {X : Type w} [TopologicalSpace X]
    (f g : ℕ → X → ℝ) (ε : ℝ)
    (hCont : ∀ i, Continuous (f i) ∧ Continuous (g i)) (n : ℕ) :
    IsOpen {x : X | ∀ i < n, f i x < ε ∧ g i x < ε} := by
  induction n with
  | zero =>
    have hUniv : {x : X | ∀ i < 0, f i x < ε ∧ g i x < ε} = Set.univ := by
      ext x
      simp
    rw [hUniv]
    exact isOpen_univ
  | succ k ih =>
    have hInter :
        {x : X | ∀ i < k + 1, f i x < ε ∧ g i x < ε} =
          {x : X | ∀ i < k, f i x < ε ∧ g i x < ε} ∩
            ({x : X | f k x < ε} ∩ {x : X | g k x < ε}) := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩
      · rintro ⟨hk, hlast⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hk i hlt
        · exact hlast
    rw [hInter]
    exact ih.inter ((isOpen_Iio.preimage (hCont k).1).inter (isOpen_Iio.preimage (hCont k).2))

theorem the_same_paired_witness_tests_give_an_open_saturated_window :
∀ (X : Type w) (M : Type z) [TopologicalSpace X] [TopologicalSpace M]
    (q : X → M) (W : Type u) (allowed : W → Set X)
    (beg fin mid len : W → X → ℝ)
    (body exit : W → ℕ → X → ℝ) (J ε R : ℝ) (n : ℕ),
    Continuous q → IsOpenMap q → (∀ a, IsOpen (allowed a)) →
    (∀ a, Continuous (beg a) ∧ Continuous (fin a) ∧ Continuous (mid a) ∧ Continuous (len a) ∧
      ∀ i, Continuous (body a i) ∧ Continuous (exit a i)) →
    let U := {x : X | ∃ a : W, x ∈ allowed a ∧
      J < beg a x ∧ fin a x < J ∧ mid a x < ε ∧ R < len a x ∧
      ∀ i < n, body a i x < ε ∧ exit a i x < ε}
    IsOpen U ∧ IsOpen (q '' U) ∧ IsOpen (q ⁻¹' (q '' U)) ∧
    ∀ x : X, q x ∈ q '' U ↔ ∃ y : X, q y = q x ∧ y ∈ U := by
  intro X M _ _ q W allowed beg fin mid len body exit J ε R n hqCont hqOpen hAllowed hCont
  dsimp only
  let Ua : W → Set X := fun a =>
    {x : X | x ∈ allowed a ∧ J < beg a x ∧ fin a x < J ∧ mid a x < ε ∧ R < len a x ∧
      ∀ i < n, body a i x < ε ∧ exit a i x < ε}
  let U : Set X := {x : X | ∃ a : W, x ∈ allowed a ∧
    J < beg a x ∧ fin a x < J ∧ mid a x < ε ∧ R < len a x ∧
    ∀ i < n, body a i x < ε ∧ exit a i x < ε}
  have hUaOpen : ∀ a : W, IsOpen (Ua a) := by
    intro a
    obtain ⟨hBeg, hFin, hMid, hLen, hBodyExit⟩ := hCont a
    have hSetEq :
        Ua a = allowed a ∩ ({x : X | J < beg a x} ∩ ({x : X | fin a x < J} ∩
          ({x : X | mid a x < ε} ∩ ({x : X | R < len a x} ∩
            {x : X | ∀ i < n, body a i x < ε ∧ exit a i x < ε})))) := by
      ext x
      simp only [Ua, mem_ofPred_eq, mem_inter_iff]
    rw [hSetEq]
    exact (hAllowed a).inter
      ((isOpen_Ioi.preimage hBeg).inter
        ((isOpen_Iio.preimage hFin).inter
          ((isOpen_Iio.preimage hMid).inter
            ((isOpen_Ioi.preimage hLen).inter
              (isOpen_forall_lt_two_upper (body a) (exit a) ε hBodyExit n)))))
  have hUeq : U = ⋃ a : W, Ua a := by
    ext x
    simp only [U, Ua, mem_iUnion, mem_ofPred_eq]
  have hUopen : IsOpen U := by
    rw [hUeq]
    exact isOpen_iUnion hUaOpen
  have hImOpen : IsOpen (q '' U) := hqOpen U hUopen
  refine ⟨hUopen, hImOpen, hImOpen.preimage hqCont, ?_⟩
  intro x
  constructor
  · rintro ⟨y, hyU, hqy⟩
    exact ⟨y, hqy, hyU⟩
  · rintro ⟨y, hqy, hyU⟩
    exact ⟨y, hyU, hqy⟩

theorem the_same_actual_window_sequences_supply_both_cofinalities :
∀ (M : Type w) (P : Type z) [TopologicalSpace M]
    (V : P → ℕ → Set M) (T₀ : P → ℝ) (γ : P → ℝ → M),
    (∀ p, Filter.Tendsto (γ p) atTop (Filter.generate (Set.range (V p)))) →
    (∀ p (x : ℕ → M), (∀ n, x n ∈ V p n) →
      ∀ T > T₀ p, ∀ᶠ n in atTop, x n ∈ γ p '' Ioi T) →
    (∀ p n, ∃ T > T₀ p, ∀ t > T, γ p t ∈ V p n) ∧
      ∀ p T, T₀ p < T → ∃ n, V p n ⊆ γ p '' Ioi T := by
  intro M P _ V T₀ γ hFwd hBwd
  refine ⟨?_, ?_⟩
  · intro p n
    have hMemGen : V p n ∈ Filter.generate (Set.range (V p)) :=
      Filter.mem_generate_of_mem ⟨n, rfl⟩
    have hEv : ∀ᶠ t in (atTop : Filter ℝ), γ p t ∈ V p n := hFwd p hMemGen
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hEv
    refine ⟨max T₁ (T₀ p) + 1, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_max_right T₁ (T₀ p)) (lt_add_one _)
    · intro t ht
      have hGe : T₁ ≤ t := le_trans (le_max_left T₁ (T₀ p)) (le_of_lt (lt_trans (lt_add_one _) ht))
      exact hT₁ t hGe
  · intro p T hT
    by_contra hNo
    have hFail : ∀ n : ℕ, ∃ y : M, y ∈ V p n ∧ y ∉ γ p '' Ioi T := by
      intro n
      have hNotSub : ¬ V p n ⊆ γ p '' Ioi T := fun hSub => hNo ⟨n, hSub⟩
      exact Set.not_subset.mp hNotSub
    let x : ℕ → M := fun n => Classical.choose (hFail n)
    have hxMem : ∀ n : ℕ, x n ∈ V p n := fun n => (Classical.choose_spec (hFail n)).1
    have hxNot : ∀ n : ℕ, x n ∉ γ p '' Ioi T := fun n => (Classical.choose_spec (hFail n)).2
    have hEv : ∀ᶠ n in (atTop : Filter ℕ), x n ∈ γ p '' Ioi T := hBwd p x hxMem T hT
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv
    exact hxNot N (hN N le_rfl)

theorem the_same_actual_window_sequences_supply_both_separations :
∀ (M : Type w) (P : Type z) [TopologicalSpace M] [FirstCountableTopology M]
    (V : P → ℕ → Set M),
    (∀ p (x : ℕ → M) (a : M), (∀ n, x n ∈ V p n) → ¬ Tendsto x atTop (nhds a)) →
    (∀ p q : P, p ≠ q → ∀ x : ℕ → M, ¬ (∀ n, x n ∈ V p n ∩ V q n)) →
    (∀ a p, ∃ (U : Set M) (n : ℕ), IsOpen U ∧ a ∈ U ∧ Disjoint U (V p n)) ∧
    ∀ p q : P, p ≠ q → ∃ i j : ℕ, Disjoint (V p i) (V q j) := by
  intro M P _ _ V hSepMP hSepPP
  refine ⟨?_, ?_⟩
  · intro a p
    by_contra hNo
    obtain ⟨B, hB⟩ := (𝓝 a).exists_antitone_basis
    have hHit : ∀ n : ℕ, ∃ y : M, y ∈ B n ∧ y ∈ V p n := by
      intro n
      have hIntMem : a ∈ interior (B n) := mem_interior_iff_mem_nhds.mpr (hB.mem n)
      have hNotDisj : ¬ Disjoint (interior (B n)) (V p n) :=
        fun hDisj => hNo ⟨interior (B n), n, isOpen_interior, hIntMem, hDisj⟩
      obtain ⟨y, hyInt, hyV⟩ := Set.not_disjoint_iff.mp hNotDisj
      exact ⟨y, interior_subset hyInt, hyV⟩
    let x : ℕ → M := fun n => Classical.choose (hHit n)
    have hxB : ∀ n : ℕ, x n ∈ B n := fun n => (Classical.choose_spec (hHit n)).1
    have hxV : ∀ n : ℕ, x n ∈ V p n := fun n => (Classical.choose_spec (hHit n)).2
    have hTend : Tendsto x atTop (𝓝 a) := hB.tendsto hxB
    exact hSepMP p x a hxV hTend
  · intro p q hpq
    by_contra hNo
    have hHit : ∀ n : ℕ, ∃ y : M, y ∈ V p n ∩ V q n := by
      intro n
      have hNotDisj : ¬ Disjoint (V p n) (V q n) :=
        fun hDisj => hNo ⟨n, n, hDisj⟩
      obtain ⟨y, hyp, hyq⟩ := Set.not_disjoint_iff.mp hNotDisj
      exact ⟨y, ⟨hyp, hyq⟩⟩
    let x : ℕ → M := fun n => Classical.choose (hHit n)
    have hxMem : ∀ n : ℕ, x n ∈ V p n ∩ V q n := fun n => Classical.choose_spec (hHit n)
    exact hSepPP p q hpq x hxMem

theorem the_same_sequential_extraction_supplies_the_original_ranked_collar :
∀ (X : Type u) (M : Type w) (P : Type z) [TopologicalSpace X] [TopologicalSpace M]
    [T2Space M] [FirstCountableTopology M]
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ)
    (T₀ : P → ℝ) (γ : P → ℝ → M) (c : ℝ),
    IsOpenMap q → 0 < c →
    (∀ p n, IsOpen {x | label p x n}) →
    (∀ p x i j, i ≤ j → label p x j → label p x i) →
    (∀ p, Continuous (middle p)) → (∀ p i, Continuous (high p i)) →
    (∀ p, Continuous (length p)) →
    let ε : ℕ → ℝ := fun n => (1 + (n : ℝ))⁻¹
    let V : P → ℕ → Set M := fun p n =>
      originalRankedStrictWindow q (label p) (middle p) (high p) (length p) (ε n) n n
    (∀ p, Topology.IsOpenEmbedding (fun T : Ioi (T₀ p) => γ p T.val)) →
    (∀ p, Tendsto (γ p) atTop (Filter.generate (Set.range (V p)))) →
    (∀ p (x : ℕ → M), (∀ n, x n ∈ V p n) →
      ∀ T > T₀ p, ∀ᶠ n in atTop, x n ∈ γ p '' Ioi T) →
    (∀ p (x : ℕ → M) (a : M), (∀ n, x n ∈ V p n) → ¬ Tendsto x atTop (nhds a)) →
    (∀ p q : P, p ≠ q → ∀ x : ℕ → M, ¬ (∀ n, x n ∈ V p n ∩ V q n)) →
    ∃ t : TopologicalSpace (M ⊕ P),
      letI : TopologicalSpace (M ⊕ P) := t
      (∀ U : Set (M ⊕ P), IsOpen U ↔
        OriginalASDLongNeckGivesItsActualCollar.originalExtractionOpen V U) ∧
      T2Space (M ⊕ P) ∧
      Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) ∧
      (∀ p : P, ∃ e : OpenPartialHomeomorph (M ⊕ P) NNReal,
        e.source = OriginalASDLongNeckGivesItsActualCollar.originalCollarSource (γ p) p (T₀ p) ∧
        e.target = Iio (OriginalASDLongNeckGivesItsActualCollar.originalCollarCoordinate c (T₀ p)) ∧
        e (Sum.inr p) = 0 ∧
        ∀ T > T₀ p, e (Sum.inl (γ p T)) =
          OriginalASDLongNeckGivesItsActualCollar.originalCollarCoordinate c T) := by
  intro X M P _ _ _ _ q label middle high length T₀ γ c
    hqOpen hc hLabelOpen hLabelMono hMiddle hHigh hLength
    ε V hγEmb hFwd hBwd hSepMPSeq hSepPPSeq
  obtain ⟨hCofinal1, hCofinal2⟩ :=
    the_same_actual_window_sequences_supply_both_cofinalities M P V T₀ γ hFwd hBwd
  obtain ⟨hSepMP, hSepPP⟩ :=
    the_same_actual_window_sequences_supply_both_separations M P V hSepMPSeq hSepPPSeq
  exact OriginalASDStrictWindowsGiveItsActualExtractionBasis.the_same_ranked_extraction_windows_supply_the_actual_boundary_chart
    X M P q label middle high length T₀ γ c
    hqOpen hc hLabelOpen hLabelMono hMiddle hHigh hLength
    hγEmb hCofinal1 hCofinal2 hSepMP hSepPP

end KnotHolonomy.ProofExecution20261113.OriginalASDAlignedExtractionWindowsUseTheirActualProductJets
