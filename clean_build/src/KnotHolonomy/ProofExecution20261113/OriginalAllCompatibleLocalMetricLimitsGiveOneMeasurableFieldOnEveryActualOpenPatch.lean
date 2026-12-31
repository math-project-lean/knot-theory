import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory
open scoped _root_.Topology ENNReal Classical
set_option maxHeartbeats 870000000
set_option maxRecDepth 124000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalAllCompatibleLocalMetricLimitsGiveOneMeasurableFieldOnEveryActualOpenPatch

universe u v

theorem local_cauchy_limits_have_measurable_representatives_and_compatible_representatives_glue_on_the_entire_cover :
  ∀ {P : Type u} [TopologicalSpace P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E],
    (∀ (W : Set P) (A : ℕ → P → E),
      (∀ n, MemLp (A n) 2 (μ.restrict W)) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        eLpNorm (fun p => A m p - A n p) 2 (μ.restrict W) < ENNReal.ofReal ε) →
      ∃ f : P → E, Measurable f ∧ MemLp f 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun p => A n p - f p) 2 (μ.restrict W)) atTop (𝓝 0)) ∧
    ∀ {ι : Type v} (W : ι → Set P) (f : ι → P → E),
      (∀ i, IsOpen (W i)) → (∀ p, ∃ i, p ∈ W i) →
      (∀ i, MemLp (f i) 2 (μ.restrict (W i))) →
      (∀ i j, f i =ᵐ[μ.restrict (W i ∩ W j)] f j) →
      ∃ g : P → E, Measurable g ∧
        (∀ i, g =ᵐ[μ.restrict (W i)] f i) ∧
        (∀ K : Set P, IsCompact K → MemLp g 2 (μ.restrict K)) ∧
        ∀ h : P → E, (∀ i, h =ᵐ[μ.restrict (W i)] f i) → h =ᵐ[μ] g := by
  intro P _ _ _ _ μ E _ _ _ _ _ _
  constructor
  · intro W A hA hc
    let B : ℕ → Lp E 2 (μ.restrict W) := fun n => (hA n).toLp (A n)
    have hB : CauchySeq B := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := hc ε hε
      refine ⟨N, fun m hm n hn => edist_lt_ofReal.mp ?_⟩
      dsimp only [B]
      rw [Lp.edist_toLp_toLp]
      exact hN m hm n hn
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hB
    refine ⟨⇑b, (Lp.stronglyMeasurable b).measurable, (Lp.memLp b), ?_⟩
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) A hA ⇑b (Lp.memLp b)).mp
    rw [Lp.toLp_coeFn]
    exact hb
  · intro ι W f ho hc hf he
    have hU : ⋃ i, W i = univ := eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (hc x)
    obtain ⟨S, hS, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable W ho
    let : Countable S := hS.to_subtype
    have hsub : ⋃ j : S, W j.val = univ :=
      (Set.biUnion_eq_iUnion S (fun i _ => W i)).symm.trans (hcover.trans hU)
    have hs : ∀ x : P, ∃ j : S, x ∈ W j.val := by
      intro x
      apply mem_iUnion.mp
      rw [hsub]
      exact mem_univ _
    choose sel hsel using hs
    let a : P → E := fun x => f (sel x).val x
    have ha (i : ι) : a =ᵐ[μ.restrict (W i)] f i := by
      apply (ae_restrict_iff' (ho i).measurableSet).mpr
      have hall : ∀ᵐ x ∂μ, ∀ j : S, x ∈ W j.val ∩ W i → f j.val x = f i x := by
        apply ae_all_iff.mpr
        intro j
        exact (ae_restrict_iff' ((ho j.val).inter (ho i)).measurableSet).mp (he j.val i)
      exact hall.mono fun x hx hi => hx (sel x) ⟨hsel x, hi⟩
    have ham : AEStronglyMeasurable a μ := by
      have hm : AEStronglyMeasurable a (μ.restrict (⋃ j : S, W j.val)) :=
        aestronglyMeasurable_iUnion_iff.mpr fun j =>
          (hf j.val).aestronglyMeasurable.congr (ha j.val).symm
      rwa [hsub, Measure.restrict_univ] at hm
    let g := ham.mk a
    have hg (i : ι) : g =ᵐ[μ.restrict (W i)] f i := by
      have hga : g =ᵐ[μ.restrict (W i)] a := ae_restrict_of_ae ham.ae_eq_mk.symm
      exact hga.trans (ha i)
    refine ⟨g, ham.measurable_mk, hg, ?_, ?_⟩
    · intro K hK
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover W ho (by rw [hU]; exact subset_univ K)
      have hfin : ∀ T : Set ι, T.Finite → MemLp g 2 (μ.restrict (⋃ i ∈ T, W i)) := by
        intro T hT
        induction T, hT using Set.Finite.induction_on with
        | empty => simp
        | @insert i T _ _ ih =>
          rw [Set.biUnion_insert]
          have hi : MemLp g 2 (μ.restrict (W i)) := (hf i).ae_eq (hg i).symm
          have h0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
          have ht' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
          have hm : Measurable g := ham.measurable_mk
          rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h0 ht'
            hm.aestronglyMeasurable]
          exact lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr
            ⟨lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h0 ht' hi,
             lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h0 ht' ih⟩)
      exact (hfin (↑t) t.finite_toSet).mono_measure (Measure.restrict_mono ht le_rfl)
    · intro h hh
      have hu : h =ᵐ[μ.restrict (⋃ j : S, W j.val)] g :=
        (ae_eq_restrict_iUnion_iff _ _ _).mpr fun j => (hh j.val).trans (hg j.val).symm
      rwa [hsub, Measure.restrict_univ] at hu

end KnotHolonomy.ProofExecution20261113.OriginalAllCompatibleLocalMetricLimitsGiveOneMeasurableFieldOnEveryActualOpenPatch
