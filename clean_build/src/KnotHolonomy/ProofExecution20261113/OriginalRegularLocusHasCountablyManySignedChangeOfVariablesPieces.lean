import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularLocusHasCountablyManySignedChangeOfVariablesPieces

theorem the_whole_regular_locus_in_one_euclidean_chart_splits_into_countably_many_disjoint_injective_signed_jacobian_pieces :
  let E := Fin 3 → ℝ
    ∀ (O : Set E) (F : E → E), IsOpen O → ContDiffOn ℝ ∞ F O →
    let J := fun x => (fderiv ℝ F x).det
    ∃ (P : ℕ → Set E) (s : ℕ → ℝ), Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (⋃ n, P n) = {x ∈ O | J x ≠ 0} ∧
      ∀ n, MeasurableSet (P n) ∧ P n ⊆ O ∧ InjOn F (P n) ∧
        MeasurableSet (F '' P n) ∧ (s n = 1 ∨ s n = -1) ∧
        (∀ x ∈ P n, J x = s n * |J x|) ∧
        volume (F '' P n) = ∫⁻ x in P n, ENNReal.ofReal |J x| ∧
        (∀ φ : E → ℝ,
          (∫ x in P n, J x * φ (F x)) = s n * ∫ y in F '' P n, φ y) := by
  classical
  intro E O F hO hF J
  let R := {x ∈ O | J x ≠ 0}
  let S := {U : Set E | IsOpen U ∧ U ⊆ R ∧ InjOn F U ∧
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ y ∈ U, J y = a * |J y|}
  have hcover : ⋃₀ S = R := by
    refine Set.Subset.antisymm (sUnion_subset fun U hU => hU.2.1) ?_
    intro x hx
    have hfx := hF.contDiffAt (hO.mem_nhds hx.1)
    have hdet : ContinuousAt J x :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (hfx.continuousAt_fderiv (by simp))
    let L := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero hx.2
    have hL : HasStrictFDerivAt F (L : E →L[ℝ] E) x := by
      unfold L
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hfx.hasStrictFDerivAt (by simp)
    let e := hL.toOpenPartialHomeomorph F
    have he : x ∈ e.source := hL.mem_toOpenPartialHomeomorph_source
    have hsign : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
        ∀ᶠ y in 𝓝 x, J y ≠ 0 ∧ J y = a * |J y| := by
      rcases lt_or_gt_of_ne hx.2 with hn | hp
      · refine ⟨-1, Or.inr rfl, ?_⟩
        filter_upwards [hdet.eventually (gt_mem_nhds hn)] with y hy
        have hy' : J y < 0 := hy
        exact ⟨hy'.ne, by rw [abs_of_neg hy', neg_one_mul, neg_neg]⟩
      · refine ⟨1, Or.inl rfl, ?_⟩
        filter_upwards [hdet.eventually (lt_mem_nhds hp)] with y hy
        have hy' : 0 < J y := hy
        exact ⟨hy'.ne', by rw [abs_of_pos hy', one_mul]⟩
    obtain ⟨a, ha, hs⟩ := hsign
    have hn : {y | y ∈ O ∧ y ∈ e.source ∧ J y ≠ 0 ∧ J y = a * |J y|} ∈ 𝓝 x :=
      inter_mem (hO.mem_nhds hx.1) (inter_mem (e.open_source.mem_nhds he) hs)
    obtain ⟨U, hU, ho, hu⟩ := _root_.mem_nhds_iff.mp hn
    have hi : InjOn F e.source := e.injOn
    exact mem_sUnion.mpr ⟨U, ⟨ho, fun y hy => ⟨(hU hy).1, (hU hy).2.2.1⟩,
      hi.mono (fun y hy => (hU hy).2.1), a, ha, fun y hy => (hU hy).2.2.2⟩, hu⟩
  obtain ⟨T, hTc, hTS, hT⟩ :=
    TopologicalSpace.isOpen_sUnion_countable S (fun U hU => hU.1)
  have hempty : (∅ : Set E) ∈ S :=
    ⟨isOpen_empty, empty_subset _, injOn_empty _, 1, Or.inl rfl, by simp⟩
  obtain ⟨U, hU⟩ := (hTc.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
  have hu (n : ℕ) : U n ∈ S := by
    have hn : U n ∈ insert ∅ T := hU.symm ▸ (mem_range_self n : U n ∈ range U)
    exact (mem_insert_iff.mp hn).elim (fun h => h.symm ▸ hempty) (fun h => hTS h)
  have hUnion : (⋃ n, U n) = R := by
    rw [← sUnion_range, ← hU, sUnion_insert, empty_union, hT, hcover]
  choose s hs hsign using fun n => (hu n).2.2.2
  refine ⟨disjointed U, s, disjoint_disjointed _, ?_, ?_⟩
  · rw [iUnion_disjointed]
    exact hUnion
  intro n
  have hm : MeasurableSet (disjointed U n) :=
    MeasurableSet.disjointed (fun i => (hu i).1.measurableSet) n
  have hsub : disjointed U n ⊆ U n := disjointed_subset _ _
  have ho : disjointed U n ⊆ O := fun _ hx => ((hu n).2.1 (hsub hx)).1
  have hi := (hu n).2.2.1.mono hsub
  have hd : ∀ x ∈ disjointed U n, HasFDerivWithinAt F (fderiv ℝ F x) (disjointed U n) x :=
    fun x hx => ((hF.contDiffAt (hO.mem_nhds (ho hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  refine ⟨hm, ho, hi, measurable_image_of_fderivWithin hm hd hi, hs n,
    fun x hx => hsign n x (hsub hx),
    (lintegral_abs_det_fderiv_eq_addHaar_image volume hm hd hi).symm, ?_⟩
  intro φ
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hi φ, ← integral_const_mul]
  apply setIntegral_congr_fun hm
  intro x hx
  change J x * φ (F x) = s n * (|J x| * φ (F x))
  exact (congrArg (fun z => z * φ (F x)) (hsign n x (hsub hx))).trans (mul_assoc _ _ _)

end KnotHolonomy.ProofExecution20261113.OriginalRegularLocusHasCountablyManySignedChangeOfVariablesPieces
