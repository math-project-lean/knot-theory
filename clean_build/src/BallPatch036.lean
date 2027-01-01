import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set MeasureTheory
open scoped BigOperators

namespace Knot036.Tail

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
variable {ι : Type*}

private def ballPatchSq (f : ι → X → ℝ) (i : ι) (a : ℝ) (x : X) : ℝ :=
  (f i x - a) ^ 2

private theorem ballPatch_integral_mono (μ : Measure X)
    {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T)
    {g : X → ℝ} (hg : IntegrableOn g T μ) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ x in S, g x ∂μ) ≤ ∫ x in T, g x ∂μ := by
  calc
    (∫ x in S, g x ∂μ) = ∫ x, S.indicator g x ∂μ := (integral_indicator hS).symm
    _ ≤ ∫ x, T.indicator g x ∂μ := by
      refine integral_mono ((integrable_indicator_iff hS).2 (hg.mono_set hST))
        ((integrable_indicator_iff hT).2 hg) (fun x => ?_)
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem (hST hx)]
      · rw [indicator_of_notMem hx]
        by_cases hx' : x ∈ T
        · simpa only [indicator_of_mem hx'] using hg₀ x
        · rw [indicator_of_notMem hx']
    _ = ∫ x in T, g x ∂μ := integral_indicator hT

private theorem ballPatch_integrable (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) (i : ι) (a : ℝ)
    {S : Set X} (hS : IsCompact S) :
    IntegrableOn (ballPatchSq f i a) S μ :=
  ((hf i).sub continuous_const |>.pow 2).continuousOn.integrableOn_compact hS

private theorem ballPatch_transfer (μ : Measure X)
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (f : ι → X → ℝ) (E : ι → ℝ) (hf : ∀ i, Continuous (f i))
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcU : IsCompact (closure U)) (hcV : IsCompact (closure V))
    (hUV : (U ∩ V).Nonempty) (c a : ι → ℝ)
    {LU LV : ℝ} (hLU : 0 ≤ LU) (hLV : 0 ≤ LV)
    (hUb : ∀ i, (∫ z in U, ballPatchSq f i (c i) z ∂μ) ≤ LU * E i)
    (hVb : ∀ i, (∫ z in V, ballPatchSq f i (a i) z ∂μ) ≤ LV * E i) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ i, (∫ z in V, ballPatchSq f i (c i) z ∂μ) ≤ L * E i := by
  let W : Set X := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hWU : W ⊆ U := inter_subset_left
  have hWV : W ⊆ V := inter_subset_right
  have hWt : μ W < ⊤ :=
    (measure_mono (hWU.trans subset_closure)).trans_lt (hcU.measure_lt_top (μ := μ))
  have hVt : μ V < ⊤ :=
    (measure_mono (subset_closure : V ⊆ closure V)).trans_lt (hcV.measure_lt_top (μ := μ))
  have hWpos : 0 < μ.real W := ENNReal.toReal_pos (hW.measure_pos μ hUV).ne' hWt.ne
  have hV₀ : 0 ≤ μ.real V := ENNReal.toReal_nonneg
  let D : ℝ := 2 * (LU + LV) / μ.real W
  have hD : 0 ≤ D := div_nonneg (by positivity) hWpos.le
  have hUi (i : ι) : IntegrableOn (ballPatchSq f i (c i)) U μ :=
    (ballPatch_integrable μ f hf i (c i) hcU).mono_set subset_closure
  have hVi (i : ι) (b : ℝ) : IntegrableOn (ballPatchSq f i b) V μ :=
    (ballPatch_integrable μ f hf i b hcV).mono_set subset_closure
  refine ⟨2 * (LV + μ.real V * D), by positivity, fun i => ?_⟩
  have hWa : Integrable (ballPatchSq f i (a i)) (μ.restrict W) := (hVi i (a i)).mono_set hWV
  have hWc : Integrable (ballPatchSq f i (c i)) (μ.restrict W) := (hUi i).mono_set hWU
  have hWconst : Integrable (fun _ : X => (a i - c i) ^ 2) (μ.restrict W) :=
    integrableOn_const hWt.ne
  have hCompare : μ.real W * (a i - c i) ^ 2 ≤
      2 * ((∫ z in W, ballPatchSq f i (a i) z ∂μ) +
        (∫ z in W, ballPatchSq f i (c i) z ∂μ)) := by
    have hInt : (∫ _ in W, (a i - c i) ^ 2 ∂μ) ≤
        ∫ z in W, 2 * (ballPatchSq f i (a i) z + ballPatchSq f i (c i) z) ∂μ := by
      refine integral_mono hWconst ((hWa.add hWc).const_mul 2) (fun z => ?_)
      dsimp only [ballPatchSq]
      nlinarith only [sq_nonneg ((f i z - a i) + (f i z - c i))]
    rwa [setIntegral_const, smul_eq_mul, integral_const_mul, integral_add hWa hWc] at hInt
  have hWab : (∫ z in W, ballPatchSq f i (a i) z ∂μ) ≤ LV * E i :=
    (ballPatch_integral_mono μ hW.measurableSet hV.measurableSet hWV (hVi i (a i))
      (fun _ => sq_nonneg _)).trans (hVb i)
  have hWcb : (∫ z in W, ballPatchSq f i (c i) z ∂μ) ≤ LU * E i :=
    (ballPatch_integral_mono μ hW.measurableSet hU.measurableSet hWU (hUi i)
      (fun _ => sq_nonneg _)).trans (hUb i)
  have hDiff : (a i - c i) ^ 2 ≤ D * E i := by
    calc
      (a i - c i) ^ 2 ≤ (2 * (LU + LV) * E i) / μ.real W := by
        apply (le_div_iff₀ hWpos).2
        rw [mul_comm ((a i - c i) ^ 2)]
        calc
          _ ≤ _ := hCompare
          _ ≤ 2 * (LV * E i + LU * E i) :=
            mul_le_mul_of_nonneg_left (add_le_add hWab hWcb) (by positivity)
          _ = _ := by ring
      _ = D * E i := by dsimp only [D]; ring
  have hVa : Integrable (ballPatchSq f i (a i)) (μ.restrict V) := hVi i (a i)
  have hVconst : Integrable (fun _ : X => (a i - c i) ^ 2) (μ.restrict V) :=
    integrableOn_const hVt.ne
  calc
    (∫ z in V, ballPatchSq f i (c i) z ∂μ) ≤
        ∫ z in V, 2 * (ballPatchSq f i (a i) z + (a i - c i) ^ 2) ∂μ := by
      refine integral_mono (hVi i (c i)) ((hVa.add hVconst).const_mul 2) (fun z => ?_)
      dsimp only [ballPatchSq]
      nlinarith only [sq_nonneg ((f i z - a i) - (a i - c i))]
    _ = 2 * ((∫ z in V, ballPatchSq f i (a i) z ∂μ) + μ.real V * (a i - c i) ^ 2) := by
      rw [integral_const_mul, integral_add hVa hVconst, setIntegral_const, smul_eq_mul]
    _ ≤ 2 * (LV * E i + μ.real V * (D * E i)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (hVb i) (mul_le_mul_of_nonneg_left hDiff hV₀)) (by positivity)
    _ = 2 * (LV + μ.real V * D) * E i := by ring

/-- Uniform bounds on relatively compact open neighborhoods give a uniform
bound on the compact preconnected set, with one constant per function. -/
theorem ball_patch_poincare (μ : Measure X)
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (K : Set X) (hc : IsCompact K) (hp : IsPreconnected K)
    (f : ι → X → ℝ) (E : ι → ℝ) (hE : ∀ i, 0 ≤ E i) (hf : ∀ i, Continuous (f i))
    (h : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∃ a : ℝ, (∫ z in U, |f i z - a| ^ 2 ∂μ) ≤ L * E i) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∃ a : ℝ, (∫ z in K, |f i z - a| ^ 2 ∂μ) ≤ L * E i := by
  classical
  simp only [sq_abs] at h ⊢
  by_cases hK : K.Nonempty
  swap
  · have hEmpty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    exact ⟨0, le_rfl, fun i => ⟨0, by simp [hEmpty]⟩⟩
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨U₀, hU₀, hx₀U, hcU₀, L₀, hL₀, hU₀b⟩ := h x₀ hx₀
  choose c hc₀ using hU₀b
  let Good (U : Set X) : Prop :=
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, (∫ z in U, ballPatchSq f i (c i) z ∂μ) ≤ L * E i
  let A : Set X :=
    {x | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) ∧ Good U}
  have hx₀A : x₀ ∈ A := ⟨U₀, hU₀, hx₀U, hcU₀, L₀, hL₀, hc₀⟩
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
    obtain ⟨U, hU, hxU, hcU, hUg⟩ := hx
    exact Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => ⟨U, hU, hy, hcU, hUg⟩)
  have hCovered : K ⊆ A ∪ interior (Aᶜ) := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · obtain ⟨V, hV, hxV, hcV, LV, hLV, hVb⟩ := h x hx
      choose a ha using hVb
      have hVsub : V ⊆ Aᶜ := by
        intro y hyV hyA
        obtain ⟨U, hU, hyU, hcU, LU, hLU, hUb⟩ := hyA
        have hGoodV : Good V :=
          ballPatch_transfer μ f E hf hU hV hcU hcV ⟨y, hyU, hyV⟩ c a hLU hLV hUb ha
        exact hxA ⟨V, hV, hxV, hcV, hGoodV⟩
      exact Or.inr (interior_maximal hVsub hV hxV)
  have hKA : K ⊆ A := by
    intro x hx
    by_contra hxA
    have hxB : x ∈ interior (Aᶜ) := (hCovered hx).resolve_left hxA
    obtain ⟨y, _, hyA, hyB⟩ :=
      hp A (interior (Aᶜ)) hAo isOpen_interior hCovered ⟨x₀, hx₀, hx₀A⟩ ⟨x, hx, hxB⟩
    exact (interior_subset hyB : y ∈ Aᶜ) hyA
  have hNeighborhoods (x : K) :
      ∃ U : Set X, IsOpen U ∧ x.1 ∈ U ∧ IsCompact (closure U) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ i, (∫ z in U, ballPatchSq f i (c i) z ∂μ) ≤ L * E i :=
    hKA x.2
  choose V hV hMem hVc L hL hVb using hNeighborhoods
  have hCover : K ⊆ ⋃ x, V x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem _⟩
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover V hV hCover
  refine ⟨∑ x ∈ F, L x, Finset.sum_nonneg (fun x _ => hL x), fun i => ⟨c i, ?_⟩⟩
  let g (x : K) : X → ℝ := (V x).indicator (ballPatchSq f i (c i))
  have hgi (x : K) : Integrable (g x) μ :=
    (integrable_indicator_iff (hV x).measurableSet).2
      ((ballPatch_integrable μ f hf i (c i) (hVc x)).mono_set subset_closure)
  have hg₀ (x : K) (z : X) : 0 ≤ g x z := by
    change 0 ≤ (V x).indicator (ballPatchSq f i (c i)) z
    by_cases hz : z ∈ V x
    · rw [indicator_of_mem hz]
      exact sq_nonneg _
    · rw [indicator_of_notMem hz]
  have hpoint (z : X) : K.indicator (ballPatchSq f i (c i)) z ≤ ∑ x ∈ F, g x z := by
    by_cases hz : z ∈ K
    · obtain ⟨x, hx'⟩ := mem_iUnion.mp (hF hz)
      obtain ⟨hxF, hzV⟩ := mem_iUnion.mp hx'
      calc
        _ = g x z := by
          change K.indicator (ballPatchSq f i (c i)) z =
            (V x).indicator (ballPatchSq f i (c i)) z
          rw [indicator_of_mem hz, indicator_of_mem hzV]
        _ ≤ _ := Finset.single_le_sum (f := fun p => g p z) (fun p _ => hg₀ p z) hxF
    · rw [indicator_of_notMem hz]
      exact Finset.sum_nonneg (fun x _ => hg₀ x z)
  change (∫ z in K, ballPatchSq f i (c i) z ∂μ) ≤ _
  calc
    (∫ z in K, ballPatchSq f i (c i) z ∂μ) =
        ∫ z, K.indicator (ballPatchSq f i (c i)) z ∂μ :=
      (integral_indicator hc.isClosed.measurableSet).symm
    _ ≤ ∫ z, ∑ x ∈ F, g x z ∂μ :=
      integral_mono ((integrable_indicator_iff hc.isClosed.measurableSet).2
        (ballPatch_integrable μ f hf i (c i) hc))
        (integrable_finsetSum F (fun x _ => hgi x)) hpoint
    _ = ∑ x ∈ F, (∫ z in V x, ballPatchSq f i (c i) z ∂μ) := by
      rw [integral_finsetSum F (fun x _ => hgi x)]
      apply Finset.sum_congr rfl
      intro x _
      exact integral_indicator (hV x).measurableSet
    _ ≤ ∑ x ∈ F, L x * E i := Finset.sum_le_sum (fun x _ => hVb x i)
    _ = (∑ x ∈ F, L x) * E i := by rw [Finset.sum_mul]

#print axioms ball_patch_poincare

end Knot036.Tail
