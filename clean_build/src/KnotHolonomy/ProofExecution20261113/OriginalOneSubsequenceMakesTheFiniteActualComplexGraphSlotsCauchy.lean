import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace _root_.Topology ENNReal
open OriginalFullAxisOverlapRellich (bounded_compact_full_axis_weak_graph_has_weighted_rellich)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceMakesTheFiniteActualComplexGraphSlotsCauchy

private theorem test_pair_integrable
    {v w : E4 → C4} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    Integrable (fun x => inner ℂ (v x) (w x)) volume := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hv.toLp v) (hw.toLp w)).congr
  filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Global first jets test against every smooth compactly supported function.
The position of its support relative to the chosen axis is irrelevant. -/
private theorem weak_test_with_integrals
    {v w : E4 → C4} {i : Fin 4}
    (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (hjet : firstWeakJet v w i)
    (φ : E4 → C4) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    let e := EuclideanSpace.single i (1 : ℝ)
    Integrable (fun x => inner ℂ (φ x) (w x)) volume ∧
    Integrable (fun x => inner ℂ (fderiv ℝ φ x e) (v x)) volume ∧
    (∫ x, inner ℂ (φ x) (w x)) =
      -(∫ x, inner ℂ (fderiv ℝ φ x e) (v x)) := by
  intro e
  have htest : MemLp φ 2 volume :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have hdtest : MemLp (fun x => fderiv ℝ φ x e) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply ℝ hc e)
  exact ⟨test_pair_integrable htest hw, test_pair_integrable hdtest hv, hjet φ hφ hc⟩

private theorem unit_weight :
    ((volume : Measure E4).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))).restrict
      Set.univ = volume := by
  rw [Measure.restrict_univ]
  simp only [ENNReal.ofReal_one]
  change (volume : Measure E4).withDensity 1 = volume
  exact withDensity_one

private theorem five_norms
    {v : E4 → C4} {w : Fin 4 → E4 → C4} {B : ℝ}
    (hv : MemLp v 2 volume) (hw : ∀ i, MemLp (w i) 2 volume)
    (hvb : (eLpNorm v 2 volume).toReal ≤ B)
    (hwb : ∀ i, (eLpNorm (w i) 2 volume).toReal ≤ B) :
    ‖hv.toLp v‖ + ∑ i, ‖(hw i).toLp (w i)‖ ≤ 5 * B := by
  have hv' : ‖hv.toLp v‖ ≤ B := by
    rw [Lp.norm_toLp]
    exact hvb
  have hw' (i : Fin 4) : ‖(hw i).toLp (w i)‖ ≤ B := by
    rw [Lp.norm_toLp]
    exact hwb i
  calc
    _ ≤ B + ∑ _i : Fin 4, B :=
      add_le_add hv' (Finset.sum_le_sum fun i _ => hw' i)
    _ = 5 * B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Use the complex graph itself in the full-axis theorem. The density
and restriction are removed before passing in the actual L² witnesses. -/
private theorem compact_graph_values
    (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (B : ℝ) (hK : IsCompact K) (hB : 0 ≤ B)
    (f : ℕ → E4 → C4) (g : ℕ → Fin 4 → E4 → C4)
    (hs : ∀ n, Function.support (f n) ⊆ K)
    (hsg : ∀ n i, Function.support (g n i) ⊆ K)
    (hf : ∀ n, MemLp (f n) 2 volume)
    (hg : ∀ n i, MemLp (g n i) 2 volume)
    (hb : ∀ n, (eLpNorm (f n) 2 volume).toReal ≤ B)
    (hbg : ∀ n i, (eLpNorm (g n i) 2 volume).toReal ≤ B)
    (hj : ∀ n i, firstWeakJet (f n) (g n i) i) :
    IsCompact (closure (Set.range (fun n => (hf n).toLp (f n)))) := by
  have hrel := bounded_compact_full_axis_weak_graph_has_weighted_rellich
    ℕ split Set.univ K (fun _ => 1)
    isOpen_univ hK (Set.subset_univ K)
    measurable_const continuous_const.continuousOn (fun _ _ => zero_lt_one)
    f g (fun n => ⟨hs n, hsg n⟩) (fun n => ⟨hf n, hg n⟩)
    (fun n i φ hφ hc _ =>
      weak_test_with_integrals (hf n) (hg n i) (hj n i) φ hφ hc)
  rw [unit_weight] at hrel
  have hbound (n : ℕ) :
      ‖(hf n).toLp (f n)‖ + ∑ i, ‖(hg n i).toLp (g n i)‖ ≤ 5 * B :=
    five_norms (hf n) (hg n) (hb n) (hbg n)
  exact (hrel hf hg (5 * B) (mul_nonneg (by norm_num) hB) hbound).2

private abbrev Space := Lp C4 2 (volume : Measure E4)

/-- Keep the original readings as well as their representatives. -/
private def OnRow (v : ℕ → E4 → C4) (σ : ℕ → ℕ) : Prop :=
  (∃ F : ℕ → Space,
    (∀ n, (fun z => F n z) =ᵐ[volume] v (σ n)) ∧ CauchySeq F) ∧
  (∀ᵐ z ∂(volume : Measure E4), CauchySeq (fun n => v (σ n) z))

private theorem refine_row
    {v : ℕ → E4 → C4} {σ τ : ℕ → ℕ}
    (h : OnRow v σ) (ht : StrictMono τ) :
    OnRow v (σ ∘ τ) := by
  obtain ⟨⟨F, heq, hc⟩, hae⟩ := h
  refine ⟨⟨F ∘ τ, fun n => heq (τ n), hc.comp_tendsto ht.tendsto_atTop⟩, ?_⟩
  filter_upwards [hae] with z hz
  exact hz.comp_tendsto ht.tendsto_atTop

/-- Countably many representative identities hold on one common full
measure set. This step transfers convergence to the specified functions. -/
private theorem readings_cauchy
    (v : ℕ → E4 → C4) (F : ℕ → Space) (L : Space)
    (heq : ∀ n, (fun z => F n z) =ᵐ[volume] v n)
    (hlim : ∀ᵐ z ∂(volume : Measure E4),
      Tendsto (fun n => F n z) atTop (𝓝 (L z))) :
    ∀ᵐ z ∂(volume : Measure E4), CauchySeq (fun n => v n z) := by
  have hall : ∀ᵐ z ∂(volume : Measure E4), ∀ n, F n z = v n z :=
    ae_all_iff.mpr heq
  filter_upwards [hall, hlim] with z hz hL
  have hfun : (fun n => F n z) = (fun n => v n z) := funext hz
  rw [← hfun]
  exact hL.cauchySeq

private theorem from_strong_limit
    (v : ℕ → E4 → C4) (F : ℕ → Space) (L : Space)
    (heq : ∀ n, (fun z => F n z) =ᵐ[volume] v n)
    (hlim : Tendsto F atTop (𝓝 L)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ OnRow v τ := by
  have hin : TendstoInMeasure volume (fun n z => F n z) atTop (fun z => L z) :=
    tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨τ, ht, hae⟩ := hin.exists_seq_tendsto_ae
  have htlim : Tendsto (F ∘ τ) atTop (𝓝 L) := hlim.comp ht.tendsto_atTop
  have heq' (n : ℕ) : (fun z => (F ∘ τ) n z) =ᵐ[volume] (v ∘ τ) n :=
    heq (τ n)
  exact ⟨τ, ht, ⟨F ∘ τ, heq', htlim.cauchySeq⟩,
    readings_cauchy (v ∘ τ) (F ∘ τ) L heq' hae⟩

/-- Start at an arbitrary previously selected sequence. Compactness is
used on its image in the original closure, which stays fixed. -/
private theorem extract_row
    (v : ℕ → E4 → C4) (F : ℕ → Space)
    (heq : ∀ n, (fun z => F n z) =ᵐ[volume] v n)
    (hc : IsCompact (closure (Set.range F)))
    (σ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ OnRow v (σ ∘ τ) := by
  have hmem (n : ℕ) : (F ∘ σ) n ∈ closure (Set.range F) :=
    subset_closure (Set.mem_range_self (σ n))
  obtain ⟨L, _, ρ, hr, hl⟩ := hc.tendsto_subseq (x := F ∘ σ) hmem
  have heq' (n : ℕ) :
      (fun z => ((F ∘ σ) ∘ ρ) n z) =ᵐ[volume] ((v ∘ σ) ∘ ρ) n :=
    heq (σ (ρ n))
  obtain ⟨τ, ht, hrow⟩ :=
    from_strong_limit ((v ∘ σ) ∘ ρ) ((F ∘ σ) ∘ ρ) L heq' hl
  exact ⟨ρ ∘ τ, hr.comp ht, hrow⟩

private theorem simultaneous_refinement
    {ι : Type} (v : ι → ℕ → E4 → C4)
    (hex : ∀ a (σ : ℕ → ℕ),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ OnRow (v a) (σ ∘ τ))
    (s : Finset ι) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ a ∈ s, OnRow (v a) σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id, strictMono_id, fun a ha => (Finset.notMem_empty a ha).elim⟩
  | @insert a s _ ih =>
    obtain ⟨σ, hs, hprev⟩ := ih
    obtain ⟨τ, ht, ha⟩ := hex a σ
    refine ⟨σ ∘ τ, hs.comp ht, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ha
    · exact refine_row (hprev b hb) ht

/-- The same subsequence works for the actual functions at every slot.
Neither a pointwise choice of indices nor a change of the original
readings on null sets is needed. -/
theorem one_subsequence_makes_the_finite_actual_complex_graph_slots_cauchy :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (B : ℝ), IsCompact K → 0 ≤ B →
  ∀ (ι : Type) [Fintype ι] (f : ℕ → ι → E4 → C4) (g : ℕ → ι → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B
  (∀ n a, good (f n a) ∧ ∀ i, good (g n a i) ∧ firstWeakJet (f n a) (g n a i) i) →
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ a : ι,
    (∃ F : ℕ → Lp C4 2 (volume : Measure E4),
      (∀ n, (fun z => F n z) =ᵐ[volume] f (σ n) a) ∧ CauchySeq F) ∧
    (∀ᵐ z ∂(volume : Measure E4), CauchySeq (fun n => f (σ n) a z)) := by
  intro split K B hK hB ι _inst f g good h
  let v := fun (a : ι) (n : ℕ) => f n a
  let w := fun (a : ι) (n : ℕ) => g n a
  have hf (a : ι) (n : ℕ) : MemLp (v a n) 2 volume :=
    (h n a).1.2.1
  have hg (a : ι) (n : ℕ) (i : Fin 4) : MemLp (w a n i) 2 volume :=
    ((h n a).2 i).1.2.1
  let F := fun (a : ι) (n : ℕ) => (hf a n).toLp (v a n)
  have hc (a : ι) : IsCompact (closure (Set.range (F a))) :=
    compact_graph_values split K B hK hB (v a) (w a)
      (fun n => (h n a).1.1)
      (fun n i => ((h n a).2 i).1.1)
      (hf a) (hg a)
      (fun n => (h n a).1.2.2)
      (fun n i => ((h n a).2 i).1.2.2)
      (fun n i => ((h n a).2 i).2)
  have heq (a : ι) (n : ℕ) :
      (fun z => F a n z) =ᵐ[volume] v a n :=
    (hf a n).coeFn_toLp
  have hex (a : ι) (σ : ℕ → ℕ) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ OnRow (v a) (σ ∘ τ) :=
    extract_row (v a) (F a) (heq a) (hc a) σ
  obtain ⟨σ, hs, hall⟩ := simultaneous_refinement v hex Finset.univ
  exact ⟨σ, hs, fun a => hall a (Finset.mem_univ a)⟩

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (B : ℝ), IsCompact K → 0 ≤ B →
  ∀ (ι : Type) [Fintype ι] (f : ℕ → ι → E4 → C4) (g : ℕ → ι → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B
  (∀ n a, good (f n a) ∧ ∀ i, good (g n a i) ∧ firstWeakJet (f n a) (g n a i) i) →
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ a : ι,
    (∃ F : ℕ → Lp C4 2 (volume : Measure E4),
      (∀ n, (fun z => F n z) =ᵐ[volume] f (σ n) a) ∧ CauchySeq F) ∧
    (∀ᵐ z ∂(volume : Measure E4), CauchySeq (fun n => f (σ n) a z)) := one_subsequence_makes_the_finite_actual_complex_graph_slots_cauchy

end KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceMakesTheFiniteActualComplexGraphSlotsCauchy
