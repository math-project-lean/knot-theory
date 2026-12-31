import KnotHolonomy.Unknotting.DiagramEquivalence.EmbeddingStability
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Finiteness of actual transverse double-point events

The event set consists of actual equalities of distinct points of a smooth
circle homotopy. Slice immersion excludes accumulation on the source diagonal.
A compact angle box covers the resulting compact event set. Transversality of
the actual three-variable pair difference makes its zeros isolated, hence finite.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Unknotting.DiagramEquivalence

/-- Actual ordered double-point events during the closed unit time interval. -/
def orderedDoubleEvents {E : Type*} (H : ℝ × Circle → E) : Set (ℝ × (Circle × Circle)) :=
  {z | z.1 ∈ Icc 0 1 ∧ z.2.1 ≠ z.2.2 ∧ H (z.1, z.2.1) = H (z.1, z.2.2)}

/-- Times at which an actual pair of distinct source points coincides. -/
def doubleEventTimes {E : Type*} (H : ℝ × Circle → E) : Set ℝ :=
  Prod.fst '' orderedDoubleEvents H

section Compactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Slice immersions prevent actual double points from accumulating on the
source diagonal, so the actual ordered event set is closed. -/
theorem isClosed_orderedDoubleEvents
    {H : ℝ × Circle → E}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ H)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => H (t, y)) x) :
    IsClosed (orderedDoubleEvents H) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases ht : z.1 ∈ Icc (0 : ℝ) 1
  · by_cases hab : z.2.1 = z.2.2
    · obtain ⟨U, hU, hi, _⟩ := circle_parameterized_local_embedding hH (hreg z.1 ht z.2.1)
      have hc₁ : Continuous (fun q : ℝ × (Circle × Circle) => (q.1, q.2.1)) := by fun_prop
      have hc₂ : Continuous (fun q : ℝ × (Circle × Circle) => (q.1, q.2.2)) := by fun_prop
      have hU₂ : U ∈ 𝓝 (z.1, z.2.2) := by simpa only [hab] using hU
      filter_upwards [hc₁.continuousAt.preimage_mem_nhds hU,
        hc₂.continuousAt.preimage_mem_nhds hU₂] with q hq₁ hq₂
      intro hq
      exact hq.2.1 (hi q.1 q.2.1 q.2.2 hq₁ hq₂ hq.2.2)
    · have hne : H (z.1, z.2.1) ≠ H (z.1, z.2.2) := by
        intro heq
        exact hz ⟨ht, hab, heq⟩
      have hc₁ : Continuous (fun q : ℝ × (Circle × Circle) => H (q.1, q.2.1)) := by
        exact hH.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hc₂ : Continuous (fun q : ℝ × (Circle × Circle) => H (q.1, q.2.2)) := by
        exact hH.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      filter_upwards [(isClosed_eq hc₁ hc₂).isOpen_compl.mem_nhds hne] with q hq
      exact fun h => hq h.2.2
  · have ho : {q : ℝ × (Circle × Circle) | q.1 ∉ Icc (0 : ℝ) 1} ∈ 𝓝 z :=
      (isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds ht
    filter_upwards [ho] with q hq
    exact fun h => hq h.1

/-- The actual ordered double-event set is compact; compactness is derived
from regularity of the slices rather than assumed as finiteness data. -/
theorem isCompact_orderedDoubleEvents
    {H : ℝ × Circle → E}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ H)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => H (t, y)) x) :
    IsCompact (orderedDoubleEvents H) := by
  apply (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set (Circle × Circle)))).of_isClosed_subset
    (isClosed_orderedDoubleEvents hH hreg)
  exact fun z hz => ⟨hz.1, mem_univ _⟩

end Compactness

/-- The actual pair difference in time and two angular variables. -/
def anglePairDifference (H : ℝ × Circle → (Fin 3 → ℝ))
    (z : ℝ × (ℝ × ℝ)) : Fin 3 → ℝ :=
  H (z.1, Circle.exp z.2.1) - H (z.1, Circle.exp z.2.2)

/-- The angular covering map for actual events. -/
def eventAngleMap (z : ℝ × (ℝ × ℝ)) : ℝ × (Circle × Circle) :=
  (z.1, Circle.exp z.2.1, Circle.exp z.2.2)

private theorem continuous_eventAngleMap : Continuous eventAngleMap := by
  exact continuous_fst.prodMk
    ((Circle.exp.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (Circle.exp.continuous.comp (continuous_snd.comp continuous_snd)))

/-- Compact angular representatives of actual events. -/
def angleDoubleEvents (H : ℝ × Circle → (Fin 3 → ℝ)) : Set (ℝ × (ℝ × ℝ)) :=
  (Icc 0 1 ×ˢ (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi)) ∩
    eventAngleMap ⁻¹' orderedDoubleEvents H

theorem contDiff_anglePairDifference
    {H : ℝ × Circle → (Fin 3 → ℝ)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Fin 3 → ℝ) ∞ H) :
    ContDiff ℝ ∞ (anglePairDifference H) := by
  have ht : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => z.1) := contDiff_fst
  have ha : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => z.2.1) := contDiff_fst.comp contDiff_snd
  have hb : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => z.2.2) := contDiff_snd.comp contDiff_snd
  exact (hH.comp (ht.contMDiff.prodMk (contMDiff_circleExp.comp ha.contMDiff))).contDiff.sub
    (hH.comp (ht.contMDiff.prodMk (contMDiff_circleExp.comp hb.contMDiff))).contDiff

/-- All angular representatives lie in a compact closed set. -/
theorem isCompact_angleDoubleEvents
    {H : ℝ × Circle → (Fin 3 → ℝ)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Fin 3 → ℝ) ∞ H)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Fin 3 → ℝ) (fun y => H (t, y)) x) :
    IsCompact (angleDoubleEvents H) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    ((isClosed_orderedDoubleEvents hH hreg).preimage continuous_eventAngleMap)

/-- Every actual event has representatives in the compact angle box. -/
theorem eventAngleMap_image_angleDoubleEvents (H : ℝ × Circle → (Fin 3 → ℝ)) :
    eventAngleMap '' angleDoubleEvents H = orderedDoubleEvents H := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  · intro z hz
    refine ⟨(z.1, Complex.arg z.2.1, Complex.arg z.2.2), ?_, ?_⟩
    · constructor
      · exact ⟨hz.1, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
          ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
      · simpa only [Set.mem_preimage, eventAngleMap, Circle.exp_arg] using hz
    · simp only [eventAngleMap, Circle.exp_arg]

/-- Injective endpoints ensure that actual double events occur at interior times. -/
theorem orderedDoubleEvents_time_mem_Ioo
    {H : ℝ × Circle → (Fin 3 → ℝ)}
    (h₀ : Injective (fun x => H (0, x))) (h₁ : Injective (fun x => H (1, x)))
    {z : ℝ × (Circle × Circle)} (hz : z ∈ orderedDoubleEvents H) : z.1 ∈ Ioo (0 : ℝ) 1 := by
  have ht₀ : z.1 ≠ 0 := by
    intro ht
    exact hz.2.1 (h₀ (by simpa only [ht] using hz.2.2))
  have ht₁ : z.1 ≠ 1 := by
    intro ht
    exact hz.2.1 (h₁ (by simpa only [ht] using hz.2.2))
  exact ⟨lt_of_le_of_ne hz.1.1 ht₀.symm, lt_of_le_of_ne hz.1.2 ht₁⟩

/-- Transversality makes the compact set of angular event representatives finite.
The derivative condition is imposed only at actual interior distinct-source zeros. -/
theorem finite_angleDoubleEvents
    {H : ℝ × Circle → (Fin 3 → ℝ)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Fin 3 → ℝ) ∞ H)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Fin 3 → ℝ) (fun y => H (t, y)) x)
    (h₀ : Injective (fun x => H (0, x))) (h₁ : Injective (fun x => H (1, x)))
    (htrans : ∀ z : ℝ × (ℝ × ℝ), z.1 ∈ Ioo (0 : ℝ) 1 →
      Circle.exp z.2.1 ≠ Circle.exp z.2.2 → anglePairDifference H z = 0 →
      Surjective (fderiv ℝ (anglePairDifference H) z)) :
    (angleDoubleEvents H).Finite := by
  apply (isCompact_angleDoubleEvents hH hreg).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  have hzero : ∀ w ∈ angleDoubleEvents H, anglePairDifference H w = 0 := by
    intro w hw
    exact sub_eq_zero.mpr hw.2.2.2
  have hsurj := htrans z (orderedDoubleEvents_time_mem_Ioo h₀ h₁ hz.2)
    hz.2.2.1 (hzero z hz)
  have hdim : Module.finrank ℝ (ℝ × (ℝ × ℝ)) = Module.finrank ℝ (Fin 3 → ℝ) := by
    simp [Module.finrank_prod]
  have hinj : Injective (fderiv ℝ (anglePairDifference H) z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (fderiv ℝ (anglePairDifference H) z).toLinearMap)).mpr hsurj
  obtain ⟨U, hU, hUi⟩ := exists_injOn_nhds_of_injective_fderiv
    (contDiff_anglePairDifference hH) hinj
  obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, hVo, ?_⟩
  ext w
  constructor
  · intro hw
    apply mem_singleton_iff.mpr
    exact hUi (hVU hw.1) (hVU hzV) ((hzero w hw.2).trans (hzero z hz).symm)
  · intro hw
    obtain rfl := mem_singleton_iff.mp hw
    exact ⟨hzV, hz⟩

/-- A regular smooth circle homotopy with injective endpoints and transverse
actual pair-map zeros has finitely many actual ordered double-point events. -/
theorem finite_orderedDoubleEvents
    {H : ℝ × Circle → (Fin 3 → ℝ)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Fin 3 → ℝ) ∞ H)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Fin 3 → ℝ) (fun y => H (t, y)) x)
    (h₀ : Injective (fun x => H (0, x))) (h₁ : Injective (fun x => H (1, x)))
    (htrans : ∀ z : ℝ × (ℝ × ℝ), z.1 ∈ Ioo (0 : ℝ) 1 →
      Circle.exp z.2.1 ≠ Circle.exp z.2.2 → anglePairDifference H z = 0 →
      Surjective (fderiv ℝ (anglePairDifference H) z)) :
    (orderedDoubleEvents H).Finite := by
  rw [← eventAngleMap_image_angleDoubleEvents H]
  exact (finite_angleDoubleEvents hH hreg h₀ h₁ htrans).image eventAngleMap

/-- The times of actual double-point events form a finite set. -/
theorem finite_doubleEventTimes
    {H : ℝ × Circle → (Fin 3 → ℝ)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Fin 3 → ℝ) ∞ H)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Fin 3 → ℝ) (fun y => H (t, y)) x)
    (h₀ : Injective (fun x => H (0, x))) (h₁ : Injective (fun x => H (1, x)))
    (htrans : ∀ z : ℝ × (ℝ × ℝ), z.1 ∈ Ioo (0 : ℝ) 1 →
      Circle.exp z.2.1 ≠ Circle.exp z.2.2 → anglePairDifference H z = 0 →
      Surjective (fderiv ℝ (anglePairDifference H) z)) :
    (doubleEventTimes H).Finite :=
  (finite_orderedDoubleEvents hH hreg h₀ h₁ htrans).image Prod.fst

/-- The event-time set is exactly the literal existence of distinct source
points with the same image, with time in the closed unit interval. -/
theorem mem_doubleEventTimes_iff {E : Type*} {H : ℝ × Circle → E} {t : ℝ} :
    t ∈ doubleEventTimes H ↔ t ∈ Icc (0 : ℝ) 1 ∧
      ∃ a b : Circle, a ≠ b ∧ H (t, a) = H (t, b) := by
  constructor
  · rintro ⟨⟨s, a, b⟩, hz, rfl⟩
    exact ⟨hz.1, a, b, hz.2⟩
  · rintro ⟨ht, a, b, hab, heq⟩
    exact ⟨(t, a, b), ⟨ht, hab, heq⟩, rfl⟩

/-- At every regular time outside the actual event set, the circle slice is a
genuine smooth embedding. -/
theorem isSmoothEmbedding_of_not_mem_doubleEventTimes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : ℝ × Circle → E} {t : ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ H)
    (hreg : ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) (fun y => H (t, y)) x)
    (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ∉ doubleEventTimes H) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => H (t, x)) := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ (fun x => H (t, x)) :=
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hi : Injective (fun x => H (t, x)) := by
    intro a b hab
    by_contra hneq
    exact hne (mem_doubleEventTimes_iff.mpr ⟨ht, a, b, hneq, hab⟩)
  exact ⟨circle_isImmersion_of_isDiffImmersionAt hs hreg,
    (hs.continuous.isClosedEmbedding hi).isEmbedding⟩

/-- There are only finitely many times at which the actual slice fails to be
a genuine smooth embedding. -/
theorem finite_nonembedding_times
    {H : ℝ × Circle → (Fin 3 → ℝ)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Fin 3 → ℝ) ∞ H)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Fin 3 → ℝ) (fun y => H (t, y)) x)
    (h₀ : Injective (fun x => H (0, x))) (h₁ : Injective (fun x => H (1, x)))
    (htrans : ∀ z : ℝ × (ℝ × ℝ), z.1 ∈ Ioo (0 : ℝ) 1 →
      Circle.exp z.2.1 ≠ Circle.exp z.2.2 → anglePairDifference H z = 0 →
      Surjective (fderiv ℝ (anglePairDifference H) z)) :
    {t | t ∈ Icc (0 : ℝ) 1 ∧
      ¬ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x => H (t, x))}.Finite := by
  apply (finite_doubleEventTimes hH hreg h₀ h₁ htrans).subset
  intro t ht
  by_contra hne
  exact ht.2 (isSmoothEmbedding_of_not_mem_doubleEventTimes hH (hreg t ht.1) ht.1 hne)

end KnotHolonomy.Unknotting.DiagramEquivalence



