import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import Mathlib.MeasureTheory.Group.Measure

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTranslation

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev Word := List (Fin 4)

/-- Returning from centered coordinates by the actual translation preserves
all literal ordered derivatives, with the same directions and no Jacobian
factor. No identification of the actual axis center with zero is used. -/
theorem same_translation_returns_every_literal_ordered_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (center : V) (word : Word) (f : V → F) :
    axisOrdered word (fun z => f (z-center)) =
      fun z => axisOrdered word f (z-center) := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    change (fun z => fderiv ℝ (axisOrdered word (fun z => f (z-center))) z
      (EuclideanSpace.single i (1 : ℝ))) =
      fun z => fderiv ℝ (axisOrdered word f) (z-center) (EuclideanSpace.single i (1 : ℝ))
    rw [ih]
    funext z
    rw [fderiv_comp_sub]

/-- The same compact smooth centered tensor returns with exactly its
translated support. The translated compact set is explicit. -/
theorem same_translation_returns_the_actual_smooth_compact_support
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (center : V) (Q : Set V) (hQ : IsCompact Q) (f : V → F)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Q) :
    ContDiff ℝ ∞ (fun z => f (z-center)) ∧
      HasCompactSupport (fun z => f (z-center)) ∧
      tsupport (fun z => f (z-center)) ⊆ (fun z => center+z) '' Q := by
  have hSupport : tsupport (fun z => f (z-center)) ⊆ (fun z => center+z) '' Q := by
    intro z hz
    have hp := tsupport_comp_subset_preimage f
      (show Continuous (fun z : V => z-center) from continuous_id.sub continuous_const) hz
    refine ⟨z-center,hs hp,?_⟩
    abel
  have hImage : IsCompact ((fun z => center+z) '' Q) :=
    hQ.image (continuous_const.add continuous_id)
  exact ⟨hf.comp (contDiff_id.sub contDiff_const),
    hImage.of_isClosed_subset (isClosed_tsupport _) hSupport,hSupport⟩

/-- Every actual linear deck action fixing the actual center has exactly the
same covariant tensor law after translation back. The fiber action is kept
unchanged. -/
theorem same_translation_keeps_the_actual_covariant_deck_law
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (center : V) (D : V ≃ₗᵢ[ℝ] V) (rho : F ≃ₗᵢ[ℝ] F)
    (hFix : D center = center)
    (theta : V → ContinuousMultilinearMap ℝ (fun _ : Fin p => V) F)
    (hDeck : ∀ z v, theta (D z) (fun i => D (v i)) = rho (theta z v)) :
    ∀ z v, theta (D z-center) (fun i => D (v i)) = rho (theta (z-center) v) := by
  intro z v
  have hMove : D z-center = D (z-center) := by rw [map_sub,hFix]
  rw [hMove]
  exact hDeck (z-center) v

/-- Literal volume restriction is preserved by the same translation. -/
theorem same_translation_preserves_the_exact_restricted_flat_measure
    (center : V) (B : Set V) (hB : MeasurableSet B) :
    MeasurePreserving (fun z : V => z-center)
      ((volume : Measure V).restrict ((fun z : V => z-center) ⁻¹' B))
      ((volume : Measure V).restrict B) :=
  (measurePreserving_sub_right (volume : Measure V) center).restrict_preimage hB

/-- The very same smooth approximants and their all-order L2 limits return
through the volume-preserving translation. Their reads remain literal and
the convergent sequence is the continuous image of the original sequence. -/
theorem same_translation_returns_the_same_ordered_L2_approximants_and_limits
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (center : V) (B : Set V) (hB : MeasurableSet B) (k : ℕ)
    (theta : ℕ → V → F)
    (jets : Word → Lp F 2 ((volume : Measure V).restrict B))
    (approx : Word → ℕ → Lp F 2 ((volume : Measure V).restrict B))
    (hRead : ∀ word, word.length ≤ k → ∀ n,
      (fun z => approx word n z) =ᵐ[(volume : Measure V).restrict B]
        axisOrdered word (theta n))
    (hLim : ∀ word, word.length ≤ k → Tendsto (approx word) atTop (𝓝 (jets word))) :
    let shifted := (volume : Measure V).restrict ((fun z : V => z-center) ⁻¹' B)
    ∃ (out : Word → Lp F 2 shifted) (outApprox : Word → ℕ → Lp F 2 shifted),
      (∀ word, (fun z => out word z) =ᵐ[shifted] fun z => jets word (z-center)) ∧
      ∀ word, word.length ≤ k →
        (∀ n, (fun z => outApprox word n z) =ᵐ[shifted]
          axisOrdered word (fun z => theta n (z-center))) ∧
        Tendsto (outApprox word) atTop (𝓝 (out word)) := by
  intro shifted
  have hMP := same_translation_preserves_the_exact_restricted_flat_measure center B hB
  let R : Lp F 2 ((volume : Measure V).restrict B) →L[ℝ] Lp F 2 shifted :=
    (Lp.compMeasurePreservingₗᵢ ℝ (fun z : V => z-center) hMP).toContinuousLinearMap
  have hLiteral (f : Lp F 2 ((volume : Measure V).restrict B)) :
      (fun z => R f z) =ᵐ[shifted] fun z => f (z-center) := by
    change Lp.compMeasurePreserving (fun z : V => z-center) hMP f
      =ᵐ[(volume : Measure V).restrict ((fun z : V => z-center) ⁻¹' B)]
        f ∘ (fun z : V => z-center)
    exact Lp.coeFn_compMeasurePreserving f hMP
  refine ⟨fun word => R (jets word),fun word n => R (approx word n),
    fun word => hLiteral (jets word),?_⟩
  intro word hword
  refine ⟨?_,(R.continuous.tendsto (jets word)).comp (hLim word hword)⟩
  intro n
  filter_upwards [hLiteral (approx word n),hMP.quasiMeasurePreserving.ae (hRead word hword n)]
    with z hz ht
  rw [hz,ht]
  exact (congrFun (same_translation_returns_every_literal_ordered_derivative
    center word (theta n)) z).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTranslation
