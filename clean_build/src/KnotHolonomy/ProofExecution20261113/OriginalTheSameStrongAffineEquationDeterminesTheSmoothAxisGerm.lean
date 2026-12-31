import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedStrongRowsGiveTheActualPuncturedAdjointTestWithoutALift
import KnotHolonomy.ProofExecution20261113.OriginalOneSmallWindowRetainsBothTheSignAndTheExactSmallnessBound
import KnotHolonomy.ProofExecution20261113.OriginalThePuncturedAffineEquationHasOneSmoothRepresentativeAcrossTheSameAxis

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation
open scoped Topology ContDiff InnerProductSpace BigOperators Matrix.Norms.Elementwise Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalTheSelectedStrongRowsGiveTheActualPuncturedAdjointTestWithoutALift
open KnotHolonomy.ProofExecution20261113.OriginalOneSmallWindowRetainsBothTheSignAndTheExactSmallnessBound
open KnotHolonomy.ProofExecution20261113.OriginalThePuncturedAffineEquationHasOneSmoothRepresentativeAcrossTheSameAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameStrongAffineEquationDeterminesTheSmoothAxisGerm

private theorem restore_original_unknown (O Z : Set V) (u f : V → C)
    (hae : f =ᵐ[(volume : Measure V).restrict O] (spatialFiberFlip ∘ u))
    (hsm : ContDiffOn ℝ ∞ f O)
    (he : Set.EqOn f (spatialFiberFlip ∘ u) (O \ Z)) :
    ∃ g : V → C, g =ᵐ[(volume : Measure V).restrict O] u ∧
      ContDiffOn ℝ ∞ g O ∧ Set.EqOn g u (O \ Z) := by
  have hrestore (x : V) (hx : f x = (spatialFiberFlip ∘ u) x) :
      (spatialFiberFlip ∘ f) x = u x := by
    change spatialFiberFlip (f x) = u x
    rw [hx]
    exact same_spatial_fiber_flip_is_an_involution (u x)
  refine ⟨spatialFiberFlip ∘ f, ?_, spatialFiberFlip.contDiff.comp_contDiffOn hsm, ?_⟩
  · filter_upwards [hae] with x hx using hrestore x hx
  · exact fun x hx => hrestore x (he hx)

theorem the_same_strong_affine_equation_determines_the_smooth_axis_germ :
  ∀ (s : ℝ) (_hs : s = 1 ∨ s = -1) (W : Set V) (_hW : IsOpen W) (_hz : (0 : V) ∈ W)
    (A : V → Fin 4 → End) (D : V → End) (F : V → C),
    (∀ j, A 0 j = signedPrincipal 1 s j) →
    (∀ j, ContDiffOn ℝ ∞ (fun x => A x j) W) →
    ContDiffOn ℝ ∞ D W → ContDiffOn ℝ ∞ F W →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ (c : V) (L : V ≃L[ℝ] V) (u : V → C), ASDGeometry.normalProjection c = 0 →
      let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
      MemLp u 2 ((volume : Measure V).restrict W) →
      ContDiffOn ℝ ∞ u (W \ Z) →
      (∀ x ∈ W \ Z, (∑ j, A x j (fderiv ℝ u x (b j))) + D x (u x) = F x) →
      ∃ t > 0, let O := Metric.ball (0 : V) t
               O ⊆ W ∧ ∃ f : V → C, f =ᵐ[(volume : Measure V).restrict O] u ∧
                 ContDiffOn ℝ ∞ f O ∧ Set.EqOn f u (O \ Z) := by
  intro s hs W hW hz A D F hA₀ hA hD hF b c L u hc Z hu hd he
  let P := fun x j => spatialFiberFlip.comp ((A x j).adjoint.comp spatialFiberFlip)
  let Q := fun x => (∑ j, fderiv ℝ (fun y => P y j) x (b j)) -
    spatialFiberFlip.comp ((D x).adjoint.comp spatialFiberFlip)
  let H := fun x => -(spatialFiberFlip (F x))
  obtain ⟨_, r, hr, hclosed, hP, hQ, hH, hbox, hsmall, hmem⟩ :=
    one_small_window_retains_both_the_sign_and_the_exact_smallness_bound
      s hs W hW hz A D F hA₀ hA hD hF
  let O₀ := Metric.ball (0 : V) (4 * r)
  have hsub : O₀ ⊆ W := Metric.ball_subset_closedBall.trans hclosed
  have hpunct : O₀ \ Z ⊆ W \ Z := fun _ hx => ⟨hsub hx.1, hx.2⟩
  have hZ : IsClosed Z :=
    isClosed_eq (ASDGeometry.normalProjection.continuous.comp
      (continuous_const.add L.continuous)) continuous_const
  have htest := the_selected_strong_rows_give_the_actual_punctured_adjoint_test_without_a_lift
    s hs W hW hz A D F hA₀ hA hD hF O₀ Z u Metric.isOpen_ball hsub hZ
    (hd.mono hpunct) (fun x hx => he x (hpunct hx))
  have hsign : -s = 1 ∨ -s = -1 := by
    rcases hs with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])
  have hv : MemLp (spatialFiberFlip ∘ u) 2 ((volume : Measure V).restrict O₀) :=
    spatialFiberFlip.comp_memLp' (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
  obtain ⟨_, t, ht, htr, f, hae, hsm, heq⟩ :=
    the_punctured_affine_equation_has_one_smooth_representative_across_the_same_axis
      c L hc r hr (-s) hsign P Q (spatialFiberFlip ∘ u) H hP hQ hbox hsmall hv hmem hH htest
  let O := Metric.ball (0 : V) t
  have hsmallO : O ⊆ O₀ := Metric.ball_subset_ball (by linarith : t ≤ 4 * r)
  have hOW : O ⊆ W := hsmallO.trans hsub
  have hcut : O \ Z ⊆ W \ Z := fun _ hx => ⟨hOW hx.1, hx.2⟩
  have hcont : ContinuousOn (spatialFiberFlip ∘ u) (O \ Z) :=
    spatialFiberFlip.continuous.comp_continuousOn (hd.continuousOn.mono hcut)
  exact ⟨t, ht, hOW, restore_original_unknown O Z u f hae hsm (heq hcont)⟩

private theorem checkedExpected :
  ∀ (s : ℝ) (_hs : s = 1 ∨ s = -1) (W : Set V) (_hW : IsOpen W) (_hz : (0 : V) ∈ W)
    (A : V → Fin 4 → End) (D : V → End) (F : V → C),
    (∀ j, A 0 j = signedPrincipal 1 s j) →
    (∀ j, ContDiffOn ℝ ∞ (fun x => A x j) W) →
    ContDiffOn ℝ ∞ D W → ContDiffOn ℝ ∞ F W →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ (c : V) (L : V ≃L[ℝ] V) (u : V → C), ASDGeometry.normalProjection c = 0 →
      let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
      MemLp u 2 ((volume : Measure V).restrict W) →
      ContDiffOn ℝ ∞ u (W \ Z) →
      (∀ x ∈ W \ Z, (∑ j, A x j (fderiv ℝ u x (b j))) + D x (u x) = F x) →
      ∃ t > 0, let O := Metric.ball (0 : V) t
               O ⊆ W ∧ ∃ f : V → C, f =ᵐ[(volume : Measure V).restrict O] u ∧
                 ContDiffOn ℝ ∞ f O ∧ Set.EqOn f u (O \ Z) := the_same_strong_affine_equation_determines_the_smooth_axis_germ

end KnotHolonomy.ProofExecution20261113.OriginalTheSameStrongAffineEquationDeterminesTheSmoothAxisGerm
