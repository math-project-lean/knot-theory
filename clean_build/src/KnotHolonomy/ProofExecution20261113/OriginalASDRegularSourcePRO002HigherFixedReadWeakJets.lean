import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Words := List (Fin 4)
abbrev Flat (O : Set E4) := (volume : Measure E4).restrict O

def OrderedWeakJets {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : Set E4) (k : ℕ) (jets : Words → Lp F 2 (Flat O)) : Prop :=
  ∀ (word : Words) (i : Fin 4), word.length < k →
    ∀ v : E4 → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      (∫ x, inner ℝ (jets (i::word) x) (v x) ∂(Flat O)) =
        -(∫ x, inner ℝ (jets word x)
          (fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))) ∂(Flat O))

/-- Every fixed literal linear read, including the original scalar and
self-dual target selectors, preserves every ordered compact-test weak identity.
No frame regularity is assumed. -/
theorem same_fixed_linear_read_preserves_every_actual_ordered_weak_jet
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : F →L[ℝ] H) (O : Set E4) (k : ℕ)
    (jets : Words → Lp F 2 (Flat O)) (hWeak : OrderedWeakJets O k jets) :
    OrderedWeakJets O k (fun word => A.compLpL 2 (Flat O) (jets word)) := by
  intro word i hi v hv hc hs
  let B := A.adjoint
  let w := B ∘ v
  have hw : ContDiff ℝ ∞ w := B.contDiff.comp hv
  have hwc : HasCompactSupport w := hc.comp_left (map_zero B)
  have hws : tsupport w ⊆ O := (tsupport_comp_subset (map_zero B) v).trans hs
  have hInner (x : F) (y : H) : inner ℝ (A x) y = inner ℝ x (B y) :=
    (A.adjoint_inner_right x y).symm
  have hd (x : E4) : fderiv ℝ w x (EuclideanSpace.single i (1 : ℝ)) =
      B (fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))) := by
    exact congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ)))
      ((B.hasFDerivAt.comp x ((hv.differentiable (by simp) x).hasFDerivAt)).fderiv)
  calc
    _ = ∫ x, inner ℝ (jets (i::word) x) (w x) ∂(Flat O) := by
      apply integral_congr_ae
      filter_upwards [A.coeFn_compLpL (jets (i::word))] with x hx
      rw [hx,hInner]
      rfl
    _ = -(∫ x, inner ℝ (jets word x)
        (fderiv ℝ w x (EuclideanSpace.single i (1 : ℝ))) ∂(Flat O)) :=
      hWeak word i hi w hw hwc hws
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [A.coeFn_compLpL (jets word)] with x hx
      rw [hx,hInner,hd]

/-- The exact zero word is the same pointwise literal linear read. -/
theorem same_fixed_linear_read_keeps_the_literal_zero_word
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : F →L[ℝ] H) (O : Set E4) (jets : Words → Lp F 2 (Flat O)) :
    (fun x => A.compLpL 2 (Flat O) (jets []) x) =ᵐ[Flat O]
      fun x => A (jets [] x) := A.coeFn_compLpL (jets [])

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
