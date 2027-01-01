import DR01CartanAlgebra

/-!
Linear algebra and actual integration for preservation of tangential trace.
The derivative factorization in the main lemma is the chain rule for a
homotopy which restricts to the SAME boundary inclusion.  Deriving that
factorization from the actual GC12 boundary homotopy is a separate geometric
obligation; no ambient derivative on a lower-dimensional face is used here.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open ContinuousAlternatingMap MeasureTheory Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

variable {E B F C V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem timeComponent_pullback_product (k : ℕ)
    (a : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] V) (j : B →L[ℝ] E) :
    timeComponent k (a.compContinuousLinearMap ((ContinuousLinearMap.id ℝ ℝ).prodMap j)) =
      (timeComponent k a).compContinuousLinearMap j := by
  ext v
  simp only [timeComponent_apply, compContinuousLinearMap_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun m => ?_) i <;> simp

theorem pullback_comp (k : ℕ) (a : F [⋀^Fin k]→L[ℝ] V)
    (D : E →L[ℝ] F) (j : B →L[ℝ] E) :
    (a.compContinuousLinearMap D).compContinuousLinearMap j =
      a.compContinuousLinearMap (D.comp j) := rfl

/-- Tangential vanishing propagates to the time component using the genuine
boundary derivative factorization, without requiring ambient covectors to vanish. -/
theorem timeComponent_tangential_zero (k : ℕ)
    (a : F [⋀^Fin (k + 1)]→L[ℝ] V)
    (j₀ : B →L[ℝ] E) (j₁ : C →L[ℝ] F)
    (D : (ℝ × E) →L[ℝ] F) (DΓ : (ℝ × B) →L[ℝ] C)
    (hchain : D.comp ((ContinuousLinearMap.id ℝ ℝ).prodMap j₀) = j₁.comp DΓ)
    (htrace : a.compContinuousLinearMap j₁ = 0) :
    (timeComponent k (a.compContinuousLinearMap D)).compContinuousLinearMap j₀ = 0 := by
  rw [← timeComponent_pullback_product, pullback_comp, hchain, ← pullback_comp, htrace]
  ext v
  rfl

/-- Integrating zero tangential restrictions gives zero tangential restriction
of the negative time integral. The actual integral is used, including its sign. -/
theorem negativeIntegral_tangential_zero [CompleteSpace V] (k : ℕ)
    (β : ℝ → E [⋀^Fin k]→L[ℝ] V) (j : B →L[ℝ] E)
    (hi : IntervalIntegrable β volume 0 1)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, (β t).compContinuousLinearMap j = 0) :
    (-∫ t in (0 : ℝ)..1, β t).compContinuousLinearMap j = 0 := by
  change (compContinuousLinearMapCLM j) (-∫ t in (0 : ℝ)..1, β t) = 0
  rw [map_neg, ← (compContinuousLinearMapCLM j).intervalIntegral_comp_comm hi]
  have he : (∫ t in (0 : ℝ)..1, (β t).compContinuousLinearMap j) = 0 := by
    calc
      _ = ∫ _t in (0 : ℝ)..1, (0 : B [⋀^Fin k]→L[ℝ] V) :=
        intervalIntegral.integral_congr (fun t ht => hz t (by simpa using ht))
      _ = 0 := by simp
  simp only [compContinuousLinearMapCLM_apply, he, neg_zero]

#print axioms timeComponent_tangential_zero
#print axioms negativeIntegral_tangential_zero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
