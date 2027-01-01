import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Only the two closed-graph operations and symmetric cross-term
cancellation needed by compact-time mollification.  The quotient map
proves preservation directly, without an orthogonal projection on the
product Banach graph, spectral calculus, or new physical assumptions.
This is an intermediate receiver; it asserts no actual time L1 result.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ClosedSubmoduleTimeCalculus

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace X]

theorem integral_mem_closedSubmodule (G : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (μ : Measure X) (f : X → E)
    (hf : ∀ᵐ x ∂μ, f x ∈ G) : (∫ x, f x ∂μ) ∈ G := by
  letI : IsClosed (G : Set E) := hG
  by_cases hi : Integrable f μ
  · apply (Submodule.Quotient.mk_eq_zero G).mp
    change G.mkQL (∫ x, f x ∂μ) = 0
    rw [← G.mkQL.integral_comp_comm hi]
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with x hx
    exact (Submodule.Quotient.mk_eq_zero G).mpr hx
  · rw [integral_undef hi]
    exact G.zero_mem

theorem derivative_mem_closedSubmodule (G : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (f : ℝ → E) (hf : ∀ t, f t ∈ G)
    (t : ℝ) (v : E) (hv : HasDerivAt f v t) : v ∈ G := by
  letI : IsClosed (G : Set E) := hG
  apply (Submodule.Quotient.mk_eq_zero G).mp
  change G.mkQL v = 0
  have hd : HasDerivAt (G.mkQL ∘ f) (G.mkQL v) t :=
    G.mkQL.hasFDerivAt.comp_hasDerivAt t hv
  have hz : G.mkQL ∘ f = fun _ : ℝ => (0 : E ⧸ G) := by
    funext s
    exact (Submodule.Quotient.mk_eq_zero G).mpr (hf s)
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const t 0)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a smooth compact-time pair in one closed symmetric graph, the
mixed term has zero integral. Integrability is supplied by the later
compact convolution caller, not added to the original physical contract. -/
theorem integral_cross_eq_zero_of_closed_symmetric_graph
    (G : Submodule ℝ (H × H)) (hG : IsClosed (G : Set (H × H)))
    (hsym : ∀ a b c d : H, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d)
    (U Z dU dZ : ℝ → H) (hpair : ∀ t, (U t,Z t) ∈ G)
    (hU : ∀ t, HasDerivAt U (dU t) t) (hZ : ∀ t, HasDerivAt Z (dZ t) t)
    (hiUZ : Integrable (fun t => inner ℝ (U t) (Z t)))
    (hiUdZ : Integrable (fun t => inner ℝ (U t) (dZ t)))
    (hidUZ : Integrable (fun t => inner ℝ (dU t) (Z t))) :
    (∫ t, inner ℝ (dU t) (Z t)) = 0 := by
  have hder (t : ℝ) : (dU t,dZ t) ∈ G :=
    derivative_mem_closedSubmodule G hG (fun s => (U s,Z s)) hpair t
      (dU t,dZ t) ((hU t).prodMk (hZ t))
  have he (t : ℝ) : inner ℝ (U t) (dZ t) = inner ℝ (dU t) (Z t) := by
    rw [← hsym (U t) (Z t) (dU t) (dZ t) (hpair t) (hder t),real_inner_comm]
  have hibp := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := innerSL ℝ) (fun t _ => hU t) (fun t _ => hZ t) hiUdZ hidUZ hiUZ
  change (∫ t, inner ℝ (U t) (dZ t)) = -(∫ t, inner ℝ (dU t) (Z t)) at hibp
  have hi : (∫ t, inner ℝ (U t) (dZ t)) = ∫ t, inner ℝ (dU t) (Z t) :=
    integral_congr_ae (Filter.Eventually.of_forall he)
  linarith

#print axioms integral_mem_closedSubmodule
#print axioms derivative_mem_closedSubmodule
#print axioms integral_cross_eq_zero_of_closed_symmetric_graph
end KnotHolonomy.ContractRevision20261030.ClosedSubmoduleTimeCalculus
end
