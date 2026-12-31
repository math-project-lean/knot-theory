import KnotHolonomy.Dots.Development.FlatCorrespondence.IntervalPathRescaling
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Higher endpoint-parameter regularity in the genuine continuous-path norm.
The derivative formula was proved by the Banach FTC; induction now supplies
all finite orders and C-infinity on the actual signed parameter domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open Set Topology Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {S : Set ℝ} (hS : Convex ℝ S) (ho : IsOpen S) (h0 : (0 : ℝ) ∈ S)
include ho

/-- Finite-order norm smoothness of actual signed-time path rescaling. -/
theorem rescaledIntervalPath_contDiffOn_nat (n : ℕ) (B : ℝ → F) (hB : ContDiffOn ℝ n B S) :
    ContDiffOn ℝ n (rescaledIntervalPath S hS h0 B hB.continuousOn) S := by
  induction n generalizing B with
  | zero =>
      exact contDiffOn_zero.mpr (rescaledIntervalPath_continuousOn hS h0 B hB.continuousOn)
  | succ n ih =>
      have hd := hB.differentiableOn (by simp)
      have hder : ContDiffOn ℝ n (deriv B) S := hB.deriv_of_isOpen ho (by simp)
      have hp (t : ℝ) (ht : t ∈ S) :=
        rescaledIntervalPath_hasDerivAt hS ho h0 B hB.continuousOn hd hder.continuousOn ht
      change ContDiffOn ℝ ((n : ℕ∞ω) + 1) (rescaledIntervalPath S hS h0 B hB.continuousOn) S
      apply (contDiffOn_succ_iff_deriv_of_isOpen ho).mpr
      refine ⟨fun t ht => (hp t ht).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · intro hn
        simp at hn
      · have hr := unitTimeWeight.contDiff.comp_contDiffOn (ih (deriv B) hder)
        exact hr.congr (fun t ht => (hp t ht).deriv)

/-- A genuinely smooth time coefficient gives a genuinely smooth family in
the original path Banach space, including signed endpoints on either side of zero. -/
theorem rescaledIntervalPath_contDiffOn (B : ℝ → F) (hB : ContDiffOn ℝ ∞ B S) :
    ContDiffOn ℝ ∞ (rescaledIntervalPath S hS h0 B hB.continuousOn) S := by
  apply contDiffOn_infty.mpr
  intro n
  exact rescaledIntervalPath_contDiffOn_nat hS ho h0 n B (hB.of_le (by simp))

/-- The true pullback coefficient t B(s t) also varies smoothly in path norm;
the factor t is the actual derivative of the rescaled time segment. -/
theorem rescaledIntervalCoefficient_contDiffOn (B : ℝ → F) (hB : ContDiffOn ℝ ∞ B S) :
    ContDiffOn ℝ ∞ (fun t => t • rescaledIntervalPath S hS h0 B hB.continuousOn t) S :=
  contDiffOn_id.smul (rescaledIntervalPath_contDiffOn hS ho h0 B hB)

end KnotHolonomy.Dots.Development.FlatCorrespondence
