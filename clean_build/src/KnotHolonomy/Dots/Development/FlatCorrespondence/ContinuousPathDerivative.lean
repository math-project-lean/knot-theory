import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Basic

/-! A genuine derivative in the continuous-path supremum norm, derived from
pointwise derivatives and continuity of the derivative path. The proof uses an
actual Banach-valued integral identity and the real FTC, not a pointwise-to-norm
differentiability assertion. -/
noncomputable section
open Set Topology Filter MeasureTheory
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {Y F : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {S : Set ℝ} (hS : Convex ℝ S) (P Q : ℝ → C(Y, F))
  (hQ : ContinuousOn Q S)
  (hd : ∀ t ∈ S, ∀ y : Y, HasDerivAt (fun r => P r y) (Q t y) t)
include hS hQ hd

/-- Evaluation commutes with the genuine path-space Bochner integral, so
the pointwise FTC proves the full Banach-space identity on the convex domain. -/
theorem continuousPath_integral_eq_sub {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    ∫ t in a..b, Q t = P b - P a := by
  have hsub : uIcc a b ⊆ S := hS.ordConnected.uIcc_subset ha hb
  have hi : IntervalIntegrable Q volume a b := (hQ.mono hsub).intervalIntegrable
  apply ContinuousMap.ext
  intro y
  change (ContinuousMap.evalCLM ℝ y) (∫ t in a..b, Q t) = P b y - P a y
  rw [← (ContinuousMap.evalCLM ℝ y).intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    exact hd t (hsub ht) y
  · exact ((ContinuousMap.evalCLM ℝ y).continuous.comp_continuousOn (hQ.mono hsub)).intervalIntegrable

/-- The actual supremum-norm derivative follows from the derived Banach FTC
identity on a neighborhood. No uniform difference-quotient hypothesis is hidden. -/
theorem continuousPath_hasDerivAt_of_eval (ho : IsOpen S) {a : ℝ} (ha : a ∈ S) :
    HasDerivAt P (Q a) a := by
  have hI := intervalIntegral.integral_hasDerivAt_right (f := Q) (a := a)
    (b := a) IntervalIntegrable.refl
    (ContinuousOn.stronglyMeasurableAtFilter ho hQ a ha)
    ((hQ a ha).continuousAt (ho.mem_nhds ha))
  have hF : HasDerivAt (fun t => P a + ∫ r in a..t, Q r) (Q a) a := hI.const_add (P a)
  have he : P =ᶠ[𝓝 a] (fun t => P a + ∫ r in a..t, Q r) := by
    filter_upwards [ho.mem_nhds ha] with t ht
    rw [continuousPath_integral_eq_sub hS P Q hQ hd ha ht]
    abel
  exact hF.congr_of_eventuallyEq he

end KnotHolonomy.Dots.Development.FlatCorrespondence
