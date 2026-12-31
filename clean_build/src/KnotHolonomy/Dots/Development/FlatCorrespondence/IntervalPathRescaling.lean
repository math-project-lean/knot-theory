import KnotHolonomy.Dots.Development.FlatCorrespondence.ContinuousPathDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UnitInterval

/-! Actual coefficient paths under signed time rescaling on a convex open
interval. The supremum-norm derivative is derived by the Banach integral
comparison, including negative endpoint parameters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open Set Topology Filter MeasureTheory
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every signed segment from zero stays in the actual convex parameter domain. -/
theorem unitInterval_mul_mem {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    {t : ℝ} (ht : t ∈ S) (s : unitInterval) : (s : ℝ) * t ∈ S := by
  simpa only [smul_eq_mul] using hS.smul_mem_of_zero_mem h0 ht s.property

/-- The actual continuous rescaled path on its true parameter domain. The
zero totalization outside that domain carries no regularity claim. -/
def rescaledIntervalPath (S : Set ℝ) (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (B : ℝ → F) (hB : ContinuousOn B S) (t : ℝ) : C(unitInterval, F) := by
  classical
  exact if ht : t ∈ S then
    ⟨fun s => B ((s : ℝ) * t), hB.comp_continuous (continuous_subtype_val.mul continuous_const)
      (fun s => unitInterval_mul_mem hS h0 ht s)⟩ else 0

@[simp] theorem rescaledIntervalPath_apply {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (B : ℝ → F) (hB : ContinuousOn B S) {t : ℝ} (ht : t ∈ S) (s : unitInterval) :
    rescaledIntervalPath S hS h0 B hB t s = B ((s : ℝ) * t) := by
  simp only [rescaledIntervalPath, ht, ↓reduceDIte]
  rfl

/-- Compact-open currying supplies genuine continuity in the path norm. -/
theorem rescaledIntervalPath_continuousOn {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (B : ℝ → F) (hB : ContinuousOn B S) :
    ContinuousOn (rescaledIntervalPath S hS h0 B hB) S := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  have hc : ContinuousOn (fun w : ℝ × unitInterval => B ((w.2 : ℝ) * w.1)) (S ×ˢ univ) :=
    hB.comp (continuous_subtype_val.comp continuous_snd |>.mul continuous_fst).continuousOn
      (fun w hw => unitInterval_mul_mem hS h0 hw.1 w.2)
  apply hc.congr
  intro w hw
  exact rescaledIntervalPath_apply hS h0 B hB hw.1 w.2

/-- Multiplication of an actual path by its time coordinate is a bounded real
linear map in the same supremum norm, with norm bound one. -/
def unitTimeWeight : C(unitInterval, F) →L[ℝ] C(unitInterval, F) :=
  (show C(unitInterval, F) →ₗ[ℝ] C(unitInterval, F) from {
    toFun := fun f => ⟨fun s => (s : ℝ) • f s, continuous_subtype_val.smul f.continuous⟩
    map_add' := by intro f g; ext s; exact smul_add (s : ℝ) (f s) (g s)
    map_smul' := by intro c f; ext s; exact smul_comm (s : ℝ) c (f s)
  }).mkContinuous 1 (by
    intro f
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    change ‖(s : ℝ) • f s‖ ≤ 1 * ‖f‖
    rw [norm_smul]
    have hs : ‖(s : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg s.property.1]
      exact s.property.2
    exact mul_le_mul hs (f.norm_coe_le_norm s) (norm_nonneg _) zero_le_one)

@[simp] theorem unitTimeWeight_apply (f : C(unitInterval, F)) (s : unitInterval) :
    unitTimeWeight f s = (s : ℝ) • f s := rfl

variable [CompleteSpace F]

/-- The actual path-norm derivative is s times B'(s t). It follows from
pointwise chain rules, compact-open continuity and the proved Banach FTC lemma. -/
theorem rescaledIntervalPath_hasDerivAt {S : Set ℝ} (hS : Convex ℝ S) (ho : IsOpen S)
    (h0 : (0 : ℝ) ∈ S) (B : ℝ → F) (hB : ContinuousOn B S)
    (hd : DifferentiableOn ℝ B S) (hc : ContinuousOn (deriv B) S) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (rescaledIntervalPath S hS h0 B hB)
      (unitTimeWeight (rescaledIntervalPath S hS h0 (deriv B) hc t)) t := by
  apply continuousPath_hasDerivAt_of_eval hS _
    (fun r => unitTimeWeight (rescaledIntervalPath S hS h0 (deriv B) hc r))
    (unitTimeWeight.continuous.comp_continuousOn (rescaledIntervalPath_continuousOn hS h0 (deriv B) hc))
    ?_ ho ht
  intro r hr s
  have hs := unitInterval_mul_mem hS h0 hr s
  have hb := ((hd _ hs).differentiableAt (ho.mem_nhds hs)).hasDerivAt
  have hh := hb.scomp r (hasDerivAt_const_mul (s : ℝ))
  have he : (fun a => rescaledIntervalPath S hS h0 B hB a s) =ᶠ[𝓝 r]
      (fun a => B ((s : ℝ) * a)) := by
    filter_upwards [ho.mem_nhds hr] with a ha
    exact rescaledIntervalPath_apply hS h0 B hB ha s
  simpa only [unitTimeWeight_apply, rescaledIntervalPath_apply hS h0 (deriv B) hc hr] using
    hh.congr_of_eventuallyEq he

end KnotHolonomy.Dots.Development.FlatCorrespondence
