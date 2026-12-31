import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeCover
import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceFrameRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.TubeJacobianBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Constructed longitudinal arclength from the actual positive knot speed on the fixed Circle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Module Manifold MeasureTheory
open scoped Manifold ContDiff Interval
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence

/-- Literal actual knot speed along the unchanged positive angular curve. -/
def tubeAngularSpeed (K : Representative) (c : Circle) (t : ℝ) : ℝ :=
  tubeLongitudinalSpeed K (DiagramReparametrization.angularCurve c t)

theorem tubeAngularSpeed_contDiff (K : Representative) (c : Circle) :
    ContDiff ℝ ∞ (tubeAngularSpeed K c) :=
  contMDiff_iff_contDiff.mp ((tubeLongitudinalSpeed_contMDiff K).comp
    (DiagramReparametrization.angularCurve_contMDiff c))

theorem tubeAngularSpeed_pos (K : Representative) (c : Circle) (t : ℝ) :
    0 < tubeAngularSpeed K c t := tubeLongitudinalSpeed_pos K _

/-- The actual arclength primitive, with its zero fixed at the selected longitude point. -/
def tubeArclength (K : Representative) (c : Circle) (t : ℝ) : ℝ :=
  ∫ r in 0..t, tubeAngularSpeed K c r

theorem tubeArclength_zero (K : Representative) (c : Circle) : tubeArclength K c 0 = 0 := by
  simp [tubeArclength]

/-- Arclength has the literal true speed as its derivative, rather than an assumed unit parametrization. -/
theorem tubeArclength_hasDerivAt (K : Representative) (c : Circle) (t : ℝ) :
    HasDerivAt (tubeArclength K c) (tubeAngularSpeed K c t) t := by
  have hc := (tubeAngularSpeed_contDiff K c).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem tubeArclength_contDiff (K : Representative) (c : Circle) : ContDiff ℝ ∞ (tubeArclength K c) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (tubeArclength_hasDerivAt K c t).differentiableAt, ?_⟩
  have hd : deriv (tubeArclength K c) = tubeAngularSpeed K c :=
    funext (fun t => (tubeArclength_hasDerivAt K c t).deriv)
  rw [hd]
  exact tubeAngularSpeed_contDiff K c

theorem tubeArclength_strictMono (K : Representative) (c : Circle) : StrictMono (tubeArclength K c) :=
  strictMono_of_hasDerivAt_pos (tubeArclength_hasDerivAt K c) (tubeAngularSpeed_pos K c)

theorem tubeArclength_sub (K : Representative) (c : Circle) (a b : ℝ) :
    tubeArclength K c b - tubeArclength K c a = ∫ r in a..b, tubeAngularSpeed K c r := by
  have hc := (tubeAngularSpeed_contDiff K c).continuous
  exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 b) (hc.intervalIntegrable 0 a)

/-- A genuine uniform lower speed bounds arclength differences on the real covering coordinate. -/
theorem tubeArclength_lower (K : Representative) (c : Circle) {m : ℝ}
    (hm : ∀ s : Circle, m ≤ tubeLongitudinalSpeed K s) {a b : ℝ} (hab : a ≤ b) :
    m * (b - a) ≤ tubeArclength K c b - tubeArclength K c a := by
  rw [tubeArclength_sub]
  have hi := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ))
    (f := fun _ : ℝ => m) (g := tubeAngularSpeed K c) hab
    (continuous_const.intervalIntegrable a b) ((tubeAngularSpeed_contDiff K c).continuous.intervalIntegrable a b)
    (fun r _ => hm (DiagramReparametrization.angularCurve c r))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi

end KnotHolonomy.Dots.Development.SphereIntegration
