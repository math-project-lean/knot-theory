import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304NativeCircleChartClockFactor

/-- The scalar coordinate of the actual native Circle chart, with its actual clock. -/
def nativeCircleChartClock (z0 : Circle) (t : ℝ) : ℝ :=
  ((extChartAt (𝓡 1) z0) (z0 * Circle.exp t)) 0

private theorem clock_contMDiff (z0 : Circle) :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (fun t : ℝ => z0 * Circle.exp t) :=
  contMDiff_mul_left.comp contMDiff_circleExp

private theorem clock_source_eventually (z0 : Circle) :
    ∀ᶠ t : ℝ in 𝓝 0, z0 * Circle.exp t ∈ (extChartAt (𝓡 1) z0).source := by
  have hn : (extChartAt (𝓡 1) z0).source ∈ 𝓝 (z0 * Circle.exp 0) := by
    simpa using (extChartAt_source_mem_nhds (I := 𝓡 1) z0)
  exact (clock_contMDiff z0).continuous.continuousAt.preimage_mem_nhds hn

private theorem clock_contDiffAt (z0 : Circle) :
    ContDiffAt ℝ ∞ (nativeCircleChartClock z0) 0 := by
  have hs : z0 * Circle.exp 0 ∈
      (chartAt (EuclideanSpace ℝ (Fin 1)) z0).source := by
    simpa using (mem_chart_source (EuclideanSpace ℝ (Fin 1)) z0)
  have hv : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (fun t : ℝ => (extChartAt (𝓡 1) z0) (z0 * Circle.exp t)) 0 :=
    (contMDiffAt_extChartAt' (I := 𝓡 1) (n := ∞) (x := z0) hs).comp 0
      (clock_contMDiff z0).contMDiffAt
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hp : ContDiffAt ℝ ∞
      (fun t : ℝ => p0 ((extChartAt (𝓡 1) z0) (z0 * Circle.exp t))) 0 :=
    p0.contDiff.contDiffAt.comp 0 hv.contDiffAt
  exact hp

private theorem clock_deriv_ne_zero (z0 : Circle) :
    deriv (nativeCircleChartClock z0) 0 ≠ 0 := by
  let E := extChartAt (𝓡 1) z0
  let C : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t => E (z0 * Circle.exp t)
  let B : EuclideanSpace ℝ (Fin 1) → ℂ := fun y => (E.symm y : ℂ)
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  have hBm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℂ) ∞ B E.target :=
    hcoe.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) z0)
  have hB : ContDiffOn ℝ ∞ B E.target := hBm.contDiffOn
  have ht : E z0 ∈ E.target := E.map_source (mem_extChartAt_source (I := 𝓡 1) z0)
  have hBn : E.target ∈ 𝓝 (E z0) := extChartAt_target_mem_nhds' ht
  have hBd : DifferentiableAt ℝ B (C 0) := by
    simpa [C] using (hB.contDiffAt hBn).differentiableAt (by simp)
  intro hz
  have hg : HasDerivAt (nativeCircleChartClock z0) 0 0 := by
    simpa only [hz] using
      ((clock_contDiffAt z0).differentiableAt (by simp)).hasDerivAt
  have hCeq : C = fun t => nativeCircleChartClock z0 t • EuclideanSpace.single 0 1 := by
    funext t
    ext i
    fin_cases i
    simp [C, E, nativeCircleChartClock, EuclideanSpace.single_apply]
  have hC : HasDerivAt C (0 : EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [hCeq]
    simpa using hg.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcomp : HasDerivAt (B ∘ C) ((fderiv ℝ B (C 0)) (0 : EuclideanSpace ℝ (Fin 1))) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := B) (f := C) 0 hBd.hasFDerivAt hC
  have hcomp0 : HasDerivAt (B ∘ C) (0 : ℂ) 0 := by
    simpa only [map_zero] using hcomp
  have heq : (B ∘ C) =ᶠ[𝓝 0]
      (fun t : ℝ => ((z0 * Circle.exp t : Circle) : ℂ)) := by
    filter_upwards [clock_source_eventually z0] with t ht
    exact congrArg (fun z : Circle => (z : ℂ)) (E.left_inv ht)
  have hzero : HasDerivAt
      (fun t : ℝ => ((z0 * Circle.exp t : Circle) : ℂ)) (0 : ℂ) 0 :=
    hcomp0.congr_of_eventuallyEq heq.symm
  have hbase : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
  have hexp := (hbase.mul_const Complex.I).cexp
  have hshift := hexp.const_mul (z0 : ℂ)
  have hamb : HasDerivAt
      (fun t : ℝ => ((z0 * Circle.exp t : Circle) : ℂ)) ((z0 : ℂ) * Complex.I) 0 := by
    simpa [Circle.coe_exp] using hshift
  exact (mul_ne_zero (Circle.coe_ne_zero z0) Complex.I_ne_zero) (hamb.unique hzero)

/-- A single fixed reflection corrects the actual native Circle coordinate locally. -/
theorem actual_native_circle_chart_clock_local_phase (z0 : Circle) :
    let E := extChartAt (𝓡 1) z0
    let g : ℝ → ℝ := fun t => (E (z0 * Circle.exp t)) 0
    ∃ delta : ℝ, 0 < delta ∧
      ∃ phase : ℝ, (phase = 1 ∨ phase = -1) ∧
        ∀ t : ℝ, |t| < delta →
          z0 * Circle.exp t ∈ E.source ∧ 0 < phase * deriv g t := by
  dsimp only
  have hn := clock_deriv_ne_zero z0
  obtain ⟨phase, hphase, hsign⟩ :
      ∃ phase : ℝ, (phase = 1 ∨ phase = -1) ∧
        0 < phase * deriv (nativeCircleChartClock z0) 0 := by
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · exact ⟨-1, Or.inr rfl, by simpa using neg_pos.mpr hneg⟩
    · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
  have hd : ContinuousAt (deriv (nativeCircleChartClock z0)) 0 :=
    ((clock_contDiffAt z0).derivWithin (m := 0) (by simp)).continuousAt
  have hpd : ContinuousAt (fun t : ℝ => phase * deriv (nativeCircleChartClock z0) t) 0 :=
    continuousAt_const.mul hd
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < phase * deriv (nativeCircleChartClock z0) t :=
    hpd.eventually (isOpen_Ioi.mem_nhds hsign)
  have hboth := (clock_source_eventually z0).and hpos
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hboth
  refine ⟨delta, hdelta, phase, hphase, ?_⟩
  intro t ht
  exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)

end KnotHolonomy.ProofExecution20261021.Task0304NativeCircleChartClockFactor
