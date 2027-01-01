import DiagonalBundle
import MoveDecay
import PulseWindow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000

open Set
open Topology
open MeasureTheory
open scoped ContDiff BigOperators

namespace Knot036.Chart

variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
  {A : FirstMatrix} {B : ZeroMatrix}

def diagWeight (R : Plane → Frame4) (b : Plane → ℝ) (y : Plane) : ℝ :=
  (b y) ^ 2 * volumeFactor (R y)

def columnsOf (p : Fin 12 → Plane → WavePoly) (y : Plane) (m : ℕ) :
    Gaussian.KernelMatrix (Fin 12) :=
  fun i k => p k y m i

theorem diag_integrable (d : Window U R b) (p : Fin 12 → Plane → WavePoly)
    (hp : ∀ k m i, Gaussian.ParamPoly d.V (fun y => p k y m i)) (m : ℕ) :
    Integrable (fun y => diagWeight R b y * Gaussian.diagonalCoeff (columnsOf p y) m) volume := by
  let f : Plane → ℝ := fun y => diagWeight R b y * Gaussian.diagonalCoeff (columnsOf p y) m
  have hWeight : ContinuousOn (diagWeight R b) d.V :=
    (d.weight.continuous.continuousOn.pow 2).mul
      (volumeFactor_continuous R d.V (d.direct.continuousOn.mono d.inU))
  have hArg : Continuous (fun y : Plane => (y, (0 : Rect))) :=
    continuous_id.prodMk continuous_const
  have hCoeff (i : Fin 12) :
      ContinuousOn (fun y => MvPolynomial.eval (0 : Rect) (p i y m i)) d.V :=
    by
      have h₀ := (hp i m i).eval_continuous.comp (s := d.V) hArg.continuousOn (fun _ hy => ⟨hy, mem_univ _⟩)
      exact h₀
  have hDiag : ContinuousOn (fun y => Gaussian.diagonalCoeff (columnsOf p y) m) d.V := by
    have h := continuousOn_finsetSum (Finset.univ : Finset (Fin 12)) (fun i _ => hCoeff i)
    exact h
  have hOn : ContinuousOn f d.V := hWeight.mul hDiag
  have hContinuous : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ tsupport b
    · exact hOn.continuousAt (d.opened.mem_nhds (d.inV hy))
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [f, diagWeight, show b z = 0 from hz]
  have hs : tsupport f ⊆ tsupport b := by
    apply closure_minimal _ (isClosed_tsupport b)
    intro y hy
    by_contra hn
    exact hy (by simp [f, diagWeight, image_eq_zero_of_notMem_tsupport hn])
  exact hContinuous.integrable_of_hasCompactSupport
    ((show IsCompact (tsupport b) from d.support).of_isClosed_subset (isClosed_tsupport f) hs)

theorem diag_expansion (d : Window U R b) (p : Fin 12 → Plane → WavePoly)
    (hp : ∀ k m i, Gaussian.ParamPoly d.V (fun y => p k y m i)) (h : ℝ) (hh : 0 < h) :
    (∫ y, ∑ k, b y * pulse R b d.η (p k) (h ^ 2) y y k) =
      (∑ j ∈ Finset.range 5,
        Gaussian.integratedDiagonalCoeff volume (columnsOf p) (diagWeight R b) (4 - j) / h ^ j) +
      h * Gaussian.integratedDiagonalCoeff volume (columnsOf p) (diagWeight R b) 5 := by
  have hη : d.η 0 = 1 := d.one (Metric.mem_ball_self d.positive)
  have ht : 0 < h ^ 2 := pow_pos hh 2
  calc
    _ = Gaussian.integratedDiagonalBundle volume (columnsOf p) (diagWeight R b) h := by
      apply integral_congr_ae
      refine ae_of_all volume (fun y => ?_)
      change (∑ k, b y * pulse R b d.η (p k) (h ^ 2) y y k) =
        diagWeight R b y * Gaussian.diagonalBundle (columnsOf p y) h
      rw [Gaussian.diagonalBundle, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hPulse : pulse R b d.η (p k) (h ^ 2) y y =
          (b y * volumeFactor (R y)) • wave (p k y) (h ^ 2) 0 := by
        rw [pulse_at R b d.η (p k) (h ^ 2) ht, sub_self, map_zero, hη, one_smul]
      rw [hPulse, PiLp.smul_apply, smul_eq_mul, wave_at,
        Real.sqrt_sq hh.le, WithLp.ofLp_zero]
      simp only [diagWeight, columnsOf]
      ring
    _ = _ := Gaussian.integratedDiagonalBundle_expansion volume (columnsOf p) (diagWeight R b)
      (fun m _ => diag_integrable d p hp m) h hh

theorem columns_solved (p : Fin 12 → Plane → WavePoly) (y : Plane) (J : Gaussian.Jet (Fin 12))
    (h : ∀ k, Gaussian.solved 5 J.correct (unitMass k) (p k y)) :
    Gaussian.matrixSolved J.correct ((4 * Real.pi) ^ 2)⁻¹ (columnsOf p y) := by
  intro k
  exact h k

#print axioms diagWeight
#print axioms columnsOf
#print axioms diag_integrable
#print axioms diag_expansion
#print axioms columns_solved

end Knot036.Chart

end
