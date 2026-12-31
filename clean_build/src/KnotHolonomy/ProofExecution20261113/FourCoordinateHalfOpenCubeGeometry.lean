import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped Topology MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B329:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ce964cf8a4dd_B329_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B329" then
    IO.FS.withFile "B329_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev box (a b : Fin 4 → ℝ) : Set E4 :=
  {x | ∀ i : Fin 4, a i ≤ x i ∧ x i < b i}

private abbrev center (a : Fin 4 → ℝ) (h : ℝ) : E4 :=
  WithLp.toLp 2 (fun i : Fin 4 => a i + h / 2)

private theorem box_uniform_volume (a b : Fin 4 → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hSide : ∀ i : Fin 4, b i - a i = d) :
    MeasurableSet (box a b) ∧ (volume : Measure E4) (box a b) = ENNReal.ofReal (d ^ 4) := by
  let P : Set (Fin 4 → ℝ) := Set.pi Set.univ (fun i => Ico (a i) (b i))
  have hP : MeasurableSet P :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)
  let F (x : E4) := WithLp.ofLp x
  have hF : MeasurePreserving F (volume : Measure E4) (volume : Measure (Fin 4 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 4)
  have hPre : F ⁻¹' P = box a b := by
    ext x
    change (∀ i : Fin 4, i ∈ (Set.univ : Set (Fin 4)) → a i ≤ x i ∧ x i < b i) ↔
      (∀ i : Fin 4, a i ≤ x i ∧ x i < b i)
    exact ⟨fun hx i => hx i (Set.mem_univ _), fun hx i _ => hx i⟩
  refine ⟨hPre ▸ hP.preimage hF.measurable, ?_⟩
  calc
    (volume : Measure E4) (box a b) = Measure.map F volume P := by
      rw [Measure.map_apply hF.measurable hP, hPre]
    _ = (volume : Measure (Fin 4 → ℝ)) P := by rw [hF.map_eq]
    _ = (ENNReal.ofReal d) ^ 4 := by
      unfold P
      rw [volume_pi_pi]
      simp only [Real.volume_Ico, hSide, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ENNReal.ofReal (d ^ 4) := (ENNReal.ofReal_pow hd _).symm

run_cmd recordBoundary "ACTUAL_COORDINATE_HAAR_BOX_VOLUME_END"

private theorem cube_in_closedBall (a : Fin 4 → ℝ) (h : ℝ) (hh : 0 < h) :
    closure (box a (fun i => a i + h)) ⊆ Metric.closedBall (center a h) h := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hCoord (i : Fin 4) : |(x - center a h) i| ≤ h / 2 := by
    change |x i - (a i + h / 2)| ≤ h / 2
    have hi := hx i
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hSq (i : Fin 4) : ((x - center a h) i) ^ 2 ≤ (h / 2) ^ 2 :=
    sq_le_sq.mpr ((hCoord i).trans (le_abs_self _))
  have hNorm : ‖x - center a h‖ ^ 2 ≤ h ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ i : Fin 4, (h / 2) ^ 2 := Finset.sum_le_sum (fun i _ => hSq i)
      _ = h ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring
  exact Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]
    exact le_of_sq_le_sq hNorm hh.le)

private theorem closedBall_in_fivefold (a : Fin 4 → ℝ) (h : ℝ) (hh : 0 < h) :
    Metric.closedBall (center a h) (2 * h) ⊆
    box (fun i => a i - 2 * h) (fun i => a i + 3 * h) := by
  intro x hx i
  have hNorm : ‖x - center a h‖ ≤ 2 * h := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hCoord : |x i - (a i + h / 2)| ≤ ‖x - center a h‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply, center, PiLp.toLp_apply] using
      PiLp.norm_apply_le (x - center a h) i
  obtain ⟨hLower, hUpper⟩ := abs_le.mp (hCoord.trans hNorm)
  exact ⟨by linarith, by linarith⟩

run_cmd recordBoundary "EXACT_EUCLIDEAN_RADIUS_AND_FIVEFOLD_CONTAINMENT_END"

theorem original_half_open_cube_volume_and_enlargement :
    ∀ (a : Fin 4 → ℝ) (h : ℝ), 0 < h →
        let Q := {x : E4 | ∀ i : Fin 4, a i ≤ x i ∧ x i < a i + h};
        let Q₅ := {x : E4 | ∀ i : Fin 4, a i - 2 * h ≤ x i ∧ x i < a i + 3 * h};
        let c : E4 := WithLp.toLp 2 (fun i : Fin 4 => a i + h / 2);
        MeasurableSet Q ∧ MeasurableSet Q₅ ∧
        (volume : Measure E4) Q = ENNReal.ofReal (h ^ 4) ∧
        (volume : Measure E4) Q₅ = 625 * (volume : Measure E4) Q ∧
        closure Q ⊆ Metric.closedBall c h ∧ Metric.closedBall c (2 * h) ⊆ Q₅ := by
  intro a h hh Q Q₅ c
  obtain ⟨hQ, hVolQ⟩ := box_uniform_volume a (fun i => a i + h) h hh.le
    (fun i => by ring)
  obtain ⟨hQ₅, hVolQ₅⟩ := box_uniform_volume (fun i => a i - 2 * h) (fun i => a i + 3 * h)
    (5 * h) (by positivity) (fun i => by ring)
  have hNumeral : ENNReal.ofReal ((5 * h) ^ 4) = 625 * ENNReal.ofReal (h ^ 4) := by
    rw [show (5 * h) ^ 4 = (625 : ℝ) * h ^ 4 by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 625)]
    norm_num
  refine ⟨hQ, hQ₅, hVolQ, ?_, cube_in_closedBall a h hh, closedBall_in_fivefold a h hh⟩
  exact hVolQ₅.trans (hNumeral.trans (congrArg (fun v : ENNReal => 625 * v) hVolQ.symm))

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateHalfOpenCubeGeometry
