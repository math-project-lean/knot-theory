import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierRepresentation
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateMollifierWeakDerivative
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateWeakDerivativeCutoff
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open scoped _root_.Topology ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.S4FourCoordinateSmoothGraphApproximation

open Set
open Function
open Filter
open MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff
open scoped Topology
open scoped MeasureTheory
open scoped ENNReal
open scoped Pointwise

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B269:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9195ea529349_B269_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B269" then
    IO.FS.withFile "B269_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem compact_add_closedBall_subset
    {K O : Set E4} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε < δ → K + Metric.closedBall (0 : E4) ε ⊆ O := by
  obtain ⟨δ, hδ, hThickening⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨δ, hδ, ?_⟩
  intro ε hεδ x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
  apply hThickening
  refine Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩
  have hzNorm : ‖z‖ ≤ ε := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  calc
    dist (y + z) y = ‖z‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    _ ≤ ε := hzNorm
    _ < δ := hεδ

run_cmd recordBoundary "SUPPORT_NEIGHBORHOOD_END"

theorem four_coordinate_compact_localized_weak_graph_has_smooth_approximation :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let μ : Measure E4 := volume;
    let H := Lp C 2 μ;
    ∀ (O : Set E4) (f : E4 → C) (w : Fin 4 → E4 → C),
      IsOpen O →
      (∀ (i : Fin 4) (K : Set E4), IsCompact K → K ⊆ O →
        MemLp f 2 (μ.restrict K) ∧ MemLp (w i) 2 (μ.restrict K)) →
      (∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        Integrable (fun x : E4 => inner ℂ (w i x) (φ x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (f x) (fderiv ℝ φ x (basis i))) μ ∧
        (∫ x : E4, inner ℂ (w i x) (φ x) ∂μ) =
          -(∫ x : E4, inner ℂ (f x) (fderiv ℝ φ x (basis i)) ∂μ)) →
      ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
        let u := fun x : E4 => χ x • f x;
        let v := fun (i : Fin 4) (x : E4) => χ x • w i x + fderiv ℝ χ x (basis i) • f x;
        ∃ (hu : MemLp u 2 μ) (hv : ∀ i : Fin 4, MemLp (v i) 2 μ)
          (a : ℝ → E4 → C) (A : ℝ → H) (B : Fin 4 → ℝ → H) (δ : ℝ),
          0 < δ ∧
          (∀ ε : ℝ, 0 < ε →
            ContDiff ℝ ∞ (a ε) ∧ HasCompactSupport (a ε) ∧
            tsupport (a ε) ⊆ tsupport χ + Metric.closedBall (0 : E4) ε ∧
            (fun x : E4 => A ε x) =ᵐ[μ] a ε ∧
            (∀ i : Fin 4, (fun x : E4 => B i ε x) =ᵐ[μ] fun x : E4 => fderiv ℝ (a ε) x (basis i))) ∧
          (∀ ε : ℝ, 0 < ε → ε < δ → tsupport (a ε) ⊆ O) ∧
          Tendsto A (𝓝 (0 : ℝ)) (𝓝 (hu.toLp u)) ∧
          (∀ i : Fin 4, Tendsto (B i) (𝓝 (0 : ℝ)) (𝓝 ((hv i).toLp (v i)))) := by
  intro C μ H O f w hO hLocal hTest χ hχ hχCompact hχO u v
  let K := tsupport χ
  have hK : IsCompact K := hχCompact
  have hCut (i : Fin 4) :=
    S4FourCoordinateWeakDerivativeCutoff.four_coordinate_local_weak_derivative_cutoff
      O f (w i) i (hLocal i) (hTest i) χ hχ hχCompact hχO
  have hu : MemLp u 2 μ := (hCut 0).1
  have hv (i : Fin 4) : MemLp (v i) 2 μ := (hCut i).2.1
  have huSupport : Function.support u ⊆ K :=
    subset_closure.trans (hCut 0).2.2.1
  have hvSupport (i : Fin 4) : Function.support (v i) ⊆ K :=
    subset_closure.trans (hCut i).2.2.2.1
  obtain ⟨k, T, hk, hkBall, hkCompact, _, _, hTranslation, hContinuous, _, _, hLimit⟩ :=
    S4FourCoordinateL2Mollifier.exists_actual_four_coordinate_l2_mollification
  obtain ⟨δ, hδ, hSupport⟩ := compact_add_closedBall_subset hK hO hχO
  let mollify (q : E4 → C) (ε : ℝ) (x : E4) := ∫ z : E4, k z • q (x - ε • z) ∂μ
  let average (q : H) (ε : ℝ) := ∫ z : E4, k z • T (ε • z) q ∂μ
  let a := mollify u
  let A := average (hu.toLp u)
  let B (i : Fin 4) := average ((hv i).toLp (v i))
  have hRep (q : E4 → C) (hq : MemLp q 2 μ) (hqSupport : Function.support q ⊆ K)
      (ε : ℝ) (hε : 0 < ε) :
      ContDiff ℝ ∞ (mollify q ε) ∧ HasCompactSupport (mollify q ε) ∧
      tsupport (mollify q ε) ⊆ K + Metric.closedBall (0 : E4) ε ∧
      (fun x : E4 => average (hq.toLp q) ε x) =ᵐ[μ] mollify q ε := by
    have hkSubset : tsupport k ⊆ Metric.closedBall (0 : E4) 1 := hkBall.subset
    obtain ⟨hSmooth, hCompact, hExpand, hm, hmEq⟩ :=
      S4FourCoordinateL2MollifierRepresentation.four_coordinate_mollification_has_smooth_compact_representative
        k T hk hkSubset hTranslation hContinuous K q hq ε hK hqSupport hε
    refine ⟨hSmooth, hCompact, hExpand, ?_⟩
    change hm.toLp (mollify q ε) = average (hq.toLp q) ε at hmEq
    rw [← hmEq]
    exact hm.coeFn_toLp
  refine ⟨hu, hv, a, A, B, δ, hδ, ?_, ?_, hLimit (hu.toLp u),
    fun i => hLimit ((hv i).toLp (v i))⟩
  · intro ε hε
    obtain ⟨hSmooth, hCompact, hExpand, hValues⟩ := hRep u hu huSupport ε hε
    refine ⟨hSmooth, hCompact, hExpand, hValues, ?_⟩
    intro i
    have hDerivative :=
      S4FourCoordinateMollifierWeakDerivative.four_coordinate_mollification_commutes_with_weak_derivative
        k hk hkCompact u (v i) i hu (hv i) (hCut i).2.2.2.2 ε hε
    filter_upwards [(hRep (v i) (hv i) (hvSupport i) ε hε).2.2.2] with x hx
    exact hx.trans (hDerivative x).symm
  · intro ε hε hεδ
    exact ((hRep u hu huSupport ε hε).2.2.1).trans (hSupport ε hεδ)

run_cmd recordBoundary "FOUR_COORDINATE_GRAPH_APPROXIMATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FourCoordinateSmoothGraphApproximation
