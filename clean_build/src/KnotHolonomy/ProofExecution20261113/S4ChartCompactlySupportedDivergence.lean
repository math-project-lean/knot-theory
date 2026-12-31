import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

open Manifold Module MeasureTheory Set
open KnotHolonomy.ProofExecution20261113
open scoped BigOperators InnerProductSpace ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence

private abbrev E4 := S4StereographicMetric.E4
private abbrev Coordinates := Fin 4 → ℝ

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B215:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6be2cdd2d7e2_B215_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B215" then
    IO.FS.withFile "B215_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def coordinateEquiv : E4 ≃L[ℝ] Coordinates :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

private def coordinateField (W : E4 → E4) : Coordinates → Coordinates :=
  coordinateEquiv ∘ W ∘ coordinateEquiv.symm

private def coordinateDivergence (F : Coordinates → Coordinates) (x : Coordinates) : ℝ :=
  ∑ i : Fin 4, fderiv ℝ F x (Pi.single i (1 : ℝ)) i

private def chartDivergence (W : E4 → E4) (x : E4) : ℝ :=
  ∑ i : Fin 4, inner ℝ (fderiv ℝ W x (S4StereographicMetric.basis i))
    (S4StereographicMetric.basis i)

private theorem coordinateField_contDiff (W : E4 → E4) (hW : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (coordinateField W) :=
  coordinateEquiv.contDiff.comp (hW.comp coordinateEquiv.symm.contDiff)

private theorem coordinateField_compactSupport (W : E4 → E4) (hW : HasCompactSupport W) :
    HasCompactSupport (coordinateField W) :=
  (hW.comp_homeomorph coordinateEquiv.symm.toHomeomorph).comp_left
    (g := ⇑coordinateEquiv) (map_zero coordinateEquiv)

private theorem coordinateField_fderiv (W : E4 → E4) (hW : ContDiff ℝ 1 W) (y : Coordinates) :
    fderiv ℝ (coordinateField W) y =
      coordinateEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ W (coordinateEquiv.symm y)).comp coordinateEquiv.symm.toContinuousLinearMap) := by
  have hW' := (hW.differentiable one_ne_zero (coordinateEquiv.symm y)).hasFDerivAt
  have hIn : HasFDerivAt coordinateEquiv.symm coordinateEquiv.symm.toContinuousLinearMap y :=
    coordinateEquiv.symm.toContinuousLinearMap.hasFDerivAt
  have hOut : HasFDerivAt coordinateEquiv coordinateEquiv.toContinuousLinearMap
      (W (coordinateEquiv.symm y)) := coordinateEquiv.toContinuousLinearMap.hasFDerivAt
  exact (hOut.comp y (hW'.comp y hIn)).fderiv

private theorem coordinateDivergence_eq (W : E4 → E4) (hW : ContDiff ℝ 1 W) (y : Coordinates) :
    coordinateDivergence (coordinateField W) y = chartDivergence W (coordinateEquiv.symm y) := by
  unfold coordinateDivergence chartDivergence
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinateField_fderiv W hW y]
  have hb : coordinateEquiv.symm (Pi.single i (1 : ℝ)) = S4StereographicMetric.basis i := rfl
  change coordinateEquiv (fderiv ℝ W (coordinateEquiv.symm y)
    (coordinateEquiv.symm (Pi.single i (1 : ℝ)))) i = _
  rw [hb]
  simp only [S4StereographicMetric.basis, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul]
  rfl

run_cmd recordBoundary "COORDINATE_TRANSFER_END"

private theorem abs_coord_lt_of_mem_ball {x : Coordinates} {R : ℝ}
    (hx : x ∈ Metric.ball (0 : Coordinates) R) (i : Fin 4) : |x i| < R := by
  calc
    |x i| = dist (x i) ((0 : Coordinates) i) := by simp
    _ ≤ dist x 0 := dist_le_pi_dist x 0 i
    _ < R := hx

private theorem coordinateDivergence_continuous (F : Coordinates → Coordinates)
    (hF : ContDiff ℝ 1 F) : Continuous (coordinateDivergence F) := by
  unfold coordinateDivergence
  refine continuous_finsetSum _ fun i _ => ?_
  let e : Coordinates := Pi.single i (1 : ℝ)
  have hEval : Continuous (fun x : Coordinates => fderiv ℝ F x e) :=
    (ContinuousLinearMap.apply ℝ Coordinates e).continuous.comp (hF.continuous_fderiv one_ne_zero)
  exact (continuous_apply i).comp hEval

private theorem coordinate_integral_divergence (F : Coordinates → Coordinates)
    (hF : ContDiff ℝ 1 F) (hCompact : HasCompactSupport F) :
    (∫ x, coordinateDivergence F x ∂(volume : Measure Coordinates)) = 0 := by
  have hc : IsCompact (tsupport F) := hCompact
  obtain ⟨R, hRpos, hR⟩ := hc.isBounded.subset_ball_lt 0 (0 : Coordinates)
  let a : Coordinates := fun _ => -R
  let b : Coordinates := fun _ => R
  have hab : a ≤ b := fun _ => neg_le_self hRpos.le
  have hs : tsupport F ⊆ Icc a b := by
    intro x hx
    exact ⟨fun i => (abs_lt.mp (abs_coord_lt_of_mem_ball (hR hx) i)).1.le,
      fun i => (abs_lt.mp (abs_coord_lt_of_mem_ball (hR hx) i)).2.le⟩
  have hFace (i : Fin 4) (x : Fin 3 → ℝ) (t : ℝ) (ht : |t| = R) :
      F (Fin.insertNth i t x) i = 0 := by
    have hout : Fin.insertNth i t x ∉ tsupport F := by
      intro hx
      have hi := abs_coord_lt_of_mem_ball (hR hx) i
      rw [Fin.insertNth_apply_same, ht] at hi
      exact (lt_irrefl R) hi
    rw [image_eq_zero_of_notMem_tsupport hout]
    rfl
  have hTop (i : Fin 4) (x : Fin 3 → ℝ) : F (Fin.insertNth i (b i) x) i = 0 :=
    hFace i x (b i) (abs_of_pos hRpos)
  have hBottom (i : Fin 4) (x : Fin 3 → ℝ) : F (Fin.insertNth i (a i) x) i = 0 :=
    hFace i x (a i) (by dsimp [a]; rw [abs_neg, abs_of_pos hRpos])
  have hOut (x : Coordinates) (hx : x ∉ Icc a b) : coordinateDivergence F x = 0 := by
    have hn : x ∉ tsupport F := fun hx' => hx (hs hx')
    simp [coordinateDivergence, fderiv_of_notMem_tsupport ℝ hn]
  have hInt : IntegrableOn (coordinateDivergence F) (Icc a b) :=
    (coordinateDivergence_continuous F hF).continuousOn.integrableOn_compact isCompact_Icc
  have hBox := integral_divergence_of_hasFDerivAt_off_countable (n := 3) a b hab
    F (fderiv ℝ F) ∅ Set.countable_empty hF.continuous.continuousOn
    (fun x _ => (hF.differentiable one_ne_zero x).hasFDerivAt) hInt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hOut]
  change (∫ x in Icc a b, ∑ i : Fin 4, fderiv ℝ F x (Pi.single i (1 : ℝ)) i) = 0
  rw [hBox]
  simp only [hTop, hBottom, integral_zero, sub_self, Finset.sum_const_zero]

run_cmd recordBoundary "BOX_BOUNDARY_END"

theorem chart_integral_divergence_eq_zero_of_compactSupport :
  ∀ (W : S4StereographicMetric.E4 → S4StereographicMetric.E4),
    ContDiff ℝ 1 W → HasCompactSupport W →
    (∫ x : S4StereographicMetric.E4,
        ∑ i : Fin 4, inner ℝ (fderiv ℝ W x (S4StereographicMetric.basis i))
          (S4StereographicMetric.basis i) ∂(volume : Measure S4StereographicMetric.E4)) = 0 := by
  intro W hW hCompact
  let F := coordinateField W
  let g := coordinateDivergence F
  have hM : MeasurePreserving coordinateEquiv
      (volume : Measure E4) (volume : Measure Coordinates) :=
    PiLp.volume_preserving_ofLp (Fin 4)
  have hEmb : MeasurableEmbedding coordinateEquiv := coordinateEquiv.toHomeomorph.measurableEmbedding
  change (∫ x : E4, chartDivergence W x ∂(volume : Measure E4)) = 0
  calc
    _ = ∫ x : E4, g (coordinateEquiv x) ∂(volume : Measure E4) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change chartDivergence W x = coordinateDivergence (coordinateField W) (coordinateEquiv x)
      rw [coordinateDivergence_eq W hW, coordinateEquiv.symm_apply_apply]
    _ = ∫ y : Coordinates, g y ∂(volume : Measure Coordinates) := hM.integral_comp hEmb g
    _ = 0 := coordinate_integral_divergence F
      (coordinateField_contDiff W hW) (coordinateField_compactSupport W hCompact)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
