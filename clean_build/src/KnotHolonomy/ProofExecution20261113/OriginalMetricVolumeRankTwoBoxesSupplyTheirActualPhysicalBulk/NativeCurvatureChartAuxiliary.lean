import KnotHolonomy.ProofExecution20261113.OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
import KnotHolonomy.ProofExecution20261113.PhysicalChartL2Comparison
import KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

import KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary

noncomputable section
open Set MeasureTheory Manifold Module
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 750000

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeCurvatureChartAuxiliary
universe u
local notation "RankE4" => Model 4
local notation "I4" => 𝓘(ℝ, RankE4)

open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open ASDSectors Function
open private smooth_kappa_agrees trace_comp_matrix from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

private theorem rank_curv_swap (A : RankForm) (i j : Fin 4) (x : RankE4) :
    rank_curv A j i x = -rank_curv A i j x := by
  unfold rank_curv
  abel

private theorem rank_matrix_six_pairs (A : RankForm) (z : RankE4) :
    (∑ l : Fin 6, Matrix.trace
      (rank_curv A (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) z *
        rank_curv A (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l)) z)) = rank_wedge A z := by
  simp only [Fin.sum_univ_six, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
    ASDGeometry.complementaryPair, Matrix.cons_val_zero]
  let P := rank_curv A 0 1 z
  let Q := rank_curv A 0 2 z
  let R := rank_curv A 0 3 z
  let U := rank_curv A 2 3 z
  let V := rank_curv A 1 3 z
  let W := rank_curv A 1 2 z
  change Matrix.trace (P * U) + Matrix.trace (Q * rank_curv A 3 1 z) +
      Matrix.trace (R * W) + Matrix.trace (U * P) +
      Matrix.trace (rank_curv A 3 1 z * Q) + Matrix.trace (W * R) =
        (2 : ℂ) * Matrix.trace (P * U - Q * V + R * W)
  rw [Matrix.trace_mul_comm U P, Matrix.trace_mul_comm W R,
    Matrix.trace_mul_comm (rank_curv A 3 1 z) Q,
    rank_curv_swap A 1 3 z]
  simp only [show rank_curv A 1 3 z = V from rfl, mul_neg, Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_add]
  ring

theorem actual_rank_native_connection_chart_read {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (g : ASDGeometry.Metric G)
    (Ω : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E Ω.val.val F) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (E.Fiber q) :=
      FramedSU2Bundle.normedFiber E
    letI : (q : ASDGeometry.Complement G) → InnerProductSpace ℂ (E.Fiber q) :=
      FramedSU2Bundle.hermitianFiber E
    letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (E.Fiber q) :=
      FramedSU2Bundle.realNormedFiber E
    letI : (q : ASDGeometry.Complement G) → IsScalarTower ℝ ℂ (E.Fiber q) :=
      FramedSU2Bundle.scalarTower E
    letI : (q : ASDGeometry.Complement G) → FiniteDimensional ℂ (E.Fiber q) :=
      ASDAdjoint.fiberFiniteDimensional E
    letI : (q : ASDGeometry.Complement G) → CompleteSpace (E.Fiber q) :=
      ASDAdjoint.fiberCompleteSpace E
    letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    ∀ (a : ASDGeometry.Complement G) (A : RankForm) (z : RankE4),
      z ∈ (extChartAt I4 a).target →
      let x := (extChartAt I4 a).symm z
      let v := chartFrame a z
      0 < ASDGeometry.orientationForm G x v →
      ∀ (o : OrthonormalBasis (Fin 2) ℂ (E.Fiber x)),
      (∀ i j : Fin 4,
        LinearMap.toMatrix o.toBasis o.toBasis
          (ASDAdjoint.AdjointFiber.toEnd _ (F x ![v i, v j])).toLinearMap =
            rank_curv A i j z) →
      ASDConfiguration.kappaDensity E g Ω x * AdjointCoordinateDensity.density G g a z =
        rank_read A z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (E.Fiber q) :=
    FramedSU2Bundle.normedFiber E
  letI : (q : ASDGeometry.Complement G) → InnerProductSpace ℂ (E.Fiber q) :=
    FramedSU2Bundle.hermitianFiber E
  letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (E.Fiber q) :=
    FramedSU2Bundle.realNormedFiber E
  letI : (q : ASDGeometry.Complement G) → IsScalarTower ℝ ℂ (E.Fiber q) :=
    FramedSU2Bundle.scalarTower E
  letI : (q : ASDGeometry.Complement G) → FiniteDimensional ℂ (E.Fiber q) :=
    ASDAdjoint.fiberFiniteDimensional E
  letI : (q : ASDGeometry.Complement G) → CompleteSpace (E.Fiber q) :=
    ASDAdjoint.fiberCompleteSpace E
  letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  intro a A z hz x v hOrient o hLocal
  rw [← smooth_kappa_agrees E g Ω F hF x, actual_rank_chart_kappa_read E g F a z hz hOrient]
  delta rank_read
  apply congrArg (fun z : ℂ => z.re / (8 * Real.pi ^ 2))
  rw [← rank_matrix_six_pairs A z]
  apply Finset.sum_congr rfl
  intro l _
  let U := ASDAdjoint.AdjointFiber.toEnd (E.Fiber x)
    (F x ![v (ASDGeometry.pairFirst l), v (ASDGeometry.pairSecond l)])
  let V := ASDAdjoint.AdjointFiber.toEnd (E.Fiber x)
    (F x ![v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
      v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))])
  change LinearMap.trace ℂ (E.Fiber x) (U.toLinearMap.comp V.toLinearMap) = _
  refine (trace_comp_matrix o.toBasis U V).trans ?_
  change Matrix.trace (LinearMap.toMatrix o.toBasis o.toBasis U.toLinearMap *
    LinearMap.toMatrix o.toBasis o.toBasis V.toLinearMap) = _
  dsimp only [U,V]
  simp only [hLocal]

set_option linter.unusedVariables false in
def ExpectedActualOriginalNativeCurvatureChartRead : Prop :=
  ∀ {knot : Representative}
    {disk : ImmersedDisk knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (g : ASDGeometry.Metric G)
    (Ω : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E Ω.val.val F),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (E.Fiber q) :=
      FramedSU2Bundle.normedFiber E
    letI : (q : ASDGeometry.Complement G) → InnerProductSpace ℂ (E.Fiber q) :=
      FramedSU2Bundle.hermitianFiber E
    letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (E.Fiber q) :=
      FramedSU2Bundle.realNormedFiber E
    letI : (q : ASDGeometry.Complement G) → IsScalarTower ℝ ℂ (E.Fiber q) :=
      FramedSU2Bundle.scalarTower E
    letI : (q : ASDGeometry.Complement G) → FiniteDimensional ℂ (E.Fiber q) :=
      ASDAdjoint.fiberFiniteDimensional E
    letI : (q : ASDGeometry.Complement G) → CompleteSpace (E.Fiber q) :=
      ASDAdjoint.fiberCompleteSpace E
    letI : (q : ASDGeometry.Complement G) → NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : (q : ASDGeometry.Complement G) → NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    ∀ (a : ASDGeometry.Complement G) (A : RankForm) (z : RankE4),
      z ∈ (extChartAt I4 a).target →
      let x := (extChartAt I4 a).symm z
      let v := chartFrame a z
      0 < ASDGeometry.orientationForm G x v →
      ∀ (o : OrthonormalBasis (Fin 2) ℂ (E.Fiber x)),
      (∀ i j : Fin 4,
        LinearMap.toMatrix o.toBasis o.toBasis
          (ASDAdjoint.AdjointFiber.toEnd _ (F x ![v i, v j])).toLinearMap =
            rank_curv A i j z) →
      ASDConfiguration.kappaDensity E g Ω x * AdjointCoordinateDensity.density G g a z =
        rank_read A z

end KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeCurvatureChartAuxiliary
