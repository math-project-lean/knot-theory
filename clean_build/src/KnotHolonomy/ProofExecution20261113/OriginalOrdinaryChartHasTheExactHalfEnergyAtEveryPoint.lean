import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
open OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartHasTheExactHalfEnergyAtEveryPoint

universe u

open private frameEnd frameEnd_value frameEnd_norm from
  KnotHolonomy.ProofExecution20261113.OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm
open private bilinear_slots from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private pair_eta from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

private theorem frame_norm
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    let T := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    q ∈ T.baseSet → ∀ v : ASDAdjoint.Fiber E q, ‖T.continuousLinearMapAt ℝ q v‖ = ‖v‖ := by
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  intro T hq v
  let U := J.unitaryFrame a q hq
  have hmap : T.continuousLinearMapAt ℝ q v = T.continuousLinearEquivAt ℝ q hq v :=
    (congrFun (Trivialization.coe_continuousLinearEquivAt_eq T hq) v).symm
  have hval : (T.continuousLinearEquivAt ℝ q hq v).val = frameEnd U v.val := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
    rw [frameEnd_value, ContinuousLinearEquiv.apply_symm_apply]
    exact J.frame_conjugation a q hq v
  rw [hmap]
  change ‖(T.continuousLinearEquivAt ℝ q hq v).val‖ = ‖v.val‖
  rw [hval, frameEnd_norm]

private theorem columns (g P : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ i j, (∑ a, ∑ b, g a b * P a i * P b j) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) : Pᵀ * (g * P) = 1 := by
  ext i j
  rw [← h i j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem rows_in_frame {X Y : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) Y)
    (L : Y →L[ℝ] ASDAdjoint.AdjointModel) (hL : ∀ v, ‖L v‖ = ‖v‖)
    (w v : Fin 4 → X) (g P : Matrix (Fin 4) (Fin 4) ℝ)
    (hw : ∀ i, w i = ∑ j, P j i • v j) (hcols : Pᵀ * (g * P) = 1) :
    (∑ a : Fin 2 → Fin 4, ‖F (w ∘ a)‖ ^ 2) =
      2 * OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare g⁻¹
        (fun i j => L (F ![v i,v j])) := by
  let e : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    ⟨fun a => (a 0,a 1), fun ij => ![ij.1,ij.2], pair_eta, fun _ => rfl⟩
  have hslots (i j : Fin 4) :
      L (F ![w i,w j]) = ∑ a : Fin 4, ∑ b : Fin 4,
        (P a i * P b j) • L (F ![v a,v b]) := by
    rw [hw i, hw j, bilinear_slots F v (fun a => P a i) (fun b => P b j)]
    simp only [map_sum, map_smul]
  calc
    _ = ∑ a : Fin 2 → Fin 4, ‖F ![w (a 0),w (a 1)]‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      change ‖F (w ∘ a)‖ ^ 2 = ‖F ![(w ∘ a) 0,(w ∘ a) 1]‖ ^ 2
      rw [pair_eta]
    _ = ∑ ij : Fin 4 × Fin 4, ‖F ![w ij.1,w ij.2]‖ ^ 2 :=
      e.sum_comp (fun ij => ‖F ![w ij.1,w ij.2]‖ ^ 2)
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ‖L (F ![w i,w j])‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, hL]
    _ = _ := by
      simp only [hslots]
      exact ordered_four_rows_eq_twice_metricTwoSquare g P (fun i j => L (F ![v i,v j])) hcols

theorem the_actual_ordinary_chart_has_its_exact_ordered_half_energy_on_every_native_two_form :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    S.GeometryConditions →
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let g := ASDGeometry.chartMetricGram G S.metricData.metric a
      let row := fun (H : ASDClosedGraph.TwoForm E) (z : Model 4) (i j : Fin 4) =>
        T.continuousLinearMapAt ℝ (χ.symm z) (H (χ.symm z) ![chartFrame a z i, chartFrame a z j])
      ∀ z ∈ U, ∀ F : ASDClosedGraph.TwoForm E,
        ‖readOriginalFullCurvature S F (χ.symm z)‖ ^ 2 =
          2 * OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g z)⁻¹ (row F z) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro _ a χ T U g row z hz F
  let p := χ.symm z
  let m := S.metricData.metric
  let B := CFCMetricReadout.originalMetricONB m p
  let w : Fin 4 → TangentSpace (𝓡 4) p := fun i => (B i).val
  let b := ChartMetricCoefficients.actualChartBasis a z hz.1
  let P : Matrix (Fin 4) (Fin 4) ℝ := fun j i => b.repr (w i) j
  have hw (i : Fin 4) : w i = ∑ j, P j i • chartFrame a z j := by
    simpa only [P, b, ChartMetricCoefficients.actualChartBasis_apply] using (b.sum_repr (w i)).symm
  have hcols : Pᵀ * (g z * P) = 1 := by
    apply columns
    intro i j
    change (∑ k, ∑ l, CovariantSobolev.chartMetric m a z k l * P k i * P l j) = _
    rw [ChartMetricCoefficients.chartMetric_bilinear m a z (fun k => P k i) (fun l => P l j)]
    rw [← hw i, ← hw j]
    change inner ℝ (B i) (B j) = _
    rw [Matrix.one_apply]
    exact (orthonormal_iff_ite.mp B.orthonormal) i j
  have hread : ‖readOriginalFullCurvature S F p‖ ^ 2 =
      ∑ k : Fin 2 → Fin 4, ‖F p (w ∘ k)‖ ^ 2 := by
    have hvalue : readOriginalFullCurvature S F p = CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel m p
        ASDDomains.coefficientBasis (F p).toContinuousMultilinearMap :=
      unweighted_tensor_readout ASDDomains.coefficientBasis m
        (fun q => (F q).toContinuousMultilinearMap) p
    rw [hvalue]
    exact CFCMetricReadout.originalTensorReadout_norm_sq ASDAdjoint.AdjointModel m p
      ASDDomains.coefficientBasis B (F p).toContinuousMultilinearMap
  exact hread.trans (rows_in_frame (F p).toContinuousMultilinearMap
    (T.continuousLinearMapAt ℝ p) (frame_norm E J a p hz.2)
    w (chartFrame a z) (g z) P hw hcols)

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartHasTheExactHalfEnergyAtEveryPoint
