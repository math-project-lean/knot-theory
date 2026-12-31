import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped Topology ContDiff MeasureTheory ENNReal Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureKillsTheActualKappaDensity

universe u

open private pairedWedge pairedWedge_eq_sum tracePair tracePair_symmetric tracePair_value
  smooth_kappa_agrees from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

private theorem changeFrameZero {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b : Module.Basis (Fin 4) ℝ X) (W : X [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (w : Fin 4 → X) (hw : LinearIndependent ℝ w) (hz : W w = 0) : W b = 0 := by
  have hc : Fintype.card (Fin 4) = Module.finrank ℝ X := (Module.finrank_eq_card_basis b).symm
  let c := Module.Basis.mk hw (hw.span_eq_top_of_card_eq_finrank hc).ge
  have h0 : W c = 0 := by simpa only [c, Module.Basis.coe_mk] using hz
  have he : W b = W c * c.det b := congrArg (fun T : X [⋀^Fin 4]→ₗ[ℝ] ℝ => T b)
    (W.eq_smul_basis_det c)
  rw [he,h0,zero_mul]

private theorem orderedTraceZero {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (F : X [⋀^Fin 2]→ₗ[ℝ] Y) (w : Fin 4 → X)
    (h : ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → F ![w i,w j] = 0) :
    2 * (B (F ![w 0,w 1]) (F ![w 2,w 3]) - B (F ![w 0,w 2]) (F ![w 1,w 3]) +
      B (F ![w 0,w 3]) (F ![w 1,w 2])) = 0 := by
  rw [h 2 3 (by decide) (by decide),h 0 2 (by decide) (by decide),h 0 3 (by decide) (by decide)]
  simp

theorem the_single_plane_curvature_kills_the_actual_kappa_density :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
    ∀ p : ASDGeometry.Complement S.completion,
    let vanish := ASDClosedGraph.traceWedgeCoefficient S.bundle FA p = 0 ∧
      ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric FA p = 0 ∧
      ASDConfiguration.kappaDensity S.bundle S.metricData.metric A p = 0
    (∀ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w →
      (∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0) → vanish) ∧
    (FA p = 0 → vanish ∧ ∀ i j : Fin 4,
      rank_curv (originalNativeMatrixColumn S.bundle A p) i j (originalRelativeNativeChartCenter p) = 0) := by
  intro K d ν omega S A FA hFA p vanish
  let G := S.completion
  let E := S.bundle
  let := G.ambientCharts
  let := G.ambientManifold
  let c := ASDGeometry.tangentCoordinates G p
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map c.symm.toLinearEquiv
  let W := pairedWedge tracePair tracePair_symmetric (FA p).toAlternatingMap
  have hw : ASDClosedGraph.traceWedgeCoefficient S.bundle FA p = W b := by
    rw [show W b = _ from pairedWedge_eq_sum tracePair tracePair_symmetric
      (FA p).toAlternatingMap b]
    unfold ASDClosedGraph.traceWedgeCoefficient
    simp only [tracePair_value]
    rfl
  have plane (w : Fin 4 → TangentSpace (𝓡 4) p) (hi : LinearIndependent ℝ w)
      (h : ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0) : vanish := by
    have hz : W w = 0 := orderedTraceZero tracePair (FA p).toAlternatingMap w h
    have ht := hw.trans (changeFrameZero b W w hi hz)
    have hk : ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric FA p = 0 := by
      rw [ASDClosedGraph.curvatureKappaDensity,ht,zero_div]
    exact ⟨ht,hk,(smooth_kappa_agrees S.bundle S.metricData.metric A FA hFA p).symm.trans hk⟩
  refine ⟨plane,?_⟩
  intro hflat
  refine ⟨plane b b.linearIndependent (by intro i j _ _; rw [hflat]; rfl),?_⟩
  let x := originalRelativeNativeChartCenter p
  let q := (extChartAt 𝓘(ℝ,Model 4) p).symm x
  have hq : q = p := original_relative_native_actual_center_chart_reads_its_own_point p
  have hzero : FA q = 0 := by rw [hq]; exact hflat
  obtain ⟨o,ha,_⟩ := the_two_actual_curvatures_share_their_original_native_matrix_read
    S A A FA FA hFA hFA p x (original_relative_native_actual_center_lies_in_its_own_frame S.bundle p)
  have hlin (u v : TangentSpace (𝓡 4) q) :
      LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (FA q ![u,v])).toLinearMap = 0 := by
    rw [hzero]
    exact map_zero (LinearMap.toMatrix o.toBasis o.toBasis)
  intro i j
  exact (ha i j).symm.trans (hlin _ _)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
    ∀ p : ASDGeometry.Complement S.completion,
    let vanish := ASDClosedGraph.traceWedgeCoefficient S.bundle FA p = 0 ∧
      ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric FA p = 0 ∧
      ASDConfiguration.kappaDensity S.bundle S.metricData.metric A p = 0
    (∀ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w →
      (∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0) → vanish) ∧
    (FA p = 0 → vanish ∧ ∀ i j : Fin 4,
      rank_curv (originalNativeMatrixColumn S.bundle A p) i j (originalRelativeNativeChartCenter p) = 0) := the_single_plane_curvature_kills_the_actual_kappa_density.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureKillsTheActualKappaDensity
