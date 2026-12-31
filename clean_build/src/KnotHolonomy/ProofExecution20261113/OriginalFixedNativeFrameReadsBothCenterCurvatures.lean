import KnotHolonomy.ProofExecution20261113.OriginalNativeCenterCurvaturesReadEveryActualTangentPair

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
open private actualFrame from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedNativeFrameReadsBothCenterCurvatures

universe u

open private expandBoth from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCenterCurvaturesReadEveryActualTangentPair
open private actual_curvature_reads_same_reference_chart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private originalInverseChart originalNativeFrameOpen_open originalInverseChart_smooth_on_actual_frame
  originalInverseChart_derivative actual_intrinsic_curvature_two_vectors_from_one_native_frame from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression

private theorem readInFixedFrame {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (A : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F)
    (p : ASDGeometry.Complement G) :
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv E p
    let o := (EuclideanSpace.basisFun (Fin 2) ℂ).map (actualFrame E p p).symm
    ∀ i j : Fin 4, LinearMap.toMatrix o.toBasis o.toBasis
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p)
        (F p ![J (rbasis i), J (rbasis j)])).toLinearMap =
        rank_curv (originalNativeMatrixColumn E A p) i j x₀ := by
  intro x₀ J o
  let φ := originalInverseChart p
  let O := originalNativeFrameOpen E p
  let q := φ x₀
  have hq : q = p := original_relative_native_actual_center_chart_reads_its_own_point p
  have hread : let oq := (EuclideanSpace.basisFun (Fin 2) ℂ).map (actualFrame E p q).symm
               ∀ i j : Fin 4, LinearMap.toMatrix oq.toBasis oq.toBasis
                 (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
                   (F q ![J (rbasis i), J (rbasis j)])).toLinearMap =
                   rank_curv (originalNativeMatrixColumn E A p) i j x₀ := by
    have hChart := actual_curvature_reads_same_reference_chart E A F hF p φ O
      (originalNativeFrameOpen_open E p) (originalInverseChart_smooth_on_actual_frame E p)
      (fun _ hx => hx.2) (fun x hx => originalInverseChart_derivative p x hx.1)
    have hv (i : Fin 4) : chartFrame p x₀ i = J (rbasis i) := by
      simp only [chartFrame, rbasis, EuclideanSpace.basisFun_apply]
      rfl
    intro oq i j
    simpa only [hv] using actual_intrinsic_curvature_two_vectors_from_one_native_frame E A F p
      hChart x₀ (original_relative_native_actual_center_lies_in_its_own_frame E p) i j
  rw [hq] at hread
  exact hread

theorem the_fixed_native_frame_reads_both_center_curvatures :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
    ∀ p : ASDGeometry.Complement S.completion,
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv S.bundle p
    let A₀ := originalNativeMatrixColumn S.bundle A p
    let B₀ := originalNativeMatrixColumn S.bundle B p
    let R := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x₀
    let o := (EuclideanSpace.basisFun (Fin 2) ℂ).map (actualFrame S.bundle p p).symm
    ∀ u v : TangentSpace (𝓡 4) p,
      R A₀ u v = LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FA p ![u,v])).toLinearMap ∧
      R B₀ u v = LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FB p ![u,v])).toLinearMap := by
  intro K d ν omega S A B FA FB hFA hFB p x₀ J A₀ B₀ R o u v
  constructor
  · exact expandBoth J o (FA p).toAlternatingMap (fun i j => rank_curv A₀ i j x₀)
      (readInFixedFrame S.bundle A FA hFA p) u v
  · exact expandBoth J o (FB p).toAlternatingMap (fun i j => rank_curv B₀ i j x₀)
      (readInFixedFrame S.bundle B FB hFB p) u v

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
    ∀ p : ASDGeometry.Complement S.completion,
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv S.bundle p
    let A₀ := originalNativeMatrixColumn S.bundle A p
    let B₀ := originalNativeMatrixColumn S.bundle B p
    let R := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x₀
    let o := (EuclideanSpace.basisFun (Fin 2) ℂ).map (actualFrame S.bundle p p).symm
    ∀ u v : TangentSpace (𝓡 4) p,
      R A₀ u v = LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FA p ![u,v])).toLinearMap ∧
      R B₀ u v = LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FB p ![u,v])).toLinearMap := the_fixed_native_frame_reads_both_center_curvatures.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFixedNativeFrameReadsBothCenterCurvatures
