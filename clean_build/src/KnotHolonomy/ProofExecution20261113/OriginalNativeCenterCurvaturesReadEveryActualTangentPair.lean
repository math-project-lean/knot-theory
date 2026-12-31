import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes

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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCenterCurvaturesReadEveryActualTangentPair

universe u

open private pairValue pairValue_add_left pairValue_add_right pairValue_smul_left
  pairValue_smul_right fiberEnd from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

private theorem expandOne (J : Model 4 ≃L[ℝ] Model 4) (u : Model 4)
    (f : Model 4 →ₗ[ℝ] RankMatrix) :
    (∑ i : Fin 4, (J.symm u) i • f (J (rbasis i))) = f u := by
  have h : (∑ i : Fin 4, (J.symm u) i • rbasis i) = J.symm u := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, rbasis] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (J.symm u)
  simpa only [map_sum, map_smul, J.apply_symm_apply] using
    congrArg (fun y => f (J y)) h

private theorem expandBoth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (J : Model 4 ≃L[ℝ] Model 4) (o : OrthonormalBasis (Fin 2) ℂ V)
    (F : Model 4 [⋀^Fin 2]→ₗ[ℝ] ASDAdjoint.AdjointFiber V)
    (Q : Fin 4 → Fin 4 → RankMatrix)
    (h : ∀ i j, LinearMap.toMatrix o.toBasis o.toBasis
      (ASDAdjoint.AdjointFiber.toEnd V (F ![J (rbasis i), J (rbasis j)])).toLinearMap = Q i j)
    (u v : Model 4) :
    (∑ i : Fin 4, ∑ j : Fin 4, ((J.symm u) i * (J.symm v) j) • Q i j) =
      LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd V (F ![u,v])).toLinearMap := by
  let T : ASDAdjoint.AdjointFiber V →ₗ[ℝ] RankMatrix :=
    ((LinearMap.toMatrix o.toBasis o.toBasis).toLinearMap.restrictScalars ℝ).comp fiberEnd
  let L : Model 4 →ₗ[ℝ] Model 4 →ₗ[ℝ] RankMatrix :=
    LinearMap.mk₂ ℝ (fun x y => T (pairValue F x y))
      (by intros; rw [pairValue_add_left, map_add])
      (by intros; rw [pairValue_smul_left, map_smul])
      (by intros; rw [pairValue_add_right, map_add])
      (by intros; rw [pairValue_smul_right, map_smul])
  refine Eq.trans ?_ (expandOne J u (L.flip v))
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (J.symm u) i • L (J (rbasis i)) v
  rw [← expandOne J v (L (J (rbasis i))), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h i j, mul_smul]
  rfl

theorem the_native_center_curvatures_read_every_actual_tangent_pair :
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
    ∃ o : OrthonormalBasis (Fin 2) ℂ (S.bundle.Fiber p),
      ∀ u v : TangentSpace (𝓡 4) p,
        R A₀ u v = LinearMap.toMatrix o.toBasis o.toBasis
          (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FA p ![u,v])).toLinearMap ∧
        R B₀ u v = LinearMap.toMatrix o.toBasis o.toBasis
          (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FB p ![u,v])).toLinearMap := by
  intro K d ν omega S A B FA FB hFA hFB p x₀ J A₀ B₀ R
  let q := (extChartAt 𝓘(ℝ,Model 4) p).symm x₀
  have hq : q = p := original_relative_native_actual_center_chart_reads_its_own_point p
  have hread : ∃ o : OrthonormalBasis (Fin 2) ℂ (S.bundle.Fiber q),
      (∀ i j : Fin 4, LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          (FA q ![J (rbasis i), J (rbasis j)])).toLinearMap = rank_curv A₀ i j x₀) ∧
      (∀ i j : Fin 4, LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          (FB q ![J (rbasis i), J (rbasis j)])).toLinearMap = rank_curv B₀ i j x₀) := by
    obtain ⟨o,ha,hb⟩ := the_two_actual_curvatures_share_their_original_native_matrix_read
      S A B FA FB hFA hFB p x₀ (original_relative_native_actual_center_lies_in_its_own_frame S.bundle p)
    have hv (i : Fin 4) : chartFrame p x₀ i = J (rbasis i) := by
      simp only [chartFrame, rbasis, EuclideanSpace.basisFun_apply]
      rfl
    refine ⟨o,?_,?_⟩
    · intro i j
      simpa only [hv] using ha i j
    · intro i j
      simpa only [hv] using hb i j
  rw [hq] at hread
  obtain ⟨o,ha,hb⟩ := hread
  refine ⟨o,fun u v => ⟨?_,?_⟩⟩
  · exact expandBoth J o (FA p).toAlternatingMap (fun i j => rank_curv A₀ i j x₀) ha u v
  · exact expandBoth J o (FB p).toAlternatingMap (fun i j => rank_curv B₀ i j x₀) hb u v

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
    ∃ o : OrthonormalBasis (Fin 2) ℂ (S.bundle.Fiber p),
      ∀ u v : TangentSpace (𝓡 4) p,
        R A₀ u v = LinearMap.toMatrix o.toBasis o.toBasis
          (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FA p ![u,v])).toLinearMap ∧
        R B₀ u v = LinearMap.toMatrix o.toBasis o.toBasis
          (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FB p ![u,v])).toLinearMap := the_native_center_curvatures_read_every_actual_tangent_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeCenterCurvaturesReadEveryActualTangentPair
