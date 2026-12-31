import KnotHolonomy.ProofExecution20261113.OriginalFixedNativeFrameReadsBothCenterCurvatures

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
open KnotHolonomy.ProofExecution20261113.OriginalFixedNativeFrameReadsBothCenterCurvatures

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedNativeFrameReadsConnectionDifferenceAndBothCurvatures

universe u

open private actualFrame gamma gamma_basis frameColumn frameColumn_smoothOn frameSet_open frameSet_self from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameCoefficient from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private nativeMatrixOnEnd originalInverseChart nativeFrameConjugate_matrix_reads_same_basis from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression

private theorem sameTrace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (o : OrthonormalBasis (Fin 2) ℂ V) (T : V →L[ℂ] V) (h : T ^ 2 = -1) :
    let H := LinearMap.toMatrix o.toBasis o.toBasis T.toLinearMap
    (Matrix.trace (H * H)).re = -2 := by
  have he : T.toLinearMap * T.toLinearMap = -(1 : Module.End ℂ V) := by
    rw [pow_two] at h
    exact congrArg (fun U : V →L[ℂ] V => U.toLinearMap) h
  dsimp only
  rw [← LinearMap.toMatrix_mul, he, map_neg, LinearMap.toMatrix_one]
  norm_num [Matrix.trace, Fin.sum_univ_two]

private theorem sameScale {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (o : OrthonormalBasis (Fin 2) ℂ V) (r : ℝ) (T : V →L[ℂ] V) :
    LinearMap.toMatrix o.toBasis o.toBasis (r • T).toLinearMap =
      r • LinearMap.toMatrix o.toBasis o.toBasis T.toLinearMap := by
  have he : (r • T).toLinearMap = (algebraMap ℝ ℂ r) • T.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact (IsScalarTower.algebraMap_smul ℂ r (T x)).symm
  rw [he, map_smul, IsScalarTower.algebraMap_smul]

private theorem readSlots {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (o : OrthonormalBasis (Fin 2) ℂ V)
    (F G : X [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointFiber V)
    (A B : X → X → RankMatrix) (w : Fin 4 → X) (c : Fin 4 → Fin 4 → ℝ)
    (T : V →L[ℂ] V) (P : X → RankMatrix) (a : Fin 4 → ℝ)
    (h : ∀ x y, A x y = LinearMap.toMatrix o.toBasis o.toBasis
         (ASDAdjoint.AdjointFiber.toEnd V (F ![x,y])).toLinearMap ∧
       B x y = LinearMap.toMatrix o.toBasis o.toBasis
         (ASDAdjoint.AdjointFiber.toEnd V (G ![x,y])).toLinearMap)
    (hg : G = 0) (ht : T ^ 2 = -1)
    (hf : ∀ i j, i < j → ASDAdjoint.AdjointFiber.toEnd V (F ![w i,w j]) = c i j • T)
    (hp : ∀ i, P (w i) = LinearMap.toMatrix o.toBasis o.toBasis (a i • T).toLinearMap) :
    ∃ H : RankMatrix,
    (Matrix.trace (H * H)).re = -2 ∧
    (∀ i, P (w i) = a i • H) ∧
    (∀ i j, i < j → A (w i) (w j) = c i j • H) ∧
    (∀ i j, i < j → B (w i) (w j) = 0) := by
  refine ⟨LinearMap.toMatrix o.toBasis o.toBasis T.toLinearMap, sameTrace o T ht, ?_, ?_, ?_⟩
  · exact fun i => (hp i).trans (sameScale o (a i) T)
  · intro i j hij
    exact (h (w i) (w j)).1.trans ((congrArg
      (fun U : V →L[ℂ] V => LinearMap.toMatrix o.toBasis o.toBasis U.toLinearMap)
      (hf i j hij)).trans (sameScale o (c i j) T))
  · intro i j _
    have hz : (ASDAdjoint.AdjointFiber.toEnd V (G ![w i,w j])).toLinearMap =
        (0 : Module.End ℂ V) := by
      subst G
      rfl
    exact (h (w i) (w j)).2.trans ((congrArg (LinearMap.toMatrix o.toBasis o.toBasis) hz).trans
      (map_zero (LinearMap.toMatrix o.toBasis o.toBasis)))

private theorem columnAtCenter {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (A : ASDConfiguration.SmoothSU2Connection E)
    (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p) :
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv E p
    (∑ i : Fin 4, (J.symm v) i • originalNativeMatrixColumn E A p i x₀) =
      nativeMatrixOnEnd (gamma E A p p v) := by
  intro x₀ J
  let L := nativeMatrixOnEnd.comp (referenceFrameCoefficient E A p (originalInverseChart p) x₀)
  have hv : (∑ i : Fin 4, (J.symm v) i • rbasis i) = J.symm v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, rbasis] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (J.symm v)
  have hL : (∑ i : Fin 4, (J.symm v) i • L (rbasis i)) = L (J.symm v) := by
    simpa only [map_sum, map_smul] using congrArg L hv
  refine hL.trans ?_
  let q := originalInverseChart p x₀
  have hq : q = p := original_relative_native_actual_center_chart_reads_its_own_point p
  change nativeMatrixOnEnd (gamma E A p q (J (J.symm v))) = _
  rw [J.apply_symm_apply]
  exact congrArg (fun y => nativeMatrixOnEnd (gamma E A p y v)) hq

private theorem differenceAtCenter {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (A B : ASDConfiguration.SmoothSU2Connection E)
    (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p) (T : E.Fiber p →L[ℂ] E.Fiber p)
    (h : ∀ ξ : ASDAdjoint.OriginalSection E,
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun q => (⟨q, ξ q⟩ : TotalSpace SU2Model E.Fiber)) p →
      A.val.val ξ p v - B.val.val ξ p v = T (ξ p)) :
    let x₀ := originalRelativeNativeChartCenter p
    let J := originalRelativeActualCenterTangentEquiv E p
    let o := (EuclideanSpace.basisFun (Fin 2) ℂ).map (actualFrame E p p).symm
    (∑ i : Fin 4, (J.symm v) i •
      (originalNativeMatrixColumn E A p i x₀ - originalNativeMatrixColumn E B p i x₀)) =
      LinearMap.toMatrix o.toBasis o.toBasis T.toLinearMap := by
  intro x₀ J o
  let U := actualFrame E p p
  have hconj : U.symm.conjStarAlgEquiv (gamma E A p p v - gamma E B p p v) = T := by
    apply ContinuousLinearMap.coe_injective
    apply o.toBasis.ext
    intro i
    change U.symm ((gamma E A p p v - gamma E B p p v)
      (U (U.symm (EuclideanSpace.basisFun (Fin 2) ℂ i)))) = T (frameColumn E p i p)
    rw [U.apply_symm_apply, sub_apply, gamma_basis, gamma_basis]
    change U.symm (U (A.val.val (frameColumn E p i) p v) - U (B.val.val (frameColumn E p i) p v)) = _
    rw [← map_sub, U.symm_apply_apply]
    exact h (frameColumn E p i)
      ((frameColumn_smoothOn E p i p (frameSet_self E p)).contMDiffAt
        ((frameSet_open E p).mem_nhds (frameSet_self E p)))
  simp only [smul_sub, Finset.sum_sub_distrib]
  refine (congrArg₂ (fun X Y : RankMatrix => X - Y)
    (columnAtCenter E A p v) (columnAtCenter E B p v)).trans ?_
  refine (map_sub nativeMatrixOnEnd (gamma E A p p v) (gamma E B p p v)).symm.trans ?_
  refine (nativeFrameConjugate_matrix_reads_same_basis U (gamma E A p p v - gamma E B p p v)).symm.trans ?_
  exact congrArg (fun W : E.Fiber p →L[ℂ] E.Fiber p =>
    LinearMap.toMatrix o.toBasis o.toBasis W.toLinearMap) hconj

theorem the_fixed_native_frame_reads_connection_difference_and_both_curvatures :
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
    let P := fun u : TangentSpace (𝓡 4) p =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let R := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ∀ (w : Fin 4 → TangentSpace (𝓡 4) p) (F₀ : ℝ)
      (H₀ : S.bundle.Fiber p →L[ℂ] S.bundle.Fiber p) (b : Model 2 →L[ℝ] ℝ) (z : Model 4),
      FB p = 0 → H₀ ^ 2 = -1 →
      (∀ i j, i < j → ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FA p ![w i,w j]) =
        (F₀ * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) →
      (∀ i (ξ : ASDAdjoint.OriginalSection S.bundle),
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun q => (⟨q, ξ q⟩ : TotalSpace SU2Model S.bundle.Fiber)) p →
        A.val.val ξ p (w i) - B.val.val ξ p (w i) =
          ((b (ASDGeometry.baseCoordinates (E i)) - omega * ASDGeometry.angularCoefficient z (E i)) • H₀)
            (ξ p)) →
      ∃ H : RankMatrix,
        (Matrix.trace (H * H)).re = -2 ∧
        (∀ i, P (w i) = (b (ASDGeometry.baseCoordinates (E i)) -
          omega * ASDGeometry.angularCoefficient z (E i)) • H) ∧
        (∀ i j, i < j → R A₀ (w i) (w j) =
          (F₀ * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H) ∧
        (∀ i j, i < j → R B₀ (w i) (w j) = 0) := by
  intro K d ν omega S A B FA FB hFA hFB p x₀ J A₀ B₀ P R E w F₀ H₀ b z hflat hsq hcurv hd
  let o := (EuclideanSpace.basisFun (Fin 2) ℂ).map (actualFrame S.bundle p p).symm
  have ho := the_fixed_native_frame_reads_both_center_curvatures S A B FA FB hFA hFB p
  let a : Fin 4 → ℝ := fun i =>
    b (ASDGeometry.baseCoordinates (E i)) - omega * ASDGeometry.angularCoefficient z (E i)
  exact readSlots (V := S.bundle.Fiber p) (X := Model 4) o (FA p) (FB p)
    (R A₀) (R B₀) w (fun i j => F₀ * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0))
    H₀ P a ho hflat hsq hcurv
    (fun i => differenceAtCenter S.bundle A B p (w i) (a i • H₀) (hd i))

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
    let P := fun u : TangentSpace (𝓡 4) p =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let R := fun (C : RankForm) (u v : TangentSpace (𝓡 4) p) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv C l m x₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ∀ (w : Fin 4 → TangentSpace (𝓡 4) p) (F₀ : ℝ)
      (H₀ : S.bundle.Fiber p →L[ℂ] S.bundle.Fiber p) (b : Model 2 →L[ℝ] ℝ) (z : Model 4),
      FB p = 0 → H₀ ^ 2 = -1 →
      (∀ i j, i < j → ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) (FA p ![w i,w j]) =
        (F₀ * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) →
      (∀ i (ξ : ASDAdjoint.OriginalSection S.bundle),
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun q => (⟨q, ξ q⟩ : TotalSpace SU2Model S.bundle.Fiber)) p →
        A.val.val ξ p (w i) - B.val.val ξ p (w i) =
          ((b (ASDGeometry.baseCoordinates (E i)) - omega * ASDGeometry.angularCoefficient z (E i)) • H₀)
            (ξ p)) →
      ∃ H : RankMatrix,
        (Matrix.trace (H * H)).re = -2 ∧
        (∀ i, P (w i) = (b (ASDGeometry.baseCoordinates (E i)) -
          omega * ASDGeometry.angularCoefficient z (E i)) • H) ∧
        (∀ i j, i < j → R A₀ (w i) (w j) =
          (F₀ * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H) ∧
        (∀ i j, i < j → R B₀ (w i) (w j) = 0) := the_fixed_native_frame_reads_connection_difference_and_both_curvatures.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFixedNativeFrameReadsConnectionDifferenceAndBothCurvatures
