import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes

noncomputable section
open Set Function MeasureTheory Filter Bundle Manifold Module
open scoped Topology ContDiff MeasureTheory ENNReal InnerProductSpace
  BigOperators Matrix.Norms.Elementwise Manifold Bundle Pointwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrientationAlongSmoothMaps
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
universe u
local notation "E4" => Model 4
local notation "I4" => 𝓘(ℝ, E4)

open private actualFrame frameSet frameSet_open from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameCoefficient referenceFrameRealCoefficient reference_frame_coefficients_smooth
  complexCartanCoefficient coordinateCurvature derivative_of_evaluated_linear_coefficient restrict_complex_cartan_coefficient
  frameComplexCartan_is_adjoint frameReferenceTwoForm modelFrameTwoForm modelFrameTwoForm_apply
  modelAdjointRecover_realEnd from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private actual_curvature_reads_same_reference_chart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private actual_connection_chart_read_with_both_native_signs same_connected_nonzero_real_sign from
  KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open private complementInclusionInvertible from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents

section MatrixOnTheActualModel

private abbrev nativeModelFiberBasis : OrthonormalBasis (Fin 2) ℂ SU2Model :=
  EuclideanSpace.basisFun (Fin 2) ℂ

private def modelEndAsLinearMap : ASDAdjoint.EndModel →ₗ[ℂ] (SU2Model →ₗ[ℂ] SU2Model) where
  toFun L := L.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def nativeMatrixComplexLinear : ASDAdjoint.EndModel →ₗ[ℂ] RankMatrix :=
  (LinearMap.toMatrix nativeModelFiberBasis.toBasis nativeModelFiberBasis.toBasis).toLinearMap.comp
    modelEndAsLinearMap

private def nativeMatrixOnEnd : ASDAdjoint.EndModel →L[ℝ] RankMatrix :=
  (nativeMatrixComplexLinear.restrictScalars ℝ).toContinuousLinearMap

private theorem nativeMatrixOnEnd_value (T : ASDAdjoint.EndModel) :
    nativeMatrixOnEnd T =
      LinearMap.toMatrix nativeModelFiberBasis.toBasis nativeModelFiberBasis.toBasis T.toLinearMap :=
  rfl

private theorem nativeMatrixOnEnd_mul (T U : ASDAdjoint.EndModel) :
    nativeMatrixOnEnd (T * U) = nativeMatrixOnEnd T * nativeMatrixOnEnd U := by
  simp only [nativeMatrixOnEnd_value]
  change LinearMap.toMatrix nativeModelFiberBasis.toBasis nativeModelFiberBasis.toBasis
    (T.toLinearMap.comp U.toLinearMap) = _
  exact LinearMap.toMatrix_mul nativeModelFiberBasis.toBasis T.toLinearMap U.toLinearMap

end MatrixOnTheActualModel

section OneLiteralOriginalChart

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

private def originalInverseChart (a : ASDGeometry.Complement G) : E4 → ASDGeometry.Complement G :=
  (extChartAt I4 a).symm

/-- The open set on which the actual bundle frame at this one chart center is in
    its original atlas. No independent gauge/trivialization is introduced. -/
def originalNativeFrameOpen (a : ASDGeometry.Complement G) : Set E4 :=
  (extChartAt I4 a).target ∩ (originalInverseChart a) ⁻¹' frameSet E a

private theorem originalNativeFrameOpen_open (a : ASDGeometry.Complement G) :
    IsOpen (originalNativeFrameOpen E a) := by
  exact (continuousOn_extChartAt_symm (I := I4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) (frameSet_open E a)

private theorem originalInverseChart_smooth_on_actual_frame (a : ASDGeometry.Complement G) :
    ContMDiffOn I4 (𝓡 4) ∞ (originalInverseChart a) (originalNativeFrameOpen E a) :=
  (contMDiffOn_extChartAt_symm a).mono inter_subset_left

private theorem originalInverseChart_derivative (a : ASDGeometry.Complement G) (z : E4)
    (hz : z ∈ (extChartAt I4 a).target) :
    (mfderiv I4 (𝓡 4) (originalInverseChart a) z).IsInvertible := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hz
  simpa only [originalInverseChart,(𝓡 4).range_eq_univ,mfderivWithin_univ] using h

/-- The original smooth connection column in the actual common SU(2) frame,
    read along the ordered physical coordinate basis. -/
def originalNativeMatrixColumn (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) : RankForm :=
  fun i z => nativeMatrixOnEnd (referenceFrameCoefficient E A a (originalInverseChart a) z (rbasis i))

private theorem originalNativeFrameCoefficient_smooth (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) :
    ContDiffOn ℝ ∞ (referenceFrameCoefficient E A a (originalInverseChart a))
      (originalNativeFrameOpen E a) :=
  reference_frame_coefficients_smooth E A a (originalInverseChart a)
    (originalNativeFrameOpen E a) (originalNativeFrameOpen_open E a)
    (originalInverseChart_smooth_on_actual_frame E a) (fun _ hz => hz.2)

private theorem originalNativeMatrixColumn_smooth (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (i : Fin 4) :
    ContDiffOn ℝ ∞ (originalNativeMatrixColumn E A a i) (originalNativeFrameOpen E a) := by
  exact nativeMatrixOnEnd.contDiff.comp_contDiffOn
    ((originalNativeFrameCoefficient_smooth E A a).clm_apply contDiffOn_const)

private theorem originalModelCartanCoefficient_becomes_exact_matrix_curvature
    (A : ASDConfiguration.SmoothSU2Connection E) (a : ASDGeometry.Complement G)
    (z : E4) (hz : z ∈ originalNativeFrameOpen E a) (i j : Fin 4) :
    nativeMatrixOnEnd (complexCartanCoefficient
      (referenceFrameCoefficient E A a (originalInverseChart a)) z (rbasis i) (rbasis j)) =
      rank_curv (originalNativeMatrixColumn E A a) i j z := by
  let T := referenceFrameCoefficient E A a (originalInverseChart a)
  have hD : DifferentiableAt ℝ T z := (((originalNativeFrameCoefficient_smooth E A a) z hz).contDiffAt
    ((originalNativeFrameOpen_open E a).mem_nhds hz)).differentiableAt (by simp)
  have h0 := derivative_of_evaluated_linear_coefficient nativeMatrixOnEnd T z (rbasis i) (rbasis j) hD
  have h1 := derivative_of_evaluated_linear_coefficient nativeMatrixOnEnd T z (rbasis j) (rbasis i) hD
  change _ = (fderiv ℝ (fun x => nativeMatrixOnEnd (T x (rbasis j))) z (rbasis i) -
    fderiv ℝ (fun x => nativeMatrixOnEnd (T x (rbasis i))) z (rbasis j)) +
      nativeMatrixOnEnd (T z (rbasis i)) * nativeMatrixOnEnd (T z (rbasis j)) -
      nativeMatrixOnEnd (T z (rbasis j)) * nativeMatrixOnEnd (T z (rbasis i))
  rw [h0,h1]
  simp only [complexCartanCoefficient,map_add,map_sub,nativeMatrixOnEnd_mul,T]

end OneLiteralOriginalChart


section BothIntrinsicCurvatures

private theorem nativeFrameConjugate_matrix_reads_same_basis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (U : V ≃ₗᵢ[ℂ] SU2Model) (T : ASDAdjoint.EndModel) :
    let o := nativeModelFiberBasis.map U.symm
    LinearMap.toMatrix o.toBasis o.toBasis
      (U.symm.conjStarAlgEquiv T).toLinearMap = nativeMatrixOnEnd T := by
  dsimp only
  ext i j
  rw [nativeMatrixOnEnd_value,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  change nativeModelFiberBasis.repr
      (U (U.symm (T (U (U.symm (nativeModelFiberBasis j)))))) i =
    nativeModelFiberBasis.repr (T (nativeModelFiberBasis j)) i
  simp only [LinearIsometryEquiv.apply_symm_apply]

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- Evaluating the *given genuine two-form* on the chart's true ordered
    vectors, before changing to a matrix, yields the original model Cartan
    coefficient conjugated back by the exact same actual unitary frame. -/
private theorem actual_intrinsic_curvature_two_vectors_from_one_native_frame
    (A : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := ASDAdjoint.fiberFiniteDimensional E
    letI := ASDAdjoint.fiberCompleteSpace E
    (∀ z ∈ originalNativeFrameOpen E a,
      F (originalInverseChart a z) = frameReferenceTwoForm E A a (originalInverseChart a) z) →
    ∀ (z : E4), z ∈ originalNativeFrameOpen E a → ∀ i j : Fin 4,
      let q := originalInverseChart a z
      let U := actualFrame E a q
      let o := nativeModelFiberBasis.map U.symm
      LinearMap.toMatrix o.toBasis o.toBasis
        (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (F q ![chartFrame a z i,chartFrame a z j])).toLinearMap =
          rank_curv (originalNativeMatrixColumn E A a) i j z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := ASDAdjoint.fiberFiniteDimensional E
  letI := ASDAdjoint.fiberCompleteSpace E
  dsimp only
  intro hOriginalChart z hz i j
  let φ := originalInverseChart a
  let O := originalNativeFrameOpen E a
  let q := φ z
  let U := actualFrame E a q
  let D := mfderiv I4 (𝓡 4) φ z
  let T := referenceFrameCoefficient E A a φ
  let R := referenceFrameRealCoefficient E A a φ
  let v := rbasis i
  let w := rbasis j
  let W := AdjointUnitaryConjugation.adjointConjugation E q U
  have hO : IsOpen O := originalNativeFrameOpen_open E a
  have hφ : ContMDiffOn I4 (𝓡 4) ∞ φ O := originalInverseChart_smooth_on_actual_frame E a
  have hMaps : MapsTo φ O (frameSet E a) := fun x hx => hx.2
  have hDiff (x : E4) (hx : x ∈ O) : (mfderiv I4 (𝓡 4) φ x).IsInvertible :=
    originalInverseChart_derivative a x hx.1
  have hI := hDiff z hz
  have hBase (k : Fin 4) : chartFrame a z k = D (rbasis k) := by
    simp only [chartFrame,D,φ,originalInverseChart,rbasis,EuclideanSpace.basisFun_apply]
    rfl
  have hT : DifferentiableAt ℝ T z := (((originalNativeFrameCoefficient_smooth E A a) z hz).contDiffAt
    (hO.mem_nhds hz)).differentiableAt (by simp)
  let M : ASDAdjoint.AdjointModel :=
    ⟨complexCartanCoefficient T z v w, frameComplexCartan_is_adjoint E A a φ O hO hφ hMaps z hz v w⟩
  have hReal : coordinateCurvature R z v w = ASDAdjoint.AdjointFiber.realEndInclusion SU2Model M :=
    (restrict_complex_cartan_coefficient T z v w hT).symm
  have hFchart := hOriginalChart z hz
  have hInputs : (fun l : Fin 2 =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z) (D.inverse (![D v,D w] l))) = ![v,w] := by
    funext l
    fin_cases l
    · change D.inverse (D v) = v
      exact hI.inverse_apply_eq.mpr rfl
    · change D.inverse (D w) = w
      exact hI.inverse_apply_eq.mpr rfl
  have hValues : F q ![chartFrame a z i,chartFrame a z j] = W.symm M := by
    rw [hFchart,hBase,hBase]
    unfold frameReferenceTwoForm
    rw [ContinuousLinearMap.compContinuousAlternatingMap_coe,Function.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    change W.symm (modelFrameTwoForm R z (fun l : Fin 2 =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z) (D.inverse (![D v,D w] l)))) = _
    rw [hInputs,modelFrameTwoForm_apply,hReal,modelAdjointRecover_realEnd]
  have hU := congrFun (AdjointUnitaryConjugation.adjointConjugation_symm_full_value E q U) M
  change ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (W.symm M) =
    U.symm.conjStarAlgEquiv (complexCartanCoefficient T z v w) at hU
  change LinearMap.toMatrix (nativeModelFiberBasis.map U.symm).toBasis
    (nativeModelFiberBasis.map U.symm).toBasis
    (ASDAdjoint.AdjointFiber.toEnd _ (F q ![chartFrame a z i,chartFrame a z j])).toLinearMap = _
  rw [hValues,hU,nativeFrameConjugate_matrix_reads_same_basis]
  exact originalModelCartanCoefficient_becomes_exact_matrix_curvature E A a z hz i j

end BothIntrinsicCurvatures

section ConstructActualPair

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- Supplies B2783's exact same-frame paired read, and thus the matrix part
    of B2747's positive version, from independent original curvature rows. -/
theorem the_two_actual_curvatures_share_their_original_native_matrix_read
    (S : ASDSetup.Raw.{u} d ν omega)
    (Ab Ar : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (hFb : ASDClosedGraph.CurvatureRepresents S.bundle Ab.val.val Fb)
    (hFr : ASDClosedGraph.CurvatureRepresents S.bundle Ar.val.val Fr)
    (a : ASDGeometry.Complement S.completion) :
    SignedNativeRankPairRead S Fb Fr a (originalNativeFrameOpen S.bundle a)
      (originalNativeMatrixColumn S.bundle Ab a) (originalNativeMatrixColumn S.bundle Ar a) := by
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := ASDAdjoint.fiberFiniteDimensional E
  letI := ASDAdjoint.fiberCompleteSpace E
  let φ := originalInverseChart a
  let O := originalNativeFrameOpen E a
  have hO : IsOpen O := originalNativeFrameOpen_open E a
  have hφ : ContMDiffOn I4 (𝓡 4) ∞ φ O := originalInverseChart_smooth_on_actual_frame E a
  have hMaps : MapsTo φ O (frameSet E a) := fun x hx => hx.2
  have hDiff (x : E4) (hx : x ∈ O) : (mfderiv I4 (𝓡 4) φ x).IsInvertible :=
    originalInverseChart_derivative a x hx.1
  have hBody : ∀ x ∈ O, Fb (φ x) = frameReferenceTwoForm E Ab a φ x :=
    fun x hx => actual_curvature_reads_same_reference_chart E Ab Fb hFb a φ O hO hφ hMaps hDiff x hx
  have hReference : ∀ x ∈ O, Fr (φ x) = frameReferenceTwoForm E Ar a φ x :=
    fun x hx => actual_curvature_reads_same_reference_chart E Ar Fr hFr a φ O hO hφ hMaps hDiff x hx
  intro z hz
  let q := originalInverseChart a z
  let U := actualFrame E a q
  refine ⟨nativeModelFiberBasis.map U.symm,?_,?_⟩
  · exact actual_intrinsic_curvature_two_vectors_from_one_native_frame E Ab Fb a hBody z hz
  · exact actual_intrinsic_curvature_two_vectors_from_one_native_frame E Ar Fr a hReference z hz

end ConstructActualPair


section ActualAmbientOrientation

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

private def originalExtAmbientParam (a : ASDGeometry.Complement G) : E4 → Completion.Ambient d :=
  Subtype.val ∘ originalInverseChart a

private theorem originalExtAmbientParam_smooth (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn I4 (𝓡 4) ∞ (originalExtAmbientParam a) (extChartAt I4 a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hφ : ContMDiffOn I4 (𝓡 4) ∞ (originalInverseChart a) (extChartAt I4 a).target :=
    contMDiffOn_extChartAt_symm a
  have hin : ContMDiffOn (𝓡 4) (𝓡 4) ∞
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) Set.univ :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := G.complementOpen)).contMDiffOn
  exact hin.comp hφ (fun _ _ => Set.mem_univ _)

private theorem originalExtAmbientParam_chain (a : ASDGeometry.Complement G) (z : E4)
    (hz : z ∈ (extChartAt I4 a).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv I4 (𝓡 4) (originalExtAmbientParam a) z =
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
        (originalInverseChart a z)).comp (mfderiv I4 (𝓡 4) (originalInverseChart a) z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let φ := originalInverseChart a
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
  have hφ : MDifferentiableAt I4 (𝓡 4) φ z :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := a) _ hz).mdifferentiableAt
      ((isOpen_extChartAt_target a).mem_nhds hz)
  have hinc : MDifferentiableAt (𝓡 4) (𝓡 4) inc (φ z) :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := G.complementOpen)).contMDiffAt.mdifferentiableAt (by simp)
  exact mfderiv_comp z hinc hφ

private theorem genuineExtOrientationCoefficient_is_its_actual_ambient_read
    (a : ASDGeometry.Complement G) (z : E4) (hz : z ∈ (extChartAt I4 a).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    genuineExtOrientationCoefficient a z = G.ambientOrientation.topForm (originalExtAmbientParam a z)
      (fun i => mfderiv I4 (𝓡 4) (originalExtAmbientParam a) z (rbasis i)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  unfold genuineExtOrientationCoefficient ASDGeometry.orientationForm
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    originalExtAmbientParam_chain a z hz]
  congr 1
  funext i
  simp only [Function.comp_apply]
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
  let q := originalInverseChart a z
  change (mfderiv (𝓡 4) (𝓡 4) inc q) (chartFrame a z i) =
    (mfderiv (𝓡 4) (𝓡 4) inc q) ((mfderiv I4 (𝓡 4) (originalInverseChart a) z) (rbasis i))
  have hb : chartFrame a z i = (mfderiv I4 (𝓡 4) (originalInverseChart a) z) (rbasis i) := by
    simp only [chartFrame,originalInverseChart,rbasis,EuclideanSpace.basisFun_apply]
    rfl
  exact congrArg (fun v => mfderiv (𝓡 4) (𝓡 4) inc q v) hb

private theorem genuineExtOrientationCoefficient_continuous_on_its_actual_target
    (a : ASDGeometry.Complement G) :
    ContinuousOn (genuineExtOrientationCoefficient a) (extChartAt I4 a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let Z := (extChartAt I4 a).target
  let η := originalExtAmbientParam a
  have hZ : IsOpen Z := isOpen_extChartAt_target a
  have hη : ContMDiffOn I4 (𝓡 4) ∞ η Z := originalExtAmbientParam_smooth a
  let TZ : Set (TangentBundle I4 E4) := (Bundle.TotalSpace.proj : TangentBundle I4 E4 → E4) ⁻¹' Z
  have hTZ : IsOpen TZ := hZ.preimage (FiberBundle.continuous_proj E4 (TangentSpace I4 : E4 → Type))
  have hT : ContMDiffOn (I4).tangent (𝓡 4).tangent ∞ (tangentMap I4 (𝓡 4) η) TZ := by
    have hw := hη.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hZ.uniqueMDiffOn
    apply hw.congr
    intro p hp
    have hpSmooth : ContMDiffAt I4 (𝓡 4) ∞ η p.proj :=
      (hη p.proj hp).contMDiffAt (hZ.mem_nhds hp)
    have hpDiff := hpSmooth.mdifferentiableAt (by simp)
    exact (tangentMapWithin_eq_tangentMap (hZ.uniqueMDiffOn p.proj hp) hpDiff).symm
  intro z hz
  have hu (i : Fin 4) : ContMDiffAt I4 (𝓡 4).tangent ∞
      (fun x => (⟨η x, mfderiv I4 (𝓡 4) η x (rbasis i)⟩ :
        TangentBundle (𝓡 4) (Completion.Ambient d))) z := by
    let v : (x : E4) → TangentSpace I4 x := fun _ => rbasis i
    have hv : ContMDiffAt I4 (I4).tangent ∞
        (fun x => (⟨x,v x⟩ : TangentBundle I4 E4)) z := by
      apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      exact contDiffAt_const
    let p : TangentBundle I4 E4 := ⟨z,v z⟩
    have hp : p ∈ TZ := hz
    change ContMDiffAt I4 (𝓡 4).tangent ∞
      (fun x => tangentMap I4 (𝓡 4) η (⟨x,v x⟩ : TangentBundle I4 E4)) z
    exact ((hT p hp).contMDiffAt (hTZ.mem_nhds hp)).comp z hv
  have hAt := same_physical_orientation_is_smooth_along_the_given_native_vectors I4
    G.ambientOrientation η z (fun x i => mfderiv I4 (𝓡 4) η x (rbasis i))
    ((hη z hz).contMDiffAt (hZ.mem_nhds hz)) hu
  exact hAt.continuousAt.continuousWithinAt.congr
    (fun x hx => genuineExtOrientationCoefficient_is_its_actual_ambient_read a x hx)
    (genuineExtOrientationCoefficient_is_its_actual_ambient_read a z hz)

private theorem genuineExtOrientationCoefficient_nonzero_in_actual_chart
    (a : ASDGeometry.Complement G) (z : E4) (hz : z ∈ (extChartAt I4 a).target) :
    genuineExtOrientationCoefficient a z ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let η := originalExtAmbientParam a
  let φ := originalInverseChart a
  have hInv := originalInverseChart_derivative a z hz
  have hInc := complementInclusionInvertible G (φ z)
  obtain ⟨D,hD⟩ := hInv
  obtain ⟨I,hI⟩ := hInc
  let L := D.trans I
  have hL : mfderiv I4 (𝓡 4) η z = L.toContinuousLinearMap := by
    rw [originalExtAmbientParam_chain a z hz, ← hI, ← hD]
    rfl
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map L.toLinearEquiv
  have hb (i : Fin 4) : b i = mfderiv I4 (𝓡 4) η z (rbasis i) := by
    rw [hL]
    simp only [b,Module.Basis.map_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,rbasis]
    rfl
  let O := G.ambientOrientation.topForm (η z)
  rw [genuineExtOrientationCoefficient_is_its_actual_ambient_read a z hz]
  change O (fun i => mfderiv I4 (𝓡 4) η z (rbasis i)) ≠ 0
  rw [← show (b : Fin 4 → TangentSpace (𝓡 4) (η z)) = _ from funext hb]
  intro hzO
  have hall : O.toAlternatingMap = 0 := by
    rw [O.toAlternatingMap.eq_smul_basis_det b]
    change O b • b.det = 0
    rw [hzO,zero_smul]
  apply G.ambientOrientation.nonvanishing (η z)
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun f : TangentSpace (𝓡 4) (η z) [⋀^Fin 4]→ₗ[ℝ] ℝ => f v) hall

def originalOrientedBoxSign (a : ASDGeometry.Complement G) (lo : Fin 4 → ℝ) : ℝ :=
  nativeOrientationSign (genuineExtOrientationCoefficient a (rankPack lo))

theorem actual_original_closed_box_has_its_one_native_sign
    (a : ASDGeometry.Complement G) (lo hi : Fin 4 → ℝ) (hle : lo ≤ hi)
    (hBox : rankBox lo hi ⊆ (extChartAt I4 a).target) :
    ∀ z ∈ rankBox lo hi,
      nativeOrientationSign (genuineExtOrientationCoefficient a z) = originalOrientedBoxSign a lo := by
  have hconv : Convex ℝ (rankBox lo hi) := (convex_Icc lo hi).linear_image rankPack.toLinearMap
  intro z hz
  exact same_connected_nonzero_real_sign (genuineExtOrientationCoefficient a) hconv.isPreconnected
    ((genuineExtOrientationCoefficient_continuous_on_its_actual_target a).mono hBox)
    (fun y hy => genuineExtOrientationCoefficient_nonzero_in_actual_chart a y (hBox hy))
    (rankPack lo) ⟨lo,⟨le_rfl,hle⟩,rfl⟩ z hz

end ActualAmbientOrientation


section ActualPhysicalMeasure

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- Compact regular physical patch integrability is obtained from the actual chart
    measure, not from a global finite-charge assumption for either connection. -/
private theorem actual_native_box_measure_pulls_smooth_local_values
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
    (a : ASDGeometry.Complement S.completion) (C : Set E4) (hC : IsCompact C)
    (hT : C ⊆ (extChartAt I4 a).target) (f : ASDGeometry.Complement S.completion → ℝ)
    (hCont : ContinuousOn (f ∘ originalInverseChart a) C) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    IntegrableOn f (nativeRankRegion a C) S.measure ∧
      (∫ p in nativeRankRegion a C, f p ∂S.measure) =
        ∫ z in C, AdjointCoordinateDensity.density S.completion S.metricData.metric a z *
          f (originalInverseChart a z) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := ASDGeometry.Complement G
  letI : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let e := extChartAt I4 a
  let W := nativeRankRegion a C
  let μ := S.measure.restrict W
  let η := Measure.map e μ
  let ρ := AdjointCoordinateDensity.density G S.metricData.metric a
  have hW : MeasurableSet W := (nativeRankRegion_compact a C hC hT).measurableSet
  have he : AEMeasurable e μ :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
      (Measure.restrict_mono_set _ inter_subset_left)
  have hMap : η = PhysicalChartL2Comparison.chartWeighted G S.metricData.metric a C :=
    (actual_rank_chart_compact_measure S hS).2 a C hC hT
  have hOn : ∀ᵐ z ∂η, z ∈ C := by
    apply (ae_map_iff he (p := fun z => z ∈ C) hC.measurableSet).2
    filter_upwards [ae_restrict_mem hW] with x hx
    exact (show x ∈ e.source ∩ e ⁻¹' C from hx).2
  have hρ : ContinuousOn ρ C :=
    (AdjointCoordinateDensity.density_contDiffOn S.metricData.metric a).continuousOn.mono hT
  have hiρ : IntegrableOn ρ C (volume : Measure E4) := hρ.integrableOn_compact hC
  have hρlt : (∫⁻ z in C, ENNReal.ofReal (ρ z) ∂(volume : Measure E4)) < (⊤ : ℝ≥0∞) := by
    refine lt_of_le_of_lt (lintegral_mono ?_) hiρ.hasFiniteIntegral
    intro z
    change ENNReal.ofReal (ρ z) ≤ ‖ρ z‖ₑ
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (ρ z))
  have hηfin : η Set.univ < (⊤ : ℝ≥0∞) := by
    rw [hMap,PhysicalChartL2Comparison.chartWeighted_full_value,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hρlt
  letI : IsFiniteMeasure η := ⟨hηfin⟩
  have hfηmeas : AEStronglyMeasurable (f ∘ originalInverseChart a) η := by
    rw [← Measure.restrict_eq_self_of_ae_mem hOn]
    exact hCont.aestronglyMeasurable hC.measurableSet
  obtain ⟨M,hM⟩ := (hC.image_of_continuousOn hCont.norm).bddAbove
  have hfη : Integrable (f ∘ originalInverseChart a) η := by
    apply Integrable.of_bound hfηmeas M
    filter_upwards [hOn] with z hz
    exact hM ⟨z,hz,rfl⟩
  have hCompμ : Integrable ((f ∘ originalInverseChart a) ∘ e) μ :=
    (integrable_map_measure hfηmeas he).mp hfη
  have hfW : Integrable f μ := by
    refine hCompμ.congr ?_
    filter_upwards [ae_restrict_mem hW] with x hx
    simp only [Function.comp_apply,originalInverseChart]
    rw [show (extChartAt I4 a).symm (e x) = x from e.left_inv
      (show x ∈ e.source ∩ e ⁻¹' C from hx).1]
  change Integrable f μ ∧ _
  refine ⟨hfW,?_⟩
  have hρm : AEMeasurable ρ ((volume : Measure E4).restrict C) :=
    hρ.aemeasurable hC.measurableSet
  calc
    (∫ x in W, f x ∂S.measure) = ∫ x, ((f ∘ originalInverseChart a) ∘ e) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hW] with x hx
      change f x = f (e.symm (e x))
      exact (congrArg f (e.left_inv (show x ∈ e.source ∩ e ⁻¹' C from hx).1)).symm
    _ = ∫ z, (f ∘ originalInverseChart a) z ∂η := (integral_map he hfηmeas).symm
    _ = ∫ z in C, ρ z * f (originalInverseChart a z) := by
      rw [hMap,PhysicalChartL2Comparison.chartWeighted_full_value]
      exact original_rank_integral_of_nonnegative_chart_density C (f ∘ originalInverseChart a) ρ hρm
        (by filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
            exact (AdjointCoordinateDensity.density_pos S.metricData.metric a z (hT hz)).le)

private theorem rank_curvature_continuous_on_original_open (A : RankForm) (O : Set E4)
    (hO : IsOpen O) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (i j : Fin 4) :
    ContinuousOn (rank_curv A i j) O := by
  have hD (k l : Fin 4) : ContinuousOn (fun z => fderiv ℝ (A l) z (rbasis k)) O :=
    ((hA l).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  unfold rank_curv
  exact (((hD i j).sub (hD j i)).add ((hA i).continuousOn.mul (hA j).continuousOn)).sub
    ((hA j).continuousOn.mul (hA i).continuousOn)

private theorem rank_read_continuous_on_original_open (A : RankForm) (O : Set E4)
    (hO : IsOpen O) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) :
    ContinuousOn (rank_read A) O := by
  have hF (i j : Fin 4) := rank_curvature_continuous_on_original_open A O hO hA i j
  have ht {f : E4 → RankMatrix} (h : ContinuousOn f O) :
      ContinuousOn (fun z => Matrix.trace (f z)) O := by
    unfold Matrix.trace
    apply continuousOn_finsetSum
    intro i _
    exact (continuous_apply i).comp_continuousOn ((continuous_apply i).comp_continuousOn h)
  have h := (continuousOn_const (c := (2 : ℂ))).mul
    (ht ((((hF 0 1).mul (hF 2 3)).sub ((hF 0 2).mul (hF 1 3))).add ((hF 0 3).mul (hF 1 2))))
  unfold rank_read rank_wedge
  exact (Complex.continuous_re.comp_continuousOn h).div_const _

end ActualPhysicalMeasure


section ActualEightNativeFaces

private def originalNativeRelativeCartanFlux (A B : RankForm) (i : Fin 4) (x : E4) : ℂ :=
  let d := fun (j : Fin 4) (g : E4 → RankMatrix) => fderiv ℝ g x (rbasis j)
  let δ := fun (j : Fin 4) (z : E4) => A j z - B j z
  let da := fun (j k : Fin 4) => d j (δ k) - d k (δ j)
  let Dδ := fun (j k : Fin 4) => da j k + B j x * δ k x - δ k x * B j x
    - B k x * δ j x + δ j x * B k x
  let sq := fun (j k : Fin 4) => δ j x * δ k x - δ k x * δ j x
  let cyc := fun (Q : Fin 4 → Fin 4 → RankMatrix) (j k l : Fin 4) =>
    δ j x * Q k l + δ k x * Q l j + δ l x * Q j k
  let T := fun j k l => Matrix.trace
    (2 • cyc (fun a b => rank_curv B a b x) j k l + cyc Dδ j k l + (2 / 3 : ℂ) • cyc sq j k l)
  (![T 1 2 3, -T 0 2 3, T 0 1 3, -T 0 1 2] : Fin 4 → ℂ) i

/-- Normalized real transgression with the same ordered tangential slots
    as the original geometric box face. The lower face is subtracted in
    the theorem, rather than silently changing its native parameterization. -/
def originalNativeRankRelativeFace (A B : RankForm) (lo hi : Fin 4 → ℝ)
    (i : Fin 4) (upper : Bool) : ℝ :=
  ∫ z in Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove),
    (originalNativeRelativeCartanFlux A B i (rankPack (i.insertNth (if upper then hi i else lo i) z))).re /
      (8 * Real.pi ^ 2)

private theorem actual_rank_columns_use_the_original_B2661_box
    (O : Set E4) (A B : RankForm)
    (hO : IsOpen O) (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O)
    (lo hi : Fin 4 → ℝ) (hle : lo ≤ hi) (hBox : rankBox lo hi ⊆ O) :
    (∫ x in rankBox lo hi, rank_read A x - rank_read B x) =
      ∑ i : Fin 4, (originalNativeRankRelativeFace A B lo hi i true -
        originalNativeRankRelativeFace A B lo hi i false) := by
  have hMP : MeasurePreserving rankPack volume volume := PiLp.volume_preserving_toLp (Fin 4)
  have hVolume := hMP.setIntegral_image_emb rankPack.toHomeomorph.measurableEmbedding
    (fun x => rank_read A x - rank_read B x) (Icc lo hi)
  have hStokes :=
    (the_same_relative_curvature_supplies_its_actual_oriented_box_stokes O A B hO hAB lo hi hle hBox).1
  exact hVolume.trans hStokes

end ActualEightNativeFaces

/-- On one genuine regular compact chart cell the original physical measure
    integrates the signed relative rank density to the eight actual faces.
    The paired read, compact-patch integrability, and orientation are results. -/
def ExactWholeB2796OriginalNativeSignedBox : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ (Ab Ar : ASDConfiguration.SmoothSU2Connection S.bundle)
      (Fb Fr : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle Ab.val.val Fb →
      ASDClosedGraph.CurvatureRepresents S.bundle Ar.val.val Fr →
      ∀ (a : ASDGeometry.Complement S.completion) (lo hi : Fin 4 → ℝ),
        lo ≤ hi → rankBox lo hi ⊆ originalNativeFrameOpen S.bundle a →
        letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
        let A := originalNativeMatrixColumn S.bundle Ab a
        let B := originalNativeMatrixColumn S.bundle Ar a
        let ε := originalOrientedBoxSign a lo
        let C := rankBox lo hi
        let W := nativeRankRegion a C
        let f := fun x => ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ab x -
          ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ar x
        SignedNativeRankPairRead S Fb Fr a C A B ∧
        (ε = 1 ∨ ε = -1) ∧
        (∀ z ∈ C, nativeOrientationSign (genuineExtOrientationCoefficient a z) = ε) ∧
        IntegrableOn f W S.measure ∧
        (∫ x in W, f x ∂S.measure) =
          ε * ∑ i : Fin 4, (originalNativeRankRelativeFace A B lo hi i true -
            originalNativeRankRelativeFace A B lo hi i false)

theorem the_same_original_intrinsic_curvature_pair_has_its_physical_signed_box_transgression :
    ExactWholeB2796OriginalNativeSignedBox.{u} := by
  intro K d ν omega S hS Ab Ar Fb Fr hFb hFr a lo hi hle hBox
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  dsimp only
  let O := originalNativeFrameOpen E a
  let A := originalNativeMatrixColumn E Ab a
  let B := originalNativeMatrixColumn E Ar a
  let ε := originalOrientedBoxSign a lo
  let C := rankBox lo hi
  let W := nativeRankRegion a C
  let φ := originalInverseChart a
  let ρ := AdjointCoordinateDensity.density G S.metricData.metric a
  let f := fun x => ASDConfiguration.kappaDensity E S.metricData.metric Ab x -
    ASDConfiguration.kappaDensity E S.metricData.metric Ar x
  have hC : IsCompact C := isCompact_Icc.image rankPack.continuous
  have hO : IsOpen O := originalNativeFrameOpen_open E a
  have hAB (i : Fin 4) : ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O :=
    ⟨originalNativeMatrixColumn_smooth E Ab a i,originalNativeMatrixColumn_smooth E Ar a i⟩
  have hTarget : C ⊆ (extChartAt I4 a).target := fun z hz => (hBox hz).1
  have hReadO := the_two_actual_curvatures_share_their_original_native_matrix_read S Ab Ar Fb Fr hFb hFr a
  have hRead : SignedNativeRankPairRead S Fb Fr a C A B := fun z hz => hReadO z (hBox hz)
  have hSign := actual_original_closed_box_has_its_one_native_sign a lo hi hle hTarget
  have hEither : ε = 1 ∨ ε = -1 := by
    unfold ε originalOrientedBoxSign nativeOrientationSign
    by_cases hpos : 0 < genuineExtOrientationCoefficient a (rankPack lo)
    · left; rw [ite_eq_left hpos]
    · right; rw [ite_eq_right hpos]
  have hRaw (z : E4) (hz : z ∈ C) : ρ z * f (φ z) = ε * (rank_read A z - rank_read B z) := by
    obtain ⟨o,hLeft,hRight⟩ := hRead z hz
    have hn := genuineExtOrientationCoefficient_nonzero_in_actual_chart a z (hTarget hz)
    have hb := actual_connection_chart_read_with_both_native_signs E S.metricData.metric Ab Fb hFb
      a A z (hTarget hz) hn o hLeft
    have hr := actual_connection_chart_read_with_both_native_signs E S.metricData.metric Ar Fr hFr
      a B z (hTarget hz) hn o hRight
    have hs := hSign z hz
    unfold f
    rw [mul_sub,mul_comm _ (ASDConfiguration.kappaDensity E S.metricData.metric Ab (φ z)),
      mul_comm _ (ASDConfiguration.kappaDensity E S.metricData.metric Ar (φ z))]
    change (ASDConfiguration.kappaDensity E S.metricData.metric Ab (φ z) * ρ z) -
      (ASDConfiguration.kappaDensity E S.metricData.metric Ar (φ z) * ρ z) = _
    have hb' : ASDConfiguration.kappaDensity E S.metricData.metric Ab (φ z) * ρ z =
        nativeOrientationSign (genuineExtOrientationCoefficient a z) * rank_read A z := hb
    have hr' : ASDConfiguration.kappaDensity E S.metricData.metric Ar (φ z) * ρ z =
        nativeOrientationSign (genuineExtOrientationCoefficient a z) * rank_read B z := hr
    rw [hb',hr']
    change nativeOrientationSign (genuineExtOrientationCoefficient a z) * rank_read A z -
      nativeOrientationSign (genuineExtOrientationCoefficient a z) * rank_read B z = _
    rw [hs,mul_sub]
  have hRho (z : E4) (hz : z ∈ C) : 0 < ρ z :=
    AdjointCoordinateDensity.density_pos S.metricData.metric a z (hTarget hz)
  have hρ : ContinuousOn ρ C :=
    (AdjointCoordinateDensity.density_contDiffOn S.metricData.metric a).continuousOn.mono hTarget
  have hκ : ContinuousOn (f ∘ φ) C := by
    have hA := (rank_read_continuous_on_original_open A O hO (fun i => (hAB i).1)).mono hBox
    have hB := (rank_read_continuous_on_original_open B O hO (fun i => (hAB i).2)).mono hBox
    have hm : ContinuousOn (fun z => ε * (rank_read A z - rank_read B z) / ρ z) C :=
      (continuousOn_const.mul (hA.sub hB)).div hρ (fun z hz => (hRho z hz).ne')
    apply hm.congr
    intro z hz
    exact (eq_div_iff ((hRho z hz).ne')).mpr (by rw [mul_comm]; exact hRaw z hz)
  obtain ⟨hInt,hMass⟩ := actual_native_box_measure_pulls_smooth_local_values S hS a C hC hTarget f hκ
  refine ⟨hRead,hEither,hSign,hInt,?_⟩
  calc
    (∫ x in W, f x ∂S.measure) = ∫ z in C, ρ z * f (φ z) := hMass
    _ = ∫ z in C, ε * (rank_read A z - rank_read B z) :=
      setIntegral_congr_fun hC.measurableSet hRaw
    _ = ε * (∫ z in C, rank_read A z - rank_read B z) := integral_const_mul _ _
    _ = _ := congrArg (fun x : ℝ => ε * x) (actual_rank_columns_use_the_original_B2661_box O A B hO hAB lo hi hle hBox)

end KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
