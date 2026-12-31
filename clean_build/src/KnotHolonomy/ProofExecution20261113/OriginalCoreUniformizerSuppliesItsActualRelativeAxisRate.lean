import KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise Bundle BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 140000
set_option linter.style.haveILetI false

open private originalModelCommutator_inner_adj from
  KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection
open private original_curvature_has_smooth_cover_lift from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
universe u
local notation "E4" => Model 4
local notation "Ad" => ASDAdjoint.AdjointModel
local notation "AdEnd" => (Ad →L[ℝ] Ad)
local notation "Ω₁" => (E4 [×1]→L[ℝ] Ad)
local notation "Ω₂" => (E4 [⋀^Fin 2]→L[ℝ] Ad)
local notation "κ" => originalModelCommutatorBilinear

private def liftedOriginalBracketCoefficient : Ω₁ →L[ℝ] E4 →L[ℝ] AdEnd :=
  ((ContinuousLinearMap.compL ℝ E4 Ad AdEnd) κ).comp
    (continuousMultilinearCurryFin1 ℝ E4 Ad).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] private theorem liftedOriginalBracketCoefficient_apply (f : Ω₁) (v : E4) :
    liftedOriginalBracketCoefficient f v = κ (f (fun _ => v)) := by
  change κ ((continuousMultilinearCurryFin1 ℝ E4 Ad) f v) = _
  rw [continuousMultilinearCurryFin1_apply]
  congr 2

private theorem native_model_bracket_antisymmetric (a b : Ad) :
    κ a b = -κ b a := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd SU2Model (κ a b) =
    -ASDAdjoint.AdjointFiber.toEnd SU2Model (κ b a)
  rw [originalModelCommutatorBilinear_full_value, originalModelCommutatorBilinear_full_value]
  abel

private theorem native_model_bracket_left_is_skew (d a b : Ad) :
    inner ℝ (κ d a) b + inner ℝ a (κ d b) = 0 := by
  rw [real_inner_comm (κ d b) a, originalModelCommutator_inner_adj d a b,
    originalModelCommutator_inner_adj d b a, ← inner_add_right,
    native_model_bracket_antisymmetric b a, add_neg_cancel, inner_zero_right]

private theorem actual_affine_native_cover_derivative_reads_same_commutator
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (C : ASDAdjoint.OrbifoldChart E ν omega)
      (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E J T)
      (z : ASDAdjoint.OffAxisSource ν C.chart) (v : E4),
        let q := ASDAdjoint.coverPoint ν C.chart z
        let w := ASDAdjoint.coverTangent ν C.chart z v
        C.fiberIsometry z (DA.val T q w) =
          C.fiberIsometry z (Dref.val T q w) +
            κ (C.fiberIsometry z (a q (fun _ => w))) (C.fiberIsometry z (T q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro Aref Dref a DA C T hT z v q w
  let U := C.unitaryFrame z
  let t := a q (fun _ => w)
  let d0 := Dref.val T q w
  let d1 := DA.val T q w
  change C.fiberIsometry z d1 =
    C.fiberIsometry z d0 + κ (C.fiberIsometry z t) (C.fiberIsometry z (T q))
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd SU2Model (C.fiberIsometry z d1) =
    ASDAdjoint.AdjointFiber.toEnd SU2Model (C.fiberIsometry z d0) +
      ASDAdjoint.AdjointFiber.toEnd SU2Model (κ (C.fiberIsometry z t) (C.fiberIsometry z (T q)))
  rw [C.frame_conjugation, C.frame_conjugation,
    originalModelCommutatorBilinear_full_value, C.frame_conjugation, C.frame_conjugation]
  apply ContinuousLinearMap.ext
  intro y
  change U (ASDAdjoint.AdjointFiber.toEnd _ d1 (U.symm y)) =
    U (ASDAdjoint.AdjointFiber.toEnd _ d0 (U.symm y)) +
    (U (ASDAdjoint.AdjointFiber.toEnd _ t
      (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ (T q) (U.symm y))))) -
    U (ASDAdjoint.AdjointFiber.toEnd _ (T q)
      (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ t (U.symm y)))))) 
  simp only [LinearIsometryEquiv.symm_apply_apply]
  rw [show ASDAdjoint.AdjointFiber.toEnd _ d1 (U.symm y) =
    ASDAdjoint.AdjointFiber.toEnd _ d0 (U.symm y) +
      ASDAdjoint.AdjointFiber.toEnd _ t (ASDAdjoint.AdjointFiber.toEnd _ (T q) (U.symm y)) -
      ASDAdjoint.AdjointFiber.toEnd _ (T q) (ASDAdjoint.AdjointFiber.toEnd _ t (U.symm y))
    from original_actual_perturbed_adjoint_derivative_literal_fiber_value E J
      Aref Dref a DA T hT q w (U.symm y), map_sub, map_add]
  abel

theorem actual_affine_connection_has_same_smooth_native_cover_coefficient
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
    (a : ASDAdjoint.CovariantTensor E 1)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
    (hA : A = ASDAdjoint.addToConnection E Aref a)
    (C : ASDAdjoint.OrbifoldChart E ν omega)
    (V : E4 → E4 →L[ℝ] AdEnd) (hV : ASDAdjoint.CoverConnectionCondition E C J Aref Dref V)
    (f : E4 → Ω₁) (hf : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 1 → E4), f z.val v =
      C.fiberIsometry z (a (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    ASDAdjoint.CoverConnectionCondition E C J A D
      (fun z => V z + liftedOriginalBracketCoefficient (f z)) := by
  subst A
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hRead
  have hSmooth : ContDiffOn ℝ ∞ (fun z : E4 => liftedOriginalBracketCoefficient (f z))
      (ASDGeometry.uniformizingSource G ν C.chart) := by
    exact (ContinuousLinearMap.contDiff (liftedOriginalBracketCoefficient :
      Ω₁ →L[ℝ] (E4 →L[ℝ] AdEnd))).comp_contDiffOn hf
  refine ⟨hV.1.add hSmooth, ?_, ?_⟩
  · intro z hz v a0 b0
    simp only [add_apply, liftedOriginalBracketCoefficient_apply,
      inner_add_left, inner_add_right]
    have h0 := hV.2.1 z hz v a0 b0
    have h1 := native_model_bracket_left_is_skew (f z (fun _ => v)) a0 b0
    linarith
  · intro T hT z v
    have h0 := hV.2.2 T hT z v
    have h1 := actual_affine_native_cover_derivative_reads_same_commutator
      E J Aref Dref a D C T hT z v
    have hL : ASDAdjoint.localLift E C T z.val =
        C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)) := by
      unfold ASDAdjoint.localLift
      rw [dite_eq_left z.property]
    simp only [add_apply, liftedOriginalBracketCoefficient_apply]
    rw [← add_assoc, h0, hRead z (fun _ => v), hL]
    exact h1.symm

private def recoveredNativeContinuousAlternatingTwo
    (F : E4 [×2]→L[ℝ] Ad) (hF : ∀ u : E4, F ![u,u] = 0) : Ω₂ where
  toContinuousMultilinearMap := F
  map_eq_zero_of_eq' v := by
    intro i j he hn
    have h : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact (hn rfl).elim
      · exact he
      · exact he.symm
      · exact (hn rfl).elim
    have t : v = ![v 0,v 0] := by
      funext k
      fin_cases k
      · rfl
      · exact h.symm
    rw [t]
    exact hF (v 0)

private theorem smooth_recovered_native_continuous_alternating_two
    (U : Set E4) (F : E4 → (E4 [×2]→L[ℝ] Ad)) (hF : ContDiffOn ℝ ∞ F U)
    (hDiag : ∀ z u, F z ![u,u] = 0) :
    ContDiffOn ℝ ∞ (fun z => recoveredNativeContinuousAlternatingTwo (F z) (hDiag z)) U := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let T : E4 → Ω₂ := fun z => recoveredNativeContinuousAlternatingTwo (F z) (hDiag z)
  let L : Ω₂ →ₗ[ℝ] ((Fin 4 × Fin 4) → Ad) :=
    { toFun := fun f i => f ![B i.1,B i.2]
      map_add' := by intros; funext i; rfl
      map_smul' := by intros; funext i; rfl }
  have hL : Function.Injective L := by
    intro x y h
    apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => B)
    intro i
    have hVec : (fun k : Fin 2 => B (i k)) = ![B (i 0),B (i 1)] := by
      funext k
      fin_cases k <;> rfl
    change x (fun k => B (i k)) = y (fun k => B (i k))
    rw [hVec]
    exact congrFun h (i 0,i 1)
  obtain ⟨r,hr⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  let D := r.toContinuousLinearMap
  have hMono : ContDiffOn ℝ ∞ (fun z => L (T z)) U := by
    apply contDiffOn_pi.2
    intro i
    change ContDiffOn ℝ ∞ (fun z => F z ![B i.1,B i.2]) U
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E4) Ad
      ![B i.1,B i.2]).contDiff.comp_contDiffOn hF
  have hRet : (fun z => D (L (T z))) = T := by
    funext z
    exact congrArg (fun A : Ω₂ →ₗ[ℝ] Ω₂ => A (T z)) hr
  change ContDiffOn ℝ ∞ T U
  rw [← hRet]
  have hDr : ContDiff ℝ ∞ (fun w : ((Fin 4 × Fin 4) → Ad) => r w) := by
    first
    | exact r.contDiff
    | exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (Fin 4 × Fin 4) → Ad)
        (F := Ω₂) (n := (∞ : ℕ∞ω)) r.toContinuousLinearMap
    | exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (Fin 4 × Fin 4) → Ad)
        (F := Ω₂) (n := (∞ : ℕ∞ω))
        { toLinearMap := r, cont := r.continuous_of_finiteDimensional }
  change ContDiffOn ℝ ∞ (fun z => r (L (T z))) U
  exact hDr.comp_contDiffOn hMono

set_option maxHeartbeats 7000000 in
theorem each_original_unweighted_core_supplies_its_actual_smooth_cover_curvature
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
    (a : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle)
    (hA : A.val.val = ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) a)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (s : Completion.Surface d) :
    let G := S.completion
    let E := S.bundle
    let C := S.atlas.charts s
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := ASDGeometry.uniformizingSource G ν C.chart
    ∃ (f : E4 → Ω₁) (F : E4 → Ω₂),
      ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ F U ∧
      (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (w : Fin 1 → E4), f z.val w =
        C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (w i)))) ∧
      ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (w : Fin 2 → E4), F z.val w =
        C.fiberIsometry z (FA (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (w i))) := by
  let G := S.completion
  let E := S.bundle
  let C := S.atlas.charts s
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  dsimp only
  obtain ⟨f,hf,hRead,_⟩ := a.property s
  obtain ⟨V,gc,hV,hMetric,_⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  let D := NativeAdjointConnectionConstruction.nativeAdjointConnection E S.adjoint A
  have hAffine : A.val.val = ASDAdjoint.addToConnection E S.reference.val.val a.val.val := by
    have hCore : ASDClosedGraph.coreDifference S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order (fun _ => 1) a = a.val.val := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      change (1 : ℝ) • (a.val.val q) v = (a.val.val q) v
      exact one_smul ℝ _
    refine hA.trans ?_
    unfold ASDClosedGraph.coreConnection
    rw [hCore]
  let B := fun z => V z + liftedOriginalBracketCoefficient (f z)
  have hB : ASDAdjoint.CoverConnectionCondition E C S.adjoint A.val.val D B :=
    actual_affine_connection_has_same_smooth_native_cover_coefficient
      E S.adjoint S.reference.val.val S.nativeAdjoint a.val.val A.val.val D hAffine C V hV f hf hRead
  obtain ⟨F,hF,hDiag,hFRead⟩ :=
    original_curvature_has_smooth_cover_lift E S.adjoint S.metricData.metric gc A D FA hFA C B hB hMetric
  exact ⟨f,fun z => recoveredNativeContinuousAlternatingTwo (F z) (hDiag z),hf,
    smooth_recovered_native_continuous_alternating_two _ F hF hDiag,hRead,hFRead⟩

/-- Bare bounded-stage contract: common cover data read this actual
unweighted core and its own curvature. It imposes no extension hypothesis
other than the original core membership; the true F smooth lift is an output. -/
def ExpectedB2832BoundedOriginalCoreCurvatureCover : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
    (a : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle),
    A.val.val = ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) a →
    ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
    ∀ (s : Completion.Surface d),
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      ∃ (g : Model 4 → (Model 4 [×1]→L[ℝ] ASDAdjoint.AdjointModel))
        (H : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointModel)),
        ContDiffOn ℝ ∞ g U ∧ ContDiffOn ℝ ∞ H U ∧
        (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (w : Fin 1 → Model 4), g z.val w =
          C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (w i)))) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (w : Fin 2 → Model 4), H z.val w =
          C.fiberIsometry z (FA (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (w i)))

theorem b2832_bounded_exact_original_core_native_cover_curvature :
    ExpectedB2832BoundedOriginalCoreCurvatureCover.{u} :=
  @each_original_unweighted_core_supplies_its_actual_smooth_cover_curvature.{u}


/- B2832 same actual ordered coefficient bridge, prepared independently of the
   native affine-support diagnostic. Imports and closures are spelled in the
   composed main, not here. -/
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open private bundle bundle_basis basis_ext from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges
open private nativeRealFormCoordinateLinear native_real_form_coordinate_linear_is_injective from
  KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open private nativeMatrixOnEnd nativeMatrixOnEnd_value nativeMatrixOnEnd_mul
  nativeModelFiberBasis nativeFrameConjugate_matrix_reads_same_basis
  originalInverseChart originalNativeFrameOpen_open originalNativeMatrixColumn_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private actualFrame frameSet gamma gammaForm original_connection_frame_formula
  smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameCoefficient from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

private abbrev Rank2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev RankThree := E4 [⋀^Fin 3]→L[ℝ] ℂ
private abbrev AltReal := E4 [⋀^Fin 3]→L[ℝ] ℝ
private abbrev e4 (i : Fin 4) : E4 := EuclideanSpace.single i 1

private def nativeOrbifoldAdjointMatrix : Ad →L[ℝ] Rank2 :=
  nativeMatrixOnEnd.comp (ASDAdjoint.AdjointFiber.endInclusion SU2Model)

private theorem nativeOrbifoldAdjointMatrix_value (a : Ad) :
    nativeOrbifoldAdjointMatrix a = nativeMatrixOnEnd (ASDAdjoint.AdjointFiber.toEnd SU2Model a) := rfl

private def actualRelativeCycle
    (P : Fin 4 → Rank2) (Q : Fin 4 → Fin 4 → Rank2) (i j k : Fin 4) : Rank2 :=
  P i * Q j k + P j * Q k i + P k * Q i j

private def actualRelativePairPolynomial
    (P : Fin 4 → Rank2) (FA FB : Fin 4 → Fin 4 → Rank2) (i j k : Fin 4) : ℂ :=
  Matrix.trace (actualRelativeCycle P (fun v w =>
    FA v w + FB v w - (1/3 : ℂ) • (P v * P w - P w * P v)) i j k)

private theorem actual_relative_cycle_swaps01
    (P : Fin 4 → Rank2) (Q : Fin 4 → Fin 4 → Rank2)
    (hQ : ∀ i j, Q i j = -Q j i) (i j k : Fin 4) :
    actualRelativeCycle P Q i j k = -actualRelativeCycle P Q j i k := by
  unfold actualRelativeCycle
  conv_rhs => rw [hQ i k, hQ k j, hQ j i]
  simp only [mul_neg]
  abel

private theorem actual_relative_cycle_swaps12
    (P : Fin 4 → Rank2) (Q : Fin 4 → Fin 4 → Rank2)
    (hQ : ∀ i j, Q i j = -Q j i) (i j k : Fin 4) :
    actualRelativeCycle P Q i j k = -actualRelativeCycle P Q i k j := by
  unfold actualRelativeCycle
  conv_rhs => rw [hQ k j, hQ j i, hQ i k]
  simp only [mul_neg]
  abel

private theorem actual_two_curvatures_minus_relative_square_swaps
    (P : Fin 4 → Rank2) (F H : Fin 4 → Fin 4 → Rank2)
    (hF : ∀ i j, F i j = -F j i) (hH : ∀ i j, H i j = -H j i) (i j : Fin 4) :
    F i j + H i j - (1/3 : ℂ) • (P i * P j - P j * P i) =
      -(F j i + H j i - (1/3 : ℂ) • (P j * P i - P i * P j)) := by
  conv_lhs => rw [hF i j,hH i j]
  simp only [smul_sub]
  abel

private theorem actual_relative_pair_poly_swap01
    (P : Fin 4 → Rank2) (F H : Fin 4 → Fin 4 → Rank2)
    (hF : ∀ i j, F i j = -F j i) (hH : ∀ i j, H i j = -H j i) :
    ∀ i j k, actualRelativePairPolynomial P F H i j k =
      -actualRelativePairPolynomial P F H j i k := by
  intro i j k
  unfold actualRelativePairPolynomial
  rw [actual_relative_cycle_swaps01 P _ (actual_two_curvatures_minus_relative_square_swaps P F H hF hH),
    Matrix.trace_neg]

private theorem actual_relative_pair_poly_swap12
    (P : Fin 4 → Rank2) (F H : Fin 4 → Fin 4 → Rank2)
    (hF : ∀ i j, F i j = -F j i) (hH : ∀ i j, H i j = -H j i) :
    ∀ i j k, actualRelativePairPolynomial P F H i j k =
      -actualRelativePairPolynomial P F H i k j := by
  intro i j k
  unfold actualRelativePairPolynomial
  rw [actual_relative_cycle_swaps12 P _ (actual_two_curvatures_minus_relative_square_swaps P F H hF hH),
    Matrix.trace_neg]

private def actualRelativePolynomialForm
    (P : Fin 4 → Rank2) (F H : Fin 4 → Fin 4 → Rank2)
    (hF : ∀ i j, F i j = -F j i) (hH : ∀ i j, H i j = -H j i) : RankThree :=
  bundle (actualRelativePairPolynomial P F H)
    (actual_relative_pair_poly_swap01 P F H hF hH)
    (actual_relative_pair_poly_swap12 P F H hF hH)

private theorem actual_relative_polynomial_form_basis
    (P : Fin 4 → Rank2) (F H : Fin 4 → Fin 4 → Rank2)
    (hF : ∀ i j, F i j = -F j i) (hH : ∀ i j, H i j = -H j i) (i j k : Fin 4) :
    actualRelativePolynomialForm P F H hF hH ![e4 i,e4 j,e4 k] =
      actualRelativePairPolynomial P F H i j k :=
  bundle_basis _ _ _ i j k

private theorem actualRankCurvaturePolynomial_compat
    (A B : RankForm) (x : E4) (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) (i j k : Fin 4) :
    nativeTwoFrameRelativeForm A B x ![e4 i,e4 j,e4 k] =
      actualRelativePairPolynomial (fun l => A l x - B l x)
        (fun l m => rank_curv A l m x) (fun l m => rank_curv B l m x) i j k := by
  unfold nativeTwoFrameRelativeForm
  rw [(Classical.choose_spec the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).1]
  let P : Fin 4 → Rank2 := fun l => A l x - B l x
  let a : RankForm := fun l y => A l y - B l y
  let D : Fin 4 → Fin 4 → Rank2 := fun l m =>
    fderiv ℝ (a m) x (e4 l) - fderiv ℝ (a l) x (e4 m) +
      B l x * P m - P m * B l x - B m x * P l + P l * B m x
  let Q : Fin 4 → Fin 4 → Rank2 := fun l m => P l * P m - P m * P l
  have hCov (l m : Fin 4) : rank_curv A l m x + rank_curv B l m x - (1/3 : ℂ) • Q l m =
      2 • rank_curv B l m x + D l m + (2/3 : ℂ) • Q l m := by
    have h₁ : fderiv ℝ (fun y => A m y - B m y) x =
        fderiv ℝ (A m) x - fderiv ℝ (B m) x := fderiv_sub (hA m) (hB m)
    have h₂ : fderiv ℝ (fun y => A l y - B l y) x =
        fderiv ℝ (A l) x - fderiv ℝ (B l) x := fderiv_sub (hA l) (hB l)
    have h : rank_curv A l m x = rank_curv B l m x + D l m + Q l m := by
      dsimp [rank_curv, D,Q,a,P]
      rw [h₁,h₂]
      have he (i : Fin 4) : rbasis i = e4 i := rfl
      simp only [he,sub_apply]
      noncomm_ring
    rw [h]
    have hQ : Q l m - (1/3 : ℂ) • Q l m = (2/3 : ℂ) • Q l m := by
      calc
        _ = ((1 : ℂ) - (1/3 : ℂ)) • Q l m := by rw [sub_smul, one_smul]
        _ = _ := by norm_num
    calc
      _ = 2 • rank_curv B l m x + D l m + (Q l m - (1/3 : ℂ) • Q l m) := by abel
      _ = _ := by rw [hQ]
  change Matrix.trace (2 • actualRelativeCycle P (fun l m => rank_curv B l m x) i j k +
    actualRelativeCycle P D i j k + (2/3 : ℂ) • actualRelativeCycle P Q i j k) = _
  unfold actualRelativePairPolynomial
  have hQ' : (fun l m =>
      rank_curv A l m x + rank_curv B l m x - (1/3 : ℂ) • (P l * P m - P m * P l)) =
      (fun l m => 2 • rank_curv B l m x + D l m + (2/3 : ℂ) • Q l m) :=
    funext (fun l => funext (hCov l))
  rw [hQ']
  unfold actualRelativeCycle
  congr 1
  simp only [mul_add, mul_smul_comm, mul_nsmul, nsmul_add, smul_add]
  abel

private theorem alternate_two_end_values {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : E4 [⋀^Fin 2]→L[ℝ] W) (v w : E4) : F ![v,w] = -F ![w,v] := by
  have he : ![v,w] = (fun i => (![w,v] : Fin 2 → E4) ((Equiv.swap 0 1) i)) := by
    funext i
    fin_cases i <;> simp
  rw [he]
  exact F.map_swap (v := ![w,v]) (i := 0) (j := 1) (by decide)

private abbrev liftOne (a b : E4 → Ω₁) (x : E4) (i : Fin 4) : Rank2 :=
  nativeOrbifoldAdjointMatrix (a x (fun _ => e4 i) - b x (fun _ => e4 i))

private abbrev liftTwo (F : E4 → Ω₂) (x : E4) (i j : Fin 4) : Rank2 :=
  nativeOrbifoldAdjointMatrix (F x ![e4 i,e4 j])

private theorem lift_two_is_skew (F : E4 → Ω₂) (x : E4) (i j : Fin 4) :
    liftTwo F x i j = -liftTwo F x j i := by
  unfold liftTwo
  rw [alternate_two_end_values, map_neg]

private def liftedRelativeCorePolynomialForm
    (a b : E4 → Ω₁) (FA FB : E4 → Ω₂) (x : E4) : AltReal :=
  nativeRelativeRealNormalization.compContinuousAlternatingMap
    (actualRelativePolynomialForm (liftOne a b x) (liftTwo FA x) (liftTwo FB x)
      (lift_two_is_skew FA x) (lift_two_is_skew FB x))

private theorem liftedRelativeCorePolynomialForm_basis
    (a b : E4 → Ω₁) (FA FB : E4 → Ω₂) (x : E4) (i j k : Fin 4) :
    liftedRelativeCorePolynomialForm a b FA FB x ![e4 i,e4 j,e4 k] =
      nativeRelativeRealNormalization
        (actualRelativePairPolynomial (liftOne a b x) (liftTwo FA x) (liftTwo FB x) i j k) := by
  change nativeRelativeRealNormalization
    (actualRelativePolynomialForm (liftOne a b x) (liftTwo FA x) (liftTwo FB x)
      (lift_two_is_skew FA x) (lift_two_is_skew FB x) ![e4 i,e4 j,e4 k]) = _
  rw [actual_relative_polynomial_form_basis]

private theorem liftedRelativeCorePolynomialForm_smooth
    (a b : E4 → Ω₁) (FA FB : E4 → Ω₂) (U : Set E4)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hFA : ContDiffOn ℝ ∞ FA U) (hFB : ContDiffOn ℝ ∞ FB U) :
    ContDiffOn ℝ ∞ (liftedRelativeCorePolynomialForm a b FA FB) U := by
  let C := nativeRealFormCoordinateLinear
  obtain ⟨rev,hrev⟩ := C.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 native_real_form_coordinate_linear_is_injective)
  let D := rev.toContinuousLinearMap
  have hOne (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => liftOne a b x i) U :=
    nativeOrbifoldAdjointMatrix.contDiff.comp_contDiffOn
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E4) Ad (fun _ => e4 i)).contDiff.comp_contDiffOn ha).sub
       ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E4) Ad (fun _ => e4 i)).contDiff.comp_contDiffOn hb))
  have hTwo (F : E4 → Ω₂) (hF : ContDiffOn ℝ ∞ F U) (i j : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => liftTwo F x i j) U := by
    let ev : Ω₂ →L[ℝ] Ad := ContinuousAlternatingMap.apply ℝ E4 Ad ![e4 i,e4 j]
    have hc : ContDiffOn ℝ ∞ ((ev : Ω₂ → Ad) ∘ F) U :=
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Ω₂) (F := Ad) (n := (∞ : ℕ∞ω)) ev).comp_contDiffOn hF
    have he : ((ev : Ω₂ → Ad) ∘ F) = (fun x => F x ![e4 i,e4 j]) := rfl
    rw [he] at hc
    exact nativeOrbifoldAdjointMatrix.contDiff.comp_contDiffOn hc
  have hMat {A B : E4 → Rank2} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) :
      ContDiffOn ℝ ∞ (fun x => A x * B x) U := by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro j
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum (fun k _ => ((contDiffOn_pi.1 ((contDiffOn_pi.1 hA) i)) k).mul
      ((contDiffOn_pi.1 ((contDiffOn_pi.1 hB) k)) j))
  have hSec (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => liftTwo FA x i j + liftTwo FB x i j -
      (1/3 : ℂ) • (liftOne a b x i * liftOne a b x j - liftOne a b x j * liftOne a b x i)) U := by
    let R : Rank2 →L[ℝ] Rank2 := (1/3 : ℂ) • ContinuousLinearMap.id ℝ Rank2
    exact ((hTwo FA hFA i j).add (hTwo FB hFB i j)).sub
      ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Rank2) (F := Rank2) (n := (∞ : ℕ∞ω)) R).comp_contDiffOn
        ((hMat (hOne i) (hOne j)).sub (hMat (hOne j) (hOne i))))
  have hMono : ContDiffOn ℝ ∞ (fun x => C (liftedRelativeCorePolynomialForm a b FA FB x)) U := by
    apply contDiffOn_pi.2
    rintro ⟨i,j,k⟩
    change ContDiffOn ℝ ∞ (fun x => liftedRelativeCorePolynomialForm a b FA FB x ![e4 i,e4 j,e4 k]) U
    simp_rw [liftedRelativeCorePolynomialForm_basis]
    apply nativeRelativeRealNormalization.contDiff.comp_contDiffOn
    let tr : Rank2 →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
    exact tr.contDiff.comp_contDiffOn (((hMat (hOne i) (hSec j k)).add
      (hMat (hOne j) (hSec k i))).add (hMat (hOne k) (hSec i j)))
  have hRet : (fun x => D (C (liftedRelativeCorePolynomialForm a b FA FB x))) =
      liftedRelativeCorePolynomialForm a b FA FB := by
    funext x
    exact congrArg (fun L : AltReal →ₗ[ℝ] AltReal => L (liftedRelativeCorePolynomialForm a b FA FB x)) hrev
  rw [← hRet]
  exact D.contDiff.comp_contDiffOn hMono


open private pullOne pullTwo pullThree pullTwo_sub pull_comm cyclic_pull
  trace_pullThree bundle_value tripleSum from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges

private theorem relative_polynomial_pulls_from_actual_slots
    (L : Fin 4 → Fin 4 → ℝ) (P : Fin 4 → Rank2) (F H : Fin 4 → Fin 4 → Rank2)
    (i j k : Fin 4) :
    actualRelativePairPolynomial (pullOne L P) (pullTwo L F) (pullTwo L H) i j k =
      pullThree L (actualRelativePairPolynomial P F H) i j k := by
  let Q : Fin 4 → Fin 4 → Rank2 := fun a b => F a b + H a b -
    (1/3 : ℂ) • (P a * P b - P b * P a)
  have hTerm (i j : Fin 4) : pullTwo L F i j + pullTwo L H i j -
      (1/3 : ℂ) • (pullOne L P i * pullOne L P j - pullOne L P j * pullOne L P i) =
      pullTwo L Q i j := by
    rw [pull_comm]
    have hScale : (1/3 : ℂ) • pullTwo L (fun r t => P r * P t - P t * P r) i j =
        pullTwo L (fun r t => (1/3 : ℂ) • (P r * P t - P t * P r)) i j := by
      simp only [pullTwo,Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
      exact smul_comm (1/3 : ℂ) (L i r * L j t) (P r * P t - P t * P r)
    rw [hScale]
    simp only [pullTwo,Q,smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  change Matrix.trace (actualRelativeCycle (pullOne L P)
      (fun i j => pullTwo L F i j + pullTwo L H i j -
        (1/3 : ℂ) • (pullOne L P i * pullOne L P j - pullOne L P j * pullOne L P i))
      i j k) = _
  rw [show (fun i j => pullTwo L F i j + pullTwo L H i j -
        (1/3 : ℂ) • (pullOne L P i * pullOne L P j - pullOne L P j * pullOne L P i)) =
      pullTwo L Q from funext (fun i => funext (hTerm i))]
  change Matrix.trace (KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate.actualRelativeCycle
    (pullOne L P) (pullTwo L Q) i j k) = _
  unfold actualRelativeCycle
  rw [show (pullOne L P i * pullTwo L Q j k + pullOne L P j * pullTwo L Q k i +
      pullOne L P k * pullTwo L Q i j) =
     pullThree L (actualRelativeCycle P Q) i j k from cyclic_pull L P Q i j k, trace_pullThree]
  rfl

private theorem actual_model_four_basis_sum (v : E4) : (∑ i, v i • e4 i) = v := by
  convert (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v using 1
  simp [e4,EuclideanSpace.basisFun_apply]

private theorem actual_pull_one_reads_linear_row
    (P : E4 →L[ℝ] Rank2) (v : E4) :
    P v = ∑ i : Fin 4, v i • P (e4 i) := by
  calc
    _ = P (∑ i : Fin 4, v i • e4 i) := congrArg P (actual_model_four_basis_sum v).symm
    _ = _ := by simp only [map_sum,map_smul]

private theorem actual_pull_two_reads_bilinear_row
    (Q : E4 →L[ℝ] E4 →L[ℝ] Rank2) (u v : E4) :
    Q u v = ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) • Q (e4 i) (e4 j) := by
  calc
    _ = Q (∑ i : Fin 4, u i • e4 i) (∑ j : Fin 4, v j • e4 j) := by
      rw [actual_model_four_basis_sum,actual_model_four_basis_sum]
    _ = _ := by
      simp only [map_sum,map_smul,sum_apply,ContinuousLinearMap.smul_apply,
        Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]

private def actual_two_slot_linear_bilinear
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (F : V [⋀^Fin 2]→L[ℝ] W) :
    V →L[ℝ] V →L[ℝ] W :=
  ((continuousMultilinearCurryFin1 ℝ V W).toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (1+1) => V) W) F.toContinuousMultilinearMap)

private theorem actual_two_slot_linear_bilinear_apply
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (F : V [⋀^Fin 2]→L[ℝ] W) (u v : V) :
    actual_two_slot_linear_bilinear F u v = F ![u,v] := by
  change (continuousMultilinearCurryFin1 ℝ V W)
    (F.toContinuousMultilinearMap.curryLeft u) v = _
  rw [continuousMultilinearCurryFin1_apply,ContinuousMultilinearMap.curryLeft_apply]
  change F.toContinuousMultilinearMap _ = F.toContinuousMultilinearMap ![u,v]
  have he : (Fin.cons u (Fin.snoc (0 : Fin 0 → V) v) : Fin 2 → V) = ![u,v] := by
    funext i
    fin_cases i <;> simp
  rw [he]

private theorem genuine_alternating_relative_polynomial_reads_all_actual_vectors
    (P : E4 →L[ℝ] Rank2) (F H : E4 →L[ℝ] E4 →L[ℝ] Rank2)
    (hF : ∀ i j : Fin 4, F (e4 i) (e4 j) = -F (e4 j) (e4 i))
    (hH : ∀ i j : Fin 4, H (e4 i) (e4 j) = -H (e4 j) (e4 i))
    (v : Fin 3 → E4) :
    actualRelativePolynomialForm (fun i => P (e4 i)) (fun i j => F (e4 i) (e4 j))
        (fun i j => H (e4 i) (e4 j)) hF hH v =
      actualRelativePairPolynomial (fun i => P (v (if i=0 then 0 else if i=1 then 1 else 2)))
        (fun i j => F (v (if i=0 then 0 else if i=1 then 1 else 2)) (v (if j=0 then 0 else if j=1 then 1 else 2)))
        (fun i j => H (v (if i=0 then 0 else if i=1 then 1 else 2)) (v (if j=0 then 0 else if j=1 then 1 else 2)))
        0 1 2 := by
  let w (i : Fin 4) : E4 := v (if i=0 then 0 else if i=1 then 1 else 2)
  let L (i j : Fin 4) := w i j
  have hP (i : Fin 4) : P (w i) = pullOne L (fun j => P (e4 j)) i :=
    actual_pull_one_reads_linear_row P (w i)
  have hF' (i j : Fin 4) : F (w i) (w j) = pullTwo L (fun a b => F (e4 a) (e4 b)) i j :=
    actual_pull_two_reads_bilinear_row F (w i) (w j)
  have hH' (i j : Fin 4) : H (w i) (w j) = pullTwo L (fun a b => H (e4 a) (e4 b)) i j :=
    actual_pull_two_reads_bilinear_row H (w i) (w j)
  unfold actualRelativePolynomialForm
  rw [bundle_value]
  change _ = actualRelativePairPolynomial (fun i => P (w i)) (fun i j => F (w i) (w j))
    (fun i j => H (w i) (w j)) 0 1 2
  simp_rw [hP,hF',hH',relative_polynomial_pulls_from_actual_slots]
  rfl

section MatrixBasisNatural
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

private def putIntrinsicFiberIntoOrderedMatrix (o : Module.Basis (Fin 2) ℂ W)
    (X : ASDAdjoint.AdjointFiber W) : Rank2 :=
  LinearMap.toMatrix o o (ASDAdjoint.AdjointFiber.toEnd W X).toLinearMap

private def readIntrinsicRelativePolynomial
    (P : Fin 4 → ASDAdjoint.AdjointFiber W) (F H : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber W)
    (i j k : Fin 4) : ℂ :=
  let C := fun a => (ASDAdjoint.AdjointFiber.toEnd W (P a)).toLinearMap
  let D := fun a b =>
    (ASDAdjoint.AdjointFiber.toEnd W (F a b)).toLinearMap +
    (ASDAdjoint.AdjointFiber.toEnd W (H a b)).toLinearMap -
      (1/3 : ℂ) • (C a * C b - C b * C a)
  LinearMap.trace ℂ W (C i * D j k + C j * D k i + C k * D i j)

private theorem intrinsic_relative_trace_does_not_depend_on_rank_two_basis
    (o : Module.Basis (Fin 2) ℂ W)
    (P : Fin 4 → ASDAdjoint.AdjointFiber W) (F H : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber W)
    (i j k : Fin 4) :
    actualRelativePairPolynomial (putIntrinsicFiberIntoOrderedMatrix o ∘ P)
        (fun a b => putIntrinsicFiberIntoOrderedMatrix o (F a b))
        (fun a b => putIntrinsicFiberIntoOrderedMatrix o (H a b)) i j k =
      readIntrinsicRelativePolynomial P F H i j k := by
  unfold readIntrinsicRelativePolynomial
  rw [LinearMap.trace_eq_matrix_trace ℂ o]
  unfold actualRelativePairPolynomial actualRelativeCycle putIntrinsicFiberIntoOrderedMatrix
  simp only [Function.comp_apply, map_add, map_sub, LinearMap.toMatrix_mul, map_smul]

private theorem native_rank_matrix_from_its_true_unitary_frame
    (U : W ≃ₗᵢ[ℂ] SU2Model) (X : ASDAdjoint.AdjointFiber W) :
    let o := nativeModelFiberBasis.map U.symm
    putIntrinsicFiberIntoOrderedMatrix o.toBasis X =
      nativeMatrixOnEnd (U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd W X)) := by
  dsimp only
  unfold putIntrinsicFiberIntoOrderedMatrix
  let D : ASDAdjoint.EndModel := U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd W X)
  have hm := nativeFrameConjugate_matrix_reads_same_basis U D
  rw [← hm]
  have h0 : U.symm.conjStarAlgEquiv D = ASDAdjoint.AdjointFiber.toEnd W X := by
    apply ContinuousLinearMap.ext
    intro v
    change U.symm (U (ASDAdjoint.AdjointFiber.toEnd W X (U.symm (U v)))) =
      ASDAdjoint.AdjointFiber.toEnd W X v
    simp only [LinearIsometryEquiv.symm_apply_apply]
  rw [h0]

end MatrixBasisNatural


/- B2832 compact norm calibration in the very same smooth physical cover metric.
   This supplies the last-slot estimate needed by the original B2829 consumer. -/

private theorem underlying_original_cover_metric_quadratic_positive
    (gc : SmoothMetric (n := 4) E4) (z v : E4) (hv : v ≠ 0) :
    0 < originalCoverMetricLinear gc z v v := by
  let e := PhysicalTangentMetric.PhysicalTangent.toNative gc z
  let w := e.symm ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  have hw : w ≠ 0 := by
    intro h
    apply hv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective
    apply e.symm.injective
    simpa only [map_zero] using h
  rw [original_cover_metric_linear_value, ← PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g]
  exact pow_pos (norm_pos_iff.mpr hw) _

private theorem compact_original_cover_metric_controls_ordinary_vector_norm
    (gc : SmoothMetric (n := 4) E4) (Q : Set E4) (hQ : IsCompact Q) :
    ∃ η : ℝ, 0 < η ∧
      ∀ z ∈ Q, ∀ v : E4, ‖v‖ ≤ (Real.sqrt η)⁻¹ *
        Real.sqrt (originalCoverMetricLinear gc z v v) := by
  classical
  by_cases hne : Q.Nonempty
  · let X := Q ×ˢ Metric.sphere (0 : E4) 1
    have hK : IsCompact X := hQ.prod (isCompact_sphere _ _)
    have hx : X.Nonempty := hne.prod ⟨e4 0,by
      rw [Metric.mem_sphere,dist_zero_right]
      simp [e4]⟩
    let h : E4 × E4 → ℝ := fun x => originalCoverMetricLinear gc x.1 x.2 x.2
    have hc : Continuous h :=
      (((original_cover_metric_linear_smooth gc).continuous.comp continuous_fst).clm_apply
        continuous_snd).clm_apply continuous_snd
    obtain ⟨t,ht,htMin⟩ := hK.exists_isMinOn hx hc.continuousOn
    have htn : ‖t.2‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using ht.2
    have ht0 : t.2 ≠ 0 := by
      intro hz
      simp [hz] at htn
    have hp : 0 < h t := underlying_original_cover_metric_quadratic_positive gc t.1 t.2 ht0
    refine ⟨h t,hp,?_⟩
    intro z hz v
    by_cases hv : v = 0
    · simp only [hv,norm_zero,map_zero,ContinuousLinearMap.zero_apply,Real.sqrt_zero,mul_zero,le_rfl]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := by
        simp [u,norm_smul,abs_of_pos hnv,ne_of_gt hnv]
      have hZu : (z,u) ∈ X := ⟨hz,by simpa only [Metric.mem_sphere,dist_zero_right] using hu⟩
      have hLower := htMin hZu
      have hvScale : v = ‖v‖ • u := by
        simp [u,smul_smul,ne_of_gt hnv]
      have hPow : (h t) * ‖v‖^2 ≤ originalCoverMetricLinear gc z v v := by
        calc
          _ ≤ (h (z,u)) * ‖v‖^2 := mul_le_mul_of_nonneg_right hLower (sq_nonneg _)
          _ = _ := by
            change originalCoverMetricLinear gc z u u * ‖v‖^2 = _
            conv_rhs => rw [hvScale]
            simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
            ring
      have hSqrt : Real.sqrt (h t) * ‖v‖ ≤ Real.sqrt (originalCoverMetricLinear gc z v v) := by
        rw [← Real.sqrt_sq hnv.le,← Real.sqrt_mul hp.le]
        exact Real.sqrt_le_sqrt hPow
      calc
        ‖v‖ = (Real.sqrt (h t))⁻¹ * (Real.sqrt (h t) * ‖v‖) := by
          rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 hp).ne',one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hSqrt (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · exact ⟨1,zero_lt_one,fun z hz => (hne ⟨z,hz⟩).elim⟩

private theorem compact_native_lift_controls_real_transgression_last_slot
    (gc : SmoothMetric (n := 4) E4)
    (Q U : Set E4) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (T : E4 → AltReal) (hT : ContDiffOn ℝ ∞ T U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Q, ∀ w : E4,
      |T z ![e4 0,e4 1,w]| ≤ M * Real.sqrt (originalCoverMetricLinear gc z w w) := by
  obtain ⟨ε,hε,hLower⟩ := compact_original_cover_metric_controls_ordinary_vector_norm gc Q hQ
  obtain ⟨b,hb⟩ := hQ.bddAbove_image (hT.continuousOn.norm.mono hQU)
  let M := max b 0 * (Real.sqrt ε)⁻¹
  have h0 : 0 ≤ max b 0 := le_max_right _ _
  refine ⟨M,mul_nonneg h0 (inv_nonneg.mpr (Real.sqrt_nonneg _)),?_⟩
  intro z hz w
  have hTz : ‖T z‖ ≤ max b 0 := (hb ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  have hn0 : ‖e4 0‖ = 1 := by simp [e4]
  have hn1 : ‖e4 1‖ = 1 := by simp [e4]
  calc
    _ ≤ ‖T z‖ * (∏ i : Fin 3, ‖(![e4 0,e4 1,w] : Fin 3 → E4) i‖) :=
      (T z).le_opNorm _
    _ = ‖T z‖ * ‖w‖ := by simp [Fin.prod_univ_three,hn0,hn1]
    _ ≤ max b 0 * ‖w‖ := mul_le_mul_of_nonneg_right hTz (norm_nonneg _)
    _ ≤ M * Real.sqrt (originalCoverMetricLinear gc z w w) := by
      unfold M
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLower z hz w) h0


/- Actual native difference of two independently chosen smooth connections at the
   same physical point. No smoothness of either raw reference matrix on the cut
   at r=0 is used. -/
open private frameSet_self from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private actual_intrinsic_curvature_two_vectors_from_one_native_frame
  originalInverseChart_smooth_on_actual_frame originalInverseChart_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private actual_curvature_reads_same_reference_chart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private chartFrame_matches_real_derivative_column from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport

private theorem actual_native_frame_delta_reads_the_core_difference
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (A B : ASDConfiguration.SmoothSU2Connection E)
    (Aref : E.NativeConnection) (a b : ASDAdjoint.CovariantTensor E 1)
    (hA : A.val.val = ASDAdjoint.addToConnection E Aref a)
    (hB : B.val.val = ASDAdjoint.addToConnection E Aref b)
    (c q : ASDGeometry.Complement G) (hq : q ∈ frameSet E c)
    (v : TangentSpace (𝓡 4) q) :
    gammaForm E A c q v - gammaForm E B c q v =
      (actualFrame E c q).conjStarAlgEquiv
        (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v) - b q (fun _ => v))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := ASDAdjoint.fiberCompleteSpace E
  let U := actualFrame E c q
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨σ,hσ,hσx⟩ := smoothOriginalSection_surjective_at E q (U.symm x)
  have hu : U (σ q) = x := by rw [hσx,U.apply_symm_apply]
  have hcA := original_connection_frame_formula E A c q hq σ hσ.contMDiffOn v
  have hcB := original_connection_frame_formula E B c q hq σ hσ.contMDiffOn v
  let dσ := mvfderiv (𝓡 4) (fun p => actualFrame E c p (σ p)) q v
  change U (A.val.val σ q v) = dσ + gamma E A c q v (U (σ q)) at hcA
  change U (B.val.val σ q v) = dσ + gamma E B c q v (U (σ q)) at hcB
  rw [hu] at hcA hcB
  change gamma E A c q v x - gamma E B c q v x =
    U (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v) - b q (fun _ => v)) (U.symm x))
  calc
    _ = U (A.val.val σ q v) - U (B.val.val σ q v) := by
      rw [hcA,hcB]
      abel
    _ = _ := by
      rw [hA,hB,ASDAdjoint.addToConnection_apply,ASDAdjoint.addToConnection_apply]
      rw [hσx]
      change U (Aref σ q v + ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) (U.symm x)) -
        U (Aref σ q v + ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) (U.symm x)) =
        U (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) (U.symm x) -
            ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) (U.symm x))
      simp only [map_add,map_sub]
      abel

private def nativeIntrinsicFiberMatrixLinear
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [FiniteDimensional ℂ W] (o : Module.Basis (Fin 2) ℂ W) :
    ASDAdjoint.AdjointFiber W →L[ℝ] Rank2 :=
  (((LinearMap.toMatrix o o).restrictScalars ℝ).comp
    (((ContinuousLinearMap.coeLM ℂ).restrictScalars ℝ).comp
      (ASDAdjoint.AdjointFiber.endInclusion W).toLinearMap)).toContinuousLinearMap

private theorem nativeIntrinsicFiberMatrixLinear_apply
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [FiniteDimensional ℂ W] (o : Module.Basis (Fin 2) ℂ W) (v : ASDAdjoint.AdjointFiber W) :
    nativeIntrinsicFiberMatrixLinear o v = putIntrinsicFiberIntoOrderedMatrix o v := rfl

private theorem native_full_chart_relative_form_has_its_intrinsic_polynomial
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hA : A.val.val = ASDAdjoint.addToConnection S.bundle S.reference.val.val a)
    (hB : B.val.val = ASDAdjoint.addToConnection S.bundle S.reference.val.val b)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (c : ASDGeometry.Complement S.completion) (x : E4) (hx : x ∈ originalNativeFrameOpen S.bundle c)
    (v : Fin 3 → E4) :
    let E := S.bundle
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let q := originalInverseChart c x
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := ASDAdjoint.fiberCompleteSpace E
    let P := fun i : Fin 4 => v (if i=0 then 0 else if i=1 then 1 else 2)
    let L := originalRelativeNativeChartTangent c x
    originalRelativeNativeChartForm (originalNativeMatrixColumn E A c) (originalNativeMatrixColumn E B c) x v =
      nativeRelativeRealNormalization
        (readIntrinsicRelativePolynomial (fun i => a q (fun _ => L (P i)) - b q (fun _ => L (P i)))
          (fun i j => FA q ![L (P i),L (P j)]) (fun i j => FB q ![L (P i),L (P j)]) 0 1 2) := by
  classical
  let E := S.bundle
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := ASDAdjoint.fiberFiniteDimensional E
  letI := ASDAdjoint.fiberCompleteSpace E
  let q := originalInverseChart c x
  let L := originalRelativeNativeChartTangent c x
  let Uc := actualFrame E c q
  let o := (nativeModelFiberBasis.map Uc.symm).toBasis
  let M := nativeIntrinsicFiberMatrixLinear o
  let P : E4 →L[ℝ] Rank2 := M.comp
    (((continuousMultilinearCurryFin1 ℝ E4 (ASDAdjoint.Fiber E q))
      (a q - b q)).comp L)
  let F2 : E4 [⋀^Fin 2]→L[ℝ] Rank2 :=
    M.compContinuousAlternatingMap ((FA q).compContinuousLinearMap L)
  let H2 : E4 [⋀^Fin 2]→L[ℝ] Rank2 :=
    M.compContinuousAlternatingMap ((FB q).compContinuousLinearMap L)
  let F := actual_two_slot_linear_bilinear F2
  let H := actual_two_slot_linear_bilinear H2
  have hP (u : E4) : P u = putIntrinsicFiberIntoOrderedMatrix o (a q (fun _ => L u) - b q (fun _ => L u)) := by
    change M ((continuousMultilinearCurryFin1 ℝ E4 (ASDAdjoint.Fiber E q)) (a q - b q) (L u)) = _
    rw [continuousMultilinearCurryFin1_apply]
    have hh : Fin.snoc (0 : Fin 0 → E4) (L u) = (fun _ : Fin 1 => L u) := by
      funext j
      fin_cases j
      simp
    rw [hh]
    rfl
  have hF (u w : E4) : F u w = putIntrinsicFiberIntoOrderedMatrix o (FA q ![L u,L w]) := by
    rw [actual_two_slot_linear_bilinear_apply]
    change M (FA q (fun i => L ((![u,w] : Fin 2 → E4) i))) = _
    have hh : (fun i => L ((![u,w] : Fin 2 → E4) i)) = ![L u,L w] := by
      funext i
      fin_cases i <;> rfl
    rw [hh]
    rfl
  have hH (u w : E4) : H u w = putIntrinsicFiberIntoOrderedMatrix o (FB q ![L u,L w]) := by
    rw [actual_two_slot_linear_bilinear_apply]
    change M (FB q (fun i => L ((![u,w] : Fin 2 → E4) i))) = _
    have hh : (fun i => L ((![u,w] : Fin 2 → E4) i)) = ![L u,L w] := by
      funext i
      fin_cases i <;> rfl
    rw [hh]
    rfl
  have hP2 (i : Fin 4) : P (e4 i) =
    originalNativeMatrixColumn E A c i x - originalNativeMatrixColumn E B c i x := by
    rw [hP,native_rank_matrix_from_its_true_unitary_frame]
    change _ = nativeMatrixOnEnd (gammaForm E A c q (L (e4 i))) -
      nativeMatrixOnEnd (gammaForm E B c q (L (e4 i)))
    rw [←map_sub, actual_native_frame_delta_reads_the_core_difference E A B
      S.reference.val.val a b hA hB c q hx.2]
  let O := originalNativeFrameOpen E c
  have hOpen : IsOpen O := originalNativeFrameOpen_open E c
  have hs := originalInverseChart_smooth_on_actual_frame E c
  have hMaps : MapsTo (originalInverseChart c) O (frameSet E c) := fun _ hy => hy.2
  have hi (z : E4) (hz : z ∈ O) :
      (mfderiv 𝓘(ℝ,E4) (𝓡 4) (originalInverseChart c) z).IsInvertible :=
    originalInverseChart_derivative c z hz.1
  have hFread := actual_intrinsic_curvature_two_vectors_from_one_native_frame E A FA c
    (fun z hz => actual_curvature_reads_same_reference_chart E A FA hFA c
      (originalInverseChart c) O hOpen hs hMaps hi z hz) x hx
  have hHread := actual_intrinsic_curvature_two_vectors_from_one_native_frame E B FB c
    (fun z hz => actual_curvature_reads_same_reference_chart E B FB hFB c
      (originalInverseChart c) O hOpen hs hMaps hi z hz) x hx
  have hColumn (i : Fin 4) : chartFrame c x i = L (e4 i) := by
    simpa only [EuclideanSpace.basisFun_apply,e4] using chartFrame_matches_real_derivative_column c x i
  have hF2 (i j : Fin 4) : F (e4 i) (e4 j) = rank_curv (originalNativeMatrixColumn E A c) i j x := by
    rw [hF,← hColumn i,← hColumn j]
    exact hFread i j
  have hH2 (i j : Fin 4) : H (e4 i) (e4 j) = rank_curv (originalNativeMatrixColumn E B c) i j x := by
    rw [hH,← hColumn i,← hColumn j]
    exact hHread i j
  have hskF (i j : Fin 4) : F (e4 i) (e4 j) = -F (e4 j) (e4 i) := by
    change actual_two_slot_linear_bilinear F2 (e4 i) (e4 j) =
      -actual_two_slot_linear_bilinear F2 (e4 j) (e4 i)
    rw [actual_two_slot_linear_bilinear_apply,actual_two_slot_linear_bilinear_apply]
    exact alternate_two_end_values F2 _ _
  have hskH (i j : Fin 4) : H (e4 i) (e4 j) = -H (e4 j) (e4 i) := by
    change actual_two_slot_linear_bilinear H2 (e4 i) (e4 j) =
      -actual_two_slot_linear_bilinear H2 (e4 j) (e4 i)
    rw [actual_two_slot_linear_bilinear_apply,actual_two_slot_linear_bilinear_apply]
    exact alternate_two_end_values H2 _ _
  have hEq : nativeTwoFrameRelativeForm (originalNativeMatrixColumn E A c) (originalNativeMatrixColumn E B c) x =
      actualRelativePolynomialForm (fun i => P (e4 i)) (fun i j => F (e4 i) (e4 j))
        (fun i j => H (e4 i) (e4 j)) hskF hskH := by
    apply basis_ext
    intro i j k
    rw [actual_relative_polynomial_form_basis]
    have hAQ (i : Fin 4) : DifferentiableAt ℝ (originalNativeMatrixColumn E A c i) x :=
      (((originalNativeMatrixColumn_smooth E A c i) x hx).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hBQ (i : Fin 4) : DifferentiableAt ℝ (originalNativeMatrixColumn E B c i) x :=
      (((originalNativeMatrixColumn_smooth E B c i) x hx).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [actualRankCurvaturePolynomial_compat _ _ _ hAQ hBQ]
    simp_rw [hP2,hF2,hH2]
  change nativeRelativeRealNormalization
    (nativeTwoFrameRelativeForm (originalNativeMatrixColumn E A c) (originalNativeMatrixColumn E B c) x v) = _
  rw [hEq,genuine_alternating_relative_polynomial_reads_all_actual_vectors]
  simp_rw [hP,hF,hH]
  apply congrArg nativeRelativeRealNormalization
  exact intrinsic_relative_trace_does_not_depend_on_rank_two_basis o _ _ _ 0 1 2


open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
  (Z2 Z3 Z4 tangentPart bulkCoord₄ angularRectangle)
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
open KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
open private tube_membership coordinate_tube_compact same_chart_normal_radius_positive from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open private normal_proj_eq normal_incl_eq model2_expand from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open private original_components_separate polar_normal_radius original_polar_columns from
  KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes

private theorem true_original_tangential_normal_block_coordinates
    (z : E4) (u : Model 2) :
    (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion u) 0 = z 0 ∧
    (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion u) 1 = z 1 ∧
    ASDGeometry.normalProjection (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion u) = u := by
  have he (i : Fin 4) (j : Fin 4) : e4 i j = if j = i then 1 else 0 := by
    simp [e4,PiLp.single_apply]
  have hp (u : E4) : ASDGeometry.tangentialProjection u = u 0 • e4 0 + u 1 • e4 1 := by
    simp [ASDGeometry.tangentialProjection, innerSL_apply_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, e4]
  rw [hp,normal_incl_eq]
  refine ⟨?_,?_,?_⟩
  · simp [e4,PiLp.single_apply]
  · simp [e4,PiLp.single_apply]
  · rw [normal_proj_eq]
    have h2 : ((z 0 • e4 0 + z 1 • e4 1) + (u 0 • e4 2 + u 1 • e4 3)) 2 = u 0 := by
      simp [e4,PiLp.single_apply]
    have h3 : ((z 0 • e4 0 + z 1 • e4 1) + (u 0 • e4 2 + u 1 • e4 3)) 3 = u 1 := by
      simp [e4,PiLp.single_apply]
    rw [h2,h3,model2_expand]

private theorem original_normal_cover_preserves_native_tube_set
    (ν : ℕ) (lo hi : Z2) (R : ℝ) (z : E4) :
    ASDGeometry.normalUniformizingCoordinates ν z ∈ originalCoordinateTube lo hi R ↔
      z ∈ originalCoordinateTube lo hi R := by
  rw [tube_membership,tube_membership]
  have hC := true_original_tangential_normal_block_coordinates z
    (coverMap ν (ASDGeometry.normalProjection z))
  have hT : tangentPart (bulkCoord₄ (ASDGeometry.normalUniformizingCoordinates ν z)) =
      tangentPart (bulkCoord₄ z) := by
    funext i
    fin_cases i
    · exact hC.1
    · exact hC.2.1
  have hN : ‖ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates ν z)‖ =
      ‖ASDGeometry.normalProjection z‖ := by
    change ‖ASDGeometry.normalProjection (ASDGeometry.tangentialProjection z + _)‖ = _
    rw [hC.2.2,coverMap_norm]
  rw [hT,hN]

private theorem original_normal_uniformizer_mfderiv_on_chart_base_slot
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource ν C)
    (i : Fin 4) (hi : i=0 ∨ i=1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDGeometry.uniformizingDerivative G ν C z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (e4 i)) =
      mfderiv 𝓘(ℝ,E4) (𝓡 4) C.chart (ASDGeometry.normalUniformizingCoordinates ν z.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (ASDGeometry.normalUniformizingCoordinates ν z.val)).symm (e4 i)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hNormal : ASDGeometry.normalProjection z.val ≠ 0 := by
    intro h0
    have hvol := (same_chart_normal_radius_positive C z.property.1).1 z.property.2
    have hC := true_original_tangential_normal_block_coordinates z.val (coverMap ν (ASDGeometry.normalProjection z.val))
    change 0 < ‖ASDGeometry.normalProjection (ASDGeometry.tangentialProjection z.val +
      ASDGeometry.normalInclusion (coverMap ν (ASDGeometry.normalProjection z.val)))‖ at hvol
    rw [hC.2.2,coverMap_norm,h0,norm_zero] at hvol
    exact (lt_irrefl _ hvol)
  let N := ASDGeometry.normalProjection
  let P := ASDGeometry.tangentialProjection
  let O := ASDGeometry.normalInclusion
  let D := fderiv ℝ (coverMap ν) (N z.val)
  have hd := ((coverMap_contDiffAt ν hNormal).differentiableAt (by simp)).hasFDerivAt
  have hU : HasFDerivAt (ASDGeometry.normalUniformizingCoordinates ν)
      (P + O.comp (D.comp N)) z.val := by
    exact P.hasFDerivAt.add (O.hasFDerivAt.comp z.val (hd.comp z.val N.hasFDerivAt))
  have hV : (P + O.comp (D.comp N)) (e4 i) = e4 i := by
    have hN : N (e4 i) = 0 := by
      rcases hi with rfl | rfl <;>
        simp [N,normal_proj_eq,e4,PiLp.single_apply]
    have hP : P (e4 i) = e4 i := by
      rcases hi with rfl | rfl <;>
        simp [P,ASDGeometry.tangentialProjection,e4,EuclideanSpace.basisFun_apply,
          innerSL_apply_apply,EuclideanSpace.inner_single_left,PiLp.single_apply]
    simp only [add_apply,ContinuousLinearMap.comp_apply,hN,map_zero,add_zero,hP]
  unfold ASDGeometry.uniformizingDerivative ASDGeometry.uniformizingMap
  have hC : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) C.chart
      (ASDGeometry.normalUniformizingCoordinates ν z.val) :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds z.property.1)).mdifferentiableAt (by simp)
  rw [mfderiv_comp z.val hC hU.differentiableAt.mdifferentiableAt]
  have hRead : mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (ASDGeometry.normalUniformizingCoordinates ν) z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (e4 i)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.normalUniformizingCoordinates ν z.val)).symm (e4 i) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z.val (e4 i) = e4 i
    rw [hU.fderiv,hV]
  exact congrArg (fun v => mfderiv 𝓘(ℝ,E4) (𝓡 4) C.chart
    (ASDGeometry.normalUniformizingCoordinates ν z.val) v) hRead

private theorem actual_positive_native_cut_has_its_common_cover_slot_lift
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (C : ASDAdjoint.OrbifoldChart S.bundle ν omega) (lo hi : Z2) (R : ℝ)
    (x : E4) (hr : 0 < x 2) (hx : polarEmbedding x ∈ originalCoordinateTube lo hi R)
    (hxs : polarEmbedding x ∈ C.chart.chart.source) :
    let q := originalAdaptedPolarPoint S C.chart x hxs hr
    let D := originalAdaptedPolarTangent S C.chart x hxs hr
    ∃ z : ASDAdjoint.OffAxisSource ν C.chart, z.val ∈ originalCoordinateTube lo hi R ∧
      ASDAdjoint.coverPoint ν C.chart z = q ∧
      ASDAdjoint.coverTangent ν C.chart z (e4 0) = D (e4 0) ∧
      ASDAdjoint.coverTangent ν C.chart z (e4 1) = D (e4 1) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q D
  let y := polarEmbedding x
  obtain ⟨u,hu⟩ := coverMap_surjective (Nat.ne_of_gt C.positive_order) (ASDGeometry.normalProjection y)
  let w := ASDGeometry.tangentialProjection y + ASDGeometry.normalInclusion u
  have hw := true_original_tangential_normal_block_coordinates y u
  let x' := ASDGeometry.normalUniformizingCoordinates ν w
  have hx' := true_original_tangential_normal_block_coordinates w (coverMap ν (ASDGeometry.normalProjection w))
  have hNormW : ASDGeometry.normalProjection w = u := hw.2.2
  have hy : x' = y := original_components_separate x' y
    (hx'.1.trans hw.1) (hx'.2.1.trans hw.2.1) (by
      change ASDGeometry.normalProjection (ASDGeometry.tangentialProjection w +
        ASDGeometry.normalInclusion (coverMap ν (ASDGeometry.normalProjection w))) =
        ASDGeometry.normalProjection y
      rw [hx'.2.2,hNormW,hu])
  have hwQ : w ∈ originalCoordinateTube lo hi R :=
    (original_normal_cover_preserves_native_tube_set ν lo hi R w).mp (by
      change x' ∈ originalCoordinateTube lo hi R
      rw [hy]
      exact hx)
  have hwU : w ∈ ASDGeometry.uniformizingSource G ν C.chart := by
    change x' ∈ C.chart.chart.source
    rw [hy]
    exact hxs
  have hwN : ASDGeometry.uniformizingMap G ν C.chart w ∉ range (Completion.surfaceMap d) := by
    change C.chart.chart x' ∉ _
    rw [hy]
    exact (same_chart_normal_radius_positive C.chart hxs).2 (by rwa [polar_normal_radius x hr.le])
  let z : ASDAdjoint.OffAxisSource ν C.chart := ⟨w,hwU,hwN⟩
  have heq : ASDAdjoint.coverPoint ν C.chart z = q := by
    apply Subtype.ext
    exact congrArg C.chart.chart hy
  refine ⟨z,hwQ,heq,?_⟩
  have hEq (i : Fin 4) (hi : i=0 ∨ i=1) :
      ASDAdjoint.coverTangent ν C.chart z (e4 i) = D (e4 i) := by
    change ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint ν C.chart z)
      (ASDGeometry.uniformizingDerivative G ν C.chart z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (e4 i))) = D (e4 i)
    rw [original_normal_uniformizer_mfderiv_on_chart_base_slot G ν C.chart z i hi]
    change ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint ν C.chart z)
      (mfderiv 𝓘(ℝ,E4) (𝓡 4) C.chart.chart x'
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x').symm (e4 i))) =
        ASDGeometry.inclusionDerivativeInverse G q
          (mfderiv 𝓘(ℝ,E4) (𝓡 4) C.chart.chart y
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (fderiv ℝ polarEmbedding x (e4 i))))
    rw [heq,hy]
    rcases hi with rfl | rfl
    · have h0 : fderiv ℝ polarEmbedding x (e4 0) = e4 0 := (original_polar_columns x).1
      rw [h0]
    · have h1 : fderiv ℝ polarEmbedding x (e4 1) = e4 1 := (original_polar_columns x).2.1
      rw [h1]
  exact ⟨hEq 0 (Or.inl rfl),hEq 1 (Or.inr rfl)⟩


private theorem actual_unweighted_core_connection_is_native_addition
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (a : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) :
    ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order (fun _ => 1) a =
      ASDAdjoint.addToConnection S.bundle S.reference.val.val a.val.val := by
  have hCore : ASDClosedGraph.coreDifference S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order (fun _ => 1) a = a.val.val := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    change (1 : ℝ) • (a.val.val q) v = (a.val.val q) v
    exact one_smul ℝ _
  unfold ASDClosedGraph.coreConnection
  rw [hCore]

private theorem native_cover_matrix_is_its_same_fiber_matrix
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    {G : Completion.Geometry d} {E : FramedSU2Bundle.{u} d G}
    (C : ASDAdjoint.OrbifoldChart E ν omega) (z : ASDAdjoint.OffAxisSource ν C.chart) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := ASDAdjoint.fiberCompleteSpace E
    ∀ (w : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C.chart z)),
      nativeOrbifoldAdjointMatrix (C.fiberIsometry z w) =
        putIntrinsicFiberIntoOrderedMatrix (nativeModelFiberBasis.map (C.unitaryFrame z).symm).toBasis w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := ASDAdjoint.fiberCompleteSpace E
  intro w
  rw [nativeOrbifoldAdjointMatrix_value,native_rank_matrix_from_its_true_unitary_frame,C.frame_conjugation]
  rfl

private theorem actual_two_original_core_relatives_have_their_common_smooth_uniformizing_trace
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
    (a b : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hA : A.val.val = ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order (fun _ => 1) a)
    (hB : B.val.val = ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order (fun _ => 1) b)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (s : Completion.Surface d) :
    let G := S.completion
    let E := S.bundle
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let α := originalGlobalNativeRelativeThreeForm E A B
    ∃ T : E4 → AltReal, ContDiffOn ℝ ∞ T U ∧
      ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (w : Fin 3 → E4),
        T z.val w = α (ASDAdjoint.coverPoint ν C.chart z)
          (fun k => ASDAdjoint.coverTangent ν C.chart z (w k)) := by
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := ASDAdjoint.fiberCompleteSpace E
  let C := S.atlas.charts s
  let α := originalGlobalNativeRelativeThreeForm E A B
  obtain ⟨gA,FAc,hgA,hFAc,readA,readFA⟩ :=
    each_original_unweighted_core_supplies_its_actual_smooth_cover_curvature S hS a A FA hA hFA s
  obtain ⟨gB,FBc,hgB,hFBc,readB,readFB⟩ :=
    each_original_unweighted_core_supplies_its_actual_smooth_cover_curvature S hS b B FB hB hFB s
  refine ⟨liftedRelativeCorePolynomialForm gA gB FAc FBc,
    liftedRelativeCorePolynomialForm_smooth gA gB FAc FBc _ hgA hgB hFAc hFBc,?_⟩
  intro z w
  let q := ASDAdjoint.coverPoint ν C.chart z
  let D := ASDAdjoint.coverTangent ν C.chart z
  let o := (nativeModelFiberBasis.map (C.unitaryFrame z).symm).toBasis
  have hδ (i : Fin 4) :
      liftOne gA gB z.val i = putIntrinsicFiberIntoOrderedMatrix o
        (a.val.val q (fun _ => D (e4 i)) - b.val.val q (fun _ => D (e4 i))) := by
    change nativeOrbifoldAdjointMatrix (gA z.val (fun _ => e4 i) - gB z.val (fun _ => e4 i)) = _
    rw [readA z (fun _ => e4 i),readB z (fun _ => e4 i),←map_sub]
    exact native_cover_matrix_is_its_same_fiber_matrix C z _
  have h₂ (i j : Fin 4) :
      liftTwo FAc z.val i j = putIntrinsicFiberIntoOrderedMatrix o (FA q ![D (e4 i),D (e4 j)]) := by
    change nativeOrbifoldAdjointMatrix (FAc z.val ![e4 i,e4 j]) = _
    rw [readFA z ![e4 i,e4 j]]
    have he : (fun k => D ((![e4 i,e4 j] : Fin 2 → E4) k)) = ![D (e4 i),D (e4 j)] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact native_cover_matrix_is_its_same_fiber_matrix C z (FA q ![D (e4 i),D (e4 j)])
  have h₂' (i j : Fin 4) :
      liftTwo FBc z.val i j = putIntrinsicFiberIntoOrderedMatrix o (FB q ![D (e4 i),D (e4 j)]) := by
    change nativeOrbifoldAdjointMatrix (FBc z.val ![e4 i,e4 j]) = _
    rw [readFB z ![e4 i,e4 j]]
    have he : (fun k => D ((![e4 i,e4 j] : Fin 2 → E4) k)) = ![D (e4 i),D (e4 j)] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact native_cover_matrix_is_its_same_fiber_matrix C z (FB q ![D (e4 i),D (e4 j)])
  have hh : liftedRelativeCorePolynomialForm gA gB FAc FBc z.val =
      (α q).compContinuousLinearMap D := by
    apply native_real_form_coordinate_linear_is_injective
    funext i
    rcases i with ⟨i,j,k⟩
    change liftedRelativeCorePolynomialForm gA gB FAc FBc z.val ![e4 i,e4 j,e4 k] =
        α q (fun l => D (![e4 i,e4 j,e4 k] l))
    rw [liftedRelativeCorePolynomialForm_basis]
    have hδ' : liftOne gA gB z.val = putIntrinsicFiberIntoOrderedMatrix o ∘
        (fun i => a.val.val q (fun _ => D (e4 i)) - b.val.val q (fun _ => D (e4 i))) := funext hδ
    have hA' : liftTwo FAc z.val =
        (fun i j => putIntrinsicFiberIntoOrderedMatrix o (FA q ![D (e4 i),D (e4 j)])) :=
      funext (fun i => funext (h₂ i))
    have hB' : liftTwo FBc z.val =
        (fun i j => putIntrinsicFiberIntoOrderedMatrix o (FB q ![D (e4 i),D (e4 j)])) :=
      funext (fun i => funext (h₂' i))
    rw [hδ',hA',hB',intrinsic_relative_trace_does_not_depend_on_rank_two_basis]
    let x := originalRelativeNativeChartCenter q
    let Eq := originalRelativeActualCenterTangentEquiv E q
    let v : Fin 3 → E4 := fun l => Eq.symm (D (![e4 i,e4 j,e4 k] l))
    have hx := original_relative_native_actual_center_lies_in_its_own_frame E q
    have hReal := native_full_chart_relative_form_has_its_intrinsic_polynomial S A B a.val.val b.val.val
      (hA.trans (actual_unweighted_core_connection_is_native_addition S a))
      (hB.trans (actual_unweighted_core_connection_is_native_addition S b))
      FA FB hFA hFB q x hx v
    have hq := original_relative_native_actual_center_chart_reads_its_own_point q
    have he (t : E4) : originalRelativeNativeChartTangent q x (Eq.symm t) = t := by
      change Eq (Eq.symm t) = t
      exact Eq.apply_symm_apply t
    change _ = originalRelativeNativeChartForm
      (originalNativeMatrixColumn E A q) (originalNativeMatrixColumn E B q) x v
    rw [hReal]
    have hq0 : originalInverseChart q x = q := hq
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h21 : (2 : Fin 4) ≠ 1 := by decide
    let F (p : ASDGeometry.Complement S.completion) : ℝ := nativeRelativeRealNormalization
      (readIntrinsicRelativePolynomial
        (fun l => a.val.val p (fun _ => D (e4 l)) - b.val.val p (fun _ => D (e4 l)))
        (fun l m => FA p ![D (e4 l),D (e4 m)]) (fun l m => FB p ![D (e4 l),D (e4 m)]) i j k)
    calc
      _ = F q := rfl
      _ = F (originalInverseChart q x) := congrArg F hq0.symm
      _ = _ := by
        have hlast : Matrix.vecHead (Matrix.vecTail ![e4 j, e4 k]) = e4 k := rfl
        dsimp only [F]
        simp only [v,he,readIntrinsicRelativePolynomial,if_pos,if_neg,if_true,if_false,h10,h20,h21,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,hlast]
  exact congrArg (fun T : AltReal => T w) hh

private theorem original_native_core_relative_cut_has_actual_last_slot_bound
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (s : Completion.Surface d)
    (lo hi : Z2) (R : ℝ)
    (hU : originalCoordinateTube lo hi R ⊆ (S.metricData.normalCharts s).chart.source)
    (T : E4 → AltReal)
    (hT : ContDiffOn ℝ ∞ T (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart))
    (hRead : ∀ (z : ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart) (w : Fin 3 → E4),
      T z.val w = originalGlobalNativeRelativeThreeForm S.bundle A B (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
        (fun k => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (w k))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : E4) (hx : 0 < x 2), polarEmbedding x ∈ originalCoordinateTube lo hi R →
      ∀ hz : polarEmbedding x ∈ (S.metricData.normalCharts s).chart.source,
        let q := originalAdaptedPolarPoint S (S.metricData.normalCharts s) x hz hx
        let D := originalAdaptedPolarTangent S (S.metricData.normalCharts s) x hz hx
        ∀ w : TangentSpace (𝓡 4) q,
          |originalGlobalNativeRelativeThreeForm S.bundle A B q ![D (e4 0),D (e4 1),w]| ≤
            M * Real.sqrt (S.metricData.metric.tensor q w w) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Q := originalCoordinateTube lo hi R
  have hC : C.chart = S.metricData.normalCharts s := hS.atlasReduction.1 s
  have hU' : Q ⊆ C.chart.chart.source := by rw [hC]; exact hU
  have hQU : Q ⊆ U := by
    intro z hz
    exact hU' ((original_normal_cover_preserves_native_tube_set ν lo hi R z).2 hz)
  obtain ⟨V,gc,hV,hMetric,_⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  obtain ⟨M,hM,hEstimate⟩ :=
    compact_native_lift_controls_real_transgression_last_slot gc Q U
      (coordinate_tube_compact lo hi R) hQU T hT
  refine ⟨M,hM,?_⟩
  rw [← hC]
  intro x hx hy hz q D v
  obtain ⟨z,hzQ,hq,h₀,h₁⟩ :=
    actual_positive_native_cut_has_its_common_cover_slot_lift S C lo hi R x hx hy hz
  let EqSpec (C0 : ASDGeometry.AdaptedNormalChart G) :=
    ∀ z : ASDAdjoint.OffAxisSource ν C0,
      ∃ e : E4 ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C0 z),
        ∀ v, e v = ASDAdjoint.coverTangent ν C0 z v
  have hE : EqSpec (S.metricData.normalCharts s) :=
    same_original_normal_cover_tangent_equiv G ν S.metricData hS.metric s
  obtain ⟨e,he⟩ := (Eq.mpr (congrArg EqSpec hC) hE) z
  let w := e.symm v
  have hh : ASDAdjoint.coverTangent ν C.chart z w = v := by rw [←he,e.apply_symm_apply]
  have hBound := hEstimate z.val hzQ w
  have hval := hRead z ![e4 0,e4 1,w]
  have hw : (fun i => ASDAdjoint.coverTangent ν C.chart z ((![e4 0,e4 1,w] : Fin 3 → E4) i)) =
      ![D (e4 0),D (e4 1),v] := by
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact hh
  have hM' := hMetric z w w
  change gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
    S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
      (ASDAdjoint.coverTangent ν C.chart z w) (ASDAdjoint.coverTangent ν C.chart z w) at hM'
  rw [hh,hq] at hM'
  rw [hval,hw,hq,original_cover_metric_linear_value,hM'] at hBound
  exact hBound


/- Independent native B2832 target, frozen before compiler intake. No assumption that
   an arbitrary punctured pair extends, that the radial flux vanishes for a charged pair,
   that the punctured bulk is integrable, or that the relative 3-form is bounded. -/
def ExpectedWholeB2832OriginalCommonUniformizerCoreRelativeRate : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let CFor := S.metricData.normalCharts
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (a b : ASDClosedGraph.ConnectionCore E J S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
      (A B : ASDConfiguration.SmoothSU2Connection E)
      (FA FB : ASDClosedGraph.TwoForm E),
      A.val.val = ASDClosedGraph.coreConnection E J S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order (fun _ => 1) a →
      B.val.val = ASDClosedGraph.coreConnection E J S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order (fun _ => 1) b →
      ASDClosedGraph.CurvatureRepresents E A.val.val FA →
      ASDClosedGraph.CurvatureRepresents E B.val.val FB →
      ∀ (s : Completion.Surface d),
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let α := originalGlobalNativeRelativeThreeForm E A B
        (∃ T : Model 4 → (Model 4 [⋀^Fin 3]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ T U ∧
          ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (w : Fin 3 → Model 4),
            T z.val w = α (ASDAdjoint.coverPoint ν C.chart z)
              (fun k => ASDAdjoint.coverTangent ν C.chart z (w k))) ∧
        ∀ (lo hi : Z2) (R : ℝ), lo ≤ hi → 0 < R →
          originalCoordinateTube lo hi R ⊆ (CFor s).chart.source →
          ∃ Mα : ℝ, 0 ≤ Mα ∧
            (∀ (x : Model 4) (hρ : 0 < x 2), polarEmbedding x ∈ originalCoordinateTube lo hi R →
              ∀ hz : polarEmbedding x ∈ (CFor s).chart.source,
                let q := originalAdaptedPolarPoint S (CFor s) x hz hρ
                let D := originalAdaptedPolarTangent S (CFor s) x hz hρ
                ∀ v : TangentSpace (𝓡 4) q,
                  |α q ![D (EuclideanSpace.basisFun (Fin 4) ℝ 0),
                    D (EuclideanSpace.basisFun (Fin 4) ℝ 1),v]| ≤
                    Mα * Real.sqrt (S.metricData.metric.tensor q v v)) ∧
            ∀ (ψ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
              actualAdaptedTangentialSupport (CFor s) lo hi ψ →
              ∀ (Mψ : ℝ), 0 ≤ Mψ →
                (∀ (x : Model 4) (hρ : 0 < x 2),
                  polarEmbedding x ∈ originalCoordinateTube lo hi R →
                  ∀ hz : polarEmbedding x ∈ (CFor s).chart.source,
                    |ψ (originalAdaptedPolarPoint S (CFor s) x hz hρ)| ≤ Mψ) →
                ∀ p₀ : P,
                  let F := originalSharpNativeAngularFlux S A B (CFor s) p₀ lo hi ψ
                  let L := ((volume : Measure Z3) (angularRectangle lo hi)).toReal *
                    (Mψ * Mα / (ν : ℝ))
                  0 ≤ L ∧ (∀ r ∈ Ioo 0 R, |F r| ≤ L * r) ∧
                    Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0)


set_option maxHeartbeats 9000000 in
theorem the_same_original_native_core_pair_has_its_common_smooth_uniformizer_and_relative_axis_rate :
    ExpectedWholeB2832OriginalCommonUniformizerCoreRelativeRate.{u} := by
  intro K d ν omega S hS
  let G := S.completion
  let P := ASDGeometry.Complement G
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  dsimp only
  intro a b A B FA FB hA hB hFA hFB s
  obtain ⟨T,hT,hRead⟩ :=
    actual_two_original_core_relatives_have_their_common_smooth_uniformizing_trace
      S hS a b A B FA FB hA hB hFA hFB s
  refine ⟨⟨T,hT,hRead⟩,?_⟩
  intro lo hi R hlo hR hTube
  obtain ⟨Mα,hMα,hBound⟩ :=
    original_native_core_relative_cut_has_actual_last_slot_bound S hS A B s lo hi R hTube T hT hRead
  have he (i : Fin 4) : (EuclideanSpace.basisFun (Fin 4) ℝ) i = e4 i := by
    simp only [EuclideanSpace.basisFun_apply,e4]
  refine ⟨Mα,hMα,?_,?_⟩
  · simpa only [he] using hBound
  · intro ψ hψ hTan Mψ hMψ hψBound p₀
    exact actual_native_metric_bounds_give_true_linear_positive_radius_flux_decay
      S hS A B FA FB hFA hFB s lo hi R hlo hR hTube ψ hψ hTan p₀ Mψ Mα hMψ hMα
      (fun x hx hy hz => ⟨hψBound x hx hy hz, by simpa only [he] using hBound x hx hy hz⟩)

end KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
