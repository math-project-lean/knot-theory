import KnotHolonomy.ProofExecution20261113.OriginalASDEndColorsReadTheSameWeightedFullCoverFibers
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceEndOperatorHasBothExactWeightSigns
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndColorFrameIsSmoothOnTheOffAxisCover

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1299:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5a9695692d72_B1299_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotComplement
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise

private abbrev RealEnd := SU2Model →L[ℝ] SU2Model

private def endColorProjection : RealEnd →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  AdjointModelIdentification.modelIdentification.val.toLinearIsometry.toContinuousLinearMap.comp
    originalModelAdjointCoefficientRetraction

private def endMatrix : RealEnd →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun D i j => D (EuclideanSpace.basisFun (Fin 2) ℂ j) i
    map_add' := by
      intro D E
      ext i j
      rfl
    map_smul' := by
      intro a D
      ext i j
      rfl }

private theorem endMatrix_realEndInclusion (X : ASDAdjoint.AdjointModel) :
    endMatrix (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model X) =
      SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val X) :=
  (AdjointModelIdentification.modelIdentification_full_value X).symm

private def matrixAction (A : Matrix2) (x : SU2Model) : SU2Model :=
  WithLp.toLp 2 (A *ᵥ fun j => x j)

private theorem matrixAction_basis (A : Matrix2) (j : Fin 2) (i : Fin 2) :
    matrixAction A (EuclideanSpace.basisFun (Fin 2) ℂ j) i = A i j := by
  have hBasis : (fun k => EuclideanSpace.basisFun (Fin 2) ℂ j k) = Pi.single j 1 := by
    funext k
    rw [EuclideanSpace.basisFun_apply]
    rfl
  change (A *ᵥ fun k => EuclideanSpace.basisFun (Fin 2) ℂ j k) i = _
  rw [hBasis, Matrix.mulVec_single_one]
  rfl

private theorem complex_end_action_from_columns (L : SU2Model →L[ℂ] SU2Model)
    (x : SU2Model) (i : Fin 2) :
    L x i = ∑ j, endMatrix (L.restrictScalars ℝ) i j * x j := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hs : (∑ j, x j • b j) = x := b.sum_repr x
  calc
    _ = L (∑ j, x j • b j) i := congrArg (fun v => L v i) hs.symm
    _ = _ := by
      rw [map_sum]
      let eval : SU2Model →L[ℂ] ℂ := PiLp.proj (p := 2) (β := fun _ : Fin 2 => ℂ) i
      change eval (∑ j, L (x j • b j)) = _
      rw [map_sum]
      simp only [map_smul]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem endMatrix_connection_formula (R D : RealEnd) (W : SU2Model →L[ℂ] SU2Model)
    (A : Matrix2) (h : ∀ x, R x = D x + matrixAction A (W x) - W (matrixAction A x)) :
    endMatrix R = endMatrix D +
      (A * endMatrix (W.restrictScalars ℝ) - endMatrix (W.restrictScalars ℝ) * A) := by
  ext i j
  let b := EuclideanSpace.basisFun (Fin 2) ℂ j
  have h₀ := congrArg (fun x : SU2Model => x i) (h b)
  change endMatrix R i j = (D b + matrixAction A (W b) - W (matrixAction A b)) i at h₀
  rw [PiLp.sub_apply, PiLp.add_apply] at h₀
  have hleft : matrixAction A (W b) i = (A * endMatrix (W.restrictScalars ℝ)) i j := rfl
  have hright : W (matrixAction A b) i = (endMatrix (W.restrictScalars ℝ) * A) i j := by
    rw [complex_end_action_from_columns]
    change (∑ k, endMatrix (W.restrictScalars ℝ) i k * matrixAction A b k) =
      ∑ k, endMatrix (W.restrictScalars ℝ) i k * A k j
    simp only [b, matrixAction_basis]
  rw [h₀, hleft, hright]
  change D b i + (A * endMatrix (W.restrictScalars ℝ)) i j -
      (endMatrix (W.restrictScalars ℝ) * A) i j =
    D b i + ((A * endMatrix (W.restrictScalars ℝ)) i j -
      (endMatrix (W.restrictScalars ℝ) * A) i j)
  abel

private theorem hilbert_matrix_injective : Function.Injective SU2HilbertTrace.toMatrix := by
  intro X Y h
  apply SU2HilbertTrace.toActual.injective
  apply Subtype.val_injective
  exact h


private theorem real_restriction_is_the_same_endomorphism (a : RealEnd) :
    a.restrictScalars ℝ = a :=
  ContinuousLinearMap.ext fun _ => rfl

private theorem endColorProjection_recovers_actual_model (a : ASDAdjoint.AdjointModel) :
    endColorProjection (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model a) =
      AdjointModelIdentification.modelIdentification.val a := by
  change AdjointModelIdentification.modelIdentification.val
    (originalModelAdjointCoefficientRetraction (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model a)) = _
  rw [original_model_adjoint_coefficient_retraction_full_value]

run_cmd recordBoundary "LITERAL_REAL_MATRIX_CLM_AND_ORDERED_COMPLEX_CONJUGATION_CHECKED"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let E := S.bundle;
  let J := S.adjoint;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let Color := SU2HilbertTrace.HilbertSU2;
  let I := AdjointModelIdentification.modelIdentification.val;
  ∀ hGeom : S.GeometryConditions, ∀ (side : Bool) (T : ASDAdjoint.Section E),
    ASDAdjoint.SmoothSection E J T →
    let A := (S.boundary side).val;
    let hA := (S.boundary side).property.1;
    let f := fun p : UnitS3 × Completion.PositiveTime =>
      I (originalModelAdjointCoefficientRetraction
        ((originalActualAdjointEndSection E side T p).restrictScalars ℝ));
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (w : TangentSpace Completion.ambientEndModel p),
      let z := ASDGeometry.endPoint G side p hp;
      let x := ASDGeometry.endBoundaryPoint G side p hp;
      let v := ASDGeometry.endSpatialVector G side p hp w;
      let Dz := S.nativeAdjoint.val T z (ASDGeometry.endVector G side p hp w);
      f p = I (originalActualAdjointEndCoefficient E side z (T z)) ∧
        I (originalActualAdjointEndCoefficient E side z Dz) =
          mvfderiv Completion.ambientEndModel f p w +
            SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) A hA x v) (f p)
:= by

  classical
  intro K disk ν omega S
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro hGeom side T hT p ht hp w
  let I := AdjointModelIdentification.modelIdentification.val
  let A := (S.boundary side).val
  let hA := (S.boundary side).property.1
  let W : UnitS3 × Completion.PositiveTime → RealEnd := originalActualAdjointEndSection E side T
  let f : UnitS3 × Completion.PositiveTime → SU2HilbertTrace.HilbertSU2 :=
    fun q => I (originalModelAdjointCoefficientRetraction ((W q).restrictScalars ℝ))
  let z := ASDGeometry.endPoint G side p hp
  let x := ASDGeometry.endBoundaryPoint G side p hp
  let v := ASDGeometry.endSpatialVector G side p hp w
  let Dz := S.nativeAdjoint.val T z (ASDGeometry.endVector G side p hp w)
  have hfW : f = endColorProjection ∘ W := by
    funext q
    change I (originalModelAdjointCoefficientRetraction ((W q).restrictScalars ℝ)) =
      I (originalModelAdjointCoefficientRetraction (W q))
    rw [real_restriction_is_the_same_endomorphism]
  have hRecover :
      ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
        (originalActualAdjointEndCoefficient E side z (T z)) = W p :=
    original_actual_end_adjoint_coefficient_recovers_endSection E side T p hp
  have hValue : f p = I (originalActualAdjointEndCoefficient E side z (T z)) := by
    rw [show f p = endColorProjection (W p) from congrFun hfW p, ← hRecover]
    exact endColorProjection_recovers_actual_model _
  have hReadMatrix (q : UnitS3 × Completion.PositiveTime) :
      SU2HilbertTrace.toMatrix (f q) = endMatrix (W q) := by
    rw [show f q = endColorProjection (W q) from congrFun hfW q]
    by_cases hq : ASDGeometry.openEndMap (d := disk) side q ∉ Set.range (Completion.surfaceMap disk)
    · have hQ :
          ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
            (originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side q hq)
              (T (ASDGeometry.endPoint G side q hq))) = W q :=
        original_actual_end_adjoint_coefficient_recovers_endSection E side T q hq
      rw [← hQ, endColorProjection_recovers_actual_model]
      exact (endMatrix_realEndInclusion _).symm
    · have hZero : W q = 0 := by
        change originalActualAdjointEndSection E side T q = 0
        unfold originalActualAdjointEndSection
        rw [dite_eq_right hq]
      simp only [hZero,map_zero]
  run_tac liftM (recordBoundary "SAME_NATIVE_END_VALUE_AND_ACTUAL_MODEL_MATRIX_READ")

  have hWSmooth : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,RealEnd) ∞ W p :=
    original_actual_adjoint_endSection_smooth E J side T hT p hp
  have hProjSmooth : ContMDiff 𝓘(ℝ,RealEnd) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ endColorProjection :=
    endColorProjection.contDiff.contMDiff
  have hfSmooth : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ f p := by
    rw [hfW]
    exact hProjSmooth.contMDiffAt.comp p hWSmooth
  let D := mvfderiv Completion.ambientEndModel W p w
  have hColorDiff : SU2HilbertTrace.toMatrix (mvfderiv Completion.ambientEndModel f p w) =
      endMatrix D := by
    have hLeft :
        mvfderiv Completion.ambientEndModel (fun q => SU2HilbertTrace.toMatrix (f q)) p w =
          SU2HilbertTrace.toMatrix (mvfderiv Completion.ambientEndModel f p w) := by
      exact DFunLike.congr_fun
        (clm_mvfderiv_comp Completion.ambientEndModel SU2HilbertTrace.toMatrix
          (hfSmooth.mdifferentiableAt (by simp))) w
    have hRight := DFunLike.congr_fun
      (clm_mvfderiv_comp Completion.ambientEndModel endMatrix
        (hWSmooth.mdifferentiableAt (by simp))) w
    change mvfderiv Completion.ambientEndModel (fun q => endMatrix (W q)) p w = endMatrix D at hRight
    rw [show (fun q => SU2HilbertTrace.toMatrix (f q)) = (fun q => endMatrix (W q)) from funext hReadMatrix] at hLeft
    exact hLeft.symm.trans hRight
  run_tac liftM (recordBoundary "REAL_CLM_MATRIX_PROJECTION_COMMUTES_WITH_THE_ACTUAL_END_DERIVATIVE")

  let R : RealEnd := (originalActualEndomorphismCoefficient E side z Dz).restrictScalars ℝ
  let Wc := originalActualEndomorphismCoefficient E side z (T z)
  let result := originalActualAdjointEndCoefficient E side z Dz
  let boundaryMatrix : Matrix2 := A x v
  have hWc : W p = Wc.restrictScalars ℝ := by
    change originalActualAdjointEndSection E side T p = _
    unfold originalActualAdjointEndSection
    rw [dite_eq_left hp]
  have hRMatrix : endMatrix R = SU2HilbertTrace.toMatrix (I result) := by
    obtain ⟨V,hV⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E side p hp
    have hR : ASDAdjoint.AdjointFiber.realEndInclusion SU2Model (V Dz) = R := by
      change (ASDAdjoint.AdjointFiber.toEnd SU2Model (V Dz)).restrictScalars ℝ = R
      rw [hV]
    have hResult : V Dz = result := by
      change V Dz = originalModelAdjointCoefficientRetraction R
      rw [← hR, original_model_adjoint_coefficient_retraction_full_value]
    rw [← hR,endMatrix_realEndInclusion,hResult]
  have hAction (b : SU2Model) :
      originalActualBoundaryEndAction G S.boundary side p hp w b = matrixAction boundaryMatrix b := rfl
  have hFormula (b : SU2Model) :
      R b = D b + matrixAction boundaryMatrix (Wc b) - Wc (matrixAction boundaryMatrix b) := by
    have he := original_actual_native_adjoint_end_coefficient_formula E J S.boundary
      S.reference hGeom.ends S.nativeAdjoint side T hT p ht hp w b
    change R b = D b +
      originalActualBoundaryEndAction G S.boundary side p hp w (W p b) -
      W p (originalActualBoundaryEndAction G S.boundary side p hp w b) at he
    simpa only [hAction,hWc,ContinuousLinearMap.coe_restrictScalars'] using he
  have hComm := endMatrix_connection_formula R D Wc boundaryMatrix hFormula
  run_tac liftM (recordBoundary "SAME_BOUNDARY_MATRIX_AND_ORDERED_NATIVE_COMMUTATOR")
  refine ⟨hValue,?_⟩
  apply hilbert_matrix_injective
  change SU2HilbertTrace.toMatrix (I result) =
    SU2HilbertTrace.toMatrix (mvfderiv Completion.ambientEndModel f p w +
      SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) A hA x v) (f p))
  rw [map_add,SU2HilbertTrace.toMatrix_adjoint,tangentFormToSU2_coe,hColorDiff,
    ← hRMatrix,hComm,← hWc,← hReadMatrix p]

run_cmd recordBoundary "ORIGINAL_END_DERIVATIVE_AND_ORDERED_BOUNDARY_COMMUTATOR_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
