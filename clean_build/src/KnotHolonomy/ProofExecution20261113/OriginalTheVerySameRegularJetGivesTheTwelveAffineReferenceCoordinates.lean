import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalFirstJetOnTheRegularSetNeedsNoAxisExtension

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

open OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDMeasuredPRO002ActualAffineTwelveRows
open OriginalThePhysicalFirstJetOnTheRegularSetNeedsNoAxisExtension
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead

namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameRegularJetGivesTheTwelveAffineReferenceCoordinates

universe u

private theorem unit_weight_symbol (theta : CoverOneTensor) (u v : Model 4) :
    actualCoverFirstJetScalarSymbol 1 0 theta ![u,v] = 0 := by
  unfold actualCoverFirstJetScalarSymbol
  rw [actual_original_cover_cutoff_jet_symbol_reconstruct]
  change (0 : Model 4 →L[ℝ] ℝ) u • theta ![v] = 0
  rw [zero_apply, zero_smul]

/-- Both slots use the given linear part L. The reference coefficients
and the physical first jet share the same chart and fiber isometry. -/
theorem the_very_same_regular_jet_gives_the_twelve_affine_reference_coordinates :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (_hP : Nonempty (ASDGeometry.Complement S.completion))
      (_hν : 0 < ν),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        let theta := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
        ∀ (center : Model 4) (L : Model 4 ≃L[ℝ] Model 4) (x : Model 4)
          (hz : center + L x ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart),
          let z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart := ⟨center + L x,hz⟩
          let q := ASDAdjoint.coverPoint ν C.chart z
          let d := ASDAdjoint.coverTangent ν C.chart z
          let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
          let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
          let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
          let e := EuclideanSpace.basisFun (Fin 4) ℝ
          let kappa := fun c a l : Fin 3 => b.repr
            (originalModelCommutatorBilinear (b (idx a)) (b (idx l))) (idx c)
          let coord := fun y : Model 4 => center + L y
          let pull := fun y => (theta (coord y)).compContinuousLinearMap
            (fun _ : Fin 1 => L.toContinuousLinearMap)
          let read := fun y => tensorBodyRead (pull y)
          let Aref := fun j : Fin 4 =>
            originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))
          let A := fun (c : Fin 3) (j : Fin 4) => b.repr (Aref j) (idx c)
          let Gamma := fun j i o : Fin 4 =>
            (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
          let Y := fun j : Fin 4 => fderiv ℝ read x (e j) +
            referenceCovariantMatrix kappa Gamma A j (read x)
          ∀ (j i : Fin 4) (c : Fin 3),
            (Y j).ofLp (c,i) = b.repr
              (C.fiberIsometry z (CovariantSobolev.jetAt ASDAdjoint.AdjointModel
                S.metricData.metric S.nativeAdjoint.val T 1 q
                ![d (L (e j)),d (L (e i))])) (idx c) := by
  intro K disk ν omega S hGeom s hP hν
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro C
  obtain ⟨B,hB,hJet⟩ :=
    the_physical_first_jet_on_the_regular_set_needs_no_axis_extension S hGeom s hP hν
  refine ⟨B,hB,?_⟩
  intro T hT theta center L x hz z q d gc b idx e kappa coord pull read Aref A Gamma Y j i c
  obtain ⟨hDiff,hValue⟩ := hJet T hT z
  have hNative : C.fiberIsometry z (CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val T 1 q
      (fun t : Fin 2 => d (![L (e j),L (e i)] t))) =
      actualOriginalCoverFirstJetTensor S hGeom s 1 B theta (coord x) ![L (e j),L (e i)] :=
    hValue ![L (e j),L (e i)]
  have hArgs : (fun t : Fin 2 => d (![L (e j),L (e i)] t)) =
      ![d (L (e j)),d (L (e i))] := by
    funext t
    fin_cases t <;> rfl
  rw [hArgs] at hNative
  rw [hNative]
  have h := same_actual_affine_covariant_row_has_its_literal_twelve_coordinates
    S hGeom s B hB center L theta x hz.1 hDiff
    (0 : CoverOneTensor) (fun _ => 1) (differentiableAt_const _) j i c
  simpa only [map_zero, WithLp.ofLp_zero,
    Pi.zero_apply, zero_apply, add_zero, fderiv_const_apply, zero_div, zero_smul,
    unit_weight_symbol, smul_zero, Y, A, kappa, Gamma, Aref, read, pull, coord,
    e, b, idx, z, EuclideanSpace.basisFun_apply] using h

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (_hP : Nonempty (ASDGeometry.Complement S.completion))
      (_hν : 0 < ν),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        let theta := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
        ∀ (center : Model 4) (L : Model 4 ≃L[ℝ] Model 4) (x : Model 4)
          (hz : center + L x ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart),
          let z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart := ⟨center + L x,hz⟩
          let q := ASDAdjoint.coverPoint ν C.chart z
          let d := ASDAdjoint.coverTangent ν C.chart z
          let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
          let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
          let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
          let e := EuclideanSpace.basisFun (Fin 4) ℝ
          let kappa := fun c a l : Fin 3 => b.repr
            (originalModelCommutatorBilinear (b (idx a)) (b (idx l))) (idx c)
          let coord := fun y : Model 4 => center + L y
          let pull := fun y => (theta (coord y)).compContinuousLinearMap
            (fun _ : Fin 1 => L.toContinuousLinearMap)
          let read := fun y => tensorBodyRead (pull y)
          let Aref := fun j : Fin 4 =>
            originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))
          let A := fun (c : Fin 3) (j : Fin 4) => b.repr (Aref j) (idx c)
          let Gamma := fun j i o : Fin 4 =>
            (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
          let Y := fun j : Fin 4 => fderiv ℝ read x (e j) +
            referenceCovariantMatrix kappa Gamma A j (read x)
          ∀ (j i : Fin 4) (c : Fin 3),
            (Y j).ofLp (c,i) = b.repr
              (C.fiberIsometry z (CovariantSobolev.jetAt ASDAdjoint.AdjointModel
                S.metricData.metric S.nativeAdjoint.val T 1 q
                ![d (L (e j)),d (L (e i))])) (idx c) := the_very_same_regular_jet_gives_the_twelve_affine_reference_coordinates.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameRegularJetGivesTheTwelveAffineReferenceCoordinates
