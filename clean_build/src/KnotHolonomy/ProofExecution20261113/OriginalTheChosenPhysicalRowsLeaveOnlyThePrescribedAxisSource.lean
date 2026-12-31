import KnotHolonomy.ProofExecution20261113.OriginalTheTwoNativeAxisRowsGiveOneSignedTwelveComponentEquation
import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameRegularJetGivesTheTwelveAffineReferenceCoordinates

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff Manifold BigOperators Matrix
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead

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
open OriginalTheVerySameRegularJetGivesTheTwelveAffineReferenceCoordinates
open OriginalTheTwoNativeAxisRowsGiveOneSignedTwelveComponentEquation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenPhysicalRowsLeaveOnlyThePrescribedAxisSource

universe u

theorem the_chosen_physical_rows_leave_only_the_prescribed_axis_source :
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
          let dir := fun i : Fin 4 => d (L (e i))
          let gram := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
          let g := S.metricData.metric
          let D := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q
          let Tan := TangentSpace (𝓡 4) q
          ∀ (j : ASDAdjoint.Fiber S.bundle q) (γ : Tan [⋀^Fin 2]→L[ℝ] ℝ) (ε : ℝ),
            (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) = ε →
            -(∑ i : Fin 4, D ![CovariantSobolev.metricFrame g q i,
              CovariantSobolev.metricFrame g q i]) = 0 →
            (∃ a : Tan [⋀^Fin 2]→L[ℝ] ℝ,
              a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
              ∀ u v, D ![u,v] - D ![v,u] + γ ![u,v] • j = a ![u,v] • j) →
            let R := fun l : Fin 6 =>
              -((γ + ASDGeometry.hodgeAt S.completion g q γ)
                ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]) • C.fiberIsometry z j
            (∑ i : Fin 4, signedPrincipal gram ε i (fderiv ℝ read x (e i))) +
              (∑ i : Fin 4, signedPrincipal gram ε i
                (referenceCovariantMatrix kappa Gamma A i (read x))) =
              (WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
                Fin.cases (0 : ℝ) (fun l : Fin 3 => b.repr (R (pair3 l)) (idx r.1)) r.2) : Twelve) := by
  intro K disk ν omega S hGeom s hP hν
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro C
  obtain ⟨B,hB,hRead⟩ :=
    the_very_same_regular_jet_gives_the_twelve_affine_reference_coordinates S hGeom s hP hν
  refine ⟨B,hB,?_⟩
  intro T hT theta center L x hz z q d gc b idx e kappa coord pull read Aref A Gamma
    dir gram g D Tan j γ ε hSign hDiag hASD R
  let Y := fun i : Fin 4 => fderiv ℝ read x (e i) +
    referenceCovariantMatrix kappa Gamma A i (read x)
  have hY : ∀ k i : Fin 4, ∀ c : Fin 3, (Y k).ofLp (c,i) =
      b.repr (C.fiberIsometry z (D ![dir k,dir i])) (idx c) :=
    hRead T hT center L x hz
  let W : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint g
      S.reference.val.val S.nativeAdjoint T hT 1
  have hJet : (fun w : Fin 2 → Tan => W q w) = D :=
    AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint g
      S.reference.val.val S.nativeAdjoint T hT 1 q
  rw [← hJet] at hDiag hASD hY
  have hSigned := the_two_native_axis_rows_give_one_signed_twelve_component_equation
    S hGeom s z L (W q) j γ Y ε hSign hDiag hASD hY
  rw [← Finset.sum_add_distrib]
  refine Eq.trans ?_ hSigned
  apply Finset.sum_congr rfl
  intro i _
  exact (map_add (signedPrincipal gram ε i) (fderiv ℝ read x (e i))
    (referenceCovariantMatrix kappa Gamma A i (read x))).symm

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
          let dir := fun i : Fin 4 => d (L (e i))
          let gram := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
          let g := S.metricData.metric
          let D := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q
          let Tan := TangentSpace (𝓡 4) q
          ∀ (j : ASDAdjoint.Fiber S.bundle q) (γ : Tan [⋀^Fin 2]→L[ℝ] ℝ) (ε : ℝ),
            (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) = ε →
            -(∑ i : Fin 4, D ![CovariantSobolev.metricFrame g q i,
              CovariantSobolev.metricFrame g q i]) = 0 →
            (∃ a : Tan [⋀^Fin 2]→L[ℝ] ℝ,
              a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
              ∀ u v, D ![u,v] - D ![v,u] + γ ![u,v] • j = a ![u,v] • j) →
            let R := fun l : Fin 6 =>
              -((γ + ASDGeometry.hodgeAt S.completion g q γ)
                ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]) • C.fiberIsometry z j
            (∑ i : Fin 4, signedPrincipal gram ε i (fderiv ℝ read x (e i))) +
              (∑ i : Fin 4, signedPrincipal gram ε i
                (referenceCovariantMatrix kappa Gamma A i (read x))) =
              (WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
                Fin.cases (0 : ℝ) (fun l : Fin 3 => b.repr (R (pair3 l)) (idx r.1)) r.2) : Twelve) := the_chosen_physical_rows_leave_only_the_prescribed_axis_source.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenPhysicalRowsLeaveOnlyThePrescribedAxisSource
