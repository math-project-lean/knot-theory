import KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineAxisScaleHasSmoothSignedPrincipalLowerAndSourceRows
import KnotHolonomy.ProofExecution20261113.OriginalTheChosenPhysicalRowsLeaveOnlyThePrescribedAxisSource

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (Twelve)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedPrincipal pair3)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherFullAxisAffineSmoothData
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain (referenceCovariantMatrix)
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 300000
local notation "V" => Model 4
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDMeasuredPRO002ActualAffineTwelveRows
open OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet
open OriginalTheSameAffineAxisScaleHasSmoothSignedPrincipalLowerAndSourceRows
open OriginalTheChosenPhysicalRowsLeaveOnlyThePrescribedAxisSource

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalAxisEquationsSupplyAllTheStrongAffineRows

universe u

/-- The connection is fixed before the normalization. The physical equation
then gives the strong equation everywhere off the axis in that same window. -/
theorem the_same_physical_axis_equations_supply_all_the_strong_affine_rows :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (_hP : Nonempty (ASDGeometry.Complement S.completion))
      (_hν : 0 < ν) (c : V)
      (_hc : ASDGeometry.normalProjection c = 0)
      (R : ℝ) (_hR : 0 < R)
      (_hBall : Metric.ball c R ⊆
        ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    ∀ (Z : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ Z U →
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    let g := S.metricData.metric
    let M := ASDGeometry.Complement S.completion
    ∀ (j : ∀ q : M, ASDAdjoint.Fiber S.bundle q)
      (γ : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ q : M,
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q;
        -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
          CovariantSobolev.metricFrame g q i]) = 0) →
      (∀ q : M,
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q;
        ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
          a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
          ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q = a ![u,v] • j q) →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
        let q := ASDAdjoint.coverPoint ν C.chart z
        let d := ASDAdjoint.coverTangent ν C.chart z
        ∀ v w : V, Z z.val ![v,w] =
          -((γ q + ASDGeometry.hodgeAt S.completion g q (γ q)) ![d v,d w]) •
            C.fiberIsometry z (j q)) →
      ∃ (L : V ≃L[ℝ] V) (ϵ : ℝ) (P : V → Fin 4 → Twelve →L[ℝ] Twelve)
        (D : V → Twelve →L[ℝ] Twelve) (F : V → Twelve),
        let coord := fun x : V => c + L x
        let W := coord ⁻¹' Metric.ball c R
        let e := EuclideanSpace.basisFun (Fin 4) ℝ
        let theta := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
        let pull := fun x => (theta (coord x)).compContinuousLinearMap
          (fun _ : Fin 1 => L.toContinuousLinearMap)
        let read := fun x => tensorBodyRead (pull x)
        IsOpen W ∧ (0 : V) ∈ W ∧ (ϵ = 1 ∨ ϵ = -1) ∧
        (∀ i, P 0 i = signedPrincipal 1 ϵ i) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun x => P x i) W) ∧
        ContDiffOn ℝ ∞ D W ∧ ContDiffOn ℝ ∞ F W ∧
        (∀ x ∈ W, coord x ∈ Off →
          (∑ i, P x i (fderiv ℝ read x (e i))) + D x (read x) = F x) := by
  intro K disk ν omega S hGeom s hP hν c hc R hR hBall
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro C U Off Z hZ T hT g M j γ hDiag hASD hLift
  obtain ⟨B, hB, hPhys⟩ :=
    the_chosen_physical_rows_leave_only_the_prescribed_axis_source S hGeom s hP hν
  obtain ⟨L, ϵ, hϵ, hdata⟩ :=
    the_same_affine_axis_scale_has_smooth_signed_principal_lower_and_source_rows
      S hGeom s c hc R hR hBall Z hZ B hB
  extract_lets coord W gc G e b idx kappa Gamma Aref P D Y F at hdata
  obtain ⟨hW, hz, hP0, hPs, hD, hF, hrow, hsign⟩ := hdata
  refine ⟨L, ϵ, P, D, F, ?_⟩
  intro coord' W' e' theta pull read
  refine ⟨hW, hz, hϵ, hP0, hPs, hD, hF, ?_⟩
  intro x hx hxOff
  let z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart := ⟨coord x, hxOff⟩
  let q := ASDAdjoint.coverPoint ν C.chart z
  let dir := fun i : Fin 4 => ASDAdjoint.coverTangent ν C.chart z (L (e i))
  let src := fun l : Fin 6 =>
    -((γ q + ASDGeometry.hodgeAt S.completion g q (γ q))
      ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]) • C.fiberIsometry z (j q)
  have hpair : src = Y x := by
    funext l
    exact (hLift z (L (e (ASDGeometry.pairFirst l))) (L (e (ASDGeometry.pairSecond l)))).symm
  let pack := fun v : Fin 6 → ASDAdjoint.AdjointModel =>
    (WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
      Fin.cases (0 : ℝ) (fun l : Fin 3 => b.repr (v (pair3 l)) (idx r.1)) r.2) : Twelve)
  have hsource : pack src = F x := congrArg pack hpair
  have heq := hPhys T hT c L x hxOff (j q) (γ q) ϵ
    (hsign x hx hxOff) (hDiag q) (hASD q)
  rw [hrow x (read x)]
  exact Eq.trans heq hsource

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (_hP : Nonempty (ASDGeometry.Complement S.completion))
      (_hν : 0 < ν) (c : V)
      (_hc : ASDGeometry.normalProjection c = 0)
      (R : ℝ) (_hR : 0 < R)
      (_hBall : Metric.ball c R ⊆
        ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    ∀ (Z : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ Z U →
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    let g := S.metricData.metric
    let M := ASDGeometry.Complement S.completion
    ∀ (j : ∀ q : M, ASDAdjoint.Fiber S.bundle q)
      (γ : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ q : M,
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q;
        -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
          CovariantSobolev.metricFrame g q i]) = 0) →
      (∀ q : M,
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q;
        ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
          a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
          ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q = a ![u,v] • j q) →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
        let q := ASDAdjoint.coverPoint ν C.chart z
        let d := ASDAdjoint.coverTangent ν C.chart z
        ∀ v w : V, Z z.val ![v,w] =
          -((γ q + ASDGeometry.hodgeAt S.completion g q (γ q)) ![d v,d w]) •
            C.fiberIsometry z (j q)) →
      ∃ (L : V ≃L[ℝ] V) (ϵ : ℝ) (P : V → Fin 4 → Twelve →L[ℝ] Twelve)
        (D : V → Twelve →L[ℝ] Twelve) (F : V → Twelve),
        let coord := fun x : V => c + L x
        let W := coord ⁻¹' Metric.ball c R
        let e := EuclideanSpace.basisFun (Fin 4) ℝ
        let theta := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
        let pull := fun x => (theta (coord x)).compContinuousLinearMap
          (fun _ : Fin 1 => L.toContinuousLinearMap)
        let read := fun x => tensorBodyRead (pull x)
        IsOpen W ∧ (0 : V) ∈ W ∧ (ϵ = 1 ∨ ϵ = -1) ∧
        (∀ i, P 0 i = signedPrincipal 1 ϵ i) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun x => P x i) W) ∧
        ContDiffOn ℝ ∞ D W ∧ ContDiffOn ℝ ∞ F W ∧
        (∀ x ∈ W, coord x ∈ Off →
          (∑ i, P x i (fderiv ℝ read x (e i))) + D x (read x) = F x) := the_same_physical_axis_equations_supply_all_the_strong_affine_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalAxisEquationsSupplyAllTheStrongAffineRows
