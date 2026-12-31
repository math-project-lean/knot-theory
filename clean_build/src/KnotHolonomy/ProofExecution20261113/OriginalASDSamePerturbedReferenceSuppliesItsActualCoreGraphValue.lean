import KnotHolonomy.FullContracts20261013.CovariantSobolevZero
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePerturbedReferenceHasItsActualOrbifoldEquationCore

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePerturbedReferenceSuppliesItsActualCoreGraphValue

universe u

def ExpectedWholeB2531 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (P.family side)),
    S.GeometryConditions → P.CutoffConditions →
    (∀ side : Bool,
      let Kb := ASDGeometry.endKnot (K := K) side
      ∃ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0)
        (A : FloerPerturbations.SmoothConnection Kb)
        (B : FloerGeometricContracts.BoundaryRealizationData Kb ν ell hn A k)
        (Gd : FloerCriticalContracts.BoundaryGradientOutput Kb ν ell hn A k B)
        (T : FloerCriticalContracts.TotalGradientOutput Kb ν ell hn A k B)
        (N : FloerCriticalContracts.NativePerturbationRealizationOutput Kb ν ell hn A k B Gd)
        (_normalization : FloerCriticalContracts.NativeFlowNormalizationOutput Kb ν ell hn A k B Gd T)
        (hFamily : B.family = P.family side)
        (c : FloerGeometricContracts.Core Kb ν ell hn A k),
        FloerGeometricContracts.coreConnection A c.val = S.boundary side ∧
        CobordismPerturbations.SmoothGradientBoundaryAgreement Kb ν ell hn A k B Gd N
          (hFamily.symm ▸ V side) ∧
        HasFDerivAt (𝕜 := ℝ)
          (FloerCriticalContracts.imoriFunctional Kb ν ell hn A k B (P.fixed side))
          0 (FloerGeometricContracts.coreToBanach Kb ν ell hn A k c)) →
    let G := S.completion
    let M := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let Aref := S.reference
    let g := S.metricData.metric
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let F := ASDAdjoint.AdjointModel
    let W := ASDAdjoint.Fiber E
    let Z := Model 4
    let Tan := TangentSpace (𝓡 4) (M := M)
    (∀ a : M,
      @Measurable M (F →L[ℝ] F) (borel M) (borel (F →L[ℝ] F))
        (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F W a).symmL ℝ q)) ∧
      @Measurable M (Z →L[ℝ] Z) (borel M) (borel (Z →L[ℝ] Z))
        (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z Tan q).symmL ℝ q))) →
    (∀ (R0 : CobordismPerturbations.EndRestrictionOutput S S.reference.val.val)
      (W0 : ASDClosedGraph.TwoForm E),
      (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        R0.connection side r hr = S.boundary side) →
      CobordismPerturbations.LiftRepresents S P V S.reference.val.val R0 W0 →
      ∀ s : Completion.Surface d,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        ∀ z ∈ U, ∃ (O : Set (Model 4))
          (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) F),
          IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧ ContDiffOn ℝ ∞ f O ∧
          ∀ (y : ASDAdjoint.OffAxisSource ν C.chart), y.val ∈ O →
            ∀ v : Fin 2 → Model 4,
              f y.val v = C.fiberIsometry y
                (W0 (ASDAdjoint.coverPoint ν C.chart y)
                  (fun i => ASDAdjoint.coverTangent ν C.chart y (v i)))) →
      let a0 : CobordismPerturbations.ConnectionCore S :=
        letI : MeasurableSpace M := borel M
        ⟨CovariantSobolev.zeroCore (n := 4) F g S.nativeAdjoint.val ASDDomains.coefficientBasis
          S.measure (fun _ => 1) 1 (S.order - 1), by
          change ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 0
          intro s
          refine ⟨0, contDiffOn_const, ?_, ?_⟩
          · intro z v
            simp only [Pi.zero_apply, zero_apply, map_zero]
          · intro k z hz v
            simp only [Pi.zero_apply, zero_apply, map_zero]⟩
      let x0 : S.Configuration :=
        ASDDomains.ofCore E J S.atlas g S.measure Aref.val.val S.nativeAdjoint 1
          (S.order - 1) a0
      a0.val.val = 0 ∧ CobordismPerturbations.coreConnection S a0 = Aref.val.val ∧
      ∃ (R0 : CobordismPerturbations.EndRestrictionOutput S Aref.val.val)
        (W0 : ASDClosedGraph.TwoForm E) (F0 : ASDClosedGraph.TwoForm E)
        (b0 : CobordismPerturbations.EquationCore S),
        let y0 : CobordismPerturbations.EquationSpace S :=
          ASDDomains.ofCore E J S.atlas g S.measure Aref.val.val S.nativeAdjoint 2
            (S.order - 2) b0
        (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
          R0.connection side r hr = S.boundary side) ∧
        CobordismPerturbations.LiftRepresents S P V Aref.val.val R0 W0 ∧
        (∀ U : ASDClosedGraph.TwoForm E,
          CobordismPerturbations.LiftRepresents S P V Aref.val.val R0 U → U = W0) ∧
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2
          (fun q => (W0 q).toContinuousMultilinearMap) ∧
        ASDClosedGraph.CurvatureRepresents E Aref.val.val F0 ∧
        (∀ U : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E Aref.val.val U → U = F0) ∧
        (∀ q : M, b0.val.val q =
          (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap) ∧
        (∀ b : CobordismPerturbations.EquationCore S,
          (∀ q : M, b.val.val q =
            (ASDClosedGraph.selfDualPart E g (F0 + W0) q).toContinuousMultilinearMap) → b = b0) ∧
        (x0, y0) ∈
          CobordismPerturbations.CoreGraph S P V ∩ CobordismPerturbations.NonlinearGraph S P V ∧
        (y0.val = 0 → CobordismPerturbations.IsSolution S P V x0)

set_option linter.style.haveILetI false in
/-- The original zero deformation has its actual signed perturbed graph value.
The local regularity on the full uniformizing source is the input used in B1772. -/
theorem the_same_original_perturbed_reference_supplies_its_actual_core_graph_value :
    ExpectedWholeB2531.{u} := by
  intro K d ν omega S P V hGeometry hCutoff hCritical G M E J Aref g
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro F W Z Tan hBorel hLocal a0 x0
  obtain ⟨R0, hRef⟩ :=
    OriginalASDReferenceHasItsActualPerturbedEndRestrictions.the_original_reference_has_its_actual_perturbed_end_restrictions
      S hGeometry
  obtain ⟨W0, hLift, hUniqueW⟩ :=
    OriginalASDPerturbationHasItsActualSignedEndLift.the_original_perturbation_has_its_actual_signed_end_lift
      S P V Aref.val.val R0
  obtain ⟨hOrb, F0, b0, hF0, hUniqueF, hb0, hUniqueB⟩ :=
    OriginalASDSamePerturbedReferenceHasItsActualOrbifoldEquationCore.the_same_original_perturbed_reference_has_its_actual_orbifold_equation_core
      S P V hGeometry hCutoff hCritical hBorel R0 W0 hRef hLift (hLocal R0 W0 hRef hLift)
  have ha0 : a0.val.val = 0 := rfl
  have hConnection : CobordismPerturbations.coreConnection S a0 = Aref.val.val := by
    have hDifference :
        ASDClosedGraph.coreDifference E J S.atlas g S.measure Aref S.nativeAdjoint S.order
          (fun _ => 1) a0 = 0 := by
      funext q
      change (1 : ℝ) • a0.val.val q = 0
      exact (one_smul ℝ (a0.val.val q)).trans (congrFun ha0 q)
    change ASDAdjoint.addToConnection E Aref.val.val
      (ASDClosedGraph.coreDifference E J S.atlas g S.measure Aref S.nativeAdjoint S.order
        (fun _ => 1) a0) = Aref.val.val
    rw [hDifference]
    apply CovariantDerivative.ext
    funext s q
    apply ContinuousLinearMap.ext
    intro v
    rw [ASDAdjoint.addToConnection_apply]
    change Aref.val.val s q v + (0 : E.Fiber q) = Aref.val.val s q v
    exact add_zero _
  let y0 : CobordismPerturbations.EquationSpace S :=
    ASDDomains.ofCore E J S.atlas g S.measure Aref.val.val S.nativeAdjoint 2 (S.order - 2) b0
  have hAtConnection (A : E.NativeConnection) (hA : A = Aref.val.val) :
      ∃ R : CobordismPerturbations.EndRestrictionOutput S A,
        ASDClosedGraph.CurvatureRepresents E A F0 ∧
        CobordismPerturbations.LiftRepresents S P V A R W0 := by
    subst A
    exact ⟨R0, hF0, hLift⟩
  obtain ⟨R, hCurvature, hLiftAtCore⟩ :=
    hAtConnection (CobordismPerturbations.coreConnection S a0) hConnection
  have hCore : (x0, y0) ∈ CobordismPerturbations.CoreGraph S P V :=
    ⟨a0, b0, F0, W0, R, rfl, rfl, hCurvature, hLiftAtCore, hb0⟩
  have hGraph : (x0, y0) ∈ CobordismPerturbations.NonlinearGraph S P V :=
    subset_closure hCore
  exact ⟨ha0, hConnection, R0, W0, F0, b0, hRef, hLift, hUniqueW, hOrb, hF0, hUniqueF,
    hb0, hUniqueB, ⟨hCore, hGraph⟩, fun hy => ⟨y0, hy, hGraph⟩⟩

#print axioms the_same_original_perturbed_reference_supplies_its_actual_core_graph_value

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePerturbedReferenceSuppliesItsActualCoreGraphValue
