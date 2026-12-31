import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

noncomputable section
open Bundle Function Manifold Set Filter ContinuousLinearMap
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDProductReferenceHasItsActualZeroTimeCurvature
universe u


open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

set_option linter.unusedVariables false in
def ExpectedWholeB2510 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∃ Fref : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E A Fref ∧
      (∀ F' : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E A F' → F' = Fref) ∧
      (  ∀ (a : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ASDAdjoint.SmoothOriginalSection E s → ∀ q : ASDGeometry.Complement G,
        let tX := a q ![X q];
        let tY := a q ![Y q];
        let dt := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![X q,Y q] -
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![Y q,X q];
        ASDClosedGraph.nativeCurvatureAction E (ASDAdjoint.addToConnection E A a) X Y s q =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![X q,Y q]) (s q) +
            ASDAdjoint.AdjointFiber.toEnd _ dt (s q) +
            ASDAdjoint.AdjointFiber.toEnd _ tX (ASDAdjoint.AdjointFiber.toEnd _ tY (s q)) -
            ASDAdjoint.AdjointFiber.toEnd _ tY (ASDAdjoint.AdjointFiber.toEnd _ tX (s q))) ∧

      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        ∀ (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          let q := ASDGeometry.endPoint G side p hp
          let e := ASDGeometry.endVector G side p hp
          let spatialPart := fun v : TangentSpace Completion.ambientEndModel p =>
            (⟨v.1, 0⟩ : TangentSpace Completion.ambientEndModel p)
          let time := (⟨0, 1⟩ : TangentSpace Completion.ambientEndModel p)
          (∀ (v w : TangentSpace Completion.ambientEndModel p)
            (z : E.Fiber q),
            let curv := KnotHolonomy.Dots.Development.ManifoldConnections.complementCurvature
              (ASDGeometry.endKnot (K := K) side) (S.boundary side).val
              (ASDGeometry.endBoundaryPoint G side p hp)
              (ASDGeometry.endSpatialVector G side p hp v)
              (ASDGeometry.endSpatialVector G side p hp w)
            ASDReference.endCoefficient E side q
              (ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![e v, e w]) z) =
              WithLp.toLp 2 (fun i => ∑ j : Fin 2, curv i j * ASDReference.endCoefficient E side q z j)) ∧
          (∀ v w, Fref q ![e v, e w] = Fref q ![e (spatialPart v), e (spatialPart w)]) ∧
          (∀ (v w : TangentSpace Completion.ambientEndModel p), v.1 = 0 →
            Fref q ![e v, e w] = 0 ∧ Fref q ![e w, e v] = 0) ∧
          (∀ (C : ASDClosedGraph.TwoForm E) (w : TangentSpace Completion.ambientEndModel p),
            (Fref + C) q ![e time, e w] = C q ![e time, e w] ∧
            (Fref + C) q ![e w, e time] = C q ![e w, e time])

/-- The original end coefficient reads the same fiber through its end trivialization. -/
private theorem endCoefficient_injective
    {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    Function.Injective (ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
  let endChart := if side then E.outer else E.inner
  letI : endChart.IsLinear ℂ := by cases side <;> dsimp [endChart] <;> infer_instance
  have hBase : q.val ∈ endChart.baseSet := by
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  let coordinates := endChart.continuousLinearEquivAt ℂ q.val hBase
  have hCoordinates (z : E.Fiber q) : ASDReference.endCoefficient E side q z = coordinates z := by
    rw [Trivialization.continuousLinearEquivAt_apply]
    cases side <;> rfl
  intro z w h
  exact coordinates.injective ((hCoordinates z).symm.trans (h.trans (hCoordinates w)))

theorem the_same_original_product_reference_has_its_actual_zero_time_curvature :
    ExpectedWholeB2510.{u} := by
  intro K disk ν omega S hGeom G E J g A D
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  obtain ⟨Fref, hRef, hUnique, hReadEnd⟩ :=
    OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature.the_original_perturbed_reference_has_its_actual_spatial_end_curvature.{u}
      S hGeom
  obtain ⟨Fcart, hCartan, _, hAffine⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action.{u}
      S
  have hSame : Fcart = Fref := hUnique Fcart hCartan
  rw [hSame] at hAffine
  refine ⟨Fref, hRef, hUnique, hAffine, ?_⟩
  intro side p ht hp q e spatialPart time
  let T := TangentSpace Completion.ambientEndModel p
  have hRead := hReadEnd side p ht hp
  have hSpatialVector (v : T) : ASDGeometry.endSpatialVector G side p hp (spatialPart v) =
      ASDGeometry.endSpatialVector G side p hp v := rfl
  have hSpatial (v w : T) :
      Fref q ![e v, e w] = Fref q ![e (spatialPart v), e (spatialPart w)] := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    apply endCoefficient_injective E side p hp
    have hFull := hRead v w z
    have hPlane := hRead (spatialPart v) (spatialPart w) z
    dsimp only at hFull hPlane
    rw [hSpatialVector v, hSpatialVector w] at hPlane
    exact hFull.trans hPlane.symm
  have hTemporal (v w : T) (hv : v.1 = 0) :
      Fref q ![e v, e w] = 0 ∧ Fref q ![e w, e v] = 0 := by
    have hPart : spatialPart v = 0 := by
      change (v.1, (0 : ℝ)) = (0, 0)
      rw [hv]
    have hZero : e (spatialPart v) = 0 := by
      rw [hPart]
      simp only [e, ASDGeometry.endVector, map_zero]
    constructor
    · rw [hSpatial v w, hZero]
      exact (Fref q).map_coord_zero (0 : Fin 2) rfl
    · rw [hSpatial w v, hZero]
      exact (Fref q).map_coord_zero (1 : Fin 2) rfl
  refine ⟨hRead, hSpatial, hTemporal, ?_⟩
  intro C w
  have hTime := hTemporal time w rfl
  constructor
  · change Fref q ![e time, e w] + C q ![e time, e w] = C q ![e time, e w]
    rw [hTime.1, zero_add]
  · change Fref q ![e w, e time] + C q ![e w, e time] = C q ![e w, e time]
    rw [hTime.2, zero_add]

end KnotHolonomy.ProofExecution20261113.OriginalASDProductReferenceHasItsActualZeroTimeCurvature
