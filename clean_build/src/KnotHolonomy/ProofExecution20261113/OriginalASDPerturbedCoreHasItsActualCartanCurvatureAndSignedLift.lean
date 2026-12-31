import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualCartanCurvatureAndSignedLift

universe u

open private actual_affine_curvature_representation
  from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

theorem the_original_perturbed_core_has_its_actual_cartan_curvature_and_signed_lift :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (P.family side)),
    S.GeometryConditions →
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∃ Fref : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
      (∀ U : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val U → U = Fref) ∧
      ∀ a : CobordismPerturbations.ConnectionCore S,
        let A := CobordismPerturbations.coreConnection S a
        ∃ (R : CobordismPerturbations.EndRestrictionOutput S A)
          (F W : ASDClosedGraph.TwoForm E),
          ASDClosedGraph.CurvatureRepresents E A F ∧
          CobordismPerturbations.LiftRepresents S P V A R W ∧
          (∀ U : ASDClosedGraph.TwoForm E,
            CobordismPerturbations.LiftRepresents S P V A R U → U = W) ∧
          ∀ (q : ASDGeometry.Complement G) (x y : TangentSpace (𝓡 4) q) (z : E.Fiber q),
            let b := a.val.val
            let db := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val b 1 q
            ASDAdjoint.AdjointFiber.toEnd _ (F q ![x,y]) z =
              ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![x,y]) z +
              ASDAdjoint.AdjointFiber.toEnd _ (db ![x,y] - db ![y,x]) z +
              ASDAdjoint.AdjointFiber.toEnd _ (b q ![x])
                (ASDAdjoint.AdjointFiber.toEnd _ (b q ![y]) z) -
              ASDAdjoint.AdjointFiber.toEnd _ (b q ![y])
                (ASDAdjoint.AdjointFiber.toEnd _ (b q ![x]) z) := by
  intro K d ν omega S P V hGeometry G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  obtain ⟨Fref, hFref, hReferenceUnique, hCartan⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action
      S
  refine ⟨Fref, hFref, hReferenceUnique, ?_⟩
  intro a
  have ha := a.val.property.1
  obtain ⟨F, hF, hFormula⟩ :=
    actual_affine_curvature_representation.{u,0} E J S.metricData.metric S.reference S.nativeAdjoint
      Fref a.val.val ha (hCartan a.val.val ha)
  let A := CobordismPerturbations.coreConnection S a
  obtain ⟨R, _⟩ :=
    OriginalASDPerturbedCoreHasItsActualEndRestrictions.the_original_perturbed_core_has_its_actual_end_restrictions
      S hGeometry a
  obtain ⟨W, hLift, hLiftUnique⟩ :=
    OriginalASDPerturbationHasItsActualSignedEndLift.the_original_perturbation_has_its_actual_signed_end_lift
      S P V A R
  have hDifference :
      ASDClosedGraph.coreDifference E J S.atlas S.metricData.metric S.measure S.reference
        S.nativeAdjoint S.order (fun _ => 1) a = a.val.val := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    change (1 : ℝ) • (a.val.val q) v = (a.val.val q) v
    exact one_smul ℝ _
  have hConnection : CobordismPerturbations.coreConnection S a =
      ASDAdjoint.addToConnection E S.reference.val.val a.val.val := by
    unfold CobordismPerturbations.coreConnection ASDClosedGraph.coreConnection
    rw [hDifference]
  refine ⟨R, F, W, ?_, hLift, hLiftUnique, hFormula⟩
  rw [hConnection]
  exact hF

#print axioms the_original_perturbed_core_has_its_actual_cartan_curvature_and_signed_lift

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualCartanCurvatureAndSignedLift
