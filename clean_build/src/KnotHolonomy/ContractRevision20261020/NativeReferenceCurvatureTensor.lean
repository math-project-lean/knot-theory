import KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorFromTests

/-! The same native reference curvature satisfies the literal original
SmoothTensor predicate throughout the original ordinary complement. Its
full chart regularity is derived from its native curvature representation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

include Dref in
/-- The SAME Fref already representing the original native connection is
smooth in every original ordinary manifold and bundle chart. No separate
smoothness witness, field, or connection is supplied. -/
theorem originalReferenceCurvature_smoothTensor
    (Fref : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    CovariantSobolev.SmoothTensor AdjointModel
      (fun q => (Fref q).toContinuousMultilinearMap) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply nativeSmoothTensor_of_smoothGlobalContractions AdjointModel
  intro X hX
  have h := originalReferenceCurvature_contraction_smooth E J Aref Dref Fref hFref
    (X 0) (X 1) (hX 0) (hX 1)
  have hp : (fun q => Fref q ![X 0 q,X 1 q]) =
      (fun q => Fref q (fun i : Fin 2 => X i q)) := by
    funext q
    exact congrArg (Fref q) (NativeCurvatureUniqueness.fin_two_eta (fun i => X i q))
  rw [hp] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness
