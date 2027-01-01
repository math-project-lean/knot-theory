import KnotHolonomy.ContractRevision20261020.NativePerturbedCurvatureSmoothness
import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorFromTests

/-! The SAME native curvature of a smooth original Aref+a is a smooth
original tensor in every actual chart. This is a consequence of the native
curvature representation and the same fixed reference curvature. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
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
theorem originalPerturbedCurvature_smoothTensor
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (Fref F : ASDClosedGraph.TwoForm E)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hF : ASDClosedGraph.CurvatureRepresents E (addToConnection E Aref.val.val a) F) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    CovariantSobolev.SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply nativeSmoothTensor_of_smoothGlobalContractions AdjointModel
  intro X hX
  have h := originalPerturbedCurvature_contraction_smooth E J Aref Dref a ha Fref F hFref hF
    (X 0) (X 1) (hX 0) (hX 1)
  have hp : (fun q => F q ![X 0 q,X 1 q]) =
      (fun q => F q (fun i : Fin 2 => X i q)) := by
    funext q
    exact congrArg (F q) (NativeCurvatureUniqueness.fin_two_eta (fun i => X i q))
  rw [hp] at h
  exact h

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
