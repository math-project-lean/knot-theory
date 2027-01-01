import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereFamilyDescent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08OriginalCapFiniteSmoothing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentPositiveOrderedConsumer
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open CurrentSphereGeometry CurrentSphereCycle GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (W : GC01Data x d n hn)
variable (j : Fin n) (i : Fin 2)

/-- The actual ordered sphere is the finite-chart algorithm's input,
not a homotopy-equivalent surrogate. The positive H₂ class and literal
GC01 copy are read back from the resulting smooth endpoint. -/
theorem currentOrdered_finiteSmooth_rel
    {S A : Set Sphere2} (hS : IsClosed S) (hA : IsOpen A) (hSA : S ⊆ A) :
    letI := capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let f := currentOrderedInteriorSphere x d n hn j i
    ContMDiffOn (𝓡 2) IC ∞ (fun p => (f p).val) A →
    ∃ (g : C(Sphere2,ActualCapInterior x d n hn)) (Q : f.Homotopy g),
      ContMDiff (𝓡 2) IC ∞ (fun p => (g p).val) ∧
      IsCompact (range Q) ∧
      (∀ t : I, ∀ p ∈ S, Q (t,p) = f p) ∧
      (∀ z, W.firstCopy (Q z).val ∉ range (inclusion (actualBoundary x d n hn) false)) ∧
      (HomologicalComplex.homologyMap (chainMap g) 2).hom currentPositiveSphereGenerator =
        (currentInteriorAdjacentClass x d n hn
          (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
          (currentNumberedRadialSheet x d n hn j) (originalInteriorCircle x d i)).hom
          (ULift.up (1:ℚ)) := by
  letI := capFilledChartedSpace x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  let f := currentOrderedInteriorSphere x d n hn j i
  dsimp only
  intro hf
  obtain ⟨g,Q,hg,hQ,hfix⟩ := actualCap_finite_chart_smoothing (𝓡 2) x d n hn f hS hA hSA hf
  refine ⟨g,Q,hg,hQ,hfix,?_,?_⟩
  · rintro z ⟨y,hy⟩
    change inclusion (actualBoundary x d n hn) false y =
      inclusion (actualBoundary x d n hn) true (Q z).val at hy
    have hcomp := (inclusion_eq_iff (actualBoundary x d n hn) false true _ _).mp hy
    exact hcomp.2.elim (fun h => Bool.noConfusion h)
      (fun h => (Q z).property (hcomp.1 ▸ h))
  · have hcls := congrArg (fun k => k.hom (ULift.up (1:ℚ)))
      (CurrentSphereInterpolation.sphereMembraneClass_eq_of_homotopy Q)
    exact hcls.symm.trans (currentOrderedSphere_push_positive_generator x d n hn j i)

#print axioms currentOrdered_finiteSmooth_rel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
