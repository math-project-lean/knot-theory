import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualSphereSmoothPoles
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentWidthReferenceComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentOrderedSmoothConsumer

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
open SourceActualCapIntrinsicCollar CurrentSphereGeometry CurrentSphereCycle GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (j : Fin n) (i : Fin 2)
variable (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d)

/-- An actual smooth consumer of the CP031 two-quarter scalar clamp on
the original ordered source and current qualified cover, for every admissible width. The proof fixes
the original endpoints of the distinct ordered sheets without requiring
source smoothness; the GC01 double seam and second copy are never visited.
The north-positive normalized class is literally the retained signed one. -/
theorem archiveWidthOrdered_smooth_relative_poles :
    letI := capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let W := actualGC01Data x d n hn
    let f := currentArchiveFormulaSphere x d n hn w hw h j i
    ∃ (g : C(Sphere2,ActualCapInterior x d n hn)) (Q : f.Homotopy g),
      ContMDiff (𝓡 2) IC ∞ (fun p => (g p).val) ∧ IsCompact (range Q) ∧
      (∀ t : I, Q (t,Sphere2.north)=f Sphere2.north ∧ Q (t,Sphere2.south)=f Sphere2.south) ∧
      (∀ z, W.firstCopy (Q z).val ∉ range (inclusion (actualBoundary x d n hn) false)) ∧
      ((HomologicalComplex.homologyMap (chainMap g) 2).hom currentPositiveSphereGenerator =
        (currentInteriorAdjacentClass x d n hn
          (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
          (currentNumberedRadialSheet x d n hn j) (originalInteriorCircle x d i)).hom
          (ULift.up (1:ℚ))) ∧
      (j.val=0 → (HomologicalComplex.homologyMap (chainMap g) 2).hom currentPositiveSphereGenerator = 0) := by
  letI := capFilledChartedSpace x d n hn
  let W := actualGC01Data x d n hn
  let f := currentArchiveFormulaSphere x d n hn w hw h j i
  dsimp only
  obtain ⟨g,Q,hg,hcomp,hpole⟩ := actualSphere_finite_smooth_fix_poles x d n hn f
  have hcls := congrArg (fun k => k.hom (ULift.up (1:ℚ)))
    (CurrentSphereInterpolation.sphereMembraneClass_eq_of_homotopy Q)
  refine ⟨g,Q,hg,hcomp,hpole,?_,hcls.symm.trans
    (currentArchiveFormula_positive_push x d n hn w hw h j i),?_⟩
  · rintro z ⟨y,hy⟩
    change inclusion (actualBoundary x d n hn) false y =
      inclusion (actualBoundary x d n hn) true (Q z).val at hy
    have h := (inclusion_eq_iff (actualBoundary x d n hn) false true _ _).mp hy
    exact h.2.elim (fun h => Bool.noConfusion h) (fun hb => (Q z).property (h.1 ▸ hb))
  · intro hz
    have hF : j = ⟨0,hn⟩ := Fin.ext hz
    apply hcls.symm.trans
    change (HomologicalComplex.homologyMap (chainMap (currentArchiveFormulaSphere x d n hn w hw h j i))
      2).hom currentPositiveSphereGenerator = 0
    rw [hF]
    exact (congrArg (fun k => k.hom (ULift.up (1:ℚ)))
      (CurrentSphereInterpolation.sphereMembraneClass_eq_of_homotopy
        (currentArchiveFormulaSphereHomotopy x d n hn w hw h ⟨0,hn⟩ i))).trans
      (currentOrderedSphere_push_positive_generator_zero x d n hn i)

#print axioms archiveWidthOrdered_smooth_relative_poles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
