import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualSphereSmoothPoles
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentWidthReferenceComparison

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory AlgebraicTopology
open scoped ContDiff Topology Manifold unitInterval

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceActualCapIntrinsicCollar GC01

namespace DG08
open CurrentSphereGeometry CurrentSphereCycle CurrentLoopCircle

/-- A relative prism from the original archived-formula sphere on the
actual source collar, rather than from its reference-width substitute. -/
def ArchiveSmoothWitness (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (j : Fin n) (i : Fin 2) : Prop :=
  letI := capFilledChartedSpace x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  let W := actualGC01Data x d n hn
  let f := currentArchiveFormulaSphere x d n hn w hw h j i
  ∃ (g : C(Sphere2,ActualCapInterior x d n hn)) (Q : f.Homotopy g),
    ContMDiff (𝓡 2) IC ∞ (fun p => (g p).val) ∧ IsCompact (range Q) ∧
    (∀ t : I, Q (t,Sphere2.north)=f Sphere2.north ∧ Q (t,Sphere2.south)=f Sphere2.south) ∧
    (∀ z, W.firstCopy (Q z).val ∉ range (inclusion (actualBoundary x d n hn) false)) ∧
    (HomologicalComplex.homologyMap (chainMap g) 2).hom currentPositiveSphereGenerator =
      (currentInteriorAdjacentClass x d n hn
        (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
        (currentNumberedRadialSheet x d n hn j) (originalInteriorCircle x d i)).hom
        (ULift.up (1:ℚ))

theorem archiveSmoothWitness (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (j : Fin n) (i : Fin 2) : ArchiveSmoothWitness x d n hn w hw h j i := by
  let := capFilledChartedSpace x d n hn
  let f := currentArchiveFormulaSphere x d n hn w hw h j i
  dsimp only [ArchiveSmoothWitness]
  obtain ⟨g,Q,hg,hcomp,hfixed⟩ := actualSphere_finite_smooth_fix_poles x d n hn f
  have hc := congrArg (fun k => k.hom (ULift.up (1:ℚ)))
    (CurrentSphereInterpolation.sphereMembraneClass_eq_of_homotopy Q)
  refine ⟨g,Q,hg,hcomp,hfixed,?_,hc.symm.trans
    (currentArchiveFormula_positive_push x d n hn w hw h j i)⟩
  rintro z ⟨a,ha⟩
  change inclusion (actualBoundary x d n hn) false a =
    inclusion (actualBoundary x d n hn) true (Q z).val at ha
  have e := (inclusion_eq_iff (actualBoundary x d n hn) false true _ _).mp ha
  exact e.2.elim (fun e => Bool.noConfusion e) (fun hb => (Q z).property (e.1 ▸ hb))

end DG08

structure DG08Data : Prop where
  originalArchiveSmooth : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (j : Fin n) (i : Fin 2), DG08.ArchiveSmoothWitness x d n hn w hw h j i

theorem actualDG08Data : DG08Data :=
  ⟨DG08.archiveSmoothWitness⟩

#print axioms DG08.archiveSmoothWitness
#print axioms actualDG08Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
