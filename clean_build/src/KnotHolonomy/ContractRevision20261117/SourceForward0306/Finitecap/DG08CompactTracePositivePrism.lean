import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08PhysicalPrismAndComplexPositiveClass
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08SmoothFilledSignedSheetsPrism
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (j : Fin n) (i : Fin 2)
variable (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
section Trace
variable {Y : Type} [TopologicalSpace Y] {f g : C(Sphere2,Y)} (P : f.Homotopy g)
def traceEnd (t : unitInterval) : C(Sphere2,Set.range P) where
  toFun q := ⟨P (t,q),⟨(t,q),rfl⟩⟩
  continuous_toFun := (P.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
def traceHomotopy : (traceEnd P 0).Homotopy (traceEnd P 1) where
  toFun z := ⟨P z,z,rfl⟩
  continuous_toFun := P.continuous.subtype_mk _
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- Construct the signed prism in chains of the literal geometric image, not just the
ambient cap. Consequently neither endpoint nor a prism simplex needs external support. -/
theorem compactTraceBoundary :
    IsCompact (Set.range P) ∧
    (∀ q,(traceEnd P 0 q).val = f q) ∧ (∀ q,(traceEnd P 1 q).val = g q) ∧
    (let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
     ((chainComplexQ (Set.range P)).d 3 2).hom (positiveSpherePrism (traceHomotopy P)) =
       ((chainMap (traceEnd P 1)).f 2).hom c - ((chainMap (traceEnd P 0)).f 2).hom c) :=
  ⟨isCompact_range P.continuous,P.apply_zero,P.apply_one,positiveSpherePrism_boundary (traceHomotopy P)⟩
end Trace
#print axioms compactTraceBoundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
