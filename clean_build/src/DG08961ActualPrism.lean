import DG08961ActualSmoothClass
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set CategoryTheory
open scoped ContDiff Topology Manifold unitInterval TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08961
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry CurrentSphereInterpolation CurrentSphereCycle
open CurrentCoefficients SC20Actual MP01Port MP01Physical GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
/-- Every point of the actual smoothing cylinder stays in the same original
interior and its true GC01 first-copy image misses the second copy. -/
theorem homotopy_avoids_other_copy
    {f g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))}
    (Q : f.Homotopy g) (z : I × Sphere2) :
    (actualGC01Data x d (p+1) (Nat.zero_lt_succ p)).firstCopy (Q z).val ∉
      range (inclusion (actualBoundary x d (p+1) (Nat.zero_lt_succ p)) false) := by
  rintro ⟨y,hy⟩
  change inclusion (actualBoundary x d (p+1) (Nat.zero_lt_succ p)) false y =
    inclusion (actualBoundary x d (p+1) (Nat.zero_lt_succ p)) true (Q z).val at hy
  have h := (inclusion_eq_iff (actualBoundary x d (p+1) (Nat.zero_lt_succ p)) false true _ _).mp hy
  exact h.2.elim (fun h => Bool.noConfusion h) (fun hb => (Q z).property (h.1 ▸ hb))
/-- Literal unnormalized original positive cycle and actual chain prism;
the terminal-minus-initial sign is fixed, not an arbitrary homologous class. -/
theorem original_positive_prism
    {f g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))}
    (Q : f.Homotopy g) :
    let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
    ((chainComplexQ (ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))).d 3 2).hom (positiveSpherePrism Q) =
      ((chainMap g).f 2).hom c - ((chainMap f).f 2).hom c :=
  positiveSpherePrism_boundary Q
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08961
