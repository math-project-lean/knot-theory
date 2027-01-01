import DG08961RelativeOriginal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set CategoryTheory
open scoped ContDiff Topology Manifold unitInterval TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry CurrentSphereInterpolation CurrentSphereCycle
open CurrentCoefficients SC20Actual MP01Port MP01Physical GC01 DG08961
/-- Same literal original sphere and named physical class, with actual finite
chart smoothing, compact interior homotopy, fixed poles/seams and positive
chain prism. No arbitrary smoothing or homology supplier as INPUT. -/
structure DG08OriginalData : Prop where
  originalSmooth (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
      (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d) (j : Fin (p+1)) (i : Fin 2) :
      letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
      let f := currentArchiveFormulaSphere x d (p+1) (Nat.zero_lt_succ p) w hw h j i
      ∃ (g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))) (Q : f.Homotopy g),
        ContMDiff (𝓡 2) (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z => (g z).val) ∧
        IsCompact (range Q) ∧
        (∀ t : I, Q (t,Sphere2.north)=f Sphere2.north ∧ Q (t,Sphere2.south)=f Sphere2.south) ∧
        smoothPhysicalClass x d p g = actualAdjacentMembrane x d p j i
  originalRelative
      (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
      (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d) (j : Fin (p+1)) (i : Fin 2)
      {S A : Set Sphere2} (hS : IsClosed S) (hA : IsOpen A) (hSA : S ⊆ A) :
      letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
      let f := currentArchiveFormulaSphere x d (p+1) (Nat.zero_lt_succ p) w hw h j i
      ContMDiffOn (𝓡 2) (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z => (f z).val) A →
      ∃ (g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))) (Q : f.Homotopy g),
        ContMDiff (𝓡 2) (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z => (g z).val) ∧
        IsCompact (range Q) ∧ (∀ t : I, ∀ z ∈ S, Q (t,z)=f z) ∧
        smoothPhysicalClass x d p g = actualAdjacentMembrane x d p j i
  originalPrism (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
      {f g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))}
      (Q : f.Homotopy g) :
      let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
      ((chainComplexQ (ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))).d 3 2).hom (positiveSpherePrism Q) =
        ((chainMap g).f 2).hom c - ((chainMap f).f 2).hom c
  originalOtherCopyAvoidance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
      {f g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))}
      (Q : f.Homotopy g) (z : I × Sphere2) :
      (actualGC01Data x d (p+1) (Nat.zero_lt_succ p)).firstCopy (Q z).val ∉
        range (inclusion (actualBoundary x d (p+1) (Nat.zero_lt_succ p)) false)
namespace DG08
theorem actual : DG08OriginalData where
  originalSmooth := original_archive_smooth_same_class
  originalRelative := original_archive_relative_seam
  originalPrism := original_positive_prism
  originalOtherCopyAvoidance := homotopy_avoids_other_copy
end DG08
end KnotHolonomy.ContractRevision20261117.SourceForward0306
