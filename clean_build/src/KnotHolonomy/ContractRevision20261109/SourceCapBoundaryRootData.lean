import KnotHolonomy.ContractRevision20261109.SourceActualCapMatchedBoundaryMetric

/-! A coupled choice of the already proved ACTUAL unit-root data. Every
boundary point receives this data from the unchanged SOURCE construction;
no abstract root or metric assumption is added to the final input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapBoundaryRootData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapBoundaryNormal
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeBoundaryGerm SourceActualCapNativeBoundaryProjection
open SourceActualCapNativeRootMetric SourceActualCapBoundaryTube SourceSphereBoundaryDifferential

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

structure CapMetricRootData (n : ℕ) where
  baseSet : Set (CapCollarSource x d)
  baseSet_open : IsOpen baseSet
  depth : baseSet ⊆ {q | q.2.val < capNativeCollarWidth x d}
  root : NativeCollarRoot x d
  source_on : baseSet ×ˢ univ ⊆ root.source
  target_on : baseSet ×ˢ univ ⊆ root.target
  base_eq : ∀ q ∈ baseSet, ∀ v : NormalE2, (root (q,v)).1 = q
  norm_eq : ∀ q ∈ baseSet, ∀ v : NormalE2, ‖(root (q,v)).2‖ = ‖v‖
  projection_eq : ∀ q ∈ baseSet, ∀ v : NormalE2,
    capPositiveNativeProjection x d n q v =
      capBoundaryTube x d ((q.1,coverMap n (root (q,v)).2),q.2.val)

theorem exists_capMetricRootData (n : ℕ) (hn : 0 < n)
    (q : CapCollarSource x d) (hq : q.2.val < capNativeCollarWidth x d) :
    ∃ R : CapMetricRootData x d n, q ∈ R.baseSet := by
  obtain ⟨U,hU,hqU,hdepth,e,hes,het,hread,_,_⟩ := exists_capNativeRootMetric x d n hn q hq
  exact ⟨⟨U,hU,hdepth,e,hes,het,(fun q h v => (hread q h v).1),
    (fun q h v => (hread q h v).2.1),(fun q h v => (hread q h v).2.2)⟩,hqU⟩

def capActualBoundaryRoot (n : ℕ) (hn : 0 < n) (k : Circle) : CapMetricRootData x d n :=
  Classical.choose (exists_capMetricRootData x d n hn (collarZero x d k) (capNativeCollarWidth_pos x d))

theorem capActualBoundaryRoot_contains (n : ℕ) (hn : 0 < n) (k : Circle) :
    collarZero x d k ∈ (capActualBoundaryRoot x d n hn k).baseSet :=
  Classical.choose_spec (exists_capMetricRootData x d n hn (collarZero x d k) (capNativeCollarWidth_pos x d))

theorem capMetricRoot_depth (n : ℕ) (R : CapMetricRootData x d n)
    (q : CollarNormalSource x d) (hq : q.1 ∈ R.baseSet) :
    (R.root q).1.2.val < capCollarWidth x d := by
  rw [R.base_eq q.1 hq q.2]
  exact (R.depth hq).trans (capNativeCollarWidth_lt x d)

theorem capMetricRoot_positive (n : ℕ) (R : CapMetricRootData x d n)
    (q : CollarNormalSource x d) (hq : q.1 ∈ R.baseSet)
    (u : TangentSpace CollarNormalModel q) (hu : u ≠ 0) :
    0 < capNativeRootTensor x d R.root q u u :=
  capNativeRootTensor_positive x d R.root q (R.source_on ⟨hq,mem_univ _⟩)
    (capMetricRoot_depth x d n R q hq) u hu

#print axioms capActualBoundaryRoot
#print axioms capMetricRoot_positive
end KnotHolonomy.ContractRevision20261109.SourceCapBoundaryRootData
