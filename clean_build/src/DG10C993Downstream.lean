import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG10
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10C993
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG08961 MP01Port MP01Physical CategoryTheory
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open CurrentSphereCycle

open DG10R992 DG10R985
theorem finite_actual_zero_isolated
 {X:Type*} [MetricSpace X] (C:Set X) (hC:C.Finite) (z:X) :
 ∃r:ℝ,0<r ∧ ∀y∈ball z r,y∈C→y=z := by
 have hd:(C \ {z}).Finite:=hC.subset sdiff_subset
 have hz:z∈(C \ {z})ᶜ:=by simp
 obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hd.isClosed.isOpen_compl z hz
 refine ⟨r,hr,?_⟩
 intro y hy hyC
 by_contra hne
 exact hball hy ⟨hyC,by simpa using hne⟩

/-- Actual downstream zero-isolation input, not the DG11 oriented-count theorem.
The right representative is literally unchanged; the left class is the exact
original membrane class, including equal original labels as separate copies. -/
theorem dg11_mp07_actual_pair_input
 (D:DG10Data) (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) :
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 ∃g:Fin (p+1)→Fin 2→C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 (∀j i,smoothPhysicalClass x d p (g j i)=actualAdjacentMembrane x d p j i) ∧
 ∀j i k l,∃F:C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 ContMDiff (𝓡 2) IC ∞ (fun a=>(F a).val) ∧
 smoothPhysicalClass x d p F=actualAdjacentMembrane x d p j i ∧
 ActualPairRegular x d (p+1) (Nat.zero_lt_succ p) F (g k l) ∧
 {z:Sphere2×Sphere2 | (F z.1).val=(g k l z.2).val}.Finite ∧
 (∀z:Sphere2×Sphere2,∃r:ℝ,0<r ∧ ∀y∈ball z r,
   (F y.1).val=(g k l y.2).val→y=z) ∧
 ∃Q:(g j i).Homotopy F,
   let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
   ((chainComplexQ (ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))).d 3 2).hom (positiveSpherePrism Q) =
     ((chainMap F).f 2).hom c - ((chainMap (g j i)).f 2).hom c := by
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 obtain ⟨g,hclass,_,_,pairs⟩:=D.actualPairs x d p w hw h
 refine ⟨g,hclass,?_⟩
 intro j i k l
 obtain ⟨F,hF,hcl,hreg,hfinite,Q,hQ⟩:=pairs j i k l
 exact ⟨F,hF,hcl,hreg,hfinite,fun z=>finite_actual_zero_isolated _ hfinite z,Q,hQ⟩

/-- Read the actual cap-valued parameter family and its onto normal derivative. -/
theorem canonical_physical_normal_onto
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) (q:Sphere2) :
 letI := capFilledChartedSpace x d n hn
 ∃P:CapFilledCarrier x d n,∃r:ℝ,0<r ∧
 ∃F:E4→C(Sphere2,ActualCapInterior x d n hn),
 ∀v,‖v‖<r→
 (∃Q:f.Homotopy (F v),IsCompact (range Q)) ∧
 (extChartAt IC P (F v q).val=extChartAt IC P (f q).val+v) ∧
 ∀z:E4,Function.Surjective (fderiv ℝ (fun w:E4=>extChartAt IC P (F w q).val-z) v) := by
 letI := capFilledChartedSpace x d n hn
 obtain ⟨P,r,hr,F,hF⟩:=DG10.actual.physicalNormal x d n hn f q
 refine ⟨P,r,hr,F,?_⟩
 intro v hv
 obtain ⟨Q,he,hd⟩:=hF v hv
 refine ⟨Q,he,?_⟩
 intro z
 rw [(hd z).fderiv]
 exact fun u=>⟨u,rfl⟩

/-- Canonical constructor is actually applied, not only checked by name. -/
theorem canonical_pair_input
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) : OriginalFamilyOutput x d p :=
 DG10.actual.actualPairs x d p w hw h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10C993
