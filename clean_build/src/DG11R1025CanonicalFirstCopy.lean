import DG11R1025ActualFirstCopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1025
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
open DG08961 MP01Port MP01Physical DG10R990

theorem canonical_actual_first_copy
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) :
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 ∃g:Fin (p+1)→Fin 2→C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 (∀j i,smoothPhysicalClass x d p (g j i)=actualAdjacentMembrane x d p j i) ∧
 (∀j i,ContMDiff (𝓡 2) IC ∞ (fun a=>(g j i a).val)) ∧
 ∀j i k l,∃F:C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 ContMDiff (𝓡 2) IC ∞ (fun a=>(F a).val) ∧
 smoothPhysicalClass x d p F=actualAdjacentMembrane x d p j i ∧
 ActualPairRegular x d (p+1) (Nat.zero_lt_succ p) F (g k l) ∧
 {z:Sphere2×Sphere2 | (F z.1).val=(g k l z.2).val}.Finite ∧
 ∀z:Sphere2×Sphere2,(F z.1).val=(g k l z.2).val→
 let a:=sourcePairChart z.1 z.2
 z∈a.source ∧ ∃Q:CapFilledCarrier x d (p+1),
 inclusion (actualBoundary x d (p+1) (Nat.zero_lt_succ p)) true (F z.1).val∈
   (actualDoubleInteriorChart x d (p+1) (Nat.zero_lt_succ p) true Q).source ∧
 inclusion (actualBoundary x d (p+1) (Nat.zero_lt_succ p)) true (g k l z.2).val∈
   (actualDoubleInteriorChart x d (p+1) (Nat.zero_lt_succ p) true Q).source ∧
 Function.Bijective (fderiv ℝ (fun y=>
   tangentNormalSplit4.symm (actualDoubleInteriorChart x d (p+1) (Nat.zero_lt_succ p) true Q
     (inclusion (actualBoundary x d (p+1) (Nat.zero_lt_succ p)) true (F (a.symm y).1).val))-
   tangentNormalSplit4.symm (actualDoubleInteriorChart x d (p+1) (Nat.zero_lt_succ p) true Q
     (inclusion (actualBoundary x d (p+1) (Nat.zero_lt_succ p)) true (g k l (a.symm y).2).val))) (a z)) := by
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 obtain ⟨g,hclass,hg,_,pairs⟩:=DG10.actual.actualPairs x d p w hw h
 refine ⟨g,hclass,hg,?_⟩
 intro j i k l
 obtain ⟨F,hF,hcl,hreg,hfinite,_⟩:=pairs j i k l
 exact ⟨F,hF,hcl,hreg,hfinite,
   actual_pair_first_copy_regular x d (p+1) (Nat.zero_lt_succ p) F (g k l) hF (hg k l) hreg⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1025
