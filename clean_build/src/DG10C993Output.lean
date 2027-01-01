import DG10C993RegularWitness
import DG10R980SameFamily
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
def OriginalFamilyOutput
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 : Prop :=
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 ∃g:Fin (p+1)→Fin 2→C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 (∀j i,smoothPhysicalClass x d p (g j i)=actualAdjacentMembrane x d p j i) ∧
 (∀j i,ContMDiff (𝓡 2) IC ∞ (fun a=>(g j i a).val)) ∧
 (∀j i (m:ℕ) (J:Fin m→Fin (p+1)) (Jside:Fin m→Fin 2),
 FinitePositivePlateauControl x d p (g j i) m (fun t=>g (J t) (Jside t))) ∧
 ∀j i k l,∃F:C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 ContMDiff (𝓡 2) IC ∞ (fun a=>(F a).val) ∧
 smoothPhysicalClass x d p F=actualAdjacentMembrane x d p j i ∧
 ActualPairRegular x d (p+1) (Nat.zero_lt_succ p) F (g k l) ∧
 {z:Sphere2×Sphere2 | (F z.1).val=(g k l z.2).val}.Finite ∧
 ∃Q:(g j i).Homotopy F,
   let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
   ((chainComplexQ (ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))).d 3 2).hom (positiveSpherePrism Q) =
     ((chainMap F).f 2).hom c - ((chainMap (g j i)).f 2).hom c

theorem original_family_output
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) : OriginalFamilyOutput x d p := by
 classical
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 have all:=fun j i=>DG08.actual.originalSmooth x d p w hw h j i
 choose g Q hg hcomp hfix hclass using all
 refine ⟨g,hclass,hg,?_,?_⟩
 · intro j i m J Jside P U K hU hK hKU b hb hzero hbs r hr α β W hW hα hβ
   exact actual_positive_plateau_compact_fibers x d p
     (g j i) P U K hU hK hKU b hb hzero hbs r hr m (fun t=>g (J t) (Jside t))
     α β W hW hα hβ (hg j i) (fun t=>hg (J t) (Jside t))
 · intro j i k l
   obtain ⟨F,hF,⟨QF⟩,hreg,hfinite⟩:=actual_pair_regular_finite x d (p+1) (Nat.zero_lt_succ p)
     (g j i) (g k l) (hg j i) (hg k l)
   refine ⟨F,hF,?_,hreg,hfinite,QF,DG08.actual.originalPrism x d p QF⟩
   exact (smoothPhysicalClass_homotopy x d p (g j i) F QF).symm.trans (hclass j i)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10C993
