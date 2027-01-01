import KnotHolonomy.ContractRevision20261109.SourceCapFilledSlitHomology
import KnotHolonomy.ContractRevision20261109.SourceCapRadialTerminalTube
import KnotHolonomy.ContractRevision20261109.SourceSingularOpenMembrane

/-! Actual lower and upper membranes in the SAME filled cap, using one
terminal time common to all original sheets and all original cap loops.
The first open set is the original slit preimage. The second set remains
the indicated actual neighborhood: cover/retraction properties are not
inferred merely from containing the axis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapOpenMembrane
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapSlitSheets SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapRadialFilledExtension SourceActualCapMembraneCycle
open SourceCapFilledSlitHomology SourceCapRadialTerminalTube SourceFreeLoopMembrane
open SourceFreeLoopMembraneMap SourceSingularSquareSubdivision SourceSingularMembraneSplit
open SourceSingularStripRestriction SourceSingularOpenMembrane

theorem pathChain_eq_of_pointwise {X : Type*} [TopologicalSpace X]
    {p q r s : X} (gamma : Path p q) (eta : Path r s)
    (h : ∀ t,gamma t=eta t) : pathChain gamma=pathChain eta := by
  unfold pathChain pathSimplex
  congr 1
  congr 1
  ext t
  exact h _

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def CapTerminalCondition (V : Set (CapFilledCarrier x d n)) (a : unitInterval) : Prop :=
  ∀ (e : CapSlitCoverFiber x d n) (p : CapSurface x) (t : unitInterval),
    a≤t → capRadialFilledMap x d n hn e (p,t)∈V

theorem capLoop_lower_mem (e : CapSlitCoverFiber x d n) {p : CapSurface x}
    (gamma : Path p p) (a : unitInterval) (ha : a.val<1) (q : unitInterval × unitInterval) :
    capLoopRadialSquare x d n hn e gamma (squareTimeAffine 0 a q)∈capFilledSlitSet x d n := by
  have ht := (affineTime_mem_Icc 0 a (by exact a.property.1) q.1).2
  exact capRadialFilledMap_mem_slit x d n hn e (gamma q.2) (affineTime 0 a q.1)
    (lt_of_le_of_lt ht ha)

theorem capLoop_upper_mem (e : CapSlitCoverFiber x d n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n)) (a : unitInterval)
    (hV : CapTerminalCondition x d n hn V a) (q : unitInterval × unitInterval) :
    capLoopRadialSquare x d n hn e gamma (squareTimeAffine a 1 q)∈V :=
  hV e (gamma q.2) (affineTime a 1 q.1)
    (affineTime_mem_Icc a 1 (by exact a.property.2) q.1).1

include hn in
theorem capSlitBase_mem (e : CapSlitCoverFiber x d n) (p : CapSurface x) :
    capCoverInclusion x d n e.val∈capFilledSlitSet x d n := by
  have h := capRadialFilledMap_mem_slit x d n hn e p 0 (by norm_num)
  simpa only [capRadialFilledMap_zero] using h

def capLowerMembrane (e : CapSlitCoverFiber x d n) {p : CapSurface x}
    (gamma : Path p p) (a : unitInterval) (ha : a.val<1) :
    rationalCoefficient ⟶ (chainComplexQ (capFilledSlitSet x d n)).X 2 :=
  lowerMembrane (capLoopRadialSquare x d n hn e gamma) (capCoverInclusion x d n e.val)
    a (capFilledSlitSet x d n) (capSlitBase_mem x d n hn e p)
    (capLoop_lower_mem x d n hn e gamma a ha)

def capUpperStrip (e : CapSlitCoverFiber x d n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n)) (a : unitInterval)
    (hV : CapTerminalCondition x d n hn V a) :
    rationalCoefficient ⟶ (chainComplexQ V).X 2 :=
  restrictedStrip (capLoopRadialSquare x d n hn e gamma) a 1 V
    (capLoop_upper_mem x d n hn e gamma V a hV)

def capMiddleMap (e : CapSlitCoverFiber x d n) (V : Set (CapFilledCarrier x d n))
    (a : unitInterval) (ha : a.val<1) (hV : CapTerminalCondition x d n hn V a) :
    C(CapSurface x,↥(capFilledSlitSet x d n ∩ V)) :=
  ⟨fun p => ⟨capRadialFilledMap x d n hn e (p,a),
    capRadialFilledMap_mem_slit x d n hn e p a ha,hV e p a le_rfl⟩,
    ((capRadialFilledMap x d n hn e).continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩

def capAxisMapIn (V : Set (CapFilledCarrier x d n))
    (haxis : ∀ p,capBranchInclusion x d n p∈V) : C(CapSurface x,V) :=
  ⟨fun p => ⟨capBranchInclusion x d n p,haxis p⟩,
    (capBranchInclusion_continuous x d n hn).subtype_mk _⟩

theorem capLowerMembrane_boundary (e : CapSlitCoverFiber x d n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n)) (a : unitInterval)
    (ha : a.val<1) (hV : CapTerminalCondition x d n hn V a) :
    capLowerMembrane x d n hn e gamma a ha ≫
      (chainComplexQ (capFilledSlitSet x d n)).d 2 1=
      pathChain (gamma.map (capMiddleMap x d n hn e V a ha hV).continuous) ≫
        (chainMap (ContinuousMap.inclusion (Set.inter_subset_left (s:=capFilledSlitSet x d n) (t:=V)))).f 1 := by
  rw [capLowerMembrane,lowerMembrane_boundary _ _
    (capLoopRadialSquare_zero x d n hn e gamma) (capLoopRadialSquare_side x d n hn e gamma),
    pathChain_map]
  apply pathChain_eq_of_pointwise
  intro t
  apply Subtype.ext
  change capRadialFilledMap x d n hn e (gamma t,affineTime 0 a 1)=
    capRadialFilledMap x d n hn e (gamma t,a)
  rw [affineTime_one]

theorem capUpperStrip_boundary (e : CapSlitCoverFiber x d n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n))
    (haxis : ∀ p,capBranchInclusion x d n p∈V) (a : unitInterval)
    (ha : a.val<1) (hV : CapTerminalCondition x d n hn V a) :
    capUpperStrip x d n hn e gamma V a hV ≫ (chainComplexQ V).d 2 1=
      pathChain (gamma.map (capAxisMapIn x d n hn V haxis).continuous)-
      pathChain (gamma.map (capMiddleMap x d n hn e V a ha hV).continuous) ≫
        (chainMap (ContinuousMap.inclusion (Set.inter_subset_right (s:=capFilledSlitSet x d n) (t:=V)))).f 1 := by
  rw [capUpperStrip,restrictedStrip_boundary _ (capLoopRadialSquare_side x d n hn e gamma),pathChain_map]
  congr 1
  · apply pathChain_eq_of_pointwise
    intro t
    apply Subtype.ext
    change capRadialFilledMap x d n hn e (gamma t,affineTime a 1 1)=capBranchInclusion x d n (gamma t)
    rw [affineTime_one,capRadialFilledMap_axis]
  · apply pathChain_eq_of_pointwise
    intro t
    apply Subtype.ext
    change capRadialFilledMap x d n hn e (gamma t,affineTime a 1 0)=
      capRadialFilledMap x d n hn e (gamma t,a)
    rw [affineTime_zero]

theorem capSplitMembrane_actual (e : CapSlitCoverFiber x d n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n)) (a : unitInterval)
    (ha : a.val<1) (hV : CapTerminalCondition x d n hn V a) :
    capLowerMembrane x d n hn e gamma a ha ≫
        (chainMap (ContinuousMap.subtypeVal (capFilledSlitSet x d n))).f 2+
      capUpperStrip x d n hn e gamma V a hV ≫
        (chainMap (ContinuousMap.subtypeVal V)).f 2=
      splitMembrane (capLoopRadialSquare x d n hn e gamma) (capCoverInclusion x d n e.val) a :=
  splitMembrane_from_subspaces _ _ _ _ _ _ _ _

theorem exists_cap_common_split (V : Set (CapFilledCarrier x d n)) (hV : IsOpen V)
    (haxis : ∀ p,capBranchInclusion x d n p∈V) :
    ∃ a : unitInterval,0<a.val ∧ a.val<1 ∧ CapTerminalCondition x d n hn V a :=
  actual_radial_common_terminal_interval x d n hn V hV haxis

#print axioms capLowerMembrane_boundary
#print axioms capUpperStrip_boundary
#print axioms capSplitMembrane_actual
#print axioms exists_cap_common_split
end KnotHolonomy.ContractRevision20261109.SourceActualCapOpenMembrane
