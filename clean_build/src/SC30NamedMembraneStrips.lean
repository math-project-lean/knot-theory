import SC30NamedMembraneMiddle
import SC30OwnedOpenMembrane
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.NativeCut
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open SourceCurtainSlitBaseRetraction SourceCurtainPolarNeighborhood SourceCurtainShiftedRibbon
open SeifertRadialPushIn (unitDirection unitDirection_smul_sphere norm_smul_sphere smul_sphere_ne_zero)


open SourceFreeLoopMembrane SourceFreeLoopMembraneMap SC30OwnedSquareSubdivision SC30OwnedMembraneSplit
open SC30OwnedStripRestriction SC30OwnedOpenMembrane
private abbrev capRadialFilledMap (n : ℕ) (hn : 0<n) (j : Fin n) :=
  currentRadialFilledMap x d n hn (currentNumberedRadialSheet x d n hn j)
private theorem capRadialFilledMap_zero (n : ℕ) (hn : 0<n) (j : Fin n) (a : CapSurface x) :
    capRadialFilledMap x d n hn j (a,0) = capCoverInclusion x d n (currentNumberedRadialSheet x d n hn j).val :=
  currentRadialFilledMap_zero x d n hn _ _
private theorem capRadialFilledMap_axis (n : ℕ) (hn : 0<n) (j : Fin n) (a : CapSurface x) :
    capRadialFilledMap x d n hn j (a,1) = capBranchInclusion x d n a := currentRadialFilledMap_axis x d n hn _ _
private theorem capRadialFilledMap_mem_slit (n : ℕ) (hn : 0<n) (j : Fin n) (a : CapSurface x)
    (t : unitInterval) (h : t.val<1) : capRadialFilledMap x d n hn j (a,t) ∈ slitOpenPart x d n := by
  apply (slitOpenPart_iff x d n _).mpr
  rw [currentRadialFilledMap_projection]
  exact capRadialInterior_not_mem_curtain x d a _ t.property.1 h
def capAxisLoop (n : ℕ) (hn : 0<n) {p : CapSurface x} (γ : Path p p) :
    Path (capBranchInclusion x d n p) (capBranchInclusion x d n p) :=
  γ.map (actualBranchMouth_continuous x d n)

def capLoopRadialSquare (n : ℕ) (hn : 0<n) (e : Fin n)
    {p : CapSurface x} (γ : Path p p) : C(unitInterval × unitInterval,CapFilledCarrier x d n) :=
  (capRadialFilledMap x d n hn e).comp
    ⟨fun q => (γ q.2,q.1),(γ.continuous.comp continuous_snd).prodMk continuous_fst⟩

theorem capLoopRadialSquare_zero (n : ℕ) (hn : 0<n) (e : Fin n)
    {p : CapSurface x} (γ : Path p p) (t : unitInterval) :
    capLoopRadialSquare x d n hn e γ (0,t)=capCoverInclusion x d n (currentNumberedRadialSheet x d n hn e).val :=
  capRadialFilledMap_zero x d n hn e (γ t)

theorem capLoopRadialSquare_one (n : ℕ) (hn : 0<n) (e : Fin n)
    {p : CapSurface x} (γ : Path p p) (t : unitInterval) :
    capLoopRadialSquare x d n hn e γ (1,t)=capAxisLoop x d n hn γ t :=
  capRadialFilledMap_axis x d n hn e (γ t)

theorem capLoopRadialSquare_side (n : ℕ) (hn : 0<n) (e : Fin n)
    {p : CapSurface x} (γ : Path p p) (t : unitInterval) :
    capLoopRadialSquare x d n hn e γ (t,0)=capLoopRadialSquare x d n hn e γ (t,1) := by
  change capRadialFilledMap x d n hn e (γ 0,t)=capRadialFilledMap x d n hn e (γ 1,t)
  rw [γ.source,γ.target]

def capLoopMembrane (n : ℕ) (hn : 0<n) (e : Fin n)
    {p : CapSurface x} (γ : Path p p) :
    rationalCoefficient ⟶ (chainComplexQ (CapFilledCarrier x d n)).X 2 :=
  freeLoopMembrane (capLoopRadialSquare x d n hn e γ) (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn e).val)

theorem capLoopMembrane_boundary (n : ℕ) (hn : 0<n) (e : Fin n)
    {p : CapSurface x} (γ : Path p p) :
    capLoopMembrane x d n hn e γ ≫ (chainComplexQ (CapFilledCarrier x d n)).d 2 1=
      pathChain (capAxisLoop x d n hn γ) :=
  freeLoopMembrane_boundary _ _ (capAxisLoop x d n hn γ)
    (capLoopRadialSquare_zero x d n hn e γ) (capLoopRadialSquare_one x d n hn e γ)
    (capLoopRadialSquare_side x d n hn e γ)

def capMembraneDifferenceCycle (n : ℕ) (hn : 0<n) (e f : Fin n)
    {p : CapSurface x} (γ : Path p p) :
    rationalCoefficient ⟶ (chainComplexQ (CapFilledCarrier x d n)).cycles 2 :=
  freeMembraneDifferenceCycle
    (capLoopRadialSquare x d n hn e γ) (capLoopRadialSquare x d n hn f γ)
    (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn e).val) (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn f).val)
    (capAxisLoop x d n hn γ)
    (capLoopRadialSquare_zero x d n hn e γ) (capLoopRadialSquare_one x d n hn e γ)
    (capLoopRadialSquare_side x d n hn e γ)
    (capLoopRadialSquare_zero x d n hn f γ) (capLoopRadialSquare_one x d n hn f γ)
    (capLoopRadialSquare_side x d n hn f γ)

theorem capMembraneDifferenceCycle_iCycles (n : ℕ) (hn : 0<n) (e f : Fin n)
    {p : CapSurface x} (γ : Path p p) :
    capMembraneDifferenceCycle x d n hn e f γ ≫ (chainComplexQ (CapFilledCarrier x d n)).iCycles 2=
      capLoopMembrane x d n hn f γ-capLoopMembrane x d n hn e γ := by
  exact freeMembraneDifferenceCycle_iCycles _ _ _ _ (capAxisLoop x d n hn γ) _ _ _ _ _ _

def capMembraneDifferenceClass (n : ℕ) (hn : 0<n) (e f : Fin n)
    {p : CapSurface x} (γ : Path p p) :
    rationalCoefficient ⟶ (chainComplexQ (CapFilledCarrier x d n)).homology 2 :=
  capMembraneDifferenceCycle x d n hn e f γ ≫ (chainComplexQ (CapFilledCarrier x d n)).homologyπ 2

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
  ∀ (e : Fin n) (p : CapSurface x) (t : unitInterval),
    a≤t → capRadialFilledMap x d n hn e (p,t)∈V

theorem capLoop_lower_mem (e : Fin n) {p : CapSurface x}
    (gamma : Path p p) (a : unitInterval) (ha : a.val<1) (q : unitInterval × unitInterval) :
    capLoopRadialSquare x d n hn e gamma (squareTimeAffine 0 a q)∈slitOpenPart x d n := by
  have ht := (affineTime_mem_Icc 0 a (by exact a.property.1) q.1).2
  exact capRadialFilledMap_mem_slit x d n hn e (gamma q.2) (affineTime 0 a q.1)
    (lt_of_le_of_lt ht ha)

theorem capLoop_upper_mem (e : Fin n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n)) (a : unitInterval)
    (hV : CapTerminalCondition x d n hn V a) (q : unitInterval × unitInterval) :
    capLoopRadialSquare x d n hn e gamma (squareTimeAffine a 1 q)∈V :=
  hV e (gamma q.2) (affineTime a 1 q.1)
    (affineTime_mem_Icc a 1 (by exact a.property.2) q.1).1

include hn in
theorem capSlitBase_mem (e : Fin n) (p : CapSurface x) :
    capCoverInclusion x d n (currentNumberedRadialSheet x d n hn e).val∈slitOpenPart x d n := by
  have h := capRadialFilledMap_mem_slit x d n hn e p 0 (by norm_num)
  simpa only [capRadialFilledMap_zero] using h

def capLowerMembrane (e : Fin n) {p : CapSurface x}
    (gamma : Path p p) (a : unitInterval) (ha : a.val<1) :
    rationalCoefficient ⟶ (chainComplexQ (slitOpenPart x d n)).X 2 :=
  lowerMembrane (capLoopRadialSquare x d n hn e gamma) (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn e).val)
    a (slitOpenPart x d n) (capSlitBase_mem x d n hn e p)
    (capLoop_lower_mem x d n hn e gamma a ha)

def capUpperStrip (e : Fin n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n)) (a : unitInterval)
    (hV : CapTerminalCondition x d n hn V a) :
    rationalCoefficient ⟶ (chainComplexQ V).X 2 :=
  restrictedStrip (capLoopRadialSquare x d n hn e gamma) a 1 V
    (capLoop_upper_mem x d n hn e gamma V a hV)

def capMiddleMap (e : Fin n) (V : Set (CapFilledCarrier x d n))
    (a : unitInterval) (ha : a.val<1) (hV : CapTerminalCondition x d n hn V a) :
    C(CapSurface x,↥(slitOpenPart x d n ∩ V)) :=
  ⟨fun p => ⟨capRadialFilledMap x d n hn e (p,a),
    capRadialFilledMap_mem_slit x d n hn e p a ha,hV e p a le_rfl⟩,
    ((capRadialFilledMap x d n hn e).continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩

def capAxisMapIn (V : Set (CapFilledCarrier x d n))
    (haxis : ∀ p,capBranchInclusion x d n p∈V) : C(CapSurface x,V) :=
  ⟨fun p => ⟨capBranchInclusion x d n p,haxis p⟩,
    (actualBranchMouth_continuous x d n).subtype_mk _⟩

theorem capLowerMembrane_boundary (e : Fin n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n)) (a : unitInterval)
    (ha : a.val<1) (hV : CapTerminalCondition x d n hn V a) :
    capLowerMembrane x d n hn e gamma a ha ≫
      (chainComplexQ (slitOpenPart x d n)).d 2 1=
      pathChain (gamma.map (capMiddleMap x d n hn e V a ha hV).continuous) ≫
        (chainMap (ContinuousMap.inclusion (Set.inter_subset_left (s:=slitOpenPart x d n) (t:=V)))).f 1 := by
  rw [capLowerMembrane,lowerMembrane_boundary _ _
    (capLoopRadialSquare_zero x d n hn e gamma) (capLoopRadialSquare_side x d n hn e gamma),
    pathChain_map]
  apply pathChain_eq_of_pointwise
  intro t
  apply Subtype.ext
  change capRadialFilledMap x d n hn e (gamma t,affineTime 0 a 1)=
    capRadialFilledMap x d n hn e (gamma t,a)
  rw [affineTime_one]

theorem capUpperStrip_boundary (e : Fin n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n))
    (haxis : ∀ p,capBranchInclusion x d n p∈V) (a : unitInterval)
    (ha : a.val<1) (hV : CapTerminalCondition x d n hn V a) :
    capUpperStrip x d n hn e gamma V a hV ≫ (chainComplexQ V).d 2 1=
      pathChain (gamma.map (capAxisMapIn x d n V haxis).continuous)-
      pathChain (gamma.map (capMiddleMap x d n hn e V a ha hV).continuous) ≫
        (chainMap (ContinuousMap.inclusion (Set.inter_subset_right (s:=slitOpenPart x d n) (t:=V)))).f 1 := by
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

theorem capSplitMembrane_actual (e : Fin n) {p : CapSurface x}
    (gamma : Path p p) (V : Set (CapFilledCarrier x d n)) (a : unitInterval)
    (ha : a.val<1) (hV : CapTerminalCondition x d n hn V a) :
    capLowerMembrane x d n hn e gamma a ha ≫
        (chainMap (ContinuousMap.subtypeVal (slitOpenPart x d n))).f 2+
      capUpperStrip x d n hn e gamma V a hV ≫
        (chainMap (ContinuousMap.subtypeVal V)).f 2=
      splitMembrane (capLoopRadialSquare x d n hn e gamma) (capCoverInclusion x d n (currentNumberedRadialSheet x d n hn e).val) a :=
  splitMembrane_from_subspaces _ _ _ _ _ _ _ _


#print axioms capSplitMembrane_actual
#print axioms capUpperStrip_boundary
#print axioms capLowerMembrane_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.NativeCut
