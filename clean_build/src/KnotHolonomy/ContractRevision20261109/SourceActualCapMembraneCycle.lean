import KnotHolonomy.ContractRevision20261109.SourceCapRadialFilledExtension
import KnotHolonomy.ContractRevision20261109.SourceFreeLoopMembraneMap

/-!
Literal membranes in the SAME actual filled cap.  Every original cap loop
has one membrane per original slit fibre, with exactly that same axis
loop as boundary.  The adjacent difference is an actual singular 2-cycle
and an actual homology class.  Positive deck carries each membrane to the
next actual sheet.  Spanning and intersection computations are not inputs
and are not asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology Metric
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneCycle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapCyclicCover
open SourceActualCapSlitContraction SourceActualCapSlitSheets SourceActualCapSlitDeck
open SourceActualCapPositiveDeck SourceActualCapNativeCoverTransition
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFullDiskTransition
open SourceCapRadialFilledExtension SourceFreeLoopMembrane SourceFreeLoopMembraneMap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capBranchInclusion_continuous (n : ℕ) (hn : 0<n) :
    Continuous (capBranchInclusion x d n) := by
  obtain ⟨e,he⟩ := capCyclicCoverProjection_surjective x d n
    (sourceCapSlitInclusion x d (sourceCapSlitOrigin x d))
  let a : CapSlitCoverFiber x d n := ⟨e,he⟩
  have h := (capRadialFilledMap x d n hn a).continuous.comp
    (continuous_id.prodMk (continuous_const (y := (1:unitInterval))))
  simpa only [Function.comp_def,id_eq,capRadialFilledMap_axis] using h

def capAxisLoop (n : ℕ) (hn : 0<n) {p : CapSurface x} (γ : Path p p) :
    Path (capBranchInclusion x d n p) (capBranchInclusion x d n p) :=
  γ.map (capBranchInclusion_continuous x d n hn)

def capLoopRadialSquare (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) : C(unitInterval × unitInterval,CapFilledCarrier x d n) :=
  (capRadialFilledMap x d n hn e).comp
    ⟨fun q => (γ q.2,q.1),(γ.continuous.comp continuous_snd).prodMk continuous_fst⟩

theorem capLoopRadialSquare_zero (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) (t : unitInterval) :
    capLoopRadialSquare x d n hn e γ (0,t)=capCoverInclusion x d n e.val :=
  capRadialFilledMap_zero x d n hn e (γ t)

theorem capLoopRadialSquare_one (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) (t : unitInterval) :
    capLoopRadialSquare x d n hn e γ (1,t)=capAxisLoop x d n hn γ t :=
  capRadialFilledMap_axis x d n hn e (γ t)

theorem capLoopRadialSquare_side (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) (t : unitInterval) :
    capLoopRadialSquare x d n hn e γ (t,0)=capLoopRadialSquare x d n hn e γ (t,1) := by
  change capRadialFilledMap x d n hn e (γ 0,t)=capRadialFilledMap x d n hn e (γ 1,t)
  rw [γ.source,γ.target]

def capLoopMembrane (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) :
    rationalCoefficient ⟶ (chainComplexQ (CapFilledCarrier x d n)).X 2 :=
  freeLoopMembrane (capLoopRadialSquare x d n hn e γ) (capCoverInclusion x d n e.val)

theorem capLoopMembrane_boundary (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) :
    capLoopMembrane x d n hn e γ ≫ (chainComplexQ (CapFilledCarrier x d n)).d 2 1=
      pathChain (capAxisLoop x d n hn γ) :=
  freeLoopMembrane_boundary _ _ (capAxisLoop x d n hn γ)
    (capLoopRadialSquare_zero x d n hn e γ) (capLoopRadialSquare_one x d n hn e γ)
    (capLoopRadialSquare_side x d n hn e γ)

def capMembraneDifferenceCycle (n : ℕ) (hn : 0<n) (e f : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) :
    rationalCoefficient ⟶ (chainComplexQ (CapFilledCarrier x d n)).cycles 2 :=
  freeMembraneDifferenceCycle
    (capLoopRadialSquare x d n hn e γ) (capLoopRadialSquare x d n hn f γ)
    (capCoverInclusion x d n e.val) (capCoverInclusion x d n f.val)
    (capAxisLoop x d n hn γ)
    (capLoopRadialSquare_zero x d n hn e γ) (capLoopRadialSquare_one x d n hn e γ)
    (capLoopRadialSquare_side x d n hn e γ)
    (capLoopRadialSquare_zero x d n hn f γ) (capLoopRadialSquare_one x d n hn f γ)
    (capLoopRadialSquare_side x d n hn f γ)

theorem capMembraneDifferenceCycle_iCycles (n : ℕ) (hn : 0<n) (e f : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) :
    capMembraneDifferenceCycle x d n hn e f γ ≫ (chainComplexQ (CapFilledCarrier x d n)).iCycles 2=
      capLoopMembrane x d n hn f γ-capLoopMembrane x d n hn e γ := by
  exact freeMembraneDifferenceCycle_iCycles _ _ _ _ (capAxisLoop x d n hn γ) _ _ _ _ _ _

def capMembraneDifferenceClass (n : ℕ) (hn : 0<n) (e f : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) :
    rationalCoefficient ⟶ (chainComplexQ (CapFilledCarrier x d n)).homology 2 :=
  capMembraneDifferenceCycle x d n hn e f γ ≫ (chainComplexQ (CapFilledCarrier x d n)).homologyπ 2

theorem capFilledPositiveDeck_continuous (n : ℕ) (hn : 0<n) :
    Continuous (capFilledPositiveDeck x d n) := by
  apply (continuous_from_capFilled_iff x d n _).mpr
  constructor
  · exact (capCoverInclusion_continuous x d n).comp (capPositiveDeck x d n).continuous
  · intro p
    have hc : Continuous (fun q : CapFullChartDomain x d p =>
        (q.1,nativeFullDiskPositiveDeck n (SourceActualCapLocalNativeTube.capLocalNativeRadius x d) q.2)) :=
      continuous_fst.prodMk
        (((nativeNormalRotation (SourceFiniteFourier.deckRoot n)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    have he : capFilledPositiveDeck x d n ∘ capFullChartMap x d n p=
        capFullChartMap x d n p ∘ (fun q : CapFullChartDomain x d p =>
          (q.1,nativeFullDiskPositiveDeck n (SourceActualCapLocalNativeTube.capLocalNativeRadius x d) q.2)) :=
      funext (fun q => capFilledPositiveDeck_chart x d n hn p q.1 q.2)
    rw [he]
    exact (capFullChartMap_continuous x d n p).comp hc

def capFilledPositiveDeckMap (n : ℕ) (hn : 0<n) :
    C(CapFilledCarrier x d n,CapFilledCarrier x d n) :=
  ⟨capFilledPositiveDeck x d n,capFilledPositiveDeck_continuous x d n hn⟩

theorem capLoopRadialSquare_positiveDeck (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) :
    (capFilledPositiveDeckMap x d n hn).comp (capLoopRadialSquare x d n hn e γ)=
      capLoopRadialSquare x d n hn (capSlitDeckIndex x d n e) γ := by
  ext q
  exact capRadialFilledMap_positiveDeck x d n hn e (γ q.2,q.1)

theorem capLoopMembrane_positiveDeck (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) :
    capLoopMembrane x d n hn e γ ≫ (chainMap (capFilledPositiveDeckMap x d n hn)).f 2=
      capLoopMembrane x d n hn (capSlitDeckIndex x d n e) γ := by
  unfold capLoopMembrane
  rw [freeLoopMembrane_map,capLoopRadialSquare_positiveDeck]
  rfl

theorem capMembraneDifferenceCycle_positiveDeck (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) :
    capMembraneDifferenceCycle x d n hn e f γ ≫
      HomologicalComplex.cyclesMap (chainMap (capFilledPositiveDeckMap x d n hn)) 2=
      capMembraneDifferenceCycle x d n hn (capSlitDeckIndex x d n e) (capSlitDeckIndex x d n f) γ := by
  apply (cancel_mono ((chainComplexQ (CapFilledCarrier x d n)).iCycles 2)).mp
  rw [Category.assoc,HomologicalComplex.cyclesMap_i,←Category.assoc,
    capMembraneDifferenceCycle_iCycles,capMembraneDifferenceCycle_iCycles,
    Preadditive.sub_comp,capLoopMembrane_positiveDeck,capLoopMembrane_positiveDeck]

theorem capMembraneDifferenceClass_positiveDeck (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) :
    capMembraneDifferenceClass x d n hn e f γ ≫
      HomologicalComplex.homologyMap (chainMap (capFilledPositiveDeckMap x d n hn)) 2=
      capMembraneDifferenceClass x d n hn (capSlitDeckIndex x d n e) (capSlitDeckIndex x d n f) γ := by
  unfold capMembraneDifferenceClass
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,←Category.assoc,
    capMembraneDifferenceCycle_positiveDeck]

#print axioms capLoopMembrane_boundary
#print axioms capMembraneDifferenceCycle_iCycles
#print axioms capMembraneDifferenceClass_positiveDeck
end KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneCycle
