import KnotHolonomy.ContractRevision20261109.SourceActualCurtainNormalRibbon
import KnotHolonomy.ContractRevision20261109.SourceCapLinearNormalLocalInjectivity
import KnotHolonomy.ContractRevision20261109.SourceActualCapUniformInjectivity
import KnotHolonomy.ContractRevision20261109.SourceActualCapRadialCurtain

/-!
The literal sphere ribbon has one common positive cross-fibre injectivity
width, generated from the same compact source surface. Local injectivity
includes boundary points: the actual ribbon is represented inside the
proved linear normal chart using a fixed positive radial factor.
No tubular radius, collar injectivity or new original assumption is given.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCurtainRibbonInjectivity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation SourceActualCapNormalComplement SourceActualCapRelativeNormalMap
open SourceActualCapRadialCurtain SourceActualCapUniformInjectivity
open SourceActualCurtainNormalRibbon SourceCapLinearNormalLocalInjectivity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def ribbonLinearNormalCoordinates (p : CapSurface x) (q : CapSurface x × ℝ) :
    CapSurface x × (ℝ × ℝ) :=
  (q.1,(capRadialScale x d p*ribbonScale q.2-capRadialScale x d q.1,
    capRadialScale x d p*ribbonScale q.2*q.2*‖capTransverse x d q.1‖⁻¹))

theorem ribbonLinearNormalCoordinates_continuous (p : CapSurface x) :
    Continuous (ribbonLinearNormalCoordinates x d p) := by
  have hn : Continuous (fun q:CapSurface x × ℝ=>‖capTransverse x d q.1‖⁻¹) :=
    (((capTransverse_smooth x d).continuous.comp continuous_fst).norm).inv₀
      (fun q=>norm_ne_zero_iff.mpr (capTransverse_ne_zero x d q.1))
  exact continuous_fst.prodMk
    (((continuous_const.mul (ribbonScale_smooth.continuous.comp continuous_snd)).sub
      ((capRadialScale_continuous x d).comp continuous_fst)).prodMk
      ((((continuous_const.mul (ribbonScale_smooth.continuous.comp continuous_snd)).mul
        continuous_snd).mul hn)))

@[simp] theorem ribbonLinearNormalCoordinates_zero (p : CapSurface x) :
    ribbonLinearNormalCoordinates x d p (p,0)=(p,0) := by
  simp [ribbonLinearNormalCoordinates,ribbonScale,ribbonDenominator]

theorem ribbonLinearNormalCoordinates_actual (p : CapSurface x) (q : CapSurface x × ℝ) :
    capLinearNormalMap x d (ribbonLinearNormalCoordinates x d p q).1
      (ribbonLinearNormalCoordinates x d p q).2=
        capRadialScale x d p•curtainRibbonAmbient x d q := by
  simp only [ribbonLinearNormalCoordinates,capLinearNormalMap,capNormalFrame_apply,
    (sourceCap x d).formula,curtainRibbonAmbient,capUnitTransverse]
  change capRadialScale x d q.1•SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) q.1+
    ((capRadialScale x d p*ribbonScale q.2-capRadialScale x d q.1)•
        SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) q.1+
      (capRadialScale x d p*ribbonScale q.2*q.2*‖capTransverse x d q.1‖⁻¹)•capTransverse x d q.1)=_
  module

theorem curtainNormalRibbon_zero_locally_injective (p : CapSurface x) :
    ∃ U : Set (CapSurface x × ℝ), IsOpen U ∧ (p,0)∈U ∧ InjOn (curtainNormalRibbon x d) U := by
  obtain ⟨V,hV,hpV,hVi⟩ := capLinearNormalMap_zero_locally_injective x d p
  let U := ribbonLinearNormalCoordinates x d p ⁻¹' V
  refine ⟨U,hV.preimage (ribbonLinearNormalCoordinates_continuous x d p),?_,?_⟩
  · change ribbonLinearNormalCoordinates x d p (p,0)∈V
    rw [ribbonLinearNormalCoordinates_zero]
    exact hpV
  · intro q hq r hr hqr
    have he : ribbonLinearNormalCoordinates x d p q=ribbonLinearNormalCoordinates x d p r :=
      hVi hq hr (by
        change capLinearNormalMap x d (ribbonLinearNormalCoordinates x d p q).1
          (ribbonLinearNormalCoordinates x d p q).2 =
            capLinearNormalMap x d (ribbonLinearNormalCoordinates x d p r).1
              (ribbonLinearNormalCoordinates x d p r).2
        rw [ribbonLinearNormalCoordinates_actual,ribbonLinearNormalCoordinates_actual]
        exact congrArg (fun z:S3=>capRadialScale x d p•(z:E4)) hqr)
    have h1 : q.1=r.1 :=
      congrArg (fun z : CapSurface x × (ℝ × ℝ) => z.1) he
    have h2 : q.2=r.2 := curtainNormalRibbon_fiber_injective x d r.1 (by
      change curtainNormalRibbon x d (r.1,q.2)=curtainNormalRibbon x d (r.1,r.2)
      rw [show (r.1,q.2)=q from Prod.ext h1.symm rfl,Prod.mk.eta]
      exact hqr)
    exact Prod.ext h1 h2

def ribbonZeroNeighborhood (p : CapSurface x) : Set (CapSurface x × ℝ) :=
  (curtainNormalRibbon_zero_locally_injective x d p).choose

theorem ribbonZeroNeighborhood_isOpen (p : CapSurface x) : IsOpen (ribbonZeroNeighborhood x d p) :=
  (curtainNormalRibbon_zero_locally_injective x d p).choose_spec.1

theorem ribbonZeroNeighborhood_mem (p : CapSurface x) : (p,0)∈ribbonZeroNeighborhood x d p :=
  (curtainNormalRibbon_zero_locally_injective x d p).choose_spec.2.1

theorem ribbonZeroNeighborhood_injOn (p : CapSurface x) :
    InjOn (curtainNormalRibbon x d) (ribbonZeroNeighborhood x d p) :=
  (curtainNormalRibbon_zero_locally_injective x d p).choose_spec.2.2

def ribbonGoodPairs : Set ((CapSurface x × ℝ) × (CapSurface x × ℝ)) :=
  {pq | curtainNormalRibbon x d pq.1≠curtainNormalRibbon x d pq.2} ∪
    ⋃ p:CapSurface x,ribbonZeroNeighborhood x d p ×ˢ ribbonZeroNeighborhood x d p

theorem ribbonGoodPairs_isOpen : IsOpen (ribbonGoodPairs x d) :=
  (isOpen_ne_fun ((curtainNormalRibbon_smooth x d).continuous.comp continuous_fst)
    ((curtainNormalRibbon_smooth x d).continuous.comp continuous_snd)).union
      (isOpen_iUnion (fun p=>(ribbonZeroNeighborhood_isOpen x d p).prod
        (ribbonZeroNeighborhood_isOpen x d p)))

theorem ribbonGoodPairs_zero (p q : CapSurface x) : ((p,0),(q,0))∈ribbonGoodPairs x d := by
  by_cases hpq : p=q
  · subst q
    exact Or.inr (mem_iUnion.mpr ⟨p,ribbonZeroNeighborhood_mem x d p,
      ribbonZeroNeighborhood_mem x d p⟩)
  · apply Or.inl
    intro he
    apply hpq
    apply (sourceCapSphereEmbedding x d).isEmbedding.injective
    simpa only [curtainNormalRibbon_zero] using he

theorem ribbonGoodPairs_equal_image (p q : CapSurface x × ℝ)
    (hpq : (p,q)∈ribbonGoodPairs x d)
    (he : curtainNormalRibbon x d p=curtainNormalRibbon x d q) : p=q := by
  rcases hpq with hne|h
  · exact False.elim (hne he)
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact ribbonZeroNeighborhood_injOn x d a ha.1 ha.2 he

theorem curtainNormalRibbon_exists_uniform_closed_width :
    ∃ r : ℝ,0<r ∧ InjOn (curtainNormalRibbon x d) {q:CapSurface x × ℝ | ‖q.2‖≤r} := by
  let H : ((CapSurface x × CapSurface x) × (ℝ × ℝ))→
      ((CapSurface x × ℝ) × (CapSurface x × ℝ)) := fun q=>((q.1.1,q.2.1),(q.1.2,q.2.2))
  have hH : Continuous H := by fun_prop
  obtain ⟨r,hr,hgood⟩ := compact_base_uniform_closed_radius
    (H ⁻¹' ribbonGoodPairs x d) ((ribbonGoodPairs_isOpen x d).preimage hH)
    (fun a=>ribbonGoodPairs_zero x d a.1 a.2)
  refine ⟨r,hr,?_⟩
  intro p hp q hq he
  apply ribbonGoodPairs_equal_image x d p q _ he
  apply hgood (p.1,q.1) (p.2,q.2)
  rw [Prod.norm_mk]
  exact max_le hp hq

def curtainRibbonWidth : ℝ := (curtainNormalRibbon_exists_uniform_closed_width x d).choose

theorem curtainRibbonWidth_pos : 0<curtainRibbonWidth x d :=
  (curtainNormalRibbon_exists_uniform_closed_width x d).choose_spec.1

theorem curtainNormalRibbon_injOn_closed :
    InjOn (curtainNormalRibbon x d) {q:CapSurface x × ℝ | ‖q.2‖≤curtainRibbonWidth x d} :=
  (curtainNormalRibbon_exists_uniform_closed_width x d).choose_spec.2

#print axioms curtainNormalRibbon_zero_locally_injective
#print axioms curtainNormalRibbon_exists_uniform_closed_width
end KnotHolonomy.ContractRevision20261109.SourceActualCurtainRibbonInjectivity
