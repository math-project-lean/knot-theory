import KnotHolonomy.ContractRevision20261109.SourceCurtainInteriorRibbon

/-!
An actual open ribbon domain containing the whole interior zero section and
closed under contraction in the normal coordinate. Rectangular neighborhoods
inside the proved local-inverse domain are generated internally; no common
global interior radius is assumed near the original boundary.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainStarRibbonDomain
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity SourceCurtainInteriorRibbon

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem exists_interiorRibbonBox (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    ∃ U : Set (CapSurface x),∃ r : ℝ,IsOpen U ∧ p∈U ∧ 0<r ∧
      U ×ˢ Metric.ball (0:ℝ) r⊆curtainInteriorRibbonDomain x d := by
  have hD : curtainInteriorRibbonDomain x d∈𝓝 (p,(0:ℝ)) :=
    (curtainInteriorRibbonDomain_isOpen x d).mem_nhds (curtainInteriorRibbonDomain_zero x d p hp)
  rw [nhds_prod_eq] at hD
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hD
  obtain ⟨W,hWU,hW,hpW⟩ := mem_nhds_iff.mp hU
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨W,r,hW,hpW,hr,?_⟩
  rintro ⟨q,b⟩ ⟨hq,hb⟩
  exact hUV ⟨hWU hq,hball hb⟩

abbrev CurtainInteriorPoint := {p : CapSurface x | boundaryModel.IsInteriorPoint p}

def interiorRibbonBase (p : CurtainInteriorPoint x) : Set (CapSurface x) :=
  (exists_interiorRibbonBox x d p.val p.property).choose

def interiorRibbonRadius (p : CurtainInteriorPoint x) : ℝ :=
  (exists_interiorRibbonBox x d p.val p.property).choose_spec.choose

theorem interiorRibbonBase_open (p : CurtainInteriorPoint x) : IsOpen (interiorRibbonBase x d p) :=
  (exists_interiorRibbonBox x d p.val p.property).choose_spec.choose_spec.1

theorem interiorRibbonBase_mem (p : CurtainInteriorPoint x) : p.val∈interiorRibbonBase x d p :=
  (exists_interiorRibbonBox x d p.val p.property).choose_spec.choose_spec.2.1

theorem interiorRibbonRadius_pos (p : CurtainInteriorPoint x) : 0 < interiorRibbonRadius x d p :=
  (exists_interiorRibbonBox x d p.val p.property).choose_spec.choose_spec.2.2.1

theorem interiorRibbonBox_subset (p : CurtainInteriorPoint x) :
    interiorRibbonBase x d p ×ˢ Metric.ball (0:ℝ) (interiorRibbonRadius x d p)⊆
      curtainInteriorRibbonDomain x d :=
  (exists_interiorRibbonBox x d p.val p.property).choose_spec.choose_spec.2.2.2

def curtainRibbonStarDomain : Set (CapSurface x × ℝ) :=
  ⋃ p : CurtainInteriorPoint x,interiorRibbonBase x d p ×ˢ Metric.ball (0:ℝ) (interiorRibbonRadius x d p)

theorem curtainRibbonStarDomain_isOpen : IsOpen (curtainRibbonStarDomain x d) :=
  isOpen_iUnion (fun p=>(interiorRibbonBase_open x d p).prod Metric.isOpen_ball)

theorem curtainRibbonStarDomain_subset : curtainRibbonStarDomain x d⊆curtainInteriorRibbonDomain x d := by
  intro q hq
  obtain ⟨p,hp⟩ := mem_iUnion.mp hq
  exact interiorRibbonBox_subset x d p hp

theorem curtainRibbonStarDomain_zero (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) : (p,0)∈curtainRibbonStarDomain x d := by
  refine mem_iUnion.mpr ⟨⟨p,hp⟩,interiorRibbonBase_mem x d ⟨p,hp⟩,?_⟩
  simpa only [Metric.mem_ball,dist_self] using interiorRibbonRadius_pos x d ⟨p,hp⟩

theorem curtainRibbonStarDomain_base_interior (q : CapSurface x × ℝ)
    (hq : q∈curtainRibbonStarDomain x d) : boundaryModel.IsInteriorPoint q.1 :=
  (curtainRibbonStarDomain_subset x d hq).2.1

theorem curtainRibbonStarDomain_fiber_mono (q : CapSurface x × ℝ)
    (hq : q∈curtainRibbonStarDomain x d) (b : ℝ) (hb : ‖b‖≤‖q.2‖) :
    (q.1,b)∈curtainRibbonStarDomain x d := by
  obtain ⟨p,hp⟩ := mem_iUnion.mp hq
  refine mem_iUnion.mpr ⟨p,hp.1,?_⟩
  have hqnorm : ‖q.2‖ < interiorRibbonRadius x d p := by
    simpa only [Metric.mem_ball,dist_zero_right] using hp.2
  simpa only [Metric.mem_ball,dist_zero_right] using lt_of_le_of_lt hb hqnorm

theorem curtainRibbonStarDomain_contraction (q : CapSurface x × ℝ)
    (hq : q∈curtainRibbonStarDomain x d) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    (q.1,(1-s)*q.2)∈curtainRibbonStarDomain x d := by
  apply curtainRibbonStarDomain_fiber_mono x d q hq
  rw [norm_mul]
  have hsmall : ‖1-s‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    linarith [hs.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall (norm_nonneg q.2)

theorem curtainRibbonStarDomain_injective :
    InjOn (curtainNormalRibbon x d) (curtainRibbonStarDomain x d) :=
  (curtainInteriorRibbonDomain_injective x d).mono (curtainRibbonStarDomain_subset x d)

#print axioms exists_interiorRibbonBox
#print axioms curtainRibbonStarDomain_contraction
#print axioms curtainRibbonStarDomain_injective
end KnotHolonomy.ContractRevision20261109.SourceCurtainStarRibbonDomain
