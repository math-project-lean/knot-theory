import KnotHolonomy.ContractRevision20261109.SourceCurtainStarTube
import KnotHolonomy.ContractRevision20261109.SourceSphereBoundarySurfacePair

/-!
A compactly contained actual interior base and a single ribbon radius on its
closure. The removed set is the literal original intrinsic collar. All widths
are selected from the original x,d, before any cover or analytic datum.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainTrimmedBase
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapBoundaryCoordinates SourceActualCapBallTube
open SourceActualCapIntrinsicCollar SourceActualCapUniformInjectivity
open SourceActualCurtainNormalRibbon SourceCurtainStarRibbonDomain SourceCurtainStarTube
open SourceSphereBoundaryUniformTube SourceSphereBoundarySurfacePair

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capClosedInitialCollar (a : ℝ) : Set (CapSurface x) :=
  capCollarParameter x d '' {q : CapCollarSource x d | q.2.val≤a}

theorem capClosedInitialCollar_isCompact (a : ℝ) : IsCompact (capClosedInitialCollar x d a) :=
  (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd)).isCompact.image
    (capCollarParameter_continuous x d)

theorem capClosedInitialCollar_parameter_iff (a : ℝ) (q : CapCollarSource x d) :
    capCollarParameter x d q∈capClosedInitialCollar x d a ↔ q.2.val≤a := by
  constructor
  · rintro ⟨s,hs,he⟩
    change s.2.val≤a at hs
    simpa only [(capCollarParameter_injective x d he)] using hs
  · intro h
    exact ⟨q,h,rfl⟩

def capInitialOpenCollar (a : ℝ) : Set (CapSurface x) :=
  {p | p∈capBoundaryRegion x d ∧ (capBoundaryCoordinates x d p).2<a}

theorem capInitialOpenCollar_isOpen (a : ℝ) : IsOpen (capInitialOpenCollar x d a) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hc := (capBoundaryCoordinates_smooth x d p hp.1).contMDiffAt
    ((capBoundaryRegion_isOpen x d).mem_nhds hp.1)
  exact inter_mem ((capBoundaryRegion_isOpen x d).mem_nhds hp.1)
    (hc.snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hp.2))

theorem capInitialOpenCollar_contains_boundary (a : ℝ) (ha : 0<a) (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) : p∈capInitialOpenCollar x d a := by
  have hR := capBoundaryRegion_contains_boundary x d p hp
  refine ⟨hR,?_⟩
  rw [(capBoundaryCoordinates_time_zero_iff x d p hR).mpr hp]
  exact ha

theorem capInitialOpenCollar_subset_closed (a : ℝ) (ha : a<capCollarWidth x d) :
    capInitialOpenCollar x d a⊆capClosedInitialCollar x d a := by
  intro p hp
  have hI : p∈capIntrinsicCollarRegion x d := ⟨hp.1,hp.2.trans ha⟩
  let q := capIntrinsicCollarInverse x d p
  refine ⟨q,?_,capIntrinsicCollarInverse_right x d p hI⟩
  change (Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le
    (capBoundaryCoordinates x d p).2).val≤a
  rw [Set.projIcc_of_mem (capCollarWidth_pos x d).le
    ⟨capBoundaryCoordinates_time_nonneg x d p hp.1,hI.2.le⟩]
  exact hp.2.le

def capTrimmedBase (a : ℝ) : Set (CapSurface x) := (capClosedInitialCollar x d a)ᶜ

theorem capTrimmedBase_isOpen (a : ℝ) : IsOpen (capTrimmedBase x d a) :=
  (capClosedInitialCollar_isCompact x d a).isClosed.isOpen_compl

theorem capTrimmedBase_closure_subset_interior (a : ℝ) (ha : 0<a)
    (hacol : a<capCollarWidth x d) :
    closure (capTrimmedBase x d a)⊆{p | boundaryModel.IsInteriorPoint p} := by
  have hs : closure (capTrimmedBase x d a)⊆(capInitialOpenCollar x d a)ᶜ :=
    closure_minimal (compl_subset_compl.mpr (capInitialOpenCollar_subset_closed x d a hacol))
      (capInitialOpenCollar_isOpen x d a).isClosed_compl
  intro p hp
  change boundaryModel.IsInteriorPoint p
  rw [boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  exact hs hp (capInitialOpenCollar_contains_boundary x d a ha p hb)

theorem capTrimmedBase_parameter_iff (a : ℝ) (q : CapCollarSource x d) :
    capCollarParameter x d q∈capTrimmedBase x d a ↔ a<q.2.val := by
  change (capCollarParameter x d q∉capClosedInitialCollar x d a) ↔ _
  rw [capClosedInitialCollar_parameter_iff,not_le]

/-- The later shift has threshold pairWidth/16. This base starts at half that
threshold and is therefore strictly larger than its required compact core. -/
def curtainTrimTime : ℝ := boundarySurfacePairWidth x d/32

theorem curtainTrimTime_pos : 0 < curtainTrimTime x d :=
  div_pos (boundarySurfacePairWidth_pos x d) (by norm_num)

theorem curtainTrimTime_lt_collar : curtainTrimTime x d<capCollarWidth x d := by
  have hp := boundarySurfacePairWidth_pos x d
  have hlt := lt_trans (boundarySurfacePairWidth_lt x d) (boundaryRibbonWidth_lt_collar x d)
  unfold curtainTrimTime
  linarith

abbrev CurtainTrimBase := capTrimmedBase x d (curtainTrimTime x d)

theorem curtainTrimBase_closure_interior :
    closure (CurtainTrimBase x d)⊆{p | boundaryModel.IsInteriorPoint p} :=
  capTrimmedBase_closure_subset_interior x d _ (curtainTrimTime_pos x d) (curtainTrimTime_lt_collar x d)

theorem exists_curtainTrimRibbonRadius :
    ∃ r : ℝ,0<r ∧ ∀ p∈closure (CurtainTrimBase x d),∀ b : ℝ,‖b‖≤r→
      (p,b)∈curtainRibbonStarDomain x d := by
  let A := closure (CurtainTrimBase x d)
  letI : CompactSpace A := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let H : A × ℝ→CapSurface x × ℝ := fun q=>(q.1.val,q.2)
  have hH : Continuous H := by fun_prop
  obtain ⟨r,hr,hgood⟩ := compact_base_uniform_closed_radius
    (H ⁻¹' curtainRibbonStarDomain x d)
    ((curtainRibbonStarDomain_isOpen x d).preimage hH) (fun p=>
      curtainRibbonStarDomain_zero x d p.val (curtainTrimBase_closure_interior x d p.property))
  exact ⟨r,hr,fun p hp b hb=>hgood ⟨p,hp⟩ b hb⟩

def curtainTrimRibbonRadius : ℝ := (exists_curtainTrimRibbonRadius x d).choose

theorem curtainTrimRibbonRadius_pos : 0 < curtainTrimRibbonRadius x d :=
  (exists_curtainTrimRibbonRadius x d).choose_spec.1

def curtainTrimRibbonDomain : Set (CapSurface x × ℝ) :=
  CurtainTrimBase x d ×ˢ Metric.ball (0:ℝ) (curtainTrimRibbonRadius x d)

theorem curtainTrimRibbonDomain_isOpen : IsOpen (curtainTrimRibbonDomain x d) :=
  (capTrimmedBase_isOpen x d _).prod Metric.isOpen_ball

theorem curtainTrimRibbonDomain_subset_star :
    curtainTrimRibbonDomain x d⊆curtainRibbonStarDomain x d := by
  intro q hq
  have hb : ‖q.2‖ < curtainTrimRibbonRadius x d := by
    simpa only [Metric.mem_ball,dist_zero_right] using hq.2
  exact (exists_curtainTrimRibbonRadius x d).choose_spec.2 q.1 (subset_closure hq.1) q.2 hb.le

theorem curtainTrimRibbonDomain_zero (p : CapSurface x) (hp : p∈CurtainTrimBase x d) :
    (p,0)∈curtainTrimRibbonDomain x d := by
  exact ⟨hp,by simpa only [Metric.mem_ball,dist_self] using curtainTrimRibbonRadius_pos x d⟩

theorem curtainTrimRibbonDomain_fiber_mono (q : CapSurface x × ℝ)
    (hq : q∈curtainTrimRibbonDomain x d) (b : ℝ) (hb : ‖b‖≤‖q.2‖) :
    (q.1,b)∈curtainTrimRibbonDomain x d := by
  refine ⟨hq.1,?_⟩
  have hqnorm : ‖q.2‖ < curtainTrimRibbonRadius x d := by
    simpa only [Metric.mem_ball,dist_zero_right] using hq.2
  simpa only [Metric.mem_ball,dist_zero_right] using hb.trans_lt hqnorm

#print axioms capTrimmedBase_closure_subset_interior
#print axioms exists_curtainTrimRibbonRadius
#print axioms curtainTrimRibbonDomain_subset_star
end KnotHolonomy.ContractRevision20261109.SourceCurtainTrimmedBase
