import KnotHolonomy.ContractRevision20261109.SourceActualCapLocalInvariant

/-!
The genuine common pair collar of the unchanged unit ball and SOURCE cap.
Local one-sided/two-sided cap invariance is continued on the actual positive
time interval using closedness and connectedness.  The resulting exact
readback holds on the SAME previously generated sphere/time window.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapPairCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SeifertRadialPushIn (ballDefiner)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSphereCoordinates SourceActualCapSphereCollar SourceActualCapLocalInvariant

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CapPositiveTime := Ioo (0 : ℝ) (capFlowWidth x d)

def capPositiveTimeSet (q : S3) : Set (CapPositiveTime x d) :=
  {t | capFlow x d q.val t.val∈sourceCapDivisor x d}

private theorem positiveTime_is_fullTime (t : CapPositiveTime x d) :
    t.val∈Ioo (-capFlowWidth x d) (capFlowWidth x d) :=
  ⟨lt_trans (neg_neg_of_pos (actualCapSphereFlowData x d).width_pos) t.property.1,t.property.2⟩

theorem capPositiveTimeSet_isClopen (q : S3) : IsClopen (capPositiveTimeSet x d q) := by
  have hc : Continuous (fun t : CapPositiveTime x d => capFlow x d q.val t.val) :=
    (actualCapSphereFlowData x d).smooth.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)
  have hclosed : IsClosed (capPositiveTimeSet x d q) := (sourceCapDivisor_closed x d).preimage hc
  have hopen : IsOpen (capPositiveTimeSet x d q) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨p,hp⟩ := ht
    have hpI : boundaryModel.IsInteriorPoint p := by
      apply ((sourceCap x d).norm_lt_one_iff p).mp
      have htime := (actualCapSphereFlowData x d).time q.val q.property t.val
        (positiveTime_is_fullTime x d t)
      change ballDefiner (capFlow x d q.val t.val)=t.val at htime
      rw [←hp,ballDefiner,real_inner_self_eq_norm_sq] at htime
      have hn := norm_nonneg ((sourceCap x d).map p)
      have htpos := t.property.1
      nlinarith
    have hlocal := capFlow_eventually_mem_interior x d p hpI
    have hshift : Tendsto (fun r : CapPositiveTime x d => r.val-t.val) (𝓝 t) (𝓝 (0 : ℝ)) := by
      have hc' : Continuous (fun r : CapPositiveTime x d => r.val-t.val) :=
        continuous_subtype_val.sub continuous_const
      simpa only [sub_self] using hc'.tendsto t
    filter_upwards [hshift.eventually hlocal] with r hr
    change capFlow x d q.val r.val∈sourceCapDivisor x d
    have hadd := (actualCapSphereFlowData x d).add q.val t.val (r.val-t.val)
    rw [show t.val+(r.val-t.val)=r.val by ring] at hadd
    change capFlow x d q.val r.val=capFlow x d (capFlow x d q.val t.val) (r.val-t.val) at hadd
    rw [hadd,←hp]
    exact hr
  exact ⟨hclosed,hopen⟩

theorem capPositiveTimeSet_eq_univ_of_mem (q : S3) (t : CapPositiveTime x d)
    (ht : t∈capPositiveTimeSet x d q) : capPositiveTimeSet x d q=univ := by
  let : PreconnectedSpace (CapPositiveTime x d) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact (capPositiveTimeSet_isClopen x d q).eq_univ ⟨t,ht⟩

theorem capFlow_positive_mem_of_boundary (q : S3) (hq : q∈range d.representative)
    (t : CapPositiveTime x d) : capFlow x d q.val t.val∈sourceCapDivisor x d := by
  have hqcap := (sourceCap_boundary_iff x d q).mpr hq
  obtain ⟨p,hp⟩ := hqcap
  have hpB : boundaryModel.IsBoundaryPoint p :=
    ((sourceCap x d).norm_eq_one_iff p).mp (by
      rw [hp]
      exact mem_sphere_zero_iff_norm.mp q.property)
  have hlocal := capFlow_eventually_mem_right x d p hpB
  rw [hp] at hlocal
  have hfull := eventually_nhdsWithin_iff.mp hlocal
  obtain ⟨a,b,hab,hn⟩ := mem_nhds_iff_exists_Ioo_subset.mp hfull
  let r : ℝ := min b (capFlowWidth x d)/2
  have hm : 0<min b (capFlowWidth x d) := lt_min hab.2 (actualCapSphereFlowData x d).width_pos
  have hr : 0<r := by dsimp only [r]; positivity
  have hrb : r<b := (half_lt_self hm).trans_le (min_le_left _ _)
  have hre : r<capFlowWidth x d := (half_lt_self hm).trans_le (min_le_right _ _)
  have hrCap : capFlow x d q.val r∈sourceCapDivisor x d :=
    hn ⟨hab.1.trans hr,hrb⟩ hr.le
  have hall := capPositiveTimeSet_eq_univ_of_mem x d q ⟨r,hr,hre⟩ hrCap
  have ht : t∈capPositiveTimeSet x d q := by rw [hall]; trivial
  exact ht

theorem capFlow_boundary_of_positive_mem (q : S3) (t : CapPositiveTime x d)
    (ht : capFlow x d q.val t.val∈sourceCapDivisor x d) : q∈range d.representative := by
  have hall := capPositiveTimeSet_eq_univ_of_mem x d q t ht
  have hcap : ∀ᶠ r in 𝓝[>] (0 : ℝ), capFlow x d q.val r∈sourceCapDivisor x d := by
    have hupp : ∀ᶠ r in 𝓝 (0 : ℝ), r<capFlowWidth x d :=
      Iio_mem_nhds (actualCapSphereFlowData x d).width_pos
    filter_upwards [self_mem_nhdsWithin,hupp.filter_mono nhdsWithin_le_nhds] with r hr hre
    have h : (⟨r,hr,hre⟩ : CapPositiveTime x d)∈capPositiveTimeSet x d q := by
      rw [hall]; trivial
    exact h
  have hcont : Continuous (capFlow x d q.val) :=
    (actualCapSphereFlowData x d).smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hlim : Tendsto (capFlow x d q.val) (𝓝[>] (0 : ℝ)) (𝓝 q.val) := by
    have hh := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [capFlow,(actualCapSphereFlowData x d).zero] using hh
  exact (sourceCap_boundary_iff x d q).mp ((sourceCapDivisor_closed x d).mem_of_tendsto hlim hcap)

/-- The original pair is straightened exactly, including both boundary implications. -/
theorem capSphereTimeMap_pair_iff (p : S3 × ℝ) (hp : p∈capSphereTimeDomain x d) :
    capSphereTimeMap x d p∈sourceCapDivisor x d ↔
      p.1∈range d.representative ∧ 0≤p.2 := by
  constructor
  · intro h
    have hn : 0≤p.2 := (capSphereTimeMap_closedBall_iff x d p hp).mp (by
      obtain ⟨q,hq⟩ := h
      rw [←hq]
      exact mem_closedBall_zero_iff.mpr ((sourceCap x d).norm_le_one q))
    refine ⟨?_,hn⟩
    by_cases ht : p.2=0
    · have he : capSphereTimeMap x d p=p.1.val := by
        change capFlow x d p.1.val p.2=p.1.val
        rw [ht]
        exact (actualCapSphereFlowData x d).zero _
      exact (sourceCap_boundary_iff x d p.1).mp (he ▸ h)
    · exact capFlow_boundary_of_positive_mem x d p.1
        ⟨p.2,lt_of_le_of_ne hn (Ne.symm ht),hp.2⟩ h
  · rintro ⟨hq,hn⟩
    by_cases ht : p.2=0
    · change capFlow x d p.1.val p.2∈sourceCapDivisor x d
      rw [ht]
      simpa only [capFlow,(actualCapSphereFlowData x d).zero] using
        (sourceCap_boundary_iff x d p.1).mpr hq
    · exact capFlow_positive_mem_of_boundary x d p.1 hq
        ⟨p.2,lt_of_le_of_ne hn (Ne.symm ht),hp.2⟩

theorem capSphereCollar_pair_readback (p : S3 × ℝ) (hp : p∈(capSphereCollar x d).source) :
    capSphereCollar x d p∈sourceCapDivisor x d ↔
      p.1∈range d.representative ∧ 0≤p.2 :=
  capSphereTimeMap_pair_iff x d p hp

theorem capSphereCollar_inverse_pair (y : E4) (hy : y∈(capSphereCollar x d).target) :
    y∈sourceCapDivisor x d ↔
      ((capSphereCollar x d).symm y).1∈range d.representative ∧ 0≤ballDefiner y := by
  have h := capSphereCollar_pair_readback x d ((capSphereCollar x d).symm y)
    ((capSphereCollar x d).map_target hy)
  have hi : capSphereCollar x d ((capSphereCollar x d).symm y)=y :=
    (capSphereCollar x d).right_inv hy
  rw [hi,capSphereCollar_inverse_time x d y hy] at h
  exact h

#print axioms capPositiveTimeSet_isClopen
#print axioms capSphereCollar_pair_readback
#print axioms capSphereCollar_inverse_pair
end KnotHolonomy.ContractRevision20261109.SourceActualCapPairCollar
