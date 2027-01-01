import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorLocalDiffeomorph

/-!
A genuine relative-open boundary tube for the SAME cap normal map. The
source uses its actual normal-coordinate trivialization, and the target is
an open subset of the original closed four-ball. Inverse identities are
proved through the literal prescribed knot tube; no boundary framing is
extended by assumption.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryRelativeTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates SourceActualCapBoundaryNormal
open SourceActualCapRelativeNormalMap SourceActualCapBallTube SourceActualCapSphereCoordinates
open SourceActualCapUniformInjectivity
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeBoundaryGerm SourceActualCapInteriorLocalDiffeomorph

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capBoundaryNormalWindow : Set (CollarNormalSource x d) :=
  {q | q.1.2.val<capNativeCollarWidth x d ∧
    ‖q.2‖<KnotTubularNeighborhood.tubeRadius d.representative}

theorem capBoundaryNormalWindow_isOpen : IsOpen (capBoundaryNormalWindow x d) :=
  (isOpen_Iio.preimage (continuous_subtype_val.comp
    (continuous_snd.comp continuous_fst))).inter
      (isOpen_Iio.preimage (continuous_norm.comp continuous_snd))

def capBoundaryTubeDomain : Set (CapNormalSource x) :=
  (capBoundaryNormalTrivialization x d).source ∩
    (capBoundaryNormalChart x d) ⁻¹' capBoundaryNormalWindow x d

theorem capBoundaryTubeDomain_isOpen : IsOpen (capBoundaryTubeDomain x d) :=
  (capBoundaryNormalTrivialization x d).contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    (capBoundaryNormalTrivialization x d).open_source (capBoundaryNormalWindow_isOpen x d)

theorem capBoundaryTubeDomain_zero (p : CapSurface x) (hp : boundaryModel.IsBoundaryPoint p) :
    (p,0)∈capBoundaryTubeDomain x d := by
  have hpI := capIntrinsicCollarRegion_contains_boundary x d p hp
  refine ⟨⟨hpI,mem_univ _⟩,?_,?_⟩
  · change (Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le
      (capBoundaryCoordinates x d p).2).val<capNativeCollarWidth x d
    rw [(capBoundaryCoordinates_time_zero_iff x d p hpI.1).mpr hp,
      Set.projIcc_of_mem (capCollarWidth_pos x d).le
        (show (0 : ℝ)∈Icc 0 (capCollarWidth x d) from ⟨le_rfl,(capCollarWidth_pos x d).le⟩)]
    exact capNativeCollarWidth_pos x d
  · change ‖capBoundaryNormalTransition x d p 0‖<_
    rw [map_zero,norm_zero]
    exact KnotTubularNeighborhood.tubeRadius_pos d.representative

def capBoundaryNativeCoordinates (q : CapNormalSource x) : BoundaryTubeSource :=
  (((capBoundaryNormalChart x d q).1.1,(capBoundaryNormalChart x d q).2),
    (capBoundaryNormalChart x d q).1.2.val)

theorem capBoundaryNativeCoordinates_source (q : CapNormalSource x)
    (hq : q∈capBoundaryTubeDomain x d) :
    capBoundaryNativeCoordinates x d q∈(capBoundaryTube x d).source := by
  rw [capBoundaryTube_source_iff]
  refine ⟨hq.2.2,?_,?_⟩
  · have ht := (capBoundaryNormalChart x d q).1.2.property.1
    have hw := (actualCapSphereFlowData x d).width_pos
    change -capFlowWidth x d<(capBoundaryNormalChart x d q).1.2.val
    linarith
  · exact hq.2.1.trans ((capNativeCollarWidth_lt x d).trans (capCollarWidth_lt_flowWidth x d))

theorem capRelativeNormalMap_boundary_native (q : CapNormalSource x)
    (hq : q∈capBoundaryTubeDomain x d) :
    capRelativeNormalFunction x d q=capBoundaryTube x d (capBoundaryNativeCoordinates x d q) := by
  have h := capRelativeNormalMap_nativeBoundary_readback x d (capBoundaryNormalChart x d q) hq.2.1.le
  rw [capBoundaryNormalChart_left x d q hq.1] at h
  exact h

theorem capBoundaryTubeDomain_ball (q : CapNormalSource x)
    (hq : q∈capBoundaryTubeDomain x d) :
    capRelativeNormalFunction x d q∈Metric.closedBall (0 : E4) 1 := by
  rw [capRelativeNormalMap_boundary_native x d q hq]
  exact (capBoundaryTube_ball_iff x d _ (capBoundaryNativeCoordinates_source x d q hq)).mpr
    (capBoundaryNormalChart x d q).1.2.property.1

def capBoundaryTubeForward (q : capBoundaryTubeDomain x d) : ClosedBall4 :=
  ⟨capRelativeNormalFunction x d q.val,capBoundaryTubeDomain_ball x d q.val q.property⟩

theorem capBoundaryTubeForward_continuous : Continuous (capBoundaryTubeForward x d) :=
  ((capRelativeNormalMap_smooth x d).continuous.comp continuous_subtype_val).subtype_mk _

def capBoundaryRelativeRange : Set ClosedBall4 :=
  {y | y.val∈(capBoundaryTube x d).target ∧
    ((capBoundaryTube x d).symm y.val).2<capNativeCollarWidth x d}

theorem capBoundaryRelativeRange_isOpen : IsOpen (capBoundaryRelativeRange x d) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hO := (capBoundaryTube x d).open_target.preimage
    (continuous_subtype_val : Continuous (Subtype.val : ClosedBall4 → E4))
  have hc := ((capBoundaryTube x d).contMDiffOn_invFun.continuousOn.continuousAt
    ((capBoundaryTube x d).open_target.mem_nhds hy.1)).comp
      (continuous_subtype_val : Continuous (Subtype.val : ClosedBall4 → E4)).continuousAt
  exact inter_mem (hO.mem_nhds hy.1)
    (hc.snd.preimage_mem_nhds (Iio_mem_nhds hy.2))

theorem capBoundaryTubeForward_mem (q : capBoundaryTubeDomain x d) :
    capBoundaryTubeForward x d q∈capBoundaryRelativeRange x d := by
  have hs := capBoundaryNativeCoordinates_source x d q.val q.property
  have he := capRelativeNormalMap_boundary_native x d q.val q.property
  constructor
  · change capRelativeNormalFunction x d q.val∈(capBoundaryTube x d).target
    rw [he]
    exact (capBoundaryTube x d).map_source hs
  · change ((capBoundaryTube x d).symm (capRelativeNormalFunction x d q.val)).2<_
    rw [he]
    exact lt_of_eq_of_lt (congrArg Prod.snd ((capBoundaryTube x d).left_inv hs)) q.property.2.1

def capBoundaryInverseCollar (y : ClosedBall4) : CollarNormalSource x d :=
  ((((capBoundaryTube x d).symm y.val).1.1,
    Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le
      ((capBoundaryTube x d).symm y.val).2),((capBoundaryTube x d).symm y.val).1.2)

def capBoundaryTubeInverse (y : ClosedBall4) : CapNormalSource x :=
  capBoundaryNormalChartInverse x d (capBoundaryInverseCollar x d y)

theorem capBoundaryInverse_time (y : ClosedBall4) (hy : y∈capBoundaryRelativeRange x d) :
    0≤((capBoundaryTube x d).symm y.val).2 := by
  apply (capBoundaryTube_ball_iff x d _ ((capBoundaryTube x d).map_target hy.1)).mp
  rw [(capBoundaryTube x d).right_inv hy.1]
  exact y.property

theorem capBoundaryInverseCollar_time (y : ClosedBall4)
    (hy : y∈capBoundaryRelativeRange x d) :
    (capBoundaryInverseCollar x d y).1.2.val=((capBoundaryTube x d).symm y.val).2 := by
  change (Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le
    ((capBoundaryTube x d).symm y.val).2).val=_
  rw [Set.projIcc_of_mem (capCollarWidth_pos x d).le
    ⟨capBoundaryInverse_time x d y hy,(hy.2.trans (capNativeCollarWidth_lt x d)).le⟩]

theorem capBoundaryTubeInverse_mem (y : ClosedBall4)
    (hy : y∈capBoundaryRelativeRange x d) :
    capBoundaryTubeInverse x d y∈capBoundaryTubeDomain x d := by
  have ht : (capBoundaryInverseCollar x d y).1∈capIntrinsicCollarSource x d := by
    change (capBoundaryInverseCollar x d y).1.2.val<capCollarWidth x d
    rw [capBoundaryInverseCollar_time x d y hy]
    exact hy.2.trans (capNativeCollarWidth_lt x d)
  refine ⟨(capBoundaryNormalTrivialization x d).map_target ⟨ht,mem_univ _⟩,?_⟩
  change capBoundaryNormalChart x d (capBoundaryNormalChartInverse x d
    (capBoundaryInverseCollar x d y))∈capBoundaryNormalWindow x d
  rw [capBoundaryNormalChart_right]
  constructor
  · rw [capBoundaryInverseCollar_time x d y hy]
    exact hy.2
  · exact ((capBoundaryTube_source_iff x d _).mp ((capBoundaryTube x d).map_target hy.1)).1

theorem capBoundaryTubeInverse_left (q : capBoundaryTubeDomain x d) :
    capBoundaryTubeInverse x d (capBoundaryTubeForward x d q)=q.val := by
  have hs := capBoundaryNativeCoordinates_source x d q.val q.property
  have he : capBoundaryInverseCollar x d (capBoundaryTubeForward x d q)=
      capBoundaryNormalChart x d q.val := by
    change ((((capBoundaryTube x d).symm (capRelativeNormalFunction x d q.val)).1.1,
      Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le
        ((capBoundaryTube x d).symm (capRelativeNormalFunction x d q.val)).2),
      ((capBoundaryTube x d).symm (capRelativeNormalFunction x d q.val)).1.2)=_
    have hi : (capBoundaryTube x d).symm (capRelativeNormalFunction x d q.val)=
        capBoundaryNativeCoordinates x d q.val := by
      rw [capRelativeNormalMap_boundary_native x d q.val q.property]
      exact (capBoundaryTube x d).left_inv hs
    rw [hi]
    unfold capBoundaryNativeCoordinates
    rw [Set.projIcc_of_mem (capCollarWidth_pos x d).le
      (capBoundaryNormalChart x d q.val).1.2.property]
  unfold capBoundaryTubeInverse
  rw [he]
  exact capBoundaryNormalChart_left x d q.val q.property.1

theorem capBoundaryTubeInverse_right (y : ClosedBall4)
    (hy : y∈capBoundaryRelativeRange x d) :
    capRelativeNormalFunction x d (capBoundaryTubeInverse x d y)=y.val := by
  have ht : (capBoundaryInverseCollar x d y).1.2.val≤capNativeCollarWidth x d := by
    rw [capBoundaryInverseCollar_time x d y hy]
    exact hy.2.le
  change capRelativeNormalMap x d
    (capBoundaryNormalChartInverse x d (capBoundaryInverseCollar x d y)).1
    (capBoundaryNormalChartInverse x d (capBoundaryInverseCollar x d y)).2=y.val
  rw [capRelativeNormalMap_nativeBoundary_readback x d _ ht]
  have he : (((capBoundaryInverseCollar x d y).1.1,(capBoundaryInverseCollar x d y).2),
      (capBoundaryInverseCollar x d y).1.2.val)=(capBoundaryTube x d).symm y.val := by
    apply Prod.ext
    · rfl
    · exact capBoundaryInverseCollar_time x d y hy
  rw [he]
  exact (capBoundaryTube x d).right_inv hy.1

theorem capBoundaryTubeInverse_continuousOn :
    ContinuousOn (capBoundaryTubeInverse x d) (capBoundaryRelativeRange x d) := by
  have hb : ContinuousOn (fun y : ClosedBall4 => (capBoundaryTube x d).symm y.val)
      (capBoundaryRelativeRange x d) :=
    (capBoundaryTube x d).contMDiffOn_invFun.continuousOn.comp
      continuous_subtype_val.continuousOn (fun _ h => h.1)
  have hc : ContinuousOn (capBoundaryInverseCollar x d) (capBoundaryRelativeRange x d) :=
    (hb.fst.fst.prodMk (continuous_projIcc.comp_continuousOn hb.snd)).prodMk hb.fst.snd
  exact (capBoundaryNormalChartInverse_smooth x d).continuous.comp_continuousOn hc

def capBoundaryRelativeHomeomorph :
    capBoundaryTubeDomain x d ≃ₜ capBoundaryRelativeRange x d where
  toFun := fun q => ⟨capBoundaryTubeForward x d q,capBoundaryTubeForward_mem x d q⟩
  invFun := fun y => ⟨capBoundaryTubeInverse x d y.val,capBoundaryTubeInverse_mem x d y.val y.property⟩
  left_inv := fun q => Subtype.ext (capBoundaryTubeInverse_left x d q)
  right_inv := fun y => Subtype.ext (Subtype.ext (capBoundaryTubeInverse_right x d y.val y.property))
  continuous_toFun := (capBoundaryTubeForward_continuous x d).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_restrict.mp
    (capBoundaryTubeInverse_continuousOn x d)).subtype_mk _

theorem capBoundaryTubeForward_isOpenMap : IsOpenMap (capBoundaryTubeForward x d) :=
  (capBoundaryRelativeRange_isOpen x d).isOpenEmbedding_subtypeVal.isOpenMap.comp
    (capBoundaryRelativeHomeomorph x d).isOpenMap

#print axioms capBoundaryTubeDomain_zero
#print axioms capBoundaryRelativeHomeomorph
#print axioms capBoundaryTubeForward_isOpenMap
end KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryRelativeTube
