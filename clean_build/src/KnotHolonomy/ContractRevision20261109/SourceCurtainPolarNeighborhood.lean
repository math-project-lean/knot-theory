import KnotHolonomy.ContractRevision20261109.SourceCurtainShiftedRadius

/-!
One genuine open neighborhood of the WHOLE original radial curtain inside
the original closed ball. Its actual polar coordinates use the shifted
sphere ribbon. Only topology is asserted for this auxiliary chart.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainPolarNeighborhood
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceCurtainTrimmedBase SourceCurtainShiftedRibbon SourceCurtainShiftedRadius
open SeifertRadialPushIn (unitDirection unitDirection_continuousOn unitDirection_smul_sphere
  norm_smul_unitDirection norm_smul_sphere smul_sphere_ne_zero ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
abbrev CurtainGlobalPolarModel := (CapSurface x × ℝ) × ℝ

def curtainGlobalPolar : OpenPartialHomeomorph E4 (CurtainGlobalPolarModel x) where
  toFun y := ((shiftedRibbonHomeomorph x d).symm (unitDirection y),‖y‖)
  invFun q := q.2 • (shiftedRibbonHomeomorph x d q.1:E4)
  source := {y : E4 | y≠0 ∧ unitDirection y∈(shiftedRibbonHomeomorph x d).target}
  target := curtainTrimRibbonDomain x d ×ˢ Ioi (0:ℝ)
  map_source' y hy := ⟨(shiftedRibbonHomeomorph x d).map_target hy.2,norm_pos_iff.mpr hy.1⟩
  map_target' q hq := by
    refine ⟨smul_sphere_ne_zero q.2 hq.2 _,?_⟩
    rw [unitDirection_smul_sphere q.2 hq.2]
    exact (shiftedRibbonHomeomorph x d).map_source hq.1
  left_inv' y hy := by
    rw [(shiftedRibbonHomeomorph x d).right_inv hy.2]
    exact norm_smul_unitDirection hy.1
  right_inv' q hq := by
    apply Prod.ext
    · rw [unitDirection_smul_sphere q.2 hq.2,(shiftedRibbonHomeomorph x d).left_inv hq.1]
    · exact norm_smul_sphere q.2 hq.2 _
  open_source := unitDirection_continuousOn.isOpen_inter_preimage
    isOpen_ne (shiftedRibbonHomeomorph x d).open_target
  open_target := (curtainTrimRibbonDomain_isOpen x d).prod isOpen_Ioi
  continuousOn_toFun :=
    ((shiftedRibbonHomeomorph x d).continuousOn_symm.comp
      (unitDirection_continuousOn.mono (fun _ h=>h.1)) (fun _ h=>h.2)).prodMk continuous_norm.continuousOn
  continuousOn_invFun := continuous_snd.continuousOn.smul
    (continuous_subtype_val.comp_continuousOn
      ((shiftedRibbonHomeomorph x d).continuousOn.comp continuous_fst.continuousOn (fun _ h=>h.1)))

@[simp] theorem curtainGlobalPolar_apply (y : E4) :
    curtainGlobalPolar x d y=((shiftedRibbonHomeomorph x d).symm (unitDirection y),‖y‖) := rfl

@[simp] theorem curtainGlobalPolar_symm_apply (q : CurtainGlobalPolarModel x) :
    (curtainGlobalPolar x d).symm q=q.2 • (shiftedRibbonHomeomorph x d q.1:E4) := rfl

theorem curtainGlobalPolar_radius (y : E4) : (curtainGlobalPolar x d y).2=‖y‖ := rfl

theorem curtainGlobalPolar_symm_norm (q : CurtainGlobalPolarModel x)
    (hq : q∈(curtainGlobalPolar x d).target) : ‖(curtainGlobalPolar x d).symm q‖=q.2 :=
  norm_smul_sphere q.2 hq.2 _

def curtainAmbientNeighborhood : Set E4 :=
  (curtainGlobalPolar x d).source ∩ {y : E4 | 1/4<‖y‖}

theorem curtainAmbientNeighborhood_isOpen : IsOpen (curtainAmbientNeighborhood x d) :=
  (curtainGlobalPolar x d).open_source.inter (isOpen_Ioi.preimage continuous_norm)

theorem curtainAmbientNeighborhood_contains_curtain :
    sourceRadialCurtain x d⊆curtainAmbientNeighborhood x d := by
  intro y hy
  obtain ⟨p,r,hl,hu,he⟩ := (sourceRadialCurtain_mem_iff x d y).mp hy
  have hr := (capRadialScale_pos x d p).trans_le hl
  rw [←he]
  refine ⟨⟨smul_sphere_ne_zero r hr _,?_⟩,?_⟩
  · rw [unitDirection_smul_sphere r hr]
    exact shiftedRibbonHomeomorph_contains_original_surface x d (mem_range_self p)
  · change 1/4<‖r • (sourceCapSphereEmbedding x d p:E4)‖
    rw [norm_smul_sphere r hr]
    have hb := (capRadialScale_bounds x d p).1
    linarith

def curtainBallNeighborhood : Set ClosedBall4 := Subtype.val ⁻¹' curtainAmbientNeighborhood x d

theorem curtainBallNeighborhood_isOpen : IsOpen (curtainBallNeighborhood x d) :=
  (curtainAmbientNeighborhood_isOpen x d).preimage continuous_subtype_val

theorem curtainBallNeighborhood_contains_curtain (y : ClosedBall4)
    (hy : y.val∈sourceRadialCurtain x d) : y∈curtainBallNeighborhood x d :=
  curtainAmbientNeighborhood_contains_curtain x d hy

def curtainBallParameterSet : Set (CurtainGlobalPolarModel x) :=
  {q | q.1∈curtainTrimRibbonDomain x d ∧ 1/4<q.2 ∧ q.2≤1}

abbrev CurtainBallParameters := curtainBallParameterSet x d

theorem curtainBallParameter_radius_pos (q : CurtainBallParameters x d) : 0<q.val.2 :=
  lt_trans (by norm_num : (0:ℝ)<1/4) q.property.2.1

def curtainBallForward (y : curtainBallNeighborhood x d) : CurtainBallParameters x d :=
  ⟨curtainGlobalPolar x d y.val.val,
    ⟨((curtainGlobalPolar x d).map_source y.property.1).1,y.property.2,
      mem_closedBall_zero_iff.mp y.val.property⟩⟩

def curtainBallInverse (q : CurtainBallParameters x d) : curtainBallNeighborhood x d := by
  have hq : q.val∈(curtainGlobalPolar x d).target :=
    ⟨q.property.1,curtainBallParameter_radius_pos x d q⟩
  have hn := curtainGlobalPolar_symm_norm x d q.val hq
  refine ⟨⟨(curtainGlobalPolar x d).symm q.val,?_⟩,?_⟩
  · apply mem_closedBall_zero_iff.mpr
    rw [hn]
    exact q.property.2.2
  · refine ⟨(curtainGlobalPolar x d).map_target hq,?_⟩
    change 1/4<‖(curtainGlobalPolar x d).symm q.val‖
    rw [hn]
    exact q.property.2.1

theorem curtainBallForward_continuous : Continuous (curtainBallForward x d) := by
  exact ((curtainGlobalPolar x d).continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) (fun y=>y.property.1)).subtype_mk _

theorem curtainBallInverse_continuous : Continuous (curtainBallInverse x d) := by
  have h : Continuous (fun q : CurtainBallParameters x d=>(curtainGlobalPolar x d).symm q.val) :=
    (curtainGlobalPolar x d).continuousOn_symm.comp_continuous continuous_subtype_val
      (fun q=>⟨q.property.1,curtainBallParameter_radius_pos x d q⟩)
  exact (h.subtype_mk _).subtype_mk _

def curtainBallCoordinates : (curtainBallNeighborhood x d)≃ₜCurtainBallParameters x d where
  toFun := curtainBallForward x d
  invFun := curtainBallInverse x d
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact (curtainGlobalPolar x d).left_inv y.property.1
  right_inv q := by
    apply Subtype.ext
    exact (curtainGlobalPolar x d).right_inv ⟨q.property.1,curtainBallParameter_radius_pos x d q⟩
  continuous_toFun := curtainBallForward_continuous x d
  continuous_invFun := curtainBallInverse_continuous x d

theorem curtainBallCoordinates_inverse_value (q : CurtainBallParameters x d) :
    ((curtainBallCoordinates x d).symm q).val.val=
      q.val.2 • (shiftedRibbonHomeomorph x d q.val.1:E4) := rfl

theorem curtainGlobalPolar_curtain_parameter (p : CapSurface x) (r : ℝ) (hr : 0<r) :
    curtainGlobalPolar x d (r • (sourceCapSphereEmbedding x d p:E4))=
      ((shiftedOriginalParameter x d p,0),r) := by
  rw [curtainGlobalPolar_apply,unitDirection_smul_sphere r hr,norm_smul_sphere r hr,
    shiftedRibbonHomeomorph_original_inverse]

#print axioms curtainGlobalPolar
#print axioms curtainAmbientNeighborhood_contains_curtain
#print axioms curtainBallCoordinates
end KnotHolonomy.ContractRevision20261109.SourceCurtainPolarNeighborhood
