import KnotHolonomy.Family.DoubleTwistSeifertGlobalPortSeparation
import KnotHolonomy.Geometry.SupportedGraphShear
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Actual four-port flattening of the unchanged global filling disk

Every graph is obtained on a genuine open disk collar. Supported physical
shears use actual Q coordinates and the proved safe side-independent reserve.
The final-time graph is used only after the sequential rotation clock equals one.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 200000
namespace KnotHolonomy.Family.DoubleTwistSeifertPortFlattening
open DoubleTwistSeifertGlobalBridgeCut SmoothTwistBox DoubleTwistCrossingIndex DoubleTwistSeifertCircles DoubleTwistSeifertLensFilling DoubleTwistSeifertGlobalFilling DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertGlobalPortRotation DoubleTwistSeifertGlobalPortSeparation
open KnotHolonomy.Geometry KnotHolonomy.Dots.SharedGeometry
open StandardDiskManifold
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace

abbrev Plane : Type := ℝ × ℝ

def capLower (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ := -(3*portRadius m hm a/2)
def capUpper (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ := 3*portRadius m hm a/2

/-- A true open two-sided neighbourhood inside the actual source disk collar. -/
def graphSource (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Plane :=
  portNeighborhood m hm a ×ˢ Ioo (-(collarDepth m hm)) (collarDepth m hm)

theorem graphSource_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : IsOpen (graphSource m hm a) :=
  (portNeighborhood_isOpen m hm a).prod isOpen_Ioo

theorem graphSource_subset_strip (m : ℕ) (hm : 0<m) (a : Fin 4) :
    graphSource m hm a ⊆ collarStrip m hm := by
  intro p hp
  change |p.2| < collarMargin m hm
  exact (abs_lt.mpr hp.2).trans (collarDepth_lt_margin m hm)

theorem graphSource_subset_coordinateDomain (m : ℕ) (hm : 0<m) (a : Fin 4) :
    graphSource m hm a ⊆ coordinateDomain m hm a :=
  (graphSource_subset_strip m hm a).trans (collarStrip_subset_coordinateDomain m hm a)

/-- Actual output of the local family construction; no such certificate is an input. -/
structure PortData (m : ℕ) (hm : 0<m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) where
  c : ℝ
  d : ℝ
  η : ℝ
  e : OpenPartialHomeomorph Plane Plane
  h : Plane → ℝ
  shearData : SupportedGraphShear.Realization h c (capLower m hm a) (capUpper m hm a) d η (ρ/2)
  c_lower : coreLower m hm a < c
  c_cap : c < capLower m hm a
  d_cap : capUpper m hm a < d
  d_upper : d < coreUpper m hm a
  η_pos : 0<η
  source_subset : e.source ⊆ graphSource m hm a
  target_subset : (Ioo c d ×ˢ Ioo (-η) η) ⊆ e.target
  inverse_smooth : ContDiffOn ℝ ∞ (e.symm : Plane → Plane) e.target
  projection_inverse : ∀ q ∈ Ioo c d ×ˢ Ioo (-η) η,
    e.symm q ∈ e.source ∧
    CompactBoundaryStripGraph.projection (rotatedCoordinateCollar m hm a side ρ 1) (e.symm q) = q ∧
    rotatedCoordinateCollar m hm a side ρ 1 (e.symm q) = ![q.1,q.2,h q] ∧
    (0 ≤ (e.symm q).2 ↔ 0 ≤ q.2)
  inverse_axis : ∀ y ∈ Ioo c d, e.symm (y,0) = (y,0)
  support_y_subset : Icc shearData.yL shearData.yR ⊆ supportInterval m hm a

/-- Graph43 and genuine source refinement construct all chart/shear data. -/
theorem exists_portData (m : ℕ) (hm : 0<m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0<ρ) :
    Nonempty (PortData m hm a side ρ) := by
  let G := rotatedCoordinateCollar m hm a side ρ 1
  let U := graphSource m hm a
  let l := capLower m hm a
  let r := capUpper m hm a
  have hU : IsOpen U := graphSource_isOpen m hm a
  have hG : ContDiffOn ℝ ∞ G U :=
    (rotatedCoordinateCollar_smooth_on_domain m hm a side ρ 1).mono (graphSource_subset_coordinateDomain m hm a)
  have haxis : ∀ y ∈ Ioo (coreLower m hm a) (coreUpper m hm a),
      (y,(0:ℝ)) ∈ U ∧ G (y,0)=![y,0,0] := by
    intro y hy
    have hyc : y ∈ coreInterval m hm a := ⟨hy.1.le,hy.2.le⟩
    have hyJ := coreInterval_subset_J m hm a hyc
    refine ⟨⟨hyJ,by constructor <;> linarith [collarDepth_pos m hm]⟩,?_⟩
    exact rotatedCoordinateCollar_boundary m hm a side ρ 1 y hyJ
  have hpos : ∀ y ∈ Ioo (coreLower m hm a) (coreUpper m hm a),
      0 < CompactBoundaryStripGraph.radialDerivative G (y,0) := by
    intro y hy
    have hyc : y ∈ coreInterval m hm a := ⟨hy.1.le,hy.2.le⟩
    change 0 < fderiv ℝ (fun p => G p 1) (y,0) (0,1)
    rw [CompactBoundaryStripGraph.coordinate_fderiv_apply G U hU hG 1 (y,0) (haxis y hy).1 (0,1)]
    exact rotatedCoordinateCollar_final_r_pos m hm a side ρ hρ y hyc
  have hal : coreLower m hm a < l := by dsimp [coreLower,l,capLower]; linarith [paddingRadius_pos m hm a]
  have hlr : l ≤ r := by dsimp [l,r,capLower,capUpper]; linarith [portRadius_pos m hm a]
  have hrb : r < coreUpper m hm a := by dsimp [coreUpper,r,capUpper]; linarith [paddingRadius_pos m hm a]
  obtain ⟨sL,sR,ε,α,c0,d0,η,e,h,_,_,_,_,hSy,_,_,_,heU,_,hcl,hrd,hη,hY,hRect,heSmooth,hh,hgraph,_,hz⟩ :=
    CompactBoundaryStripGraph.exists_common_boundary_graph G U hU hG (coreLower m hm a) l r
      (coreUpper m hm a) hal hlr hrb haxis hpos
  let c := (c0+l)/2
  let d := (r+d0)/2
  have hcc : c0<c ∧ c<l := by dsimp [c]; constructor <;> linarith
  have hdd : r<d ∧ d<d0 := by dsimp [d]; constructor <;> linarith
  have hc0 : c ∈ Ioo c0 d0 := ⟨hcc.1, hcc.2.trans_le (hlr.trans hrd.le)⟩
  have hd0 : d ∈ Ioo c0 d0 := ⟨(hcl.trans_le hlr).trans hdd.1, hdd.2⟩
  have hcCore := hSy (hY hc0)
  have hdCore := hSy (hY hd0)
  have hTT : (Ioo c d ×ˢ Ioo (-η) η) ⊆ (Ioo c0 d0 ×ˢ Ioo (-η) η) := by
    intro q hq
    exact ⟨⟨hcc.1.trans hq.1.1,hq.1.2.trans hdd.2⟩,hq.2⟩
  obtain ⟨D⟩ := SupportedGraphShear.exists_supported_graph_shear h c l r d η (ρ/2)
    hcc.2 hlr hdd.1 hη (half_pos hρ) (hh.mono hTT)
      (fun y hy => (hz y ⟨hcc.1.trans hy.1,hy.2.trans hdd.2⟩).2.1)
  have hK : Icc D.yL D.yR ⊆ supportInterval m hm a := by
    intro y hy
    have hyCore : y ∈ coreInterval m hm a := by
      constructor
      · exact (hcCore.1.trans D.yL_between.1).le.trans hy.1
      · exact hy.2.trans (D.yR_between.2.trans hdCore.2).le
    have hpad := paddingRadius_pos m hm a
    constructor <;> dsimp [supportInterval,supportLower,supportUpper] <;>
      dsimp [coreInterval,coreLower,coreUpper] at hyCore <;> linarith [hyCore.1,hyCore.2]
  refine ⟨{
    c:=c,d:=d,η:=η,e:=e,h:=h,shearData:=D
    c_lower:=hcCore.1,c_cap:=hcc.2,d_cap:=hdd.1,d_upper:=hdCore.2,η_pos:=hη
    source_subset:=heU,target_subset:=hTT.trans hRect,inverse_smooth:=heSmooth
    projection_inverse:=?_,inverse_axis:=?_,support_y_subset:=hK }⟩
  · intro q hq
    exact hgraph q (hTT hq)
  · intro y hy
    exact (hz y ⟨hcc.1.trans hy.1,hy.2.trans hdd.2⟩).1

/-- Selected only from the preceding genuine existence proof. -/
def portData (m : ℕ) (hm : 0<m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0<ρ) :
    PortData m hm a side ρ := Classical.choice (exists_portData m hm a side ρ hρ)

def targetRectangle {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) : Set Plane := Ioo P.c P.d ×ˢ Ioo (-P.η) P.η

def halfStrip {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) : Set Plane :=
  Icc (capLower m hm a) (capUpper m hm a) ×ˢ Icc 0 (P.shearData.R/2)

theorem halfStrip_subset_target {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) : halfStrip P ⊆ targetRectangle P := by
  intro q hq
  exact ⟨⟨P.c_cap.trans_le hq.1.1,hq.1.2.trans_lt P.d_cap⟩,
    ⟨by linarith [P.η_pos,hq.2.1],by linarith [P.η_pos,P.shearData.R_graph,hq.2.2]⟩⟩

theorem inverse_mem_graphSource {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (q : Plane) (hq : q ∈ targetRectangle P) :
    P.e.symm q ∈ graphSource m hm a := P.source_subset (P.projection_inverse q hq).1

/-- The zero-side statement is proved from literal axis and actual projection identities. -/
theorem inverse_radial_zero_iff {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (q : Plane) (hq : q ∈ targetRectangle P) :
    (P.e.symm q).2=0 ↔ q.2=0 := by
  have hp := inverse_mem_graphSource P q hq
  constructor
  · intro hv
    have he : P.e.symm q = ((P.e.symm q).1,(0:ℝ)) := Prod.ext rfl hv
    have hg := (P.projection_inverse q hq).2.1
    rw [he] at hg
    have haxis := rotatedCoordinateCollar_boundary m hm a side ρ 1 (P.e.symm q).1 hp.1
    have hs := congrArg Prod.snd hg
    simpa only [CompactBoundaryStripGraph.projection_snd,haxis,SupportedNormalTubeRotation.axis,Matrix.cons_val_one,Matrix.cons_val_zero] using hs.symm
  · intro hv
    have hq0 : q=(q.1,(0:ℝ)) := Prod.ext rfl hv
    rw [hq0,P.inverse_axis q.1 hq.1]

/-- Genuine strict interior side, rather than only weak nonnegativity. -/
theorem inverse_radial_pos_iff {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (q : Plane) (hq : q ∈ targetRectangle P) :
    0<(P.e.symm q).2 ↔ 0<q.2 := by
  have hn := (P.projection_inverse q hq).2.2.2
  have hz := inverse_radial_zero_iff P q hq
  constructor <;> intro hp
  · have hnon := hn.mp hp.le
    have hneq : q.2 ≠ 0 := fun he => hp.ne' (hz.mpr he)
    exact lt_of_le_of_ne hnon hneq.symm
  · have hnon := hn.mpr hp.le
    have hneq : (P.e.symm q).2 ≠ 0 := fun he => hp.ne' (hz.mp he)
    exact lt_of_le_of_ne hnon hneq.symm

def sourcePoint {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (q : Plane) : E2 := sourceCollar m hm a (P.e.symm q)

theorem sourcePoint_smooth {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) : ContDiffOn ℝ ∞ (sourcePoint P) (targetRectangle P) :=
  (sourceCollar_smooth m hm a).comp_contDiffOn (P.inverse_smooth.mono P.target_subset)

theorem sourcePoint_closedD2_iff {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (q : Plane) (hq : q ∈ targetRectangle P) :
    sourcePoint P q ∈ closedD2 ↔ 0≤q.2 :=
  (sourceCollar_mem_closedD2_iff m hm a (P.e.symm q)
    (graphSource_subset_strip m hm a (inverse_mem_graphSource P q hq))).trans (P.projection_inverse q hq).2.2.2

theorem sourcePoint_interiorD2_iff {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (q : Plane) (hq : q ∈ targetRectangle P) :
    sourcePoint P q ∈ interiorD2 ↔ 0<q.2 :=
  (sourceCollar_mem_interiorD2_iff m hm a (P.e.symm q)
    (graphSource_subset_strip m hm a (inverse_mem_graphSource P q hq))).trans (inverse_radial_pos_iff P q hq)

def halfStripDisk {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (q : ↥(halfStrip P)) : Disk :=
  ⟨sourcePoint P q,(sourcePoint_closedD2_iff P q (halfStrip_subset_target P q.property)).mpr q.property.2.1⟩

@[simp] theorem halfStripDisk_coe {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (q : ↥(halfStrip P)) : (halfStripDisk P q : E2)=sourcePoint P q := rfl

theorem halfStripDisk_mem_collar {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (q : ↥(halfStrip P)) : halfStripDisk P q ∈ sourceCollarOpen m hm a := by
  rw [sourceCollarOpen_eq_range]
  have hq := halfStrip_subset_target P q.property
  have hp := inverse_mem_graphSource P q hq
  have hv := (P.projection_inverse q hq).2.2.2.mpr q.property.2.1
  refine ⟨⟨P.e.symm q,hp.1,hv,hp.2.2⟩,?_⟩
  apply Subtype.ext
  rfl

theorem sourcePoint_axis {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (y : ℝ) (hy : y ∈ Ioo P.c P.d) :
    sourcePoint P (y,0) = circlePoint (portSource m hm a y) := by
  rw [sourcePoint,P.inverse_axis y hy,sourceCollar_zero]

/-- Literal reserve membership in actual Q coordinates; no private Separation API is used. -/
theorem frame_mem_reservedTube_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (p : Space) :
    frame m hm a side p ∈ reservedTube m hm a ρ ↔
    p 0 ∈ supportInterval m hm a ∧ (p 1)^2+(p 2)^2≤ρ^2 := by
  change ((frame m hm a side p) 1-portY m hm a∈supportInterval m hm a ∧
    physicalRadiusSq m hm a (frame m hm a side p)≤ρ^2) ↔ _
  rw [← physicalRadiusSq_frameInverse m hm a side,frameInverse_frame]
  simp only [frame,Matrix.cons_val_one,Matrix.cons_val_zero,add_sub_cancel_left,SupportedNormalTubeRotation.radiusSq]

/-- Actual physical shear support fits the existing side-independent reserve. -/
theorem shearBox_subset_reservedTube {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
    (P : PortData m hm a side ρ) (hρ : 0<ρ) :
    frame m hm a side '' SupportedGraphShear.box P.shearData.yL P.shearData.yR P.shearData.R (ρ/2) ⊆
      reservedTube m hm a ρ := by
  rintro p ⟨q,hq,rfl⟩
  apply (frame_mem_reservedTube_iff m hm a side ρ q).mpr
  have hr := SupportedGraphShear.box_subset_roundTube P.shearData.yL P.shearData.yR P.shearData.R (ρ/2) ρ
    P.shearData.R_pos.le (half_pos hρ).le hρ P.shearData.R_normal le_rfl hq
  exact ⟨P.support_y_subset hr.1,hr.2⟩


section SinglePort
variable {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
variable (P : PortData m hm a side ρ)

def physicalShear (t : ℝ) (p : Space) : Space :=
  frame m hm a side (SupportedGraphShear.shear P.shearData.H P.shearData.ηw t (frameInverse m hm a side p))

def physicalShearInverse (t : ℝ) (p : Space) : Space :=
  frame m hm a side (SupportedGraphShear.inverse P.shearData.H P.shearData.ηw t (frameInverse m hm a side p))

@[simp] theorem physicalShear_inverse (t : ℝ) (p : Space) :
    physicalShearInverse P t (physicalShear P t p)=p := by
  rw [physicalShearInverse,physicalShear,frameInverse_frame,P.shearData.inverse_left,frame_frameInverse]

@[simp] theorem physicalShear_right_inverse (t : ℝ) (p : Space) :
    physicalShear P t (physicalShearInverse P t p)=p := by
  rw [physicalShearInverse,physicalShear,frameInverse_frame,P.shearData.inverse_right,frame_frameInverse]

theorem physicalShear_joint_smooth :
    ContDiff ℝ ∞ (fun q : ℝ×Space => physicalShear P q.1 q.2) :=
  (frame_smooth m hm a side).comp
    ((SupportedGraphShear.shear_joint_smooth _ _ P.shearData.H_smooth P.shearData.ηw_smooth).comp
      (contDiff_fst.prodMk ((frameInverse_smooth m hm a side).comp contDiff_snd)))

theorem physicalShearInverse_joint_smooth :
    ContDiff ℝ ∞ (fun q : ℝ×Space => physicalShearInverse P q.1 q.2) :=
  (frame_smooth m hm a side).comp
    (P.shearData.inverse_smooth.comp
      (contDiff_fst.prodMk ((frameInverse_smooth m hm a side).comp contDiff_snd)))

def physicalShearDiffeomorph (t : ℝ) : Space ≃ₘ⟮𝓘(ℝ,Space),𝓘(ℝ,Space)⟯ Space where
  toEquiv := {
    toFun := physicalShear P t
    invFun := physicalShearInverse P t
    left_inv := physicalShear_inverse P t
    right_inv := physicalShear_right_inverse P t }
  contMDiff_toFun := ((physicalShear_joint_smooth P).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((physicalShearInverse_joint_smooth P).comp (contDiff_const.prodMk contDiff_id)).contMDiff

def shearBox : Set Space := frame m hm a side ''
  SupportedGraphShear.box P.shearData.yL P.shearData.yR P.shearData.R (ρ/2)

theorem shearBox_isCompact : IsCompact (shearBox P) :=
  (SupportedGraphShear.box_isCompact _ _ _ _).image (frame_smooth m hm a side).continuous

theorem physicalShear_off_box (t : ℝ) (p : Space) (hp : p ∉ shearBox P) :
    physicalShear P t p=p ∧ physicalShearInverse P t p=p := by
  have hn : frameInverse m hm a side p ∉ SupportedGraphShear.box P.shearData.yL P.shearData.yR P.shearData.R (ρ/2) := by
    intro h
    exact hp ⟨_,h,frame_frameInverse m hm a side p⟩
  have hh := P.shearData.off_box t _ hn
  constructor
  · dsimp [physicalShear]; rw [hh.1,frame_frameInverse]
  · dsimp [physicalShearInverse]; rw [hh.2,frame_frameInverse]

/-- A support-box container is invariant; the round radius need not be preserved. -/
theorem physicalShear_mem_reservedTube_iff (hρ : 0<ρ) (t : ℝ) (p : Space) :
    physicalShear P t p∈reservedTube m hm a ρ ↔ p∈reservedTube m hm a ρ := by
  let T : Set Space := {q | q 0∈supportInterval m hm a ∧ (q 1)^2+(q 2)^2≤ρ^2}
  have hb : SupportedGraphShear.box P.shearData.yL P.shearData.yR P.shearData.R (ρ/2) ⊆ T := by
    intro q hq
    exact (frame_mem_reservedTube_iff m hm a side ρ q).mp (shearBox_subset_reservedTube P hρ ⟨q,hq,rfl⟩)
  have hT := (SupportedGraphShear.Realization.container_invariant _ _ _ _ _ _ _ P.shearData t T hb).1
  have hmem : ∀ q, SupportedGraphShear.shear P.shearData.H P.shearData.ηw t q∈T ↔ q∈T := by
    intro q
    constructor
    · intro h
      obtain ⟨r,hr,he⟩ := (show SupportedGraphShear.shear P.shearData.H P.shearData.ηw t q ∈
          SupportedGraphShear.shear P.shearData.H P.shearData.ηw t '' T from hT.symm ▸ h)
      exact (P.shearData.bijective t).injective he ▸ hr
    · intro h
      exact hT ▸ ⟨q,h,rfl⟩
  rw [← frame_frameInverse m hm a side p,physicalShear,frameInverse_frame,
    frame_mem_reservedTube_iff,frame_mem_reservedTube_iff]
  exact hmem _

theorem physicalShear_off_reserve (hρ : 0<ρ) (t : ℝ) (p : Space) (hp : p∉reservedTube m hm a ρ) :
    physicalShear P t p=p ∧ physicalShearInverse P t p=p :=
  physicalShear_off_box P t p (fun h => hp (shearBox_subset_reservedTube P hρ h))

@[simp] theorem physicalShear_portGraph (t y : ℝ) :
    physicalShear P t (portGraph m hm a y)=portGraph m hm a y := by
  rw [physicalShear,frameInverse_portGraph]
  change frame m hm a side (SupportedGraphShear.shear _ _ t ![y,0,0])=_
  rw [P.shearData.axis_fixed]
  exact frame_axis m hm a side y

theorem physicalShear_whole_boundary_fixed (hρ : 0<ρ) (hsmall : ρ≤safeRadius m hm) (t : ℝ) (z : Circle) :
    physicalShear P t (spatialCurve m hm z)=spatialCurve m hm z := by
  by_cases hp : spatialCurve m hm z∈reservedTube m hm a ρ
  · obtain ⟨y,_,_,he⟩ := boundary_mem_tube_is_axis m hm a ρ hρ hsmall z hp
    rw [he,physicalShear_portGraph]
  · exact (physicalShear_off_reserve P hρ t _ hp).1

/-- Smooth sequential clock. Raw shear time is `2*t-1`, with one internal transition. -/
def rotationClock (t : ℝ) : ℝ := Real.smoothTransition (2*t)

def oneForward (t : ℝ) (p : Space) : Space :=
  physicalShear P (2*t-1) (forward m hm a side ρ (rotationClock t) p)

def oneInverse (t : ℝ) (p : Space) : Space :=
  forward m hm a side ρ (-(rotationClock t)) (physicalShearInverse P (2*t-1) p)

@[simp] theorem oneInverse_forward (t : ℝ) (p : Space) : oneInverse P t (oneForward P t p)=p := by
  simp only [oneForward,oneInverse,physicalShear_inverse,forward_inverse]

@[simp] theorem oneForward_inverse (t : ℝ) (p : Space) : oneForward P t (oneInverse P t p)=p := by
  dsimp [oneForward,oneInverse]
  rw [show forward m hm a side ρ (rotationClock t) (forward m hm a side ρ (-(rotationClock t)) _)=_ by
    simpa only [neg_neg] using forward_inverse m hm a side ρ (-(rotationClock t)) (physicalShearInverse P (2*t-1) p)]
  exact physicalShear_right_inverse P _ _

theorem oneForward_joint_smooth : ContDiff ℝ ∞ (fun q : ℝ×Space => oneForward P q.1 q.2) := by
  have hc : ContDiff ℝ ∞ (fun q : ℝ×Space => rotationClock q.1) := by
    change ContDiff ℝ ∞ (Real.smoothTransition ∘ (fun q : ℝ×Space => 2*q.1))
    exact (Real.smoothTransition.contDiff (n:=(⊤:ℕ∞))).comp (contDiff_const.mul contDiff_fst)
  have ht : ContDiff ℝ ∞ (fun q : ℝ×Space => 2*q.1-1) := (contDiff_const.mul contDiff_fst).sub contDiff_const
  have hf : ContDiff ℝ ∞ (fun q : ℝ×Space => forward m hm a side ρ (rotationClock q.1) q.2) :=
    (forward_joint_smooth m hm a side ρ).comp (hc.prodMk contDiff_snd)
  change ContDiff ℝ ∞ ((fun q : ℝ×Space => physicalShear P q.1 q.2) ∘
    (fun q : ℝ×Space => (2*q.1-1,forward m hm a side ρ (rotationClock q.1) q.2)))
  exact (physicalShear_joint_smooth P).comp (ht.prodMk hf)

theorem oneInverse_joint_smooth : ContDiff ℝ ∞ (fun q : ℝ×Space => oneInverse P q.1 q.2) := by
  have hc : ContDiff ℝ ∞ (fun q : ℝ×Space => -(rotationClock q.1)) := by
    change ContDiff ℝ ∞ (fun q : ℝ×Space => -(Real.smoothTransition (2*q.1)))
    exact ((Real.smoothTransition.contDiff (n:=(⊤:ℕ∞))).comp (show ContDiff ℝ ∞ (fun q : ℝ×Space => 2*q.1) from contDiff_const.mul contDiff_fst)).neg
  have ht : ContDiff ℝ ∞ (fun q : ℝ×Space => 2*q.1-1) := (contDiff_const.mul contDiff_fst).sub contDiff_const
  have hf : ContDiff ℝ ∞ (fun q : ℝ×Space => physicalShearInverse P (2*q.1-1) q.2) :=
    (physicalShearInverse_joint_smooth P).comp (ht.prodMk contDiff_snd)
  change ContDiff ℝ ∞ ((fun q : ℝ×Space => forward m hm a side ρ q.1 q.2) ∘
    (fun q : ℝ×Space => (-(rotationClock q.1),physicalShearInverse P (2*q.1-1) q.2)))
  exact (forward_joint_smooth m hm a side ρ).comp (hc.prodMk hf)
theorem oneForward_of_nonpos (t : ℝ) (ht : t≤0) (p : Space) : oneForward P t p=p := by
  have hc : rotationClock t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  dsimp [oneForward]
  rw [hc,forward_zero,physicalShear,SupportedGraphShear.shear_of_nonpos _ _ _ (by linarith),frame_frameInverse]

@[simp] theorem oneForward_zero (p : Space) : oneForward P 0 p=p := oneForward_of_nonpos P 0 le_rfl p

def oneDiffeomorph (t : ℝ) : Space ≃ₘ⟮𝓘(ℝ,Space),𝓘(ℝ,Space)⟯ Space where
  toEquiv := {
    toFun := oneForward P t
    invFun := oneInverse P t
    left_inv := oneInverse_forward P t
    right_inv := oneForward_inverse P t }
  contMDiff_toFun := ((oneForward_joint_smooth P).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((oneInverse_joint_smooth P).comp (contDiff_const.prodMk contDiff_id)).contMDiff

private theorem joint_comp_smooth (f g : ℝ → Space → Space)
    (hf : ContDiff ℝ ∞ (fun q : ℝ×Space => f q.1 q.2))
    (hg : ContDiff ℝ ∞ (fun q : ℝ×Space => g q.1 q.2)) :
    ContDiff ℝ ∞ (fun q : ℝ×Space => f q.1 (g q.1 q.2)) := by
  change ContDiff ℝ ∞ ((fun q : ℝ×Space => f q.1 q.2) ∘ (fun q : ℝ×Space => (q.1,g q.1 q.2)))
  exact hf.comp (contDiff_fst.prodMk hg)

private def nativeMotionOfJointMaps (f g : ℝ → Space → Space)
    (hf : ContDiff ℝ ∞ (fun q : ℝ×Space => f q.1 q.2))
    (hg : ContDiff ℝ ∞ (fun q : ℝ×Space => g q.1 q.2))
    (hgf : ∀t p,g t (f t p)=p) (hfg : ∀t p,f t (g t p)=p)
    (hzero : ∀p,f 0 p=p) : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space := by
  have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,ℝ) ∞ (fun q : unitInterval×Space => (q.1:ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hp : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,ℝ×Space) ∞
      (fun q : unitInterval×Space => ((q.1:ℝ),q.2)) := ht.prodMk_space contMDiff_snd
  have hft : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞
      (fun q : unitInterval×Space => f (q.1:ℝ) q.2) := hf.contMDiff.comp hp
  have hgt : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞
      (fun q : unitInterval×Space => g (q.1:ℝ) q.2) := hg.contMDiff.comp hp
  exact
    { toDiffeomorph :=
        { toEquiv :=
            { toFun := fun q => (q.1,f (q.1:ℝ) q.2)
              invFun := fun q => (q.1,g (q.1:ℝ) q.2)
              left_inv := fun q => Prod.ext rfl (hgf _ _)
              right_inv := fun q => Prod.ext rfl (hfg _ _) }
          contMDiff_toFun := contMDiff_fst.prodMk hft
          contMDiff_invFun := contMDiff_fst.prodMk hgt }
      fst_apply := fun _ => rfl
      snd_apply_zero' := hzero }

def oneMotion : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space :=
  nativeMotionOfJointMaps (oneForward P) (oneInverse P) (oneForward_joint_smooth P)
    (oneInverse_joint_smooth P) (oneInverse_forward P) (oneForward_inverse P) (oneForward_zero P)

@[simp] theorem oneMotion_apply (q : unitInterval×Space) : oneMotion P q=oneForward P (q.1:ℝ) q.2 := rfl

theorem oneForward_mem_reserve_iff (hρ : 0<ρ) (t : ℝ) (p : Space) :
    oneForward P t p∈reservedTube m hm a ρ ↔ p∈reservedTube m hm a ρ :=
  (physicalShear_mem_reservedTube_iff P hρ _ _).trans (forward_mem_reservedTube_iff _ _ _ _ _ _ _)

theorem oneForward_off_reserve (hρ : 0<ρ) (t : ℝ) (p : Space) (hp : p∉reservedTube m hm a ρ) : oneForward P t p=p := by
  rw [oneForward,forward_off_support m hm a side ρ hρ _ p
    (fun h => hp (physicalSupport_subset_reservedTube m hm a side ρ h))]
  exact (physicalShear_off_reserve P hρ _ p hp).1

theorem oneForward_whole_boundary_fixed (hρ : 0<ρ) (hsmall : ρ≤safeRadius m hm) (t : ℝ) (z : Circle) :
    oneForward P t (spatialCurve m hm z)=spatialCurve m hm z := by
  rw [oneForward,forward_whole_boundary_fixed m hm a side ρ hρ hsmall,
    physicalShear_whole_boundary_fixed P hρ hsmall]

end SinglePort
section SinglePortGeometry
variable {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
variable (P : PortData m hm a side ρ)

theorem oneForward_farImage_fixed (hρ : 0<ρ) (hsmall : ρ≤safeRadius m hm) (t : ℝ) (p : Space)
    (hp : p∈farImage m hm a) : oneForward P t p=p := by
  apply oneForward_off_reserve P hρ t p
  intro h
  exact Set.disjoint_left.mp (reservedTube_disjoint_farImage m hm a ρ hρ hsmall) h hp

theorem oneForward_other_reservedTube_fixed (hρ : 0<ρ) (hsmall : ρ≤safeRadius m hm)
    (b : Fin 4) (hab : a≠b) (t : ℝ) (p : Space) (hp : p∈reservedTube m hm b ρ) : oneForward P t p=p := by
  apply oneForward_off_reserve P hρ t p
  intro h
  exact Set.disjoint_left.mp (reservedTube_pairwise_disjoint m hm ρ hρ hsmall hab) h hp

theorem oneForward_otherCurve_fixed (hρ : 0<ρ) (hsmall : ρ≤safeRadius m hm)
    (t : ℝ) (c : LensIndex m) (z : Circle) : oneForward P t (otherCurve m hm c z)=otherCurve m hm c z := by
  apply oneForward_off_reserve P hρ t
  intro h
  exact Set.disjoint_left.mp (reservedTube_disjoint_otherCurves0 m hm a ρ hρ hsmall) h (mem_iUnion.mpr ⟨c,z,rfl⟩)

theorem oneForward_highLensDisk_fixed (hρ : 0<ρ) (hsmall : ρ≤safeRadius m hm)
    (t : ℝ) (c : LensIndex m) (H : ℝ) (hH : 1/8<H) (q : Disk) :
    oneForward P t (lensSpaceDisk m hm c H q)=lensSpaceDisk m hm c H q := by
  apply oneForward_off_reserve P hρ t
  intro h
  exact Set.disjoint_left.mp (highLensDisk_disjoint_reservedTube m hm a ρ hρ hsmall c H hH) ⟨q,rfl⟩ h

/-- Every point in the whole closed graph half-strip lies in the actual support box. -/
theorem graphPoint_mem_box (q : ↥(halfStrip P)) (hρ : 0<ρ) :
    SupportedGraphShear.graphPoint P.h q∈SupportedGraphShear.box P.shearData.yL P.shearData.yR P.shearData.R (ρ/2) := by
  have hp : (q:Plane)∈Icc (capLower m hm a) (capUpper m hm a) ×ˢ Icc (-P.shearData.R/2) (P.shearData.R/2) :=
    ⟨q.property.1,⟨by linarith [P.shearData.R_pos,q.property.2.1],q.property.2.2⟩⟩
  have he := P.shearData.height_plateau hp
  have hs := P.shearData.height_small (q:Plane)
  rw [he] at hs
  change (q:Plane).1∈Icc P.shearData.yL P.shearData.yR ∧ |(q:Plane).2|≤P.shearData.R ∧ |P.h q|≤ρ/2
  exact ⟨⟨P.shearData.yL_between.2.le.trans q.property.1.1,q.property.1.2.trans P.shearData.yR_between.1.le⟩,
    ⟨by rw [abs_of_nonneg q.property.2.1]; linarith [q.property.2.2,P.shearData.R_pos],by linarith [hρ]⟩⟩

/-- The genuine final-time chart identity for the literal filling disk point. -/
theorem rotated_halfStripDisk (q : ↥(halfStrip P)) :
    forward m hm a side ρ 1 (diskFilling m hm (halfStripDisk P q))=
      frame m hm a side (SupportedGraphShear.graphPoint P.h q) := by
  change rotatedPhysicalCollar m hm a side ρ 1 (P.e.symm q)=_
  rw [rotatedPhysicalCollar_eq_frame,(P.projection_inverse q (halfStrip_subset_target P q.property)).2.2.1]
  rfl

/-- Required seed concerns the ambient disk image, not its source subtype. -/
theorem halfStripDisk_image_mem_reserve (hρ : 0<ρ) (q : ↥(halfStrip P)) :
    diskFilling m hm (halfStripDisk P q)∈reservedTube m hm a ρ := by
  apply (forward_mem_reservedTube_iff m hm a side ρ 1 _).mp
  rw [rotated_halfStripDisk P q]
  exact shearBox_subset_reservedTube P hρ ⟨_,graphPoint_mem_box P q hρ,rfl⟩

/-- Whole 2D half-strip flattening, including both full cap endpoints. -/
theorem oneForward_flat_halfStrip (q : ↥(halfStrip P)) :
    oneForward P 1 (diskFilling m hm (halfStripDisk P q))=frame m hm a side ![(q:Plane).1,(q:Plane).2,0] := by
  have hc : rotationClock 1=1 := Real.smoothTransition.one_of_one_le (by norm_num)
  dsimp [oneForward]
  rw [hc,show (2:ℝ)*1-1=1 by norm_num,rotated_halfStripDisk,physicalShear,frameInverse_frame,
    P.shearData.flat_half_strip q q.property]

/-- Only after the rotation reaches one is the final graph used in the shear stage. -/
theorem oneForward_shear_stage (t : ℝ) (ht : 1/2≤t) (q : ↥(halfStrip P)) :
    oneForward P t (diskFilling m hm (halfStripDisk P q))=
      frame m hm a side ![(q:Plane).1,(q:Plane).2,(1-Real.smoothTransition (2*t-1))*P.h q] := by
  have hc : rotationClock t=1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hp : (q:Plane)∈Icc (capLower m hm a) (capUpper m hm a) ×ˢ Icc (-P.shearData.R/2) (P.shearData.R/2) :=
    ⟨q.property.1,⟨by linarith [P.shearData.R_pos,q.property.2.1],q.property.2.2⟩⟩
  have he := P.shearData.height_plateau hp
  have hw : P.shearData.ηw (P.h q)=1 := P.shearData.ηw_one _ (by rw [← he]; exact (P.shearData.height_small q).le)
  dsimp [oneForward]
  rw [hc,rotated_halfStripDisk,physicalShear,frameInverse_frame]
  congr 1
  ext i
  fin_cases i
  · simp [SupportedGraphShear.shear,SupportedGraphShear.graphPoint]
  · simp [SupportedGraphShear.shear,SupportedGraphShear.graphPoint]
  · simp [SupportedGraphShear.shear,SupportedGraphShear.fiber,SupportedGraphShear.graphPoint,he,hw]
    ring

/-- All late real times equal the final slice. -/
theorem oneForward_of_one_le (t : ℝ) (ht : 1≤t) (p : Space) : oneForward P t p=oneForward P 1 p := by
  have hc : rotationClock t=1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hc1 : rotationClock 1=1 := Real.smoothTransition.one_of_one_le (by norm_num)
  dsimp [oneForward,physicalShear]
  rw [hc,hc1,SupportedGraphShear.shear_of_one_le _ _ _ (by linarith)]
  norm_num

end SinglePortGeometry

/-- Four actual choices, all constructed from the preceding family theorem. -/
def selectedPortData (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2) (a : Fin 4) :
    PortData m hm a (sides a) (safeRadius m hm) :=
  portData m hm a (sides a) (safeRadius m hm) (safeRadius_pos m hm)

attribute [irreducible] portData selectedPortData

section FourPorts
variable (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2)

/-- A single actual radial width works for the full cap of each of the four ports. -/
def commonWidth : ℝ := Finset.univ.inf' Finset.univ_nonempty
  (fun a : Fin 4 => (selectedPortData m hm sides a).shearData.R/2)

theorem commonWidth_pos : 0<commonWidth m hm sides := by
  apply (Finset.lt_inf'_iff _).mpr
  intro a _
  exact half_pos (selectedPortData m hm sides a).shearData.R_pos

theorem commonWidth_le (a : Fin 4) : commonWidth m hm sides≤(selectedPortData m hm sides a).shearData.R/2 :=
  Finset.inf'_le _ (Finset.mem_univ a)

def commonHalfStrip (a : Fin 4) : Set Plane :=
  Icc (capLower m hm a) (capUpper m hm a) ×ˢ Icc 0 (commonWidth m hm sides)

theorem commonHalfStrip_subset (a : Fin 4) : commonHalfStrip m hm sides a⊆halfStrip (selectedPortData m hm sides a) := by
  intro q hq
  exact ⟨hq.1,⟨hq.2.1,hq.2.2.trans (commonWidth_le m hm sides a)⟩⟩

def commonDiskPoint (a : Fin 4) (q : ↥(commonHalfStrip m hm sides a)) : Disk :=
  halfStripDisk (selectedPortData m hm sides a) ⟨q,commonHalfStrip_subset m hm sides a q.property⟩

theorem commonDiskPoint_image_mem_reserve (a : Fin 4) (q : ↥(commonHalfStrip m hm sides a)) :
    diskFilling m hm (commonDiskPoint m hm sides a q)∈reservedTube m hm a (safeRadius m hm) :=
  halfStripDisk_image_mem_reserve _ (safeRadius_pos m hm) _

def fourForward (t : ℝ) (p : Space) : Space :=
  oneForward (selectedPortData m hm sides 3) t
    (oneForward (selectedPortData m hm sides 2) t
      (oneForward (selectedPortData m hm sides 1) t
        (oneForward (selectedPortData m hm sides 0) t p)))

def fourInverse (t : ℝ) (p : Space) : Space :=
  oneInverse (selectedPortData m hm sides 0) t
    (oneInverse (selectedPortData m hm sides 1) t
      (oneInverse (selectedPortData m hm sides 2) t
        (oneInverse (selectedPortData m hm sides 3) t p)))

@[simp] theorem fourInverse_forward (t : ℝ) (p : Space) : fourInverse m hm sides t (fourForward m hm sides t p)=p := by
  simp only [fourForward,fourInverse,oneInverse_forward]

@[simp] theorem fourForward_inverse (t : ℝ) (p : Space) : fourForward m hm sides t (fourInverse m hm sides t p)=p := by
  simp only [fourForward,fourInverse,oneForward_inverse]

theorem fourForward_joint_smooth : ContDiff ℝ ∞ (fun q : ℝ×Space => fourForward m hm sides q.1 q.2) := by
  have h0 : ContDiff ℝ ∞ (fun q : ℝ×Space => oneForward (selectedPortData m hm sides 0) q.1 (q.2)) := oneForward_joint_smooth (selectedPortData m hm sides 0)
  have h1 : ContDiff ℝ ∞ (fun q : ℝ×Space => oneForward (selectedPortData m hm sides 1) q.1 (oneForward (selectedPortData m hm sides 0) q.1 (q.2))) := joint_comp_smooth (oneForward (selectedPortData m hm sides 1)) (fun t p => oneForward (selectedPortData m hm sides 0) t (p)) (oneForward_joint_smooth (selectedPortData m hm sides 1)) h0
  have h2 : ContDiff ℝ ∞ (fun q : ℝ×Space => oneForward (selectedPortData m hm sides 2) q.1 (oneForward (selectedPortData m hm sides 1) q.1 (oneForward (selectedPortData m hm sides 0) q.1 (q.2)))) := joint_comp_smooth (oneForward (selectedPortData m hm sides 2)) (fun t p => oneForward (selectedPortData m hm sides 1) t (oneForward (selectedPortData m hm sides 0) t (p))) (oneForward_joint_smooth (selectedPortData m hm sides 2)) h1
  have h3 : ContDiff ℝ ∞ (fun q : ℝ×Space => oneForward (selectedPortData m hm sides 3) q.1 (oneForward (selectedPortData m hm sides 2) q.1 (oneForward (selectedPortData m hm sides 1) q.1 (oneForward (selectedPortData m hm sides 0) q.1 (q.2))))) := joint_comp_smooth (oneForward (selectedPortData m hm sides 3)) (fun t p => oneForward (selectedPortData m hm sides 2) t (oneForward (selectedPortData m hm sides 1) t (oneForward (selectedPortData m hm sides 0) t (p)))) (oneForward_joint_smooth (selectedPortData m hm sides 3)) h2
  exact h3

theorem fourInverse_joint_smooth : ContDiff ℝ ∞ (fun q : ℝ×Space => fourInverse m hm sides q.1 q.2) := by
  have h0 : ContDiff ℝ ∞ (fun q : ℝ×Space => oneInverse (selectedPortData m hm sides 3) q.1 (q.2)) := oneInverse_joint_smooth (selectedPortData m hm sides 3)
  have h1 : ContDiff ℝ ∞ (fun q : ℝ×Space => oneInverse (selectedPortData m hm sides 2) q.1 (oneInverse (selectedPortData m hm sides 3) q.1 (q.2))) := joint_comp_smooth (oneInverse (selectedPortData m hm sides 2)) (fun t p => oneInverse (selectedPortData m hm sides 3) t (p)) (oneInverse_joint_smooth (selectedPortData m hm sides 2)) h0
  have h2 : ContDiff ℝ ∞ (fun q : ℝ×Space => oneInverse (selectedPortData m hm sides 1) q.1 (oneInverse (selectedPortData m hm sides 2) q.1 (oneInverse (selectedPortData m hm sides 3) q.1 (q.2)))) := joint_comp_smooth (oneInverse (selectedPortData m hm sides 1)) (fun t p => oneInverse (selectedPortData m hm sides 2) t (oneInverse (selectedPortData m hm sides 3) t (p))) (oneInverse_joint_smooth (selectedPortData m hm sides 1)) h1
  have h3 : ContDiff ℝ ∞ (fun q : ℝ×Space => oneInverse (selectedPortData m hm sides 0) q.1 (oneInverse (selectedPortData m hm sides 1) q.1 (oneInverse (selectedPortData m hm sides 2) q.1 (oneInverse (selectedPortData m hm sides 3) q.1 (q.2))))) := joint_comp_smooth (oneInverse (selectedPortData m hm sides 0)) (fun t p => oneInverse (selectedPortData m hm sides 1) t (oneInverse (selectedPortData m hm sides 2) t (oneInverse (selectedPortData m hm sides 3) t (p)))) (oneInverse_joint_smooth (selectedPortData m hm sides 0)) h2
  exact h3

@[simp] theorem fourForward_zero (p : Space) : fourForward m hm sides 0 p=p := by
  simp only [fourForward,oneForward_zero]

def fourDiffeomorph (t : ℝ) : Space ≃ₘ⟮𝓘(ℝ,Space),𝓘(ℝ,Space)⟯ Space where
  toEquiv := {
    toFun := fourForward m hm sides t
    invFun := fourInverse m hm sides t
    left_inv := fourInverse_forward m hm sides t
    right_inv := fourForward_inverse m hm sides t }
  contMDiff_toFun := ((fourForward_joint_smooth m hm sides).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((fourInverse_joint_smooth m hm sides).comp (contDiff_const.prodMk contDiff_id)).contMDiff

def fourMotion : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space :=
  nativeMotionOfJointMaps (fourForward m hm sides) (fourInverse m hm sides) (fourForward_joint_smooth m hm sides)
    (fourInverse_joint_smooth m hm sides) (fourInverse_forward m hm sides) (fourForward_inverse m hm sides)
    (fourForward_zero m hm sides)

@[simp] theorem fourMotion_apply (q : unitInterval×Space) : fourMotion m hm sides q=fourForward m hm sides (q.1:ℝ) q.2 := rfl

/-- Disjoint support separation proves this for every actual spatial point in a reserve. -/
theorem fourForward_on_reservedTube (a : Fin 4) (t : ℝ) (p : Space) (hp : p∈reservedTube m hm a (safeRadius m hm)) :
    fourForward m hm sides t p=oneForward (selectedPortData m hm sides a) t p := by
  have hf : ∀ b : Fin 4, b≠a → ∀ x∈reservedTube m hm a (safeRadius m hm),
      oneForward (selectedPortData m hm sides b) t x=x := by
    intro b hba x hx
    exact oneForward_other_reservedTube_fixed _ (safeRadius_pos m hm) le_rfl a hba t x hx
  have hin := (oneForward_mem_reserve_iff (selectedPortData m hm sides a) (safeRadius_pos m hm) t p).mpr hp
  fin_cases a <;> norm_num only [Fin.isValue,Fin.reduceFinMk] at *
  · change oneForward (selectedPortData m hm sides 0) t p∈reservedTube m hm 0 (safeRadius m hm) at hin
    change _=oneForward (selectedPortData m hm sides 0) t p
    simp only [fourForward]
    rw [hf 1 (by decide) _ hin,hf 2 (by decide) _ hin,hf 3 (by decide) _ hin]
  · change oneForward (selectedPortData m hm sides 1) t p∈reservedTube m hm 1 (safeRadius m hm) at hin
    change _=oneForward (selectedPortData m hm sides 1) t p
    simp only [fourForward]
    rw [hf 0 (by decide) p hp,hf 2 (by decide) _ hin,hf 3 (by decide) _ hin]
  · change oneForward (selectedPortData m hm sides 2) t p∈reservedTube m hm 2 (safeRadius m hm) at hin
    change _=oneForward (selectedPortData m hm sides 2) t p
    simp only [fourForward]
    rw [hf 0 (by decide) p hp,hf 1 (by decide) p hp,hf 3 (by decide) _ hin]
  · change oneForward (selectedPortData m hm sides 3) t p∈reservedTube m hm 3 (safeRadius m hm) at hin
    change _=oneForward (selectedPortData m hm sides 3) t p
    simp only [fourForward]
    rw [hf 0 (by decide) p hp,hf 1 (by decide) p hp,hf 2 (by decide) p hp]

theorem fourForward_flat_commonHalfStrip (a : Fin 4) (q : ↥(commonHalfStrip m hm sides a)) :
    fourForward m hm sides 1 (diskFilling m hm (commonDiskPoint m hm sides a q))=
      frame m hm a (sides a) ![(q:Plane).1,(q:Plane).2,0] := by
  rw [fourForward_on_reservedTube m hm sides a 1 _ (commonDiskPoint_image_mem_reserve m hm sides a q)]
  exact oneForward_flat_halfStrip _ _

theorem fourForward_whole_boundary_fixed (t : ℝ) (z : Circle) :
    fourForward m hm sides t (spatialCurve m hm z)=spatialCurve m hm z := by
  simp only [fourForward,oneForward_whole_boundary_fixed _ (safeRadius_pos m hm) le_rfl]

/-- A combined far-source result requires exclusion from every actual source collar. -/
theorem fourForward_farSource_fixed (t : ℝ) (p : Disk) (hp : ∀ a, p∉sourceCollarOpen m hm a) :
    fourForward m hm sides t (diskFilling m hm p)=diskFilling m hm p := by
  have hf : ∀ a, oneForward (selectedPortData m hm sides a) t (diskFilling m hm p)=diskFilling m hm p :=
    fun a => oneForward_farImage_fixed _ (safeRadius_pos m hm) le_rfl t _ ⟨p,hp a,rfl⟩
  simp only [fourForward,hf]

theorem fourForward_otherCurve_fixed (t : ℝ) (c : LensIndex m) (z : Circle) :
    fourForward m hm sides t (otherCurve m hm c z)=otherCurve m hm c z := by
  simp only [fourForward,oneForward_otherCurve_fixed _ (safeRadius_pos m hm) le_rfl]

theorem fourForward_highLensDisk_fixed (t : ℝ) (c : LensIndex m) (H : ℝ) (hH : 1/8<H) (q : Disk) :
    fourForward m hm sides t (lensSpaceDisk m hm c H q)=lensSpaceDisk m hm c H q := by
  simp only [fourForward,oneForward_highLensDisk_fixed _ (safeRadius_pos m hm) le_rfl _ _ _ hH]

/-- Literal compact uniform support container for the four motions. -/
def allReserves : Set Space := ⋃ a : Fin 4, reservedTube m hm a (safeRadius m hm)

theorem allReserves_isCompact : IsCompact (allReserves m hm) :=
  isCompact_iUnion (fun a => reservedTube_isCompact m hm a _ (safeRadius_pos m hm))

theorem fourForward_off_allReserves (t : ℝ) (p : Space) (hp : p∉allReserves m hm) : fourForward m hm sides t p=p := by
  have hf : ∀ a, oneForward (selectedPortData m hm sides a) t p=p :=
    fun a => oneForward_off_reserve _ (safeRadius_pos m hm) t p (fun h => hp (mem_iUnion.mpr ⟨a,h⟩))
  simp only [fourForward,hf]

theorem fourInverse_off_allReserves (t : ℝ) (p : Space) (hp : p∉allReserves m hm) : fourInverse m hm sides t p=p := by
  have hf := fourForward_off_allReserves m hm sides t p hp
  simpa only [hf] using fourInverse_forward m hm sides t p

/-- Actual disk after the native ambient composition, on the unchanged Disk carrier. -/
def modifiedDisk (t : ℝ) : Disk→Space := fourForward m hm sides t ∘ diskFilling m hm

theorem modifiedDisk_isSmoothEmbedding (t : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (modifiedDisk m hm sides t) :=
  TauCeti.isSmoothEmbedding_diffeomorph_comp (diskFilling_isSmoothEmbedding m hm) (fourDiffeomorph m hm sides t)

theorem modifiedDisk_boundary (t : ℝ) (z : Circle) :
    modifiedDisk m hm sides t (boundaryCircle z)=spatialCurve m hm z := by
  rw [modifiedDisk,Function.comp_apply,diskFilling_boundary,fourForward_whole_boundary_fixed]

theorem modifiedDisk_flat_commonHalfStrip (a : Fin 4) (q : ↥(commonHalfStrip m hm sides a)) :
    modifiedDisk m hm sides 1 (commonDiskPoint m hm sides a q)=frame m hm a (sides a) ![(q:Plane).1,(q:Plane).2,0] :=
  fourForward_flat_commonHalfStrip m hm sides a q

end FourPorts

section SourceEmbedding
variable {m : ℕ} {hm : 0<m} {a : Fin 4} {side : Fin 2} {ρ : ℝ}
variable (P : PortData m hm a side ρ)

/-- The true graph chart parametrizes a genuine two-dimensional embedded disk patch. -/
theorem sourcePoint_injOn_target : InjOn (sourcePoint P) (targetRectangle P) := by
  intro q hq r hr he
  have hqU := inverse_mem_graphSource P q hq
  have hrU := inverse_mem_graphSource P r hr
  have hqC : P.e.symm q∈portCollarDomain m hm a :=
    ⟨hqU.1,⟨by linarith [hqU.2.1,collarDepth_lt_margin m hm],by linarith [hqU.2.2,collarDepth_lt_margin m hm]⟩⟩
  have hrC : P.e.symm r∈portCollarDomain m hm a :=
    ⟨hrU.1,⟨by linarith [hrU.2.1,collarDepth_lt_margin m hm],by linarith [hrU.2.2,collarDepth_lt_margin m hm]⟩⟩
  have hin := sourceCollar_injOn m hm a hqC hrC he
  exact P.e.symm.injOn (P.target_subset hq) (P.target_subset hr) hin

theorem halfStripDisk_injective : Injective (halfStripDisk P) := by
  intro q r he
  apply Subtype.ext
  exact sourcePoint_injOn_target P (halfStrip_subset_target P q.property) (halfStrip_subset_target P r.property) (congrArg Subtype.val he)

end SourceEmbedding

section FourPortSupport
variable (m : ℕ) (hm : 0<m) (sides : Fin 4→Fin 2)

theorem fourForward_mem_allReserves_iff (t : ℝ) (p : Space) :
    fourForward m hm sides t p∈allReserves m hm ↔ p∈allReserves m hm := by
  constructor
  · intro hf
    by_contra hn
    rw [fourForward_off_allReserves m hm sides t p hn] at hf
    exact hn hf
  · rintro hp
    obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    rw [fourForward_on_reservedTube m hm sides a t p ha]
    exact mem_iUnion.mpr ⟨a,(oneForward_mem_reserve_iff _ (safeRadius_pos m hm) t p).mpr ha⟩

theorem fourInverse_mem_allReserves_iff (t : ℝ) (p : Space) :
    fourInverse m hm sides t p∈allReserves m hm ↔ p∈allReserves m hm := by
  simpa only [fourForward_inverse] using (fourForward_mem_allReserves_iff m hm sides t (fourInverse m hm sides t p)).symm

theorem fourForward_support (t : ℝ) :
    tsupport (fun p => fourForward m hm sides t p-p)⊆allReserves m hm := by
  apply closure_minimal _ (allReserves_isCompact m hm).isClosed
  intro p hp
  by_contra hn
  exact hp (sub_eq_zero.mpr (fourForward_off_allReserves m hm sides t p hn))

theorem fourInverse_support (t : ℝ) :
    tsupport (fun p => fourInverse m hm sides t p-p)⊆allReserves m hm := by
  apply closure_minimal _ (allReserves_isCompact m hm).isClosed
  intro p hp
  by_contra hn
  exact hp (sub_eq_zero.mpr (fourInverse_off_allReserves m hm sides t p hn))

theorem fourInverse_whole_boundary_fixed (t : ℝ) (z : Circle) :
    fourInverse m hm sides t (spatialCurve m hm z)=spatialCurve m hm z := by
  simpa only [fourForward_whole_boundary_fixed] using fourInverse_forward m hm sides t (spatialCurve m hm z)

theorem fourInverse_highLensDisk_fixed (t : ℝ) (c : LensIndex m) (H : ℝ) (hH : 1/8<H) (q : Disk) :
    fourInverse m hm sides t (lensSpaceDisk m hm c H q)=lensSpaceDisk m hm c H q := by
  simpa only [fourForward_highLensDisk_fixed m hm sides t c H hH q] using
    fourInverse_forward m hm sides t (lensSpaceDisk m hm c H q)

theorem modifiedDisk_zero : modifiedDisk m hm sides 0=diskFilling m hm := by
  funext p
  exact fourForward_zero m hm sides _

/-- The common strip uses precisely the same true source/Disk chart, at every port. -/
theorem commonDiskPoint_interior_iff (a : Fin 4) (q : ↥(commonHalfStrip m hm sides a)) :
    (commonDiskPoint m hm sides a q:E2)∈interiorD2 ↔ 0<(q:Plane).2 :=
  sourcePoint_interiorD2_iff _ q (halfStrip_subset_target _ (commonHalfStrip_subset m hm sides a q.property))

theorem commonDiskPoint_injective (a : Fin 4) : Injective (commonDiskPoint m hm sides a) := by
  intro q r he
  apply Subtype.ext
  exact congrArg (fun x : ↥(halfStrip (selectedPortData m hm sides a)) => (x:Plane)) (halfStripDisk_injective _ he)

end FourPortSupport
end KnotHolonomy.Family.DoubleTwistSeifertPortFlattening
