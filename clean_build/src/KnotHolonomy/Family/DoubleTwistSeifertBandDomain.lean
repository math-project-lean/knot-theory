import KnotHolonomy.Family.DoubleTwistSeifertBandLocalGeometry

/-! Literal compact preband sources and actual full closed-lens containment.
The rectangle has artificial end corners; no completed smooth surface,
global port gluing, boundary isotopy or genus is asserted here. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace KnotHolonomy.Family.DoubleTwistSeifertBandDomain
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistSeifertPermutation
open DoubleTwistSeifertSourcePieces DoubleTwistSeifertSeams DoubleTwistSeifertCircles
open DoubleTwistSeifertLensRadialCoordinates DoubleTwistSeifertLensFilling
open DoubleTwistSeifertLensPortCharts DoubleTwistSeifertBandLocalGeometry
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.DiagramEquivalence

def boxBandSource (m : ℕ) : Set E2 :=
  {x | x 0∈Icc (-1) (width m-1) ∧ |x 1|≤1}

def boxBandOpen (m : ℕ) : Set E2 :=
  {x | x 0∈Ioo (-1) (width m-1) ∧ |x 1|<1}

def bandCoordinates : E2≃ₜ(ℝ×ℝ) where
  toFun x := (x 0,x 1)
  invFun q := planeCoordinatesDiffeomorph.symm ![q.1,q.2]
  left_inv x := by
    have h : (![x 0,x 1] : Plane)=planeCoordinatesDiffeomorph x := by
      ext k; fin_cases k <;> rfl
    change planeCoordinatesDiffeomorph.symm ![x 0,x 1]=x
    rw [h,planeCoordinatesDiffeomorph.symm_apply_apply]
  right_inv q := by
    have h := planeCoordinatesDiffeomorph.apply_symm_apply (![q.1,q.2] : Plane)
    apply Prod.ext
    · exact congrArg (fun x:Plane=>x 0) h
    · exact congrArg (fun x:Plane=>x 1) h
  continuous_toFun := ((continuous_apply 0).comp planeCoordinateMap.continuous).prodMk
    ((continuous_apply 1).comp planeCoordinateMap.continuous)
  continuous_invFun := planeCoordinatesDiffeomorph.symm.continuous.comp (continuous_pi (by
    intro k; fin_cases k
    · exact continuous_fst
    · exact continuous_snd))

theorem boxBandSource_eq_preimage (m : ℕ) :
    boxBandSource m=bandCoordinates ⁻¹' (Icc (-1) (width m-1) ×ˢ Icc (-1:ℝ) 1) := by
  ext x
  change (x 0∈Icc (-1) (width m-1) ∧ |x 1|≤1)↔(x 0∈Icc (-1) (width m-1) ∧ x 1∈Icc (-1:ℝ) 1)
  simp only [Set.mem_Icc]; rw [←abs_le]

theorem boxBandSource_isCompact (m : ℕ) : IsCompact (boxBandSource m) := by
  rw [boxBandSource_eq_preimage,←bandCoordinates.image_symm]
  exact (isCompact_Icc.prod isCompact_Icc).image bandCoordinates.symm.continuous

theorem boxBandSource_interior (m : ℕ) : interior (boxBandSource m)=boxBandOpen m := by
  rw [boxBandSource_eq_preimage,←bandCoordinates.preimage_interior]
  simp only [interior_prod_eq,interior_Icc]
  ext x
  change (x 0∈Ioo (-1) (width m-1) ∧ x 1∈Ioo (-1:ℝ) 1)↔(x 0∈Ioo (-1) (width m-1) ∧ |x 1|<1)
  simp only [Set.mem_Ioo]; rw [←abs_lt]

theorem boxBandOpen_isOpen (m : ℕ) : IsOpen (boxBandOpen m) := by
  rw [←boxBandSource_interior]; exact isOpen_interior

abbrev BoxBandSource (m : ℕ) := {x : E2 // x∈boxBandSource m}

def restrictedBand (m : ℕ) (hm : 0<m) (p : Fin 2) (H : ℝ) :
    BoxBandSource m→Space := fun x=>constantRibbon m hm p H x.val

theorem restrictedBand_isEmbedding (m : ℕ) (hm : 0<m) (p : Fin 2) (H : ℝ) :
    IsEmbedding (restrictedBand m hm p H) :=
  (constantRibbon_isSmoothEmbedding m hm p H).isEmbedding.comp Topology.IsEmbedding.subtypeVal

theorem capGap_ge_abs (r : ℝ) (hr : 0<r) (y : ℝ) : |y|≤capGap r (r/2) y := by
  have hg:=capGap_pos r (r/2) (by linarith) y
  have hs:=capGap_sq r (r/2) (by linarith) y
  have hn:=mul_nonneg (sq_nonneg (r/2)) (capBump_nonneg r y)
  dsimp [capRadicand] at hs
  nlinarith [sq_abs y,abs_nonneg y]

theorem capGap_gt_abs (r : ℝ) (hr : 0<r) (y : ℝ) (hy : |y|<r) :
    |y|<capGap r (r/2) y := by
  have ha : |y/r|<1 := by rw [abs_div,abs_of_pos hr,div_lt_one hr]; exact hy
  have ht : 0<1-(y/r)^2 := by nlinarith [sq_abs (y/r),abs_nonneg (y/r)]
  have hb : 0<capBump r y := Real.smoothTransition.pos_of_pos ht
  have hp:=mul_pos (sq_pos_of_pos (show 0<r/2 by linarith)) hb
  have hs:=capGap_sq r (r/2) (by linarith) y
  have hg:=capGap_pos r (r/2) (by linarith) y
  dsimp [capRadicand] at hs
  nlinarith [sq_abs y,abs_nonneg y]

theorem lensPhaseSign_abs (m : ℕ) (j : Fin (2*m-1)) : |lensPhaseSign m j|=1 := by
  nlinarith [lensPhaseSign_sq m j,sq_abs (lensPhaseSign m j),abs_nonneg (lensPhaseSign m j)]

def portBandClock (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y : ℝ) : ℝ :=
  actualInverse m (portIncoming m hm c i).1.2
    (lensPhaseSign m c.2 * capGap (portRadius m hm c i) (portRadius m hm c i/2) y)

theorem portIncoming_physical (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    (portIncoming m hm c i).1.1=c.1 := by
  unfold portIncoming; rw [sourceSuccessor_smallCycleDart]

theorem portCap_clock (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y : ℝ) :
    portCap m hm c i y 0=physicalTranslation m c.1 0+portBandClock m hm c i y := by
  unfold portCap actualCap portBandClock
  simp only [Matrix.cons_val_zero,actualCapArgument]
  rw [portIncoming_physical]
  have hi : (portIncoming m hm c i).2=i := by
    unfold portIncoming; rw [sourceSuccessor_smallCycleDart]
  rw [hi]
  have hsign : strandSign (capForIncoming m (portIncoming m hm c i).1 i)=lensPhaseSign m c.2 := by
    simpa only [portIncoming] using lensCapSheet_sign m hm c.1 c.2 i
  rw [hsign]
  rfl

theorem portBandClock_quarter (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y : ℝ) :
    portBandClock m hm c i y∈Ioo (1/4) (2*(m:ℝ)-1/4) := by
  have h:=cosineChart_source_range m (portIncoming m hm c i).1.2
    (actualInverse_mem_source m (portIncoming m hm c i).1.2
      (lensPhaseSign m c.2*capGap (portRadius m hm c i) (portRadius m hm c i/2) y))
  have hk0:=Nat.cast_nonneg (α:=ℝ) (portIncoming m hm c i).1.2.val
  have hk : ((portIncoming m hm c i).1.2.val:ℝ)+1≤2*(m:ℝ) := by
    exact_mod_cast (show (portIncoming m hm c i).1.2.val+1≤2*m from
      (portIncoming m hm c i).1.2.isLt)
  change portBandClock m hm c i y∈_ at h
  dsimp [rootParameter] at h
  constructor <;> linarith [h.1,h.2]

theorem port_boundary_coordinate_formula (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (y : ℝ) (hy : y∈safePortYInterval m hm c i) :
    portCoordinateChange m hm c i (y,0)=WithLp.toLp 2
      ![portBandClock m hm c i y,
        y/(lensPhaseSign m c.2*capGap (portRadius m hm c i) (portRadius m hm c i/2) y)] := by
  have hv : (0:ℝ)∈Ioo (-safePortVWidth m hm c i) (safePortVWidth m hm c i) := by
    constructor <;> linarith [safePortVWidth_pos m hm c i]
  have hq : (y,0)∈safePortRectangle m hm c i := ⟨hy,hv⟩
  have hw:=safePortY_subset m hm c i hy
  have hsmall : |y|<2*portRadius m hm c i := by
    have hR:=portRadius_pos m hm c i
    have hE:=portExtension_le m hm c i
    change y∈Ioo _ _ at hw
    dsimp [portHalfWidth] at hw
    exact abs_lt.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hc:=actualCap_cosine m (portIncoming m hm c i).1
    (capForIncoming m (portIncoming m hm c i).1 (portIncoming m hm c i).2) y hsmall
  have hbranch : (portIncoming m hm c i).2=i := by
    unfold portIncoming; rw [sourceSuccessor_smallCycleDart]
  rw [portCoordinateChange_formula m hm c i (y,0) hq,portAmbientImage_boundary,
    portCap_clock,portCap_y,add_sub_cancel_left,add_sub_cancel_left]
  have hcos : Real.cos (fullPhase m (portBandClock m hm c i y))=
      lensPhaseSign m c.2*capGap (portRadius m hm c i) (portRadius m hm c i/2) y := by
    change cosineCoordinate m _=_ 
    rw [portIncoming_physical] at hc
    change cosineCoordinate m (portCap m hm c i y 0-physicalTranslation m c.1 0)=_ at hc
    rw [portCap_clock,add_sub_cancel_left,actualCapArgument,hbranch] at hc
    have hsign : strandSign (capForIncoming m (portIncoming m hm c i).1 i)=lensPhaseSign m c.2 := by
      simpa only [portIncoming] using lensCapSheet_sign m hm c.1 c.2 i
    rw [hsign] at hc
    exact hc
  rw [hcos]

theorem port_boundary_u_abs (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (y : ℝ) (hy : y∈safePortYInterval m hm c i) :
    |(portCoordinateChange m hm c i (y,0)) 1|=
      |y|/capGap (portRadius m hm c i) (portRadius m hm c i/2) y := by
  rw [port_boundary_coordinate_formula m hm c i y hy]
  change |y/(_*_)|=_
  rw [abs_div,abs_mul,lensPhaseSign_abs,abs_of_pos (capGap_pos _ _ (by
    linarith [portRadius_pos m hm c i]) y),one_mul]

theorem full_cap_mem_boxBandSource (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (y : ℝ) (hy : |y|≤portHalfWidth m hm c i) :
    portCoordinateChange m hm c i (y,0)∈boxBandSource m := by
  have hq:=safePortRectangle_full_closed_cap m hm c i y 0 hy (by
    rw [abs_zero]; exact safePortVWidth_pos m hm c i)
  have hs:=portBandClock_quarter m hm c i y
  refine ⟨?_,?_⟩
  · rw [port_boundary_coordinate_formula m hm c i y hq.1]
    change portBandClock m hm c i y∈Icc (-1) (width m-1)
    dsimp [width]; constructor <;> linarith [hs.1,hs.2]
  · rw [port_boundary_u_abs m hm c i y hq.1,div_le_one
      (capGap_pos _ _ (by linarith [portRadius_pos m hm c i]) y)]
    exact capGap_ge_abs _ (portRadius_pos m hm c i) y

/-- Absolute actual cosine can only increase toward the literal integer lens center. -/
theorem cosine_abs_inward_segment (m : ℕ) (j : Fin (2*m-1)) (s α : ℝ)
    (hs : s∈Ioo ((j.val:ℝ)+1/2) ((j.val:ℝ)+3/2)) (hα : α∈Icc (0:ℝ) 1) :
    |cosineCoordinate m s|≤|cosineCoordinate m ((j.val:ℝ)+1+α*(s-((j.val:ℝ)+1)))| := by
  let γ : ℝ := (j.val:ℝ)+1
  let f : ℝ→ℝ := fun t=>lensPhaseSign m j*cosineCoordinate m (γ+t*(s-γ))
  have hseg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      γ+t*(s-γ)∈Ioo ((j.val:ℝ)+1/2) ((j.val:ℝ)+3/2) :=
    (convex_Ioo _ _).add_smul_sub_mem (by constructor <;> dsimp [γ] <;> linarith) hs ht
  have hdf : ContDiff ℝ ∞ f := contDiff_const.mul
    ((cosineCoordinate_smooth m).comp (contDiff_const.add (contDiff_id.mul contDiff_const)))
  have hd (t : ℝ) : HasDerivAt f
      (lensPhaseSign m j*deriv (cosineCoordinate m) (γ+t*(s-γ))*(s-γ)) t := by
    convert ((((cosineCoordinate_smooth m).differentiable (by simp) _).hasDerivAt).comp t
      ((hasDerivAt_const t γ).add ((hasDerivAt_id t).mul_const (s-γ)))).const_mul
        (lensPhaseSign m j) using 1
    · rfl
    · dsimp; ring
  have hanti : AntitoneOn f (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hdf.continuous.continuousOn
      (hdf.differentiable (by simp)).differentiableOn
    intro t ht
    have ht' : t∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using ht
    have hrad:=lensSigned_radial_slope_nonpos m j (γ+t*(s-γ)) (hseg t ⟨ht'.1.le,ht'.2.le⟩)
    rw [(hd t).deriv]
    dsimp [γ] at hrad ⊢
    nlinarith [ht'.1]
  have habs (u : ℝ) (hu : u∈Ioo ((j.val:ℝ)+1/2) ((j.val:ℝ)+3/2)) :
      |cosineCoordinate m u|=lensPhaseSign m j*cosineCoordinate m u := by
    have he : |lensPhaseSign m j*cosineCoordinate m u|=|cosineCoordinate m u| := by
      rw [abs_mul,lensPhaseSign_abs,one_mul]
    rw [abs_of_pos (lensSigned_cosine_pos m j u hu)] at he
    exact he.symm
  rw [habs s hs,habs _ (hseg α hα)]
  have ha:=hanti hα (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num) hα.2
  simpa [f,γ] using ha

/-- Actual finite old/cap exhaustion gives the full true lens boundary strip inequality. -/
theorem lensCircle_strip_bound (m : ℕ) (hm : 0<m) (c : LensIndex m) (z : Circle) :
    |actualSeifertCircle m hm (some c) z 1-physicalTranslation m c.1 1|≤
      |cosineCoordinate m (actualSeifertCircle m hm (some c) z 0-physicalTranslation m c.1 0)| := by
  have hw : actualSeifertCircle m hm (some c) z∈pieceImage m hm (some c) := by
    rw [←actualSeifertCircle_range]; exact ⟨z,rfl⟩
  rcases hw with ho | hc
  · obtain ⟨b,t,ht,he⟩ := (oldPieceImage_lens_iff m hm c.1 c.2 _).mp ho
    rw [←he,oldLensArc_formula m hm c.1 c.2 b t ht]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_cancel_left,abs_mul]
    have hb : |strandSign b|=1 := by fin_cases b <;> norm_num [strandSign]
    rw [hb,one_mul]
    rfl
  · obtain ⟨b,t,ht,he⟩ := (capPieceImage_lens_iff m hm c.1 c.2 _).mp hc
    let e:=sourceSuccessor m (smallCycleDart m hm c.1 c.2 b)
    let y:=capSourceDirection m e.1*t
    have hp : e.1.1=c.1 := by dsimp [e]; rw [sourceSuccessor_smallCycleDart]
    have hy : |y|<2*targetRadius m e.1.2 := capArc_window m e t ht
    have hcos:=actualCap_cosine m e.1 (capForIncoming m e.1 e.2) y hy
    rw [←he]
    change |capArc m e t 1-physicalTranslation m c.1 1|≤
      |cosineCoordinate m (capArc m e t 0-physicalTranslation m c.1 0)|
    rw [←hp]
    have hyval : capArc m e t 1-physicalTranslation m e.1.1 1=y := by
      simp [capArc,orientedActualCap,actualCap,y]
    rw [hyval]
    change |y|≤|cosineCoordinate m (actualCap m e.1 (capForIncoming m e.1 e.2) y 0-
      physicalTranslation m e.1.1 0)|
    rw [hcos,actualCapArgument_abs]
    exact capGap_ge_abs _ (targetRadius_pos m e.1.2) y

/-- Entire closed actual radial Disk, not merely its boundary, lies in the physical strip. -/
theorem lensPlanarDisk_strip_bound (m : ℕ) (hm : 0<m) (c : LensIndex m) (d : StandardDiskManifold.Disk) :
    |lensPlanarDisk m hm c d 1-physicalTranslation m c.1 1|≤
      |cosineCoordinate m (lensPlanarDisk m hm c d 0-physicalTranslation m c.1 0)| := by
  have hd : lensRadialDisk m hm c d∈PositiveRadialDiskFilling.closedRayDisk (lensRadius m hm c.1 c.2) := by
    rw [←lensRadialDisk_range]; exact ⟨d,rfl⟩
  rcases hd with hz | ⟨z,r,hr0,hr,he⟩
  · have hzero : lensRadialDisk m hm c d=0 := mem_singleton_iff.mp hz
    simp only [lensPlanarDisk,hzero,map_zero,add_zero,lensCenter,
      Matrix.cons_val_zero,Matrix.cons_val_one,sub_self,abs_zero]
    exact abs_nonneg _
  · let R:=lensRadius m hm c.1 c.2 z
    have hR : 0<R := lensRadius_positive m hm c.1 c.2 z
    have hbound:=lensCircle_strip_bound m hm c ((lensDirection m hm c.1 c.2).symm z)
    rw [actualLensCircle_radius_formula] at hbound
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,lensCenter] at hbound
    have hbound' : |R*(z:ℂ).im|≤|cosineCoordinate m ((c.2.val:ℝ)+1+R*(z:ℂ).re)| := by
      convert! hbound using 1 <;> congr 2 <;> ring
    have hax:=actualLensCircle_axial_bounds m hm c.1 c.2 ((lensDirection m hm c.1 c.2).symm z)
    rw [actualLensCircle_radius_formula] at hax
    simp only [Matrix.cons_val_zero,lensCenter] at hax
    have hs : (c.2.val:ℝ)+1+R*(z:ℂ).re∈
        Ioo ((c.2.val:ℝ)+1/2) ((c.2.val:ℝ)+3/2) := by
      constructor <;> linarith [hax.1,hax.2]
    have hα : r/R∈Icc (0:ℝ) 1 := ⟨div_nonneg hr0.le hR.le,(div_le_one hR).mpr hr⟩
    have hmono:=cosine_abs_inward_segment m c.2 _ (r/R) hs hα
    have heq : (c.2.val:ℝ)+1+(r/R)*((c.2.val:ℝ)+1+R*(z:ℂ).re-((c.2.val:ℝ)+1))=
        (c.2.val:ℝ)+1+r*(z:ℂ).re := by field_simp; ring
    rw [heq] at hmono
    have hscale : |r*(z:ℂ).im|≤|R*(z:ℂ).im| := by
      rw [abs_mul,abs_mul,abs_of_pos hr0,abs_of_pos hR]
      exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
    have hcoords : planeCoordinateMap (r•circlePoint z)=![r*(z:ℂ).re,r*(z:ℂ).im] := by
      have hpoint:=congrArg (fun x:E2=>planeCoordinateMap (r•x))
        (KnotBoundaryTorus.circleCoordinates_eq_re_im z)
      convert! hpoint using 1
      ext k
      fin_cases k <;> simp [planeCoordinateMap,smul_eq_mul]
    rw [lensPlanarDisk,he,hcoords]
    simp only [Pi.add_apply,lensCenter,Matrix.cons_val_zero,Matrix.cons_val_one]
    convert! hscale.trans (hbound'.trans hmono) using 1 <;> congr 2 <;> ring

def lensBandSourcePoint (m : ℕ) (hm : 0<m) (c : LensIndex m) (d : StandardDiskManifold.Disk) : E2 :=
  boxPlanarInverse m c.1 (lensPlanarDisk m hm c d)

theorem lensBandSourcePoint_mem (m : ℕ) (hm : 0<m) (c : LensIndex m) (d : StandardDiskManifold.Disk) :
    lensBandSourcePoint m hm c d∈boxBandSource m := by
  have hx:=lensPlanarDisk_axial_bounds m hm c d
  have hj : (c.2.val:ℝ)+2≤2*(m:ℝ) := by
    exact_mod_cast (show c.2.val+2≤2*m from by have h:=c.2.isLt; omega)
  have hj0:=Nat.cast_nonneg (α:=ℝ) c.2.val
  have hc:=lensPlanarDisk_cosine_ne_zero m hm c d
  have habs : 0 < |cosineCoordinate m (lensPlanarDisk m hm c d 0-physicalTranslation m c.1 0)| :=
    abs_pos.mpr hc
  constructor
  · change lensPlanarDisk m hm c d 0-physicalTranslation m c.1 0∈Icc (-1) (width m-1)
    dsimp [width]; constructor <;> linarith [hx.1,hx.2]
  · change |(lensPlanarDisk m hm c d 1-physicalTranslation m c.1 1)/
      cosineCoordinate m (lensPlanarDisk m hm c d 0-physicalTranslation m c.1 0)|≤1
    rw [abs_div,div_le_one habs]
    exact lensPlanarDisk_strip_bound m hm c d

theorem lensBandSourcePoint_space (m : ℕ) (hm : 0<m) (c : LensIndex m) (H : ℝ)
    (d : StandardDiskManifold.Disk) :
    constantRibbon m hm c.1 H (lensBandSourcePoint m hm c d)=lensSpaceDisk m hm c H d := by
  have hc:=lensPlanarDisk_cosine_ne_zero m hm c d
  have he := (boxPlanarChart m c.1).right_inv hc
  have hβ:=splitBeta_zero_on_lens m hm c d
  rw [lensSpaceDisk_formula]
  ext k
  fin_cases k
  · exact congrArg (fun w:Plane=>w 0) he
  · exact congrArg (fun w:Plane=>w 1) he
  · change physicalTranslation m c.1 2+(H+
      (lensBandSourcePoint m hm c d) 1*(splitBeta m hm ((lensBandSourcePoint m hm c d) 0)*
        Real.sin (fullPhase m ((lensBandSourcePoint m hm c d) 0))))=H
    change physicalTranslation m c.1 2+(H+
      (lensBandSourcePoint m hm c d) 1*(splitBeta m hm (lensPlanarDisk m hm c d 0-physicalTranslation m c.1 0)*
        Real.sin (fullPhase m ((lensBandSourcePoint m hm c d) 0))))=H
    rw [physicalTranslation_height,hβ]
    ring

theorem lensBandSourcePoint_mem_and_space (m : ℕ) (hm : 0<m) (c : LensIndex m) (H : ℝ)
    (d : StandardDiskManifold.Disk) :
    lensBandSourcePoint m hm c d∈boxBandSource m ∧
      constantRibbon m hm c.1 H (lensBandSourcePoint m hm c d)=lensSpaceDisk m hm c H d :=
  ⟨lensBandSourcePoint_mem m hm c d,lensBandSourcePoint_space m hm c H d⟩

theorem lensSpaceDisk_image_subset_boxBand (m : ℕ) (hm : 0<m) (c : LensIndex m) (H : ℝ) :
    range (lensSpaceDisk m hm c H)⊆constantRibbon m hm c.1 H '' boxBandSource m := by
  rintro w ⟨d,rfl⟩
  exact ⟨lensBandSourcePoint m hm c d,lensBandSourcePoint_mem m hm c d,
    lensBandSourcePoint_space m hm c H d⟩

theorem full_cap_mem_interior_iff (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (y : ℝ) (hy : |y|≤portHalfWidth m hm c i) :
    portCoordinateChange m hm c i (y,0)∈interior (boxBandSource m) ↔ |y|<portRadius m hm c i := by
  have hq:=safePortRectangle_full_closed_cap m hm c i y 0 hy (by
    rw [abs_zero]; exact safePortVWidth_pos m hm c i)
  have hs:=portBandClock_quarter m hm c i y
  have hclock : (portCoordinateChange m hm c i (y,0)) 0∈Ioo (-1) (width m-1) := by
    rw [port_boundary_coordinate_formula m hm c i y hq.1]
    change portBandClock m hm c i y∈Ioo _ _
    dsimp [width]; constructor <;> linarith [hs.1,hs.2]
  rw [boxBandSource_interior]
  change (_ ∧ |(portCoordinateChange m hm c i (y,0)) 1|<1)↔_
  rw [and_iff_right hclock,port_boundary_u_abs m hm c i y hq.1,
    div_lt_one (capGap_pos _ _ (by linarith [portRadius_pos m hm c i]) y)]
  constructor
  · intro hh
    by_contra hn
    rw [capGap_outside _ _ (portRadius_pos m hm c i) y (le_of_not_gt hn)] at hh
    exact lt_irrefl _ hh
  · exact capGap_gt_abs _ (portRadius_pos m hm c i) y

theorem full_cap_u_abs_eq_one_iff (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (y : ℝ) (hy : |y|≤portHalfWidth m hm c i) :
    |(portCoordinateChange m hm c i (y,0)) 1|=1 ↔ portRadius m hm c i≤|y| := by
  have hq:=safePortRectangle_full_closed_cap m hm c i y 0 hy (by
    rw [abs_zero]; exact safePortVWidth_pos m hm c i)
  rw [port_boundary_u_abs m hm c i y hq.1]
  constructor
  · intro hh
    by_contra hn
    have hg:=capGap_gt_abs _ (portRadius_pos m hm c i) y (lt_of_not_ge hn)
    have hlt : |y|/capGap (portRadius m hm c i) (portRadius m hm c i/2) y<1 :=
      (div_lt_one (capGap_pos _ _ (by linarith [portRadius_pos m hm c i]) y)).mpr hg
    linarith
  · intro hh
    rw [capGap_outside _ _ (portRadius_pos m hm c i) y hh]
    exact div_self (lt_of_lt_of_le (portRadius_pos m hm c i) hh).ne'

def boxEndCorner (m : ℕ) (i j : Fin 2) : E2 :=
  WithLp.toLp 2 ![if i=0 then -1 else width m-1,strandSign j]

theorem boxEndCorner_mem (m : ℕ) (i j : Fin 2) : boxEndCorner m i j∈boxBandSource m := by
  have hw : -1≤width m-1 := by dsimp [width]; linarith [Nat.cast_nonneg (α:=ℝ) m]
  fin_cases i <;> fin_cases j <;> simp [boxEndCorner,boxBandSource,strandSign,hw]

theorem full_cap_ne_endCorner (m : ℕ) (hm : 0<m) (c : LensIndex m) (i j k : Fin 2)
    (y : ℝ) (hy : |y|≤portHalfWidth m hm c i) :
    portCoordinateChange m hm c i (y,0)≠boxEndCorner m j k := by
  intro he
  have hq:=safePortRectangle_full_closed_cap m hm c i y 0 hy (by
    rw [abs_zero]; exact safePortVWidth_pos m hm c i)
  have hc:=congrArg (fun x:E2=>x 0) he
  rw [port_boundary_coordinate_formula m hm c i y hq.1] at hc
  have hs:=portBandClock_quarter m hm c i y
  fin_cases j <;> dsimp [boxEndCorner,width] at hc <;> linarith [hs.1,hs.2]

def localCarrier (m : ℕ) (hm : 0<m) (c : LensIndex m) (H : ℝ) : Set Space :=
  constantRibbon m hm c.1 H '' boxBandSource m ∪ range (lensSpaceDisk m hm c H)

theorem localCarrier_eq_bandImage (m : ℕ) (hm : 0<m) (c : LensIndex m) (H : ℝ) :
    localCarrier m hm c H=constantRibbon m hm c.1 H '' boxBandSource m :=
  union_eq_left.mpr (lensSpaceDisk_image_subset_boxBand m hm c H)

theorem localCarrier_isCompact (m : ℕ) (hm : 0<m) (c : LensIndex m) (H : ℝ) :
    IsCompact (localCarrier m hm c H) := by
  rw [localCarrier_eq_bandImage]
  exact (boxBandSource_isCompact m).image (constantRibbon_isSmoothEmbedding m hm c.1 H).contMDiff.continuous

theorem port_localCarrier_pullback (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (H : ℝ) (q : ℝ×ℝ) (hq : q∈safePortRectangle m hm c i) :
    ![portAmbientImage m hm c i q 0,portAmbientImage m hm c i q 1,H]∈localCarrier m hm c H ↔
      portCoordinateChange m hm c i q∈boxBandSource m ∨ 0≤q.2 := by
  have hfill:=portCoordinateChange_filling m hm c i H q hq
  constructor
  · intro hw
    rcases hw with ⟨x,hx,he⟩ | hd
    · have hEq : x=portCoordinateChange m hm c i q :=
        (constantRibbon_isSmoothEmbedding m hm c.1 H).isEmbedding.injective (he.trans hfill.symm)
      left; rwa [←hEq]
    · right
      by_contra hn
      have hav:=portCoordinateChange_exterior_avoids_disk m hm c i H q hq (lt_of_not_ge hn)
      rw [hfill] at hav
      exact hav hd
  · rintro (hx | hv)
    · exact Or.inl ⟨portCoordinateChange m hm c i q,hx,hfill⟩
    · have hq':=safePortRectangle_subset m hm c i hq
      let d:=portDiskSource m hm c i q.1 q.2 hv hq'.2.2
      exact Or.inr ⟨d,portDiskSource_space m hm c i H q.1 q.2 hq'.1 hv hq'.2.2⟩

theorem exists_central_band_tube (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    ∃ ε : ℝ, 0<ε ∧ ε≤safePortVWidth m hm c i ∧
      ∀ y v : ℝ, |y|≤portRadius m hm c i/2 → |v|<ε →
        (y,v)∈safePortRectangle m hm c i ∧
        portCoordinateChange m hm c i (y,v)∈interior (boxBandSource m) := by
  let e:=portCoordinateChange m hm c i
  let W : Set (ℝ×ℝ):=e.source∩e ⁻¹' interior (boxBandSource m)
  have hct : ContinuousOn e e.source := by
    change ContinuousOn (portCoordinateChange m hm c i) _
    rw [portCoordinateChange_source]
    exact (portCoordinateChange_smooth_on m hm c i).continuousOn
  have hW : IsOpen W:=hct.isOpen_inter_preimage e.open_source isOpen_interior
  have hsub : Icc (-portRadius m hm c i/2) (portRadius m hm c i/2) ×ˢ ({0}:Set ℝ)⊆W := by
    rintro ⟨y,v⟩ ⟨hy,hv⟩
    have he : v=0:=mem_singleton_iff.mp hv
    subst v
    have hy' : |y|≤portRadius m hm c i/2:=abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
    have hyA : |y|≤portHalfWidth m hm c i := by
      dsimp [portHalfWidth]; linarith [portRadius_pos m hm c i]
    have hq:=safePortRectangle_full_closed_cap m hm c i y 0 hyA (by
      rw [abs_zero]; exact safePortVWidth_pos m hm c i)
    refine ⟨?_,?_⟩
    · change (y,0)∈(portCoordinateChange m hm c i).source
      rwa [portCoordinateChange_source]
    · exact (full_cap_mem_interior_iff m hm c i y hyA).mpr (by
        linarith [portRadius_pos m hm c i])
  obtain ⟨U,V,hU,hV,hKU,h0V,hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hW hsub
  obtain ⟨r,hr,hB⟩:=Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  refine ⟨min (safePortVWidth m hm c i) r,
    lt_min (safePortVWidth_pos m hm c i) hr,min_le_left _ _,?_⟩
  intro y v hy hv
  have hq : (y,v)∈W:=hUV ⟨hKU ⟨by linarith [(abs_le.mp hy).1],(abs_le.mp hy).2⟩,hB (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hv.trans_le (min_le_right _ _))⟩
  refine ⟨?_,hq.2⟩
  have hs : (y,v)∈(portCoordinateChange m hm c i).source:=hq.1
  rwa [portCoordinateChange_source] at hs

theorem portBandClock_eq_lensCapParameter (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y : ℝ) :
    portBandClock m hm c i y=lensCapParameter m hm c.1 c.2 i
      (y/capSourceDirection m (portIncoming m hm c i).1) := by
  have hsign : strandSign (capForIncoming m (portIncoming m hm c i).1 i)=lensPhaseSign m c.2 := by
    simpa only [portIncoming] using lensCapSheet_sign m hm c.1 c.2 i
  change actualInverse m (portIncoming m hm c i).1.2
    (lensPhaseSign m c.2*capGap _ _ y)=
      actualInverse m (portIncoming m hm c i).1.2
        (strandSign (capForIncoming m (portIncoming m hm c i).1 i)*
          capGap _ _ (capSourceDirection m (portIncoming m hm c i).1*
            (y/capSourceDirection m (portIncoming m hm c i).1)))
  rw [hsign]
  have hy : capSourceDirection m (portIncoming m hm c i).1*
      (y/capSourceDirection m (portIncoming m hm c i).1)=y := by
    field_simp [capSourceDirection_ne_zero m (portIncoming m hm c i).1]
  rw [hy]
  rfl

theorem portBandClock_between_adjacent (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y|≤portHalfWidth m hm c i) :
    portBandClock m hm c i y∈Ioo ((c.2.val:ℝ)+1/2) ((c.2.val:ℝ)+3/2) := by
  rw [portBandClock_eq_lensCapParameter]
  exact lensCapParameter_bounds m hm c.1 c.2 i _
    (port_parameter_mem m hm c i y hy)

def portKappa (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y : ℝ) : ℝ :=
  1-(portBandClock m hm c i y-((c.2.val:ℝ)+1))*
    deriv (cosineCoordinate m) (portBandClock m hm c i y)/
      cosineCoordinate m (portBandClock m hm c i y)

theorem portKappa_one_le (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y|≤portHalfWidth m hm c i) : 1≤portKappa m hm c i y := by
  have hs:=portBandClock_between_adjacent m hm c i y hy
  have hn:=lensSigned_radial_slope_nonpos m c.2 (portBandClock m hm c i y) hs
  have hc:=lensSigned_cosine_pos m c.2 (portBandClock m hm c i y) hs
  have hnum : lensPhaseSign m c.2*
      ((portBandClock m hm c i y-((c.2.val:ℝ)+1))*
        deriv (cosineCoordinate m) (portBandClock m hm c i y))≤0 := by
    convert hn using 1
    ring
  have hdiv:=div_nonpos_of_nonpos_of_nonneg hnum hc.le
  have hr : (portBandClock m hm c i y-((c.2.val:ℝ)+1))*
      deriv (cosineCoordinate m) (portBandClock m hm c i y)/
        cosineCoordinate m (portBandClock m hm c i y)≤0 := by
    convert hdiv using 1
    field_simp [lensPhaseSign_ne_zero m c.2]
  unfold portKappa
  linarith

def portEdgeSign (m : ℕ) (c : LensIndex m) (η : Fin 2) : ℝ :=
  lensPhaseSign m c.2*strandSign η

theorem portEdgeSign_abs (m : ℕ) (c : LensIndex m) (η : Fin 2) : |portEdgeSign m c η|=1 := by
  rw [portEdgeSign,abs_mul,lensPhaseSign_abs]
  fin_cases η <;> norm_num [strandSign]

def portEdgeDef (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2) (q : ℝ×ℝ) : ℝ :=
  1-portEdgeSign m c η*(portCoordinateChange m hm c i q) 1

def bandYCoordinate : E2→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj 1 : Plane→L[ℝ]ℝ).comp planeCoordinateMap

theorem portEdgeDef_smooth_on (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2) :
    ContDiffOn ℝ ∞ (portEdgeDef m hm c i η) (safePortRectangle m hm c i) :=
  contDiffOn_const.sub (contDiffOn_const.mul
    (bandYCoordinate.contDiff.comp_contDiffOn (portCoordinateChange_smooth_on m hm c i)))

theorem portEdgeDef_hasFDerivAt (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2)
    (q : ℝ×ℝ) (hq : q∈safePortRectangle m hm c i) :
    HasFDerivAt (portEdgeDef m hm c i η)
      (fderiv ℝ (portEdgeDef m hm c i η) q) q :=
  (((portEdgeDef_smooth_on m hm c i η).contDiffAt
    ((safePortRectangle_isOpen m hm c i).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt

theorem portEdgeDef_hasDerivAt_v (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2)
    (q : ℝ×ℝ) (hq : q∈safePortRectangle m hm c i) :
    HasDerivAt (fun t=>portEdgeDef m hm c i η (q.1,t))
      (fderiv ℝ (portEdgeDef m hm c i η) q (0,1)) q.2 := by
  rcases q with ⟨y,v⟩
  convert! (portEdgeDef_hasFDerivAt m hm c i η (y,v) hq).comp_hasDerivAt v
    ((hasDerivAt_const v y).prodMk (hasDerivAt_id v)) using 1
theorem portU_v_derivative_boundary (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y|≤portHalfWidth m hm c i) :
    (fderiv ℝ (portCoordinateChange m hm c i) (y,0) (0,1)) 1=
      -(portCoordinateChange m hm c i (y,0)) 1*portKappa m hm c i y := by
  have hq:=safePortRectangle_full_closed_cap m hm c i y 0 hy (by
    rw [abs_zero]; exact safePortVWidth_pos m hm c i)
  have hp:=portCoordinateChange_v_derivative m hm c i (y,0) hq
  rw [(portAmbientImage_hasDerivAt_v m hm c i y 0).deriv,
    boxPlanarDerivative_apply] at hp
  have h0:=congrArg (fun w:Plane=>w 0) hp
  have h1:=congrArg (fun w:Plane=>w 1) hp
  have hx : (portCoordinateChange m hm c i (y,0)) 0=portBandClock m hm c i y := by
    rw [port_boundary_coordinate_formula m hm c i y hq.1]; rfl
  have hforward:=congrArg (fun w:Plane=>w 1) (portCoordinateChange_forward m hm c i (y,0) hq)
  rw [portAmbientImage_boundary,portCap_y] at hforward
  have hyc : y=(portCoordinateChange m hm c i (y,0)) 1*
      cosineCoordinate m (portBandClock m hm c i y) := by
    simp only [boxPlanarForward,Matrix.cons_val_one,Matrix.cons_val_zero,hx] at hforward
    exact (add_left_cancel hforward).symm
  have hd0 : (fderiv ℝ (portCoordinateChange m hm c i) (y,0) (0,1)) 0=
      (c.2.val:ℝ)+1-portBandClock m hm c i y := by
    simp only [Pi.neg_apply,Pi.sub_apply,Matrix.cons_val_zero] at h0
    rw [portCap_clock] at h0
    simp only [lensCenter,Matrix.cons_val_zero] at h0
    linarith
  simp only [Pi.neg_apply,Pi.sub_apply,Matrix.cons_val_one,Matrix.cons_val_zero] at h1
  rw [portCap_y] at h1
  change -(physicalTranslation m c.1 1+y-lensCenter m c.1 c.2 1)=
      ((portCoordinateChange m hm c i (y,0)) 1*
        deriv (cosineCoordinate m) ((portCoordinateChange m hm c i (y,0)) 0))*
          (fderiv ℝ (portCoordinateChange m hm c i) (y,0) (0,1)) 0+
      cosineCoordinate m ((portCoordinateChange m hm c i (y,0)) 0)*
        (fderiv ℝ (portCoordinateChange m hm c i) (y,0) (0,1)) 1 at h1
  rw [hx,hd0] at h1
  simp only [lensCenter,Matrix.cons_val_one,Matrix.cons_val_zero] at h1
  have hc : cosineCoordinate m (portBandClock m hm c i y)≠0 := by
    change Real.cos (fullPhase m (portBandClock m hm c i y))≠0
    rw [←hx]
    exact portCoordinateChange_cosine_ne_zero m hm c i (y,0) hq
  apply mul_left_cancel₀ hc
  calc
    _ = -y-(portCoordinateChange m hm c i (y,0)) 1*
        deriv (cosineCoordinate m) (portBandClock m hm c i y)*
        ((c.2.val:ℝ)+1-portBandClock m hm c i y) := by nlinarith [h1]
    _ = -(portCoordinateChange m hm c i (y,0)) 1*
        cosineCoordinate m (portBandClock m hm c i y)-
      (portCoordinateChange m hm c i (y,0)) 1*
        deriv (cosineCoordinate m) (portBandClock m hm c i y)*
        ((c.2.val:ℝ)+1-portBandClock m hm c i y) := by nlinarith [hyc]
    _ = _ := by unfold portKappa; field_simp [hc]; ring

theorem portEdgeDef_v_derivative_boundary (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2)
    (y : ℝ) (hy : |y|≤portHalfWidth m hm c i) :
    fderiv ℝ (portEdgeDef m hm c i η) (y,0) (0,1)=
      portEdgeSign m c η*(portCoordinateChange m hm c i (y,0)) 1*portKappa m hm c i y := by
  have hq:=safePortRectangle_full_closed_cap m hm c i y 0 hy (by
    rw [abs_zero]; exact safePortVWidth_pos m hm c i)
  have hθ:=(portCoordinateChange_hasFDerivAt m hm c i (y,0) hq).comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const (0:ℝ) y).prodMk (hasDerivAt_id (0:ℝ)))
  have hu:=bandYCoordinate.hasFDerivAt.comp_hasDerivAt (0:ℝ) hθ
  have hCalc : HasDerivAt (fun t=>portEdgeDef m hm c i η (y,t))
      (0-portEdgeSign m c η*(fderiv ℝ (portCoordinateChange m hm c i) (y,0) (0,1)) 1) 0 := by
    convert! (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hu.const_mul (portEdgeSign m c η)) using 1
  have he:=(portEdgeDef_hasDerivAt_v m hm c i η (y,0) hq).unique hCalc
  rw [he,portU_v_derivative_boundary m hm c i y hy]
  ring
/-- Actual local IFT on an open smooth domain. The linear inverse is supplied only
as a proved derivative equivalence, never as a geometric chart certificate. -/
private theorem local_smooth_inverse_chart {g : (ℝ×ℝ)→(ℝ×ℝ)} {U : Set (ℝ×ℝ)}
    {a : ℝ×ℝ} (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U) (ha : a∈U)
    (L : (ℝ×ℝ)≃L[ℝ](ℝ×ℝ))
    (hL : HasFDerivAt g (L : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)) a) :
    ∃ e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ),
      (∀z,e z=g z) ∧ a∈e.source ∧ e.source⊆U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hga:=hg.contDiffAt (hU.mem_nhds ha)
  let e0:=hga.toOpenPartialHomeomorph g hL (by simp)
  let V : Set (ℝ×ℝ):=U∩{z | ∃T : (ℝ×ℝ)≃L[ℝ](ℝ×ℝ),
    (T : (ℝ×ℝ)→L[ℝ](ℝ×ℝ))=fderiv ℝ g z}
  have hV : IsOpen V:=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  let e:=e0.restrOpen V hV
  refine ⟨e,fun _=>rfl,?_,fun _ hx=>hx.2.1,?_,?_⟩
  · exact ⟨hga.mem_toOpenPartialHomeomorph_source hL (by simp),ha,L,hL.fderiv.symm⟩
  · exact hg.mono (fun _ hx=>hx.2.1)
  · intro y hy
    have hx:=e.map_target hy
    obtain ⟨T,hT⟩:=hx.2.2
    have hgx:=hg.contDiffAt (hU.mem_nhds hx.2.1)
    apply (e.contDiffAt_symm (f₀':=T) hy ?_ hgx).contDiffWithinAt
    rw [hT]
    exact (hgx.differentiableAt (by simp)).hasFDerivAt

private theorem pairFunctional_expansion (ℓ : (ℝ×ℝ)→L[ℝ]ℝ) (q : ℝ×ℝ) :
    ℓ q=q.1*ℓ (1,0)+q.2*ℓ (0,1) := by
  have he : q=q.1 • (1,0)+q.2 • (0,1) := by ext <;> simp
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg ℓ he

private theorem edgeChartDerivative_bijective (ℓ : (ℝ×ℝ)→L[ℝ]ℝ)
    (hℓ : ℓ (0,1)≠0) :
    Bijective (ℓ.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  constructor
  · intro q r he
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    change q.1=r.1 at h2
    change ℓ q=ℓ r at h1
    rw [pairFunctional_expansion ℓ q,pairFunctional_expansion ℓ r,h2] at h1
    have h3 : q.2=r.2 := by
      apply mul_right_cancel₀ hℓ
      linarith
    exact Prod.ext h2 h3
  · intro w
    refine ⟨(w.2,(w.1-w.2*ℓ (1,0))/ℓ (0,1)),?_⟩
    apply Prod.ext
    · change ℓ (w.2,(w.1-w.2*ℓ (1,0))/ℓ (0,1))=w.1
      rw [pairFunctional_expansion]
      dsimp
      field_simp [hℓ]
      ring
    · rfl

theorem portEdgeSign_sq (m : ℕ) (c : LensIndex m) (η : Fin 2) : portEdgeSign m c η^2=1 := by
  nlinarith [sq_abs (portEdgeSign m c η),portEdgeSign_abs m c η]

theorem port_boundary_u_le_one (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (y : ℝ) (hy : y∈safePortYInterval m hm c i) :
    |(portCoordinateChange m hm c i (y,0)) 1|≤1 := by
  rw [port_boundary_u_abs m hm c i y hy,div_le_one
    (capGap_pos _ _ (by linarith [portRadius_pos m hm c i]) y)]
  exact capGap_ge_abs _ (portRadius_pos m hm c i) y

theorem port_boundary_u_outer (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2)
    (y : ℝ) (hy : y∈safePortYInterval m hm c i)
    (hR : portRadius m hm c i≤|y|) (hη : 0<strandSign η*y) :
    (portCoordinateChange m hm c i (y,0)) 1=portEdgeSign m c η := by
  rw [port_boundary_coordinate_formula m hm c i y hy]
  change y/(lensPhaseSign m c.2*capGap _ _ y)=_
  rw [capGap_outside _ _ (portRadius_pos m hm c i) y hR]
  have hy0 : 0 < |y|:=lt_of_lt_of_le (portRadius_pos m hm c i) hR
  have hηsq : strandSign η^2=1 := by fin_cases η <;> norm_num [strandSign]
  have hsignabs : |strandSign η|=1 := by fin_cases η <;> norm_num [strandSign]
  have hab : |y|=strandSign η*y := by
    calc
      _=|strandSign η*y| := by rw [abs_mul,hsignabs,one_mul]
      _=_ := abs_of_pos hη
  apply (div_eq_iff (mul_ne_zero (lensPhaseSign_ne_zero m c.2) hy0.ne')).mpr
  unfold portEdgeSign
  rw [hab]
  calc
    y=lensPhaseSign m c.2^2*strandSign η^2*y := by rw [lensPhaseSign_sq,hηsq]; ring
    _=_ := by ring

theorem portEdgeDef_boundary_nonneg (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2)
    (y : ℝ) (hy : y∈safePortYInterval m hm c i) : 0≤portEdgeDef m hm c i η (y,0) := by
  have hu:=port_boundary_u_le_one m hm c i y hy
  have hE : portEdgeSign m c η*(portCoordinateChange m hm c i (y,0)) 1≤1 := by
    calc
      _≤|portEdgeSign m c η*(portCoordinateChange m hm c i (y,0)) 1|:=le_abs_self _
      _=|(portCoordinateChange m hm c i (y,0)) 1| := by rw [abs_mul,portEdgeSign_abs,one_mul]
      _≤1:=hu
  unfold portEdgeDef
  linarith

theorem portEdgeDef_boundary_zero_outer (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2)
    (y : ℝ) (hy : y∈safePortYInterval m hm c i)
    (hR : portRadius m hm c i≤|y|) (hη : 0<strandSign η*y) :
    portEdgeDef m hm c i η (y,0)=0 := by
  unfold portEdgeDef
  rw [port_boundary_u_outer m hm c i η y hy hR hη]
  nlinarith [portEdgeSign_sq m c η]

theorem portEdgeDef_v_derivative_outer_one_le (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2)
    (y : ℝ) (hy : |y|≤portHalfWidth m hm c i)
    (hR : portRadius m hm c i≤|y|) (hη : 0<strandSign η*y) :
    1≤fderiv ℝ (portEdgeDef m hm c i η) (y,0) (0,1) := by
  have hq:=safePortRectangle_full_closed_cap m hm c i y 0 hy (by
    rw [abs_zero]; exact safePortVWidth_pos m hm c i)
  rw [portEdgeDef_v_derivative_boundary m hm c i η y hy,
    port_boundary_u_outer m hm c i η y hq.1 hR hη]
  have he : portEdgeSign m c η*portEdgeSign m c η=1:=by
    nlinarith [portEdgeSign_sq m c η]
  rw [he,one_mul]
  exact portKappa_one_le m hm c i y hy

theorem portEdgeDef_partial_v_continuousOn (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2) :
    ContinuousOn (fun q=>fderiv ℝ (portEdgeDef m hm c i η) q (0,1))
      (safePortRectangle m hm c i) :=
  ((portEdgeDef_smooth_on m hm c i η).continuousOn_fderiv_of_isOpen
    (safePortRectangle_isOpen m hm c i) (by simp)).clm_apply continuousOn_const

private def bandSCoordinate : E2→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj 0 : Plane→L[ℝ]ℝ).comp planeCoordinateMap

private theorem exists_regular_strip_rectangle_at_cap
    (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2) (y0 : ℝ)
    (hy0 : |y0|≤portHalfWidth m hm c i)
    (hR : portRadius m hm c i≤|y0|) (hη : 0<strandSign η*y0) :
    ∃ δ ε : ℝ, 0<δ ∧ 0<ε ∧ ∀y v : ℝ, |y-y0|<δ → |v|<ε →
      (y,v)∈safePortRectangle m hm c i ∧
      (portCoordinateChange m hm c i (y,v)) 0∈Ioo (-1) (width m-1) ∧
      0<portEdgeSign m c η*(portCoordinateChange m hm c i (y,v)) 1 ∧
      0<fderiv ℝ (portEdgeDef m hm c i η) (y,v) (0,1) := by
  let S:=safePortRectangle m hm c i
  let P : (ℝ×ℝ)→ℝ×(ℝ×ℝ):=fun q=>
    (fderiv ℝ (portEdgeDef m hm c i η) q (0,1),
      ((portCoordinateChange m hm c i q) 0,
        portEdgeSign m c η*(portCoordinateChange m hm c i q) 1))
  let T : Set (ℝ×(ℝ×ℝ)):=Ioi (0:ℝ) ×ˢ (Ioo (-1) (width m-1) ×ˢ Ioi (0:ℝ))
  let W : Set (ℝ×ℝ):=S∩P ⁻¹' T
  have hS0 : ContinuousOn (fun q=>(portCoordinateChange m hm c i q) 0) S :=
    (bandSCoordinate.contDiff.comp_contDiffOn (portCoordinateChange_smooth_on m hm c i)).continuousOn
  have hU0 : ContinuousOn (fun q=>(portCoordinateChange m hm c i q) 1) S :=
    (bandYCoordinate.contDiff.comp_contDiffOn (portCoordinateChange_smooth_on m hm c i)).continuousOn
  have hP : ContinuousOn P S:=(portEdgeDef_partial_v_continuousOn m hm c i η).prodMk
    (hS0.prodMk (continuousOn_const.mul hU0))
  have hW : IsOpen W:=hP.isOpen_inter_preimage (safePortRectangle_isOpen m hm c i)
    (isOpen_Ioi.prod (isOpen_Ioo.prod isOpen_Ioi))
  have hq0:=safePortRectangle_full_closed_cap m hm c i y0 0 hy0 (by
    rw [abs_zero]; exact safePortVWidth_pos m hm c i)
  have hclock : (portCoordinateChange m hm c i (y0,0)) 0∈Ioo (-1) (width m-1) := by
    rw [port_boundary_coordinate_formula m hm c i y0 hq0.1]
    have hs:=portBandClock_quarter m hm c i y0
    change portBandClock m hm c i y0∈Ioo _ _
    dsimp [width]; constructor <;> linarith [hs.1,hs.2]
  have hEU : 0<portEdgeSign m c η*(portCoordinateChange m hm c i (y0,0)) 1 := by
    rw [port_boundary_u_outer m hm c i η y0 hq0.1 hR hη]
    nlinarith [portEdgeSign_sq m c η]
  have hDF : 0<fderiv ℝ (portEdgeDef m hm c i η) (y0,0) (0,1) :=
    lt_of_lt_of_le (by norm_num) (portEdgeDef_v_derivative_outer_one_le m hm c i η y0 hy0 hR hη)
  have hsub : ({y0}:Set ℝ) ×ˢ ({0}:Set ℝ)⊆W := by
    rintro ⟨y,v⟩ ⟨hy,hv⟩
    have heY : y=y0:=mem_singleton_iff.mp hy
    have heV : v=0:=mem_singleton_iff.mp hv
    subst y; subst v
    exact ⟨hq0,hDF,hclock,hEU⟩
  obtain ⟨U,V,hU,hV,hKU,h0V,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_singleton hW hsub
  obtain ⟨δ,hδ,hBU⟩:=Metric.isOpen_iff.mp hU y0 (hKU (mem_singleton y0))
  obtain ⟨ε,hε,hBV⟩:=Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  refine ⟨δ,ε,hδ,hε,?_⟩
  intro y v hy hv
  have hq : (y,v)∈W:=hUV ⟨hBU (by rwa [Metric.mem_ball,Real.dist_eq]),
    hBV (by rwa [Metric.mem_ball,Real.dist_eq,sub_zero])⟩
  exact ⟨hq.1,hq.2.2.1,hq.2.2.2,hq.2.1⟩

private theorem boxBand_mem_iff_edge_nonneg (m : ℕ) (c : LensIndex m) (η : Fin 2) (x : E2)
    (hx : x 0∈Ioo (-1) (width m-1)) (hu : 0<portEdgeSign m c η*x 1) :
    x∈boxBandSource m ↔ 0≤1-portEdgeSign m c η*x 1 := by
  have hc : x 0∈Icc (-1) (width m-1):=⟨hx.1.le,hx.2.le⟩
  have hab : |x 1|=portEdgeSign m c η*x 1 := by
    calc
      _=|portEdgeSign m c η*x 1| := by rw [abs_mul,portEdgeSign_abs,one_mul]
      _=_ := abs_of_pos hu
  change (_ ∧ |x 1|≤1)↔_
  rw [and_iff_right hc,hab]
  constructor <;> intro h <;> linarith

private theorem portEdgeDef_strictMonoOn_v
    (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2) (y ε : ℝ)
    (hQ : ∀v : ℝ, |v|<ε → (y,v)∈safePortRectangle m hm c i)
    (hD : ∀v : ℝ, |v|<ε → 0<fderiv ℝ (portEdgeDef m hm c i η) (y,v) (0,1)) :
    StrictMonoOn (fun v=>portEdgeDef m hm c i η (y,v)) (Ioo (-ε) ε) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro v hv
    exact (portEdgeDef_hasDerivAt_v m hm c i η (y,v) (hQ v (abs_lt.mpr hv))).continuousAt.continuousWithinAt
  · intro v hv
    have hv' : v∈Ioo (-ε) ε := by simpa only [isOpen_Ioo.interior_eq] using hv
    rw [(portEdgeDef_hasDerivAt_v m hm c i η (y,v) (hQ v (abs_lt.mpr hv'))).deriv]
    exact hD v (abs_lt.mpr hv')

theorem exists_outer_endpoint_strip_pullback
    (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2) :
    ∃ δ ε : ℝ, 0<δ ∧ 0<ε ∧ ∀y v : ℝ,
      |y-strandSign η*portHalfWidth m hm c i|<δ → |v|<ε →
      (y,v)∈safePortRectangle m hm c i ∧
      (portCoordinateChange m hm c i (y,v)∈boxBandSource m ↔ 0≤v) := by
  let A:=portHalfWidth m hm c i
  let R:=portRadius m hm c i
  let y0:=strandSign η*A
  have hA : 0<A:=portHalfWidth_pos m hm c i
  have hR0 : 0<R:=portRadius_pos m hm c i
  have hsignabs : |strandSign η|=1 := by fin_cases η <;> norm_num [strandSign]
  have hsignsq : strandSign η^2=1 := by fin_cases η <;> norm_num [strandSign]
  have hab : |y0|=A := by rw [abs_mul,hsignabs,abs_of_pos hA,one_mul]
  have hRA : R≤|y0| := by rw [hab]; dsimp [R,A,portHalfWidth]; linarith
  have hη : 0<strandSign η*y0 := by
    have he : strandSign η*y0=A := by
      dsimp [y0]; nlinarith [hsignsq]
    rw [he]; exact hA
  obtain ⟨δ0,ε,hδ0,hε,hreg⟩:=exists_regular_strip_rectangle_at_cap m hm c i η y0 (by rw [hab]) hRA hη
  refine ⟨min δ0 (R/4),ε,lt_min hδ0 (by positivity),hε,?_⟩
  intro y v hy hv
  have hy0 : |y-y0|<δ0:=hy.trans_le (min_le_left _ _)
  have hq:=hreg y v hy0 hv
  have hyR : R≤|y| ∧ 0<strandSign η*y := by
    have hclose:=abs_lt.mp (hy.trans_le (min_le_right _ _))
    fin_cases η
    · simp [strandSign,portHalfWidth] at hclose
      have hp : R<y := by change portRadius m hm c i<y; linarith only [hclose.1,portRadius_pos m hm c i]
      have hypos : 0<y:=hR0.trans hp
      exact ⟨by rw [abs_of_pos hypos]; exact hp.le,by simpa [strandSign] using hypos⟩
    · simp [strandSign,portHalfWidth] at hclose
      have hn : y< -R := by change y< -portRadius m hm c i; linarith only [hclose.2,portRadius_pos m hm c i]
      have hyneg : y<0:=hn.trans (by linarith)
      exact ⟨by rw [abs_of_neg hyneg]; linarith,by simpa [strandSign] using hyneg⟩
  have hzero : |(0:ℝ)|<ε := by rw [abs_zero]; exact hε
  have hqz:=hreg y 0 hy0 hzero
  have hF0:=portEdgeDef_boundary_zero_outer m hm c i η y hqz.1.1 hyR.1 hyR.2
  have hmono:=portEdgeDef_strictMonoOn_v m hm c i η y ε
    (fun t ht=>(hreg y t hy0 ht).1) (fun t ht=>(hreg y t hy0 ht).2.2.2)
  refine ⟨hq.1,?_⟩
  rw [boxBand_mem_iff_edge_nonneg m c η _ hq.2.1 hq.2.2.1]
  change 0≤portEdgeDef m hm c i η (y,v)↔0≤v
  simpa only [hF0] using hmono.le_iff_le (abs_lt.mp hzero) (abs_lt.mp hv)

def transitionAnchor (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2) : ℝ×ℝ :=
  (strandSign η*portRadius m hm c i,0)

/-- A genuine smooth local inverse (F,y), with actual carrier half-plane pullback,
at each of the two core/outer-cap transition points. -/
theorem exists_transition_halfplane_chart
    (m : ℕ) (hm : 0<m) (c : LensIndex m) (i η : Fin 2) (H : ℝ) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) (ℝ×ℝ) (ℝ×ℝ) ∞,
      transitionAnchor m hm c i η∈e.source ∧
      e.source⊆safePortRectangle m hm c i ∧
      (∀q,e q=(portEdgeDef m hm c i η q,q.1)) ∧
      e (transitionAnchor m hm c i η)=(0,(transitionAnchor m hm c i η).1) ∧
      (∀q∈e.source,
        ![portAmbientImage m hm c i q 0,portAmbientImage m hm c i q 1,H]∈localCarrier m hm c H ↔
          0≤(e q).1) := by
  let R:=portRadius m hm c i
  let y0:=strandSign η*R
  let q0 : ℝ×ℝ:=(y0,0)
  have hR0 : 0<R:=portRadius_pos m hm c i
  have hsignabs : |strandSign η|=1 := by fin_cases η <;> norm_num [strandSign]
  have hsignsq : strandSign η^2=1 := by fin_cases η <;> norm_num [strandSign]
  have hab : |y0|=R := by rw [abs_mul,hsignabs,abs_of_pos hR0,one_mul]
  have hyA : |y0|≤portHalfWidth m hm c i := by
    rw [hab]; dsimp [R,portHalfWidth]; linarith [portRadius_pos m hm c i]
  have hη : 0<strandSign η*y0 := by
    have he : strandSign η*y0=R := by dsimp [y0]; nlinarith [hsignsq]
    rw [he]; exact hR0
  obtain ⟨δ,ε,hδ,hε,hreg⟩:=exists_regular_strip_rectangle_at_cap m hm c i η y0 hyA (by rw [hab]) hη
  let N : Set (ℝ×ℝ):=Ioo (y0-δ) (y0+δ) ×ˢ Ioo (-ε) ε
  have hN : IsOpen N:=isOpen_Ioo.prod isOpen_Ioo
  have hN0 : q0∈N:=⟨⟨by dsimp [q0]; linarith,by dsimp [q0]; linarith⟩,
    ⟨by dsimp [q0]; linarith,by dsimp [q0]; linarith⟩⟩
  have hy_close (q : ℝ×ℝ) (hq : q∈N) : |q.1-y0|<δ :=
    abs_lt.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
  have hv_close (q : ℝ×ℝ) (hq : q∈N) : |q.2|<ε:=abs_lt.mpr hq.2
  have hNS : N⊆safePortRectangle m hm c i:=fun q hq=>
    (hreg q.1 q.2 (hy_close q hq) (hv_close q hq)).1
  let F:=portEdgeDef m hm c i η
  let G : (ℝ×ℝ)→(ℝ×ℝ):=fun q=>(F q,q.1)
  have hG : ContDiffOn ℝ ∞ G N :=
    ((portEdgeDef_smooth_on m hm c i η).mono hNS).prodMk contDiff_fst.contDiffOn
  let ℓ:=fderiv ℝ F q0
  have hℓ : 0<ℓ (0,1):=(hreg y0 0 (by rw [sub_self,abs_zero]; exact hδ)
    (by rw [abs_zero]; exact hε)).2.2.2
  let L : (ℝ×ℝ)≃L[ℝ](ℝ×ℝ):=ContinuousLinearEquiv.ofBijective
    (ℓ.prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (LinearMap.ker_eq_bot.mpr (edgeChartDerivative_bijective ℓ hℓ.ne').1)
    (LinearMap.range_eq_top.mpr (edgeChartDerivative_bijective ℓ hℓ.ne').2)
  have hF' : HasFDerivAt F ℓ q0 :=
    (((portEdgeDef_smooth_on m hm c i η).contDiffAt
      ((safePortRectangle_isOpen m hm c i).mem_nhds (hNS hN0))).differentiableAt (by simp)).hasFDerivAt
  have hG' : HasFDerivAt G (L : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)) q0 := by
    simpa only [L,ContinuousLinearEquiv.coe_ofBijective] using hF'.prodMk hasFDerivAt_fst
  obtain ⟨e,he,he0,heN,hes,het⟩:=local_smooth_inverse_chart hG hN hN0 L hG'
  let d : PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) (ℝ×ℝ) (ℝ×ℝ) ∞ :=
    {toFun:=e, invFun:=e.symm, source:=e.source,target:=e.target,
      map_source':=fun _ hx=>e.map_source hx,map_target':=fun _ hx=>e.map_target hx,
      left_inv':=fun _ hx=>e.left_inv hx,right_inv':=fun _ hx=>e.right_inv hx,
      open_source:=e.open_source,open_target:=e.open_target,
      contMDiffOn_toFun:=hes.contMDiffOn,
      contMDiffOn_invFun:=het.contMDiffOn}
  have hQ0:=hNS hN0
  have hF0:=portEdgeDef_boundary_zero_outer m hm c i η y0 hQ0.1 (by rw [hab]) hη
  refine ⟨d,he0,fun q hq=>hNS (heN hq),he,?_,?_⟩
  · change e q0=(0,y0)
    rw [he]
    exact Prod.ext hF0 rfl
  · intro q hq
    have hqn:=heN hq
    have hy:=hy_close q hqn
    have hv:=hv_close q hqn
    have hregular:=hreg q.1 q.2 hy hv
    have hzero : |(0:ℝ)|<ε:=by rw [abs_zero]; exact hε
    have hqz:=hreg q.1 0 hy hzero
    have hmono:=portEdgeDef_strictMonoOn_v m hm c i η q.1 ε
      (fun t ht=>(hreg q.1 t hy ht).1)
      (fun t ht=>(hreg q.1 t hy ht).2.2.2)
    have hnonneg (hV : 0≤q.2) : 0≤F q :=
      (portEdgeDef_boundary_nonneg m hm c i η q.1 hqz.1.1).trans
        (hmono.monotoneOn (abs_lt.mp hzero) (abs_lt.mp hv) hV)
    change ![portAmbientImage m hm c i q 0,portAmbientImage m hm c i q 1,H]∈
      localCarrier m hm c H ↔0≤(e q).1
    rw [he,port_localCarrier_pullback m hm c i H q hregular.1,
      boxBand_mem_iff_edge_nonneg m c η _ hregular.2.1 hregular.2.2.1]
    change (0≤F q ∨ 0≤q.2)↔0≤F q
    constructor
    · rintro (hF | hV)
      · exact hF
      · exact hnonneg hV
    · exact Or.inl

end KnotHolonomy.Family.DoubleTwistSeifertBandDomain


