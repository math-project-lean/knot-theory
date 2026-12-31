import KnotHolonomy.Family.DoubleTwistSeifertBandDomain
import KnotHolonomy.Family.DoubleTwistSeifertPortFlattening

/-! Actual compact end trimming of the two physical prebands.
The trimmed pieces may cusp at their core endpoints; only the actual union
with the flattened disk is intended to receive a native surface chart.
Low-ramp avoidance, a whole surface, intrinsic boundary and genus are separate. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace KnotHolonomy.Family.DoubleTwistSeifertCarrierEndTrimming
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistSeifertPermutation DoubleTwistSeifertCircles
open DoubleTwistSeifertLensRadialCoordinates DoubleTwistSeifertLensFilling
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertBandDomain
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.DiagramEquivalence
attribute [local instance] StandardDiskManifold.diskChartedSpace StandardDiskManifold.disk_isManifold
  StandardDiskManifold.diskCompactSpace

def firstClock (m : ℕ) (hm : 0<m) : ℝ := rootParameter m (zeroHalf m hm)
def lastClock (m : ℕ) (hm : 0<m) : ℝ := rootParameter m (lastHalf m hm)
def firstRadius (m : ℕ) (hm : 0<m) : ℝ := targetRadius m (zeroHalf m hm)
def lastRadius (m : ℕ) (hm : 0<m) : ℝ := targetRadius m (lastHalf m hm)
def coarseLower (m : ℕ) (hm : 0<m) : ℝ := actualInverse m (zeroHalf m hm) (3*firstRadius m hm/2)
def coarseUpper (m : ℕ) (hm : 0<m) : ℝ := actualInverse m (lastHalf m hm) (3*lastRadius m hm/2)

@[simp] theorem firstClock_eq (m : ℕ) (hm : 0<m) : firstClock m hm=1/2 := by
  simp [firstClock,rootParameter,zeroHalf]

@[simp] theorem lastClock_eq (m : ℕ) (hm : 0<m) : lastClock m hm=2*(m:ℝ)-1/2 := by
  have hN : 1≤2*m := by omega
  simp only [lastClock,rootParameter,lastHalf,Nat.cast_sub hN,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem firstRadius_pos (m : ℕ) (hm : 0<m) : 0<firstRadius m hm := targetRadius_pos _ _
theorem lastRadius_pos (m : ℕ) (hm : 0<m) : 0<lastRadius m hm := targetRadius_pos _ _

theorem coarseLower_lt_first (m : ℕ) (hm : 0<m) : coarseLower m hm<firstClock m hm := by
  let A:=3*firstRadius m hm/2
  have hA : 0<A := by have hR:=firstRadius_pos m hm; dsimp [A]; positivity
  have hsmall : |A|<4*targetRadius m (zeroHalf m hm) := by
    rw [abs_of_pos hA]; change 3*firstRadius m hm/2<4*firstRadius m hm
    linarith [firstRadius_pos m hm]
  have hprod:=actualInverse_sub_root_product_pos m (zeroHalf m hm) A hsmall hA.ne'
  have hslope : cosineSlope m (zeroHalf m hm)<0 := by
    simp [cosineSlope,zeroHalf]; positivity
  change coarseLower m hm<firstClock m hm
  by_contra hn
  have hnonneg : 0≤actualInverse m (zeroHalf m hm) A-rootParameter m (zeroHalf m hm) :=
    sub_nonneg.mpr (le_of_not_gt hn)
  have hnonpos:=mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hslope.le hnonneg) hA.le
  exact not_lt_of_ge hnonpos hprod

theorem last_lt_coarseUpper (m : ℕ) (hm : 0<m) : lastClock m hm<coarseUpper m hm := by
  let A:=3*lastRadius m hm/2
  have hA : 0<A := by have hR:=lastRadius_pos m hm; dsimp [A]; positivity
  have hsmall : |A|<4*targetRadius m (lastHalf m hm) := by
    rw [abs_of_pos hA]; change 3*lastRadius m hm/2<4*lastRadius m hm
    linarith [lastRadius_pos m hm]
  have hprod:=actualInverse_sub_root_product_pos m (lastHalf m hm) A hsmall hA.ne'
  have hparity : (2*m-1)%2=1 := by omega
  have hslope : 0<cosineSlope m (lastHalf m hm) := by
    simp [cosineSlope,lastHalf,hparity]; positivity
  by_contra hn
  have hnonpos : actualInverse m (lastHalf m hm) A-rootParameter m (lastHalf m hm)≤0 :=
    sub_nonpos.mpr (le_of_not_gt hn)
  have hp:=mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hslope.le hnonpos) hA.le
  exact not_lt_of_ge hp hprod

theorem coarseLower_quarter (m : ℕ) (hm : 0<m) : 1/4<coarseLower m hm := by
  have h:=cosineChart_source_range m (zeroHalf m hm)
    (actualInverse_mem_source m (zeroHalf m hm) (3*firstRadius m hm/2))
  dsimp [rootParameter,zeroHalf] at h
  dsimp [coarseLower,zeroHalf]
  norm_num only [Nat.cast_zero,zero_add] at h
  linarith [h.1]

theorem coarseUpper_quarter (m : ℕ) (hm : 0<m) : coarseUpper m hm<2*(m:ℝ)-1/4 := by
  have h:=cosineChart_source_range m (lastHalf m hm)
    (actualInverse_mem_source m (lastHalf m hm) (3*lastRadius m hm/2))
  have he : rootParameter m (lastHalf m hm)=2*(m:ℝ)-1/2 := lastClock_eq m hm
  rw [he] at h
  change actualInverse m (lastHalf m hm) _<_
  linarith [h.2]

def physicalY (m : ℕ) (x : E2) : ℝ := x 1*cosineCoordinate m (x 0)

def trimClockStrip (m : ℕ) (hm : 0<m) : Set E2 :=
  {x | coarseLower m hm≤x 0 ∧ x 0≤coarseUpper m hm}

def firstEndGate (m : ℕ) (hm : 0<m) : Set E2 :=
  {x | firstClock m hm≤x 0} ∪
    {x | |physicalY m x|≤firstRadius m hm ∧
      cosineCoordinate m (x 0)≤capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m x)}

def lastEndGate (m : ℕ) (hm : 0<m) : Set E2 :=
  {x | x 0≤lastClock m hm} ∪
    {x | |physicalY m x|≤lastRadius m hm ∧
      cosineCoordinate m (x 0)≤capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m x)}

/-- A literal compact source with no outer one-dimensional free-edge whiskers.
No smooth compact-band manifold structure is asserted for this trimmed set. -/
def trimmedBandSource (m : ℕ) (hm : 0<m) : Set E2 :=
  ((boxBandSource m ∩ trimClockStrip m hm) ∩ firstEndGate m hm) ∩ lastEndGate m hm

theorem physicalY_smooth (m : ℕ) : ContDiff ℝ ∞ (physicalY m) := by
  have hS : ContDiff ℝ ∞ (fun x:E2=>x 0) :=
    (ContinuousLinearMap.proj 0 : Plane→L[ℝ]ℝ).contDiff.comp planeCoordinateMap.contDiff
  have hU : ContDiff ℝ ∞ (fun x:E2=>x 1) :=
    (ContinuousLinearMap.proj 1 : Plane→L[ℝ]ℝ).contDiff.comp planeCoordinateMap.contDiff
  exact hU.mul ((cosineCoordinate_smooth m).comp hS)

theorem trimClockStrip_isClosed (m : ℕ) (hm : 0<m) : IsClosed (trimClockStrip m hm) := by
  have hS : Continuous (fun x:E2=>x 0) := (continuous_apply 0).comp planeCoordinateMap.continuous
  exact (isClosed_le continuous_const hS).inter (isClosed_le hS continuous_const)

theorem firstEndGate_isClosed (m : ℕ) (hm : 0<m) : IsClosed (firstEndGate m hm) := by
  have hS : Continuous (fun x:E2=>x 0) := (continuous_apply 0).comp planeCoordinateMap.continuous
  have hY := (physicalY_smooth m).continuous
  have hG:=((capGap_smooth (firstRadius m hm) (firstRadius m hm/2)
    (by linarith [firstRadius_pos m hm])).continuous).comp hY
  exact (isClosed_le continuous_const hS).union
    ((isClosed_le hY.abs continuous_const).inter
      (isClosed_le ((cosineCoordinate_smooth m).continuous.comp hS) hG))

theorem lastEndGate_isClosed (m : ℕ) (hm : 0<m) : IsClosed (lastEndGate m hm) := by
  have hS : Continuous (fun x:E2=>x 0) := (continuous_apply 0).comp planeCoordinateMap.continuous
  have hY := (physicalY_smooth m).continuous
  have hG:=((capGap_smooth (lastRadius m hm) (lastRadius m hm/2)
    (by linarith [lastRadius_pos m hm])).continuous).comp hY
  exact (isClosed_le hS continuous_const).union
    ((isClosed_le hY.abs continuous_const).inter
      (isClosed_le ((cosineCoordinate_smooth m).continuous.comp hS) hG))

theorem trimmedBandSource_subset_boxBand (m : ℕ) (hm : 0<m) :
    trimmedBandSource m hm⊆boxBandSource m := fun _ hx=>hx.1.1.1

theorem trimmedBandSource_isCompact (m : ℕ) (hm : 0<m) : IsCompact (trimmedBandSource m hm) :=
  (((boxBandSource_isCompact m).inter_right (trimClockStrip_isClosed m hm)).inter_right
    (firstEndGate_isClosed m hm)).inter_right (lastEndGate_isClosed m hm)

theorem trimmedBandSource_no_artificial_end (m : ℕ) (hm : 0<m) (x : E2)
    (hx : x∈trimmedBandSource m hm) : -1<x 0 ∧ x 0<width m-1 := by
  have hL:=coarseLower_quarter m hm
  have hR:=coarseUpper_quarter m hm
  have ht:=hx.1.1.2
  constructor
  · linarith [ht.1]
  · dsimp [width]; linarith [ht.2]

/-- EVERY actual closed little Disk source survives both literal end trims. -/
theorem wholeLens_source_retained (m : ℕ) (hm : 0<m) (c : LensIndex m)
    (d : StandardDiskManifold.Disk) : lensBandSourcePoint m hm c d∈trimmedBandSource m hm := by
  have hb:=lensBandSourcePoint_mem m hm c d
  have hx:=lensPlanarDisk_axial_bounds m hm c d
  have hj0:=Nat.cast_nonneg (α:=ℝ) c.2.val
  have hj : (c.2.val:ℝ)+2≤2*(m:ℝ) := by
    exact_mod_cast (show c.2.val+2≤2*m from by have h:=c.2.isLt; omega)
  have hmid : firstClock m hm<(lensBandSourcePoint m hm c d) 0 ∧
      (lensBandSourcePoint m hm c d) 0<lastClock m hm := by
    rw [firstClock_eq,lastClock_eq]
    change 1/2<lensPlanarDisk m hm c d 0-physicalTranslation m c.1 0 ∧
      lensPlanarDisk m hm c d 0-physicalTranslation m c.1 0<2*(m:ℝ)-1/2
    constructor <;> linarith [hx.1,hx.2]
  exact ⟨⟨⟨hb,⟨(coarseLower_lt_first m hm).le.trans hmid.1.le,
    hmid.2.le.trans (last_lt_coarseUpper m hm).le⟩⟩,Or.inl hmid.1.le⟩,Or.inl hmid.2.le⟩


/-- Actual physical disk sides: L-right, K-left, L-left, K-right.
These are coordinate sides, not linking/orientation certificates. -/
def attachingSides : Fin 4→Fin 2 := ![0,1,1,0]

def endBox (m : ℕ) (hm : 0<m) (a : Fin 4) : Fin 2 :=
  (DoubleTwistSeifertGlobalPortSources.portDart m hm a).1.1

def endRoot (m : ℕ) (hm : 0<m) (a : Fin 4) : Fin (2*m) :=
  (DoubleTwistSeifertGlobalPortSources.portDart m hm a).1.2

def endRadius (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ :=
  DoubleTwistSeifertGlobalPortSources.portRadius m hm a

def endCapSheet (m : ℕ) (hm : 0<m) (a : Fin 4) : Fin 2 :=
  capForIncoming m (DoubleTwistSeifertGlobalPortSources.portDart m hm a).1
    (DoubleTwistSeifertGlobalPortSources.portDart m hm a).2

theorem endBox_eq_vector (m : ℕ) (hm : 0<m) (a : Fin 4) :
    endBox m hm a=(![1,0,1,0] : Fin 4→Fin 2) a := by
  unfold endBox
  rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
  fin_cases a <;> rfl

theorem endRoot_eq_vector (m : ℕ) (hm : 0<m) (a : Fin 4) :
    endRoot m hm a=(![lastHalf m hm,zeroHalf m hm,zeroHalf m hm,lastHalf m hm] : Fin 4→Fin (2*m)) a := by
  unfold endRoot
  rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
  fin_cases a <;> rfl

/-- All four literal global reconnect arcs select the actual positive-cosine sheet. -/
theorem endCapSheet_eq_zero (m : ℕ) (hm : 0<m) (a : Fin 4) : endCapSheet m hm a=0 := by
  have hparity : (2*m-1)%2=1 := by omega
  have hpi:=Real.pi_pos
  unfold endCapSheet
  rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
  fin_cases a <;> norm_num [capForIncoming,capSourceDirection,lastHalf,zeroHalf,hparity]
  all_goals positivity

theorem endRadius_pos (m : ℕ) (hm : 0<m) (a : Fin 4) : 0<endRadius m hm a :=
  DoubleTwistSeifertGlobalPortSources.portRadius_pos m hm a

theorem endSlope_eq (m : ℕ) (hm : 0<m) (a : Fin 4) :
    cosineSlope m (endRoot m hm a)=2*Real.pi*strandSign (attachingSides a) := by
  have hparity : (2*m-1)%2=1 := by omega
  rw [endRoot_eq_vector]
  fin_cases a <;> norm_num [cosineSlope,attachingSides,strandSign,lastHalf,zeroHalf,hparity]

/-- The chosen physical outward-x direction increases the genuine positive cosine. -/
theorem endCosine_signed_deriv_pos (m : ℕ) (hm : 0<m) (a : Fin 4) (s : ℝ)
    (hs : s∈(cosineChart m (endRoot m hm a)).source) :
    0<strandSign (attachingSides a)*deriv (cosineCoordinate m) s := by
  have h:=cosineChart_source_orientation m (endRoot m hm a) s hs
  change 0<cosineSlope m (endRoot m hm a)*deriv (cosineCoordinate m) s at h
  rw [endSlope_eq] at h
  have hpi : 0<2*Real.pi := by positivity
  by_contra hn
  have hn' : strandSign (attachingSides a)*deriv (cosineCoordinate m) s≤0:=le_of_not_gt hn
  have hp:=mul_nonpos_of_nonneg_of_nonpos hpi.le hn'
  apply not_lt_of_ge hp
  convert h using 1; ring

def endClock (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) : ℝ :=
  DoubleTwistSeifertGlobalPortSources.portX m hm a y-physicalTranslation m (endBox m hm a) 0

theorem endClock_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    endClock m hm a y=actualInverse m (endRoot m hm a)
      (capGap (endRadius m hm a) (endRadius m hm a/2) y) := by
  change actualCap m (DoubleTwistSeifertGlobalPortSources.portDart m hm a).1
      (endCapSheet m hm a) y 0-physicalTranslation m (endBox m hm a) 0=_
  rw [endCapSheet_eq_zero]
  simp [actualCap,actualCapArgument,strandSign,endBox,endRoot,endRadius,
    DoubleTwistSeifertGlobalPortSources.portRadius]

theorem endClock_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (endClock m hm a) :=
  (DoubleTwistSeifertGlobalPortSources.portX_smooth m hm a).sub contDiff_const

theorem endClock_mem_source (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    endClock m hm a y∈(cosineChart m (endRoot m hm a)).source := by
  rw [endClock_formula]
  exact actualInverse_mem_source _ _ _

theorem endClock_cosine (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|<2*endRadius m hm a) :
    cosineCoordinate m (endClock m hm a y)=capGap (endRadius m hm a) (endRadius m hm a/2) y := by
  rw [endClock_formula]
  apply actualInverse_cosine_identity
  have hG:=capGap_window_bound (endRadius m hm a) (endRadius m hm a/2)
    (endRadius_pos m hm a) (by linarith [endRadius_pos m hm a]) (by linarith [endRadius_pos m hm a]) y hy
  have hG0:=capGap_pos (endRadius m hm a) (endRadius m hm a/2) (by linarith [endRadius_pos m hm a]) y
  rw [abs_of_pos hG0]
  change capGap (endRadius m hm a) (endRadius m hm a/2) y≤4*endRadius m hm a
  linarith [endRadius_pos m hm a]

/-- Only on the true root-chart/surgery neighbourhood; no inverse extrapolation across cos=0. -/
theorem endClock_outer_side (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|<2*endRadius m hm a) :
    0<strandSign (attachingSides a)*(endClock m hm a y-rootParameter m (endRoot m hm a)) := by
  have hG:=capGap_window_bound (endRadius m hm a) (endRadius m hm a/2)
    (endRadius_pos m hm a) (by linarith [endRadius_pos m hm a]) (by linarith [endRadius_pos m hm a]) y hy
  have hG0:=capGap_pos (endRadius m hm a) (endRadius m hm a/2) (by linarith [endRadius_pos m hm a]) y
  have hsmall : |capGap (endRadius m hm a) (endRadius m hm a/2) y|<
      4*targetRadius m (endRoot m hm a) := by
    rw [abs_of_pos hG0]; change capGap _ _ y<4*endRadius m hm a
    linarith [endRadius_pos m hm a]
  have h:=actualInverse_sub_root_product_pos m (endRoot m hm a) _ hsmall hG0.ne'
  rw [←endClock_formula,endSlope_eq] at h
  have hpi : 0<2*Real.pi := by positivity
  by_contra hn
  have hn' : strandSign (attachingSides a)*(endClock m hm a y-rootParameter m (endRoot m hm a))≤0 :=
    le_of_not_gt hn
  have hp:=mul_nonpos_of_nonneg_of_nonpos (mul_pos hpi hG0).le hn'
  apply not_lt_of_ge hp
  convert h using 1; ring


/-- Literal full-plane physical normal coordinates; no phase division is used here. -/
def endPlaneForward (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) : Plane :=
  ![physicalTranslation m (endBox m hm a) 0+endClock m hm a q.1+
      strandSign (attachingSides a)*q.2,
    physicalTranslation m (endBox m hm a) 1+q.1]

def endPlaneInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Plane) : ℝ×ℝ :=
  (w 1-physicalTranslation m (endBox m hm a) 1,
   strandSign (attachingSides a)*(w 0-physicalTranslation m (endBox m hm a) 0-
     endClock m hm a (w 1-physicalTranslation m (endBox m hm a) 1)))

theorem endPlaneInverse_forward (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    endPlaneInverse m hm a (endPlaneForward m hm a q)=q := by
  apply Prod.ext
  · simp [endPlaneInverse,endPlaneForward]
  · simp only [endPlaneInverse,endPlaneForward,Matrix.cons_val_zero,Matrix.cons_val_one,
      add_sub_cancel_left]
    calc
      _=strandSign (attachingSides a)^2*q.2 := by ring
      _=q.2 := by rw [strandSign_sq,one_mul]

theorem endPlaneForward_inverse (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Plane) :
    endPlaneForward m hm a (endPlaneInverse m hm a w)=w := by
  ext k
  fin_cases k
  · change physicalTranslation m (endBox m hm a) 0+
      endClock m hm a (w 1-physicalTranslation m (endBox m hm a) 1)+
      strandSign (attachingSides a)*(strandSign (attachingSides a)*
        (w 0-physicalTranslation m (endBox m hm a) 0-
          endClock m hm a (w 1-physicalTranslation m (endBox m hm a) 1)))=w 0
    calc
      _=physicalTranslation m (endBox m hm a) 0+
        endClock m hm a (w 1-physicalTranslation m (endBox m hm a) 1)+
        strandSign (attachingSides a)^2*(w 0-physicalTranslation m (endBox m hm a) 0-
          endClock m hm a (w 1-physicalTranslation m (endBox m hm a) 1)) := by ring
      _=w 0 := by rw [strandSign_sq]; ring
  · simp [endPlaneForward,endPlaneInverse]

theorem endPlaneForward_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (endPlaneForward m hm a) := by
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact (contDiff_const.add ((endClock_smooth m hm a).comp contDiff_fst)).add
      (contDiff_const.mul contDiff_snd)
  · exact contDiff_const.add contDiff_fst

theorem endPlaneInverse_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (endPlaneInverse m hm a) :=
  ((contDiff_apply ℝ ℝ 1).sub contDiff_const).prodMk
    (contDiff_const.mul (((contDiff_apply ℝ ℝ 0).sub contDiff_const).sub
      ((endClock_smooth m hm a).comp ((contDiff_apply ℝ ℝ 1).sub contDiff_const))))

/-- Actual inverse and smoothness in both genuine native Euclidean/Pi models. -/
def endPlaneDiffeomorph (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (ℝ×ℝ)≃ₘ⟮𝓘(ℝ,ℝ×ℝ),𝓘(ℝ,Plane)⟯Plane where
  toEquiv :=
    {toFun:=endPlaneForward m hm a,invFun:=endPlaneInverse m hm a,
     left_inv:=endPlaneInverse_forward m hm a,right_inv:=endPlaneForward_inverse m hm a}
  contMDiff_toFun := (endPlaneForward_smooth m hm a).contMDiff
  contMDiff_invFun := (endPlaneInverse_smooth m hm a).contMDiff

/-- Literal proposed end coordinates; all geometric claims are restricted to the actual chart window. -/
def endCoordinates (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) : E2 :=
  boxPlanarInverse m (endBox m hm a) (endPlaneForward m hm a q)

theorem endCoordinates_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    endCoordinates m hm a q=WithLp.toLp 2
      ![endClock m hm a q.1+strandSign (attachingSides a)*q.2,
        q.1/cosineCoordinate m (endClock m hm a q.1+strandSign (attachingSides a)*q.2)] := by
  unfold endCoordinates boxPlanarInverse endPlaneForward
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have hX : physicalTranslation m (endBox m hm a) 0+endClock m hm a q.1+
      strandSign (attachingSides a)*q.2-physicalTranslation m (endBox m hm a) 0=
      endClock m hm a q.1+strandSign (attachingSides a)*q.2 := by ring
  have hY : physicalTranslation m (endBox m hm a) 1+q.1-
      physicalTranslation m (endBox m hm a) 1=q.1 := by ring
  rw [hX,hY]
  rfl

/-- The unchanged native Disk after the actual frozen four-port ambient diffeomorphism. -/
def flattenedDisk (m : ℕ) (hm : 0<m) : StandardDiskManifold.Disk→Space :=
  DoubleTwistSeifertPortFlattening.modifiedDisk m hm attachingSides 1

theorem flattenedDisk_isSmoothEmbedding (m : ℕ) (hm : 0<m) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (flattenedDisk m hm) :=
  DoubleTwistSeifertPortFlattening.modifiedDisk_isSmoothEmbedding m hm attachingSides 1

theorem flattenedDisk_boundary (m : ℕ) (hm : 0<m) (z : Circle) :
    flattenedDisk m hm (StandardDiskManifold.boundaryCircle z)=
      DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z :=
  DoubleTwistSeifertPortFlattening.modifiedDisk_boundary m hm attachingSides 1 z

theorem flattenedDisk_isCompact_range (m : ℕ) (hm : 0<m) :
    IsCompact (range (flattenedDisk m hm)) := by
  simpa only [image_univ] using isCompact_univ.image
    (flattenedDisk_isSmoothEmbedding m hm).isEmbedding.continuous

theorem exists_flattenedDisk_height_bound (m : ℕ) (hm : 0<m) :
    ∃M:ℝ,0<M ∧∀d:StandardDiskManifold.Disk,|flattenedDisk m hm d 2|≤M := by
  obtain ⟨M,hM,hbound⟩:=(flattenedDisk_isCompact_range m hm).isBounded.exists_pos_norm_le
  refine ⟨M,hM,fun d=>?_⟩
  have hc : |flattenedDisk m hm d 2|≤‖flattenedDisk m hm d‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (flattenedDisk m hm d) (2:Fin 3)
  exact hc.trans (hbound _ (mem_range_self d))


def lastLens (m : ℕ) (hm : 0<m) : Fin (2*m-1) := ⟨2*m-2,by omega⟩

def adjacentLens (m : ℕ) (hm : 0<m) (a : Fin 4) : LensIndex m :=
  (endBox m hm a,if attachingSides a=0 then lastLens m hm else ⟨0,by omega⟩)

def adjacentLensPort : Fin 4→Fin 2 := ![1,1,0,0]

theorem adjacentLens_root (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (DoubleTwistSeifertLensPortCharts.portIncoming m hm (adjacentLens m hm a) (adjacentLensPort a)).1.2=
      endRoot m hm a := by
  unfold DoubleTwistSeifertLensPortCharts.portIncoming
  rw [sourceSuccessor_smallCycleDart]
  rw [endRoot_eq_vector]
  fin_cases a <;> apply Fin.ext <;>
    norm_num [adjacentLens,endBox,endBox_eq_vector,attachingSides,adjacentLensPort,
      lastLens,leftHalf,rightHalf,lastHalf,zeroHalf,
      DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector] <;> omega

theorem adjacentLens_radius (m : ℕ) (hm : 0<m) (a : Fin 4) :
    DoubleTwistSeifertLensPortCharts.portRadius m hm (adjacentLens m hm a) (adjacentLensPort a)=
      endRadius m hm a := by
  change targetRadius m
    (DoubleTwistSeifertLensPortCharts.portIncoming m hm (adjacentLens m hm a) (adjacentLensPort a)).1.2=
      targetRadius m (endRoot m hm a)
  rw [adjacentLens_root]

/-- A literal point of the actual adjacent closed radial Disk, on its full cap boundary. -/
def adjacentCapDiskPoint (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) : StandardDiskManifold.Disk :=
  StandardDiskManifold.boundaryCircle
    (lensDirection m hm (adjacentLens m hm a).1 (adjacentLens m hm a).2
      (DoubleTwistSeifertLensPortCharts.portSource m hm (adjacentLens m hm a) (adjacentLensPort a) y))

theorem adjacentCapDiskPoint_planar (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) :
    lensPlanarDisk m hm (adjacentLens m hm a) (adjacentCapDiskPoint m hm a y)=
      DoubleTwistSeifertLensPortCharts.portCap m hm (adjacentLens m hm a) (adjacentLensPort a) y := by
  rw [adjacentCapDiskPoint,lensPlanarDisk_boundary_source]
  apply DoubleTwistSeifertLensPortCharts.portSource_cap
  unfold DoubleTwistSeifertLensPortCharts.portHalfWidth
  rw [adjacentLens_radius]
  exact hy

/-- Quantitative global full-cap gap obtained from an ACTUAL adjacent closed little Disk point.
No guessed bound G≥R/2 is used. -/
theorem endCap_gap_from_actual_lens (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) :
    footprintGap m hm≤capGap (endRadius m hm a) (endRadius m hm a/2) y := by
  let c:=adjacentLens m hm a
  let i:=adjacentLensPort a
  let e:=DoubleTwistSeifertLensPortCharts.portIncoming m hm c i
  have hGap:=footprintGap_le m hm c (adjacentCapDiskPoint m hm a y)
  change footprintGap m hm≤|cosineCoordinate m
    (lensPlanarDisk m hm c (adjacentCapDiskPoint m hm a y) 0-physicalTranslation m c.1 0)| at hGap
  rw [adjacentCapDiskPoint_planar m hm a y hy] at hGap
  have hR : targetRadius m e.1.2=endRadius m hm a := adjacentLens_radius m hm a
  have hsmall : |y|<2*targetRadius m e.1.2 := by rw [hR]; linarith [endRadius_pos m hm a]
  have hcos:=actualCap_cosine m e.1 (capForIncoming m e.1 e.2) y hsmall
  have hp : e.1.1=c.1 := DoubleTwistSeifertBandDomain.portIncoming_physical m hm c i
  change cosineCoordinate m
    (DoubleTwistSeifertLensPortCharts.portCap m hm c i y 0-physicalTranslation m e.1.1 0)=
      actualCapArgument m e.1 (capForIncoming m e.1 e.2) y at hcos
  rw [hp] at hcos
  have hab:=congrArg abs hcos
  rw [actualCapArgument_abs,hR] at hab
  rw [hab] at hGap
  exact hGap

theorem endCap_beta_zero (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) :
    splitBeta m hm (endClock m hm a y)=0 := by
  apply splitBeta_eq_zero
  have hg:=endCap_gap_from_actual_lens m hm a y hy
  have hsmall : |y|<2*endRadius m hm a := by linarith [endRadius_pos m hm a]
  change splitThreshold m hm≤|cosineCoordinate m (endClock m hm a y)|
  rw [endClock_cosine m hm a y hsmall,abs_of_pos
    (capGap_pos (endRadius m hm a) (endRadius m hm a/2) (by linarith [endRadius_pos m hm a]) y)]
  have hd:=splitThreshold_le_gap m hm
  linarith [footprintGap_pos m hm]



def endPhaseParameter (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) : ℝ :=
  endClock m hm a q.1+strandSign (attachingSides a)*q.2

theorem endPhaseParameter_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (endPhaseParameter m hm a) :=
  ((endClock_smooth m hm a).comp contDiff_fst).add (contDiff_const.mul contDiff_snd)

/-- The actual root chart and nonzero cosine are explicit source conditions. -/
def endChartWindow (m : ℕ) (hm : 0<m) (a : Fin 4) : Set (ℝ×ℝ) :=
  {q | |q.1|<2*endRadius m hm a ∧
    endPhaseParameter m hm a q∈(cosineChart m (endRoot m hm a)).source ∧
    cosineCoordinate m (endPhaseParameter m hm a q)≠0}

theorem endChartWindow_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsOpen (endChartWindow m hm a) := by
  have hS:=(endPhaseParameter_smooth m hm a).continuous
  have hC:=((cosineCoordinate_smooth m).comp (endPhaseParameter_smooth m hm a)).continuous
  exact (isOpen_lt continuous_fst.abs continuous_const).inter
    (((cosineChart m (endRoot m hm a)).open_source.preimage hS).inter
      (isOpen_ne_fun hC continuous_const))

private def endBaseDiffeomorph (m : ℕ) (hm : 0<m) (a : Fin 4) :
    PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (ℝ×ℝ) E2 ∞ :=
  (endPlaneDiffeomorph m hm a).toPartialDiffeomorph.trans (boxPlanarChart m (endBox m hm a)).symm

private theorem endBaseDiffeomorph_source (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (endBaseDiffeomorph m hm a).source=
      {q | cosineCoordinate m (endPhaseParameter m hm a q)≠0} := by
  ext q
  change (q∈univ ∧endPlaneForward m hm a q∈boxPlanarTarget m (endBox m hm a))↔_
  simp only [mem_univ,true_and,boxPlanarTarget,mem_ofPred_eq]
  have hX : endPlaneForward m hm a q 0-physicalTranslation m (endBox m hm a) 0=
      endPhaseParameter m hm a q := by simp only [endPlaneForward,Matrix.cons_val_zero,endPhaseParameter]; ring
  rw [hX]
  rfl

/-- Restriction preserves proved smoothness and true inverses; it introduces no chart certificate. -/
private def restrictEndDiffeomorph
    (D : PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (ℝ×ℝ) E2 ∞)
    (U : Set (ℝ×ℝ)) (hU : IsOpen U) :
    PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (ℝ×ℝ) E2 ∞ := by
  let e:=D.toOpenPartialHomeomorph.restrOpen U hU
  exact {
    toPartialEquiv:=e.toPartialEquiv
    open_source:=e.open_source
    open_target:=e.open_target
    contMDiffOn_toFun:=fun q hq=>(D.contMDiffOn_toFun q hq.1).mono (fun _ hy=>hy.1)
    contMDiffOn_invFun:=fun x hx=>(D.contMDiffOn_invFun x hx.1).mono (fun _ hy=>hy.1)}

/-- A genuine native end chart confined to the actual root source and cos≠0. -/
def rootEndCoordinateChart (m : ℕ) (hm : 0<m) (a : Fin 4) :
    PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (ℝ×ℝ) E2 ∞ :=
  restrictEndDiffeomorph (endBaseDiffeomorph m hm a) (endChartWindow m hm a) (endChartWindow_isOpen m hm a)

theorem rootEndCoordinateChart_source (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (rootEndCoordinateChart m hm a).source=endChartWindow m hm a := by
  ext q
  change (q∈(endBaseDiffeomorph m hm a).source ∧q∈endChartWindow m hm a)↔q∈endChartWindow m hm a
  rw [endBaseDiffeomorph_source]
  constructor
  · exact And.right
  · intro hq; exact ⟨hq.2.2,hq⟩

theorem rootEndCoordinateChart_apply (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    rootEndCoordinateChart m hm a q=endCoordinates m hm a q := rfl

theorem rootEndCoordinateChart_symm_apply (m : ℕ) (hm : 0<m) (a : Fin 4) (x : E2) :
    (rootEndCoordinateChart m hm a).symm x=
      endPlaneInverse m hm a (boxPlanarForward m (endBox m hm a) x) := rfl

theorem rootEndCoordinateChart_target (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (rootEndCoordinateChart m hm a).target=endCoordinates m hm a '' endChartWindow m hm a := by
  let e:=(rootEndCoordinateChart m hm a).toOpenPartialHomeomorph
  have h:=e.image_source_eq_target
  change (rootEndCoordinateChart m hm a) '' (rootEndCoordinateChart m hm a).source=
    (rootEndCoordinateChart m hm a).target at h
  rw [rootEndCoordinateChart_source] at h
  simpa only [rootEndCoordinateChart_apply] using h.symm

/-- Actual open real padding of a compact interval, constructed from the two endpoint neighbourhoods. -/
private theorem exists_interval_padding {U : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hab : a≤b) (hI : Icc a b⊆U) :
    ∃δ:ℝ,0<δ ∧Ioo (a-δ) (b+δ)⊆U := by
  obtain ⟨l,hl,hL⟩:=Metric.isOpen_iff.mp hU a (hI ⟨le_rfl,hab⟩)
  obtain ⟨r,hr,hR⟩:=Metric.isOpen_iff.mp hU b (hI ⟨hab,le_rfl⟩)
  refine ⟨min l r,lt_min hl hr,?_⟩
  intro y hy
  by_cases hyL : y<a
  · apply hL
    rw [Metric.mem_ball,Real.dist_eq]
    apply abs_lt.mpr
    constructor <;> linarith [hy.1,min_le_left l r]
  · by_cases hyR : b<y
    · apply hR
      rw [Metric.mem_ball,Real.dist_eq]
      apply abs_lt.mpr
      constructor <;> linarith [hy.2,min_le_right l r]
    · exact hI ⟨le_of_not_gt hyL,le_of_not_gt hyR⟩

/-- A TRUE open padded-y and signed-r rectangle around the ENTIRE closed global cap.
Its quantitative cosine gap is derived from the actual adjacent closed lens. -/
theorem exists_full_end_window (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ∃δ η:ℝ,0<δ ∧δ≤endRadius m hm a/4 ∧0<η ∧
      η≤DoubleTwistSeifertPortFlattening.commonWidth m hm attachingSides ∧
      ∀y r:ℝ, |y|<3*endRadius m hm a/2+δ →|r|<η →
        (y,r)∈endChartWindow m hm a ∧
        footprintGap m hm/2<cosineCoordinate m (endPhaseParameter m hm a (y,r)) ∧
        cosineCoordinate m (endPhaseParameter m hm a (y,r))<4*endRadius m hm a := by
  let R:=endRadius m hm a
  let A:=3*R/2
  let C : (ℝ×ℝ)→ℝ:=fun q=>cosineCoordinate m (endPhaseParameter m hm a q)
  let W : Set (ℝ×ℝ):=endChartWindow m hm a ∩
    {q | footprintGap m hm/2<C q ∧C q<4*R}
  have hR:=endRadius_pos m hm a
  have hC : Continuous C:=((cosineCoordinate_smooth m).comp (endPhaseParameter_smooth m hm a)).continuous
  have hW : IsOpen W:=(endChartWindow_isOpen m hm a).inter
    ((isOpen_lt continuous_const hC).inter (isOpen_lt hC continuous_const))
  have hsub : Icc (-A) A ×ˢ ({0}:Set ℝ)⊆W := by
    rintro ⟨y,r⟩ ⟨hy,hr⟩
    have he : r=0:=mem_singleton_iff.mp hr
    subst r
    have hyA : |y|≤A:=abs_le.mpr hy
    have hsmall : |y|<2*R:=by dsimp [A] at hyA; linarith
    have heC : C (y,0)=capGap R (R/2) y := by
      simpa only [C,endPhaseParameter,mul_zero,add_zero] using endClock_cosine m hm a y hsmall
    have hG0:=capGap_pos R (R/2) (by linarith) y
    have hg:=endCap_gap_from_actual_lens m hm a y hyA
    have hG:=capGap_window_bound R (R/2) hR (by linarith) (by linarith) y hsmall
    refine ⟨⟨hsmall,?_,?_⟩,?_,?_⟩
    · simpa only [endPhaseParameter,mul_zero,add_zero] using endClock_mem_source m hm a y
    · change C (y,0)≠0; rw [heC]; exact hG0.ne'
    · rw [heC]; linarith [footprintGap_pos m hm]
    · rw [heC]; linarith
  obtain ⟨U,V,hU,hV,hIU,h0V,hUV⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton hW hsub
  obtain ⟨δ0,hδ0,hpad⟩:=exists_interval_padding hU (by dsimp [A]; linarith) hIU
  obtain ⟨r0,hr0,hball⟩:=Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  let δ:=min δ0 (R/4)
  let η:=min r0 (DoubleTwistSeifertPortFlattening.commonWidth m hm attachingSides)
  have hδ : 0<δ:=lt_min hδ0 (by positivity)
  have hη : 0<η:=lt_min hr0 (DoubleTwistSeifertPortFlattening.commonWidth_pos m hm attachingSides)
  refine ⟨δ,η,hδ,min_le_right _ _,hη,min_le_right _ _,?_⟩
  intro y r hy hr
  change |y|<A+δ at hy
  have hδle : δ≤δ0:=min_le_left _ _
  have hclose:=abs_lt.mp hy
  have hyU : y∈U := hpad ⟨by linarith [hclose.1],by linarith [hclose.2]⟩
  have hrV : r∈V := hball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hr.trans_le (min_le_left _ _))
  exact hUV ⟨hyU,hrV⟩


def fullEndYPad (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ :=
  (exists_full_end_window m hm a).choose
def fullEndRWidth (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ :=
  (exists_full_end_window m hm a).choose_spec.choose

theorem fullEndWindow_spec (m : ℕ) (hm : 0<m) (a : Fin 4) :
    0<fullEndYPad m hm a ∧ fullEndYPad m hm a≤endRadius m hm a/4 ∧
    0<fullEndRWidth m hm a ∧
    fullEndRWidth m hm a≤DoubleTwistSeifertPortFlattening.commonWidth m hm attachingSides ∧
    ∀y r:ℝ, |y|<3*endRadius m hm a/2+fullEndYPad m hm a →
      |r|<fullEndRWidth m hm a →
      (y,r)∈endChartWindow m hm a ∧
      footprintGap m hm/2<cosineCoordinate m (endPhaseParameter m hm a (y,r)) ∧
      cosineCoordinate m (endPhaseParameter m hm a (y,r))<4*endRadius m hm a :=
  (exists_full_end_window m hm a).choose_spec.choose_spec

def endRectangle (m : ℕ) (hm : 0<m) (a : Fin 4) : Set (ℝ×ℝ) :=
  Ioo (-(3*endRadius m hm a/2+fullEndYPad m hm a/2))
    (3*endRadius m hm a/2+fullEndYPad m hm a/2) ×ˢ
    Ioo (-(fullEndRWidth m hm a/2)) (fullEndRWidth m hm a/2)

def closedEndRectangle (m : ℕ) (hm : 0<m) (a : Fin 4) : Set (ℝ×ℝ) :=
  Icc (-(3*endRadius m hm a/2+fullEndYPad m hm a/2))
    (3*endRadius m hm a/2+fullEndYPad m hm a/2) ×ˢ
    Icc (-(fullEndRWidth m hm a/2)) (fullEndRWidth m hm a/2)

theorem endRectangle_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsOpen (endRectangle m hm a) := isOpen_Ioo.prod isOpen_Ioo
theorem closedEndRectangle_isCompact (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsCompact (closedEndRectangle m hm a) := isCompact_Icc.prod isCompact_Icc

theorem endRectangle_subset_closed (m : ℕ) (hm : 0<m) (a : Fin 4) :
    endRectangle m hm a⊆closedEndRectangle m hm a :=
  fun _ hq=>⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩

theorem closedEndRectangle_valid (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) :
    q∈endChartWindow m hm a ∧
      footprintGap m hm/2<cosineCoordinate m (endPhaseParameter m hm a q) ∧
      cosineCoordinate m (endPhaseParameter m hm a q)<4*endRadius m hm a := by
  have hs:=fullEndWindow_spec m hm a
  have hy:=abs_le.mpr hq.1
  have hr:=abs_le.mpr hq.2
  exact hs.2.2.2.2 q.1 q.2 (by linarith [hs.1]) (by linarith [hs.2.2.1])

/-- A true OPEN full-cap chart, with its closure inside the actual nonzero root window. -/
def endCoordinateChart (m : ℕ) (hm : 0<m) (a : Fin 4) :
    PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (ℝ×ℝ) E2 ∞ :=
  restrictEndDiffeomorph (rootEndCoordinateChart m hm a) (endRectangle m hm a) (endRectangle_isOpen m hm a)

theorem endCoordinateChart_source (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (endCoordinateChart m hm a).source=endRectangle m hm a := by
  ext q
  change (q∈(rootEndCoordinateChart m hm a).source ∧q∈endRectangle m hm a)↔q∈endRectangle m hm a
  rw [rootEndCoordinateChart_source]
  constructor
  · exact And.right
  · intro hq
    exact ⟨(closedEndRectangle_valid m hm a q (endRectangle_subset_closed m hm a hq)).1,hq⟩

theorem endCoordinateChart_apply (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    endCoordinateChart m hm a q=endCoordinates m hm a q := rfl

theorem closedEndRectangle_beta_zero (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) : splitBeta m hm (endCoordinates m hm a q 0)=0 := by
  have hc:=closedEndRectangle_valid m hm a q hq
  have hg0 : 0<footprintGap m hm/2 := by have hg:=footprintGap_pos m hm; positivity
  have hc0 : 0<cosineCoordinate m (endPhaseParameter m hm a q):=hg0.trans hc.2.1
  apply splitBeta_eq_zero
  have hS : endCoordinates m hm a q 0=endPhaseParameter m hm a q := by
    rw [endCoordinates_formula]; rfl
  rw [hS]
  change splitThreshold m hm≤|cosineCoordinate m (endPhaseParameter m hm a q)|
  rw [abs_of_pos hc0]
  have hδ:=splitThreshold_le_gap m hm
  linarith [footprintGap_pos m hm]

/-- The radius comparison follows from a real adjacent closed Disk point at y=0. -/
theorem footprintGap_le_endRadius_half (m : ℕ) (hm : 0<m) (a : Fin 4) :
    footprintGap m hm≤endRadius m hm a/2 := by
  have h:=endCap_gap_from_actual_lens m hm a 0 (by rw [abs_zero]; linarith [endRadius_pos m hm a])
  rw [capGap_zero _ _ (by linarith [endRadius_pos m hm a])] at h
  exact h

theorem footprintGap_le_firstRadius_half (m : ℕ) (hm : 0<m) :
    footprintGap m hm≤firstRadius m hm/2 := by
  have h:=footprintGap_le_endRadius_half m hm 1
  change footprintGap m hm≤targetRadius m (endRoot m hm 1)/2 at h
  rw [endRoot_eq_vector] at h
  exact h

theorem footprintGap_le_lastRadius_half (m : ℕ) (hm : 0<m) :
    footprintGap m hm≤lastRadius m hm/2 := by
  have h:=footprintGap_le_endRadius_half m hm 0
  change footprintGap m hm≤targetRadius m (endRoot m hm 0)/2 at h
  rw [endRoot_eq_vector] at h
  exact h

private theorem endInverse_of_cosine (m : ℕ) (hm : 0<m) (a : Fin 4) (s : ℝ)
    (hs : s∈(cosineChart m (endRoot m hm a)).source)
    (hc0 : 0<cosineCoordinate m s) (hc : cosineCoordinate m s<4*endRadius m hm a) :
    actualInverse m (endRoot m hm a) (cosineCoordinate m s)=s := by
  have hab : |cosineCoordinate m s|≤4*targetRadius m (endRoot m hm a) := by
    rw [abs_of_pos hc0]; exact hc.le
  unfold actualInverse
  rw [safeClamp_identity _ (targetRadius_pos m (endRoot m hm a)) _ hab]
  simpa only [cosineChart_apply] using (cosineChart m (endRoot m hm a)).left_inv hs

private theorem endInverse_comparison (m : ℕ) (hm : 0<m) (a : Fin 4) (s t : ℝ)
    (hs : s∈(cosineChart m (endRoot m hm a)).source)
    (ht : 0<t) (hct : t<cosineCoordinate m s)
    (hc : cosineCoordinate m s<4*endRadius m hm a) :
    0<strandSign (attachingSides a)*(s-actualInverse m (endRoot m hm a) t) := by
  have hc0:=ht.trans hct
  have hInv:=endInverse_of_cosine m hm a s hs hc0 hc
  have htI : t∈Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)) := by
    change t∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    constructor <;> linarith [endRadius_pos m hm a]
  have hcI : cosineCoordinate m s∈Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)) := by
    change cosineCoordinate m s∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    constructor <;> linarith [endRadius_pos m hm a]
  have hmono:=normalizedInverse_strictMonoOn m (endRoot m hm a) htI hcI hct
  dsimp [normalizedInverse] at hmono
  rw [hInv,endSlope_eq] at hmono
  by_contra hn
  have hn' : strandSign (attachingSides a)*(s-actualInverse m (endRoot m hm a) t)≤0:=le_of_not_gt hn
  have hp:=mul_nonpos_of_nonneg_of_nonpos (show 0≤2*Real.pi by positivity) hn'
  have he : (2*Real.pi)*(strandSign (attachingSides a)*(s-actualInverse m (endRoot m hm a) t))=
      (2*Real.pi*strandSign (attachingSides a))*s-
        (2*Real.pi*strandSign (attachingSides a))*actualInverse m (endRoot m hm a) t := by ring
  rw [he] at hp
  exact not_lt_of_ge hp (sub_pos.mpr hmono)

def firstGapClock (m : ℕ) (hm : 0<m) : ℝ :=
  actualInverse m (zeroHalf m hm) (footprintGap m hm/2)
def lastGapClock (m : ℕ) (hm : 0<m) : ℝ :=
  actualInverse m (lastHalf m hm) (footprintGap m hm/2)

theorem closedEndRectangle_clock_gap (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) :
    endPhaseParameter m hm a q<firstGapClock m hm ∨
      lastGapClock m hm<endPhaseParameter m hm a q := by
  have hc:=closedEndRectangle_valid m hm a q hq
  have h:=endInverse_comparison m hm a _ (footprintGap m hm/2)
    hc.1.2.1 (by have hg:=footprintGap_pos m hm; positivity) hc.2.1 hc.2.2
  rw [endRoot_eq_vector] at h
  fin_cases a
  · right; dsimp [attachingSides,strandSign,lastGapClock] at h ⊢; linarith
  · left; dsimp [attachingSides,strandSign,firstGapClock] at h ⊢; linarith
  · left; dsimp [attachingSides,strandSign,firstGapClock] at h ⊢; linarith
  · right; dsimp [attachingSides,strandSign,lastGapClock] at h ⊢; linarith




theorem firstGapClock_lt_first (m : ℕ) (hm : 0<m) : firstGapClock m hm<firstClock m hm := by
  let t:=footprintGap m hm/2
  have ht : 0<t:=by have hg:=footprintGap_pos m hm; dsimp [t]; positivity
  have htSmall : |t|<4*targetRadius m (zeroHalf m hm) := by
    rw [abs_of_pos ht]; change footprintGap m hm/2<4*firstRadius m hm
    linarith [footprintGap_le_firstRadius_half m hm,firstRadius_pos m hm]
  have hprod:=actualInverse_sub_root_product_pos m (zeroHalf m hm) t htSmall ht.ne'
  have hslope : cosineSlope m (zeroHalf m hm)<0 := by simp [cosineSlope,zeroHalf]; positivity
  by_contra hn
  have hn' : 0≤actualInverse m (zeroHalf m hm) t-rootParameter m (zeroHalf m hm) :=
    sub_nonneg.mpr (le_of_not_gt hn)
  exact not_lt_of_ge
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hslope.le hn') ht.le) hprod

theorem last_lt_lastGapClock (m : ℕ) (hm : 0<m) : lastClock m hm<lastGapClock m hm := by
  let t:=footprintGap m hm/2
  have ht : 0<t:=by have hg:=footprintGap_pos m hm; dsimp [t]; positivity
  have htSmall : |t|<4*targetRadius m (lastHalf m hm) := by
    rw [abs_of_pos ht]; change footprintGap m hm/2<4*lastRadius m hm
    linarith [footprintGap_le_lastRadius_half m hm,lastRadius_pos m hm]
  have hprod:=actualInverse_sub_root_product_pos m (lastHalf m hm) t htSmall ht.ne'
  have hparity : (2*m-1)%2=1 := by omega
  have hslope : 0<cosineSlope m (lastHalf m hm) := by simp [cosineSlope,lastHalf,hparity]; positivity
  by_contra hn
  have hn' : actualInverse m (lastHalf m hm) t-rootParameter m (lastHalf m hm)≤0 :=
    sub_nonpos.mpr (le_of_not_gt hn)
  exact not_lt_of_ge
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hslope.le hn') ht.le) hprod

def leftZeroCut (m : ℕ) (hm : 0<m) : ℝ := (firstGapClock m hm+firstClock m hm)/2
def rightZeroCut (m : ℕ) (hm : 0<m) : ℝ := (lastClock m hm+lastGapClock m hm)/2

theorem leftZeroCut_bounds (m : ℕ) (hm : 0<m) :
    firstGapClock m hm<leftZeroCut m hm ∧leftZeroCut m hm<firstClock m hm := by
  dsimp [leftZeroCut]; constructor <;> linarith [firstGapClock_lt_first m hm]

theorem rightZeroCut_bounds (m : ℕ) (hm : 0<m) :
    lastClock m hm<rightZeroCut m hm ∧rightZeroCut m hm<lastGapClock m hm := by
  dsimp [rightZeroCut]; constructor <;> linarith [last_lt_lastGapClock m hm]

theorem firstClock_lt_lastClock (m : ℕ) (hm : 0<m) : firstClock m hm<lastClock m hm := by
  have hm1 : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
  rw [firstClock_eq,lastClock_eq]
  linarith

/-- Actual smooth profile with genuine end zero plateaus and root-to-root H plateau.
Low-ramp avoidance is not assumed. -/
def carrierHeight (m : ℕ) (hm : 0<m) (H s : ℝ) : ℝ :=
  H*Real.smoothTransition ((s-leftZeroCut m hm)/(firstClock m hm-leftZeroCut m hm))*
    Real.smoothTransition ((rightZeroCut m hm-s)/(rightZeroCut m hm-lastClock m hm))

theorem carrierHeight_smooth (m : ℕ) (hm : 0<m) (H : ℝ) :
    ContDiff ℝ ∞ (carrierHeight m hm H) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem carrierHeight_zero_left (m : ℕ) (hm : 0<m) (H s : ℝ)
    (hs : s≤leftZeroCut m hm) : carrierHeight m hm H s=0 := by
  have ht : Real.smoothTransition ((s-leftZeroCut m hm)/(firstClock m hm-leftZeroCut m hm))=0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr (leftZeroCut_bounds m hm).2).le)
  rw [carrierHeight,ht]
  ring

theorem carrierHeight_zero_right (m : ℕ) (hm : 0<m) (H s : ℝ)
    (hs : rightZeroCut m hm≤s) : carrierHeight m hm H s=0 := by
  have ht : Real.smoothTransition ((rightZeroCut m hm-s)/(rightZeroCut m hm-lastClock m hm))=0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr (rightZeroCut_bounds m hm).1).le)
  rw [carrierHeight,ht]
  ring

theorem carrierHeight_eq_H (m : ℕ) (hm : 0<m) (H s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) : carrierHeight m hm H s=H := by
  have hL : 1≤(s-leftZeroCut m hm)/(firstClock m hm-leftZeroCut m hm) :=
    (le_div_iff₀ (sub_pos.mpr (leftZeroCut_bounds m hm).2)).mpr (by linarith [hs.1])
  have hR : 1≤(rightZeroCut m hm-s)/(rightZeroCut m hm-lastClock m hm) :=
    (le_div_iff₀ (sub_pos.mpr (rightZeroCut_bounds m hm).1)).mpr (by linarith [hs.2])
  rw [carrierHeight,Real.smoothTransition.one_of_one_le hL,Real.smoothTransition.one_of_one_le hR]
  ring

theorem carrierHeight_nonneg_le (m : ℕ) (hm : 0<m) (H : ℝ) (hH : 0≤H) (s : ℝ) :
    carrierHeight m hm H s∈Icc 0 H := by
  let L:=Real.smoothTransition ((s-leftZeroCut m hm)/(firstClock m hm-leftZeroCut m hm))
  let R:=Real.smoothTransition ((rightZeroCut m hm-s)/(rightZeroCut m hm-lastClock m hm))
  have hL0 : 0≤L:=Real.smoothTransition.nonneg _
  have hR0 : 0≤R:=Real.smoothTransition.nonneg _
  have hL1 : L≤1:=Real.smoothTransition.le_one _
  have hR1 : R≤1:=Real.smoothTransition.le_one _
  exact ⟨mul_nonneg (mul_nonneg hH hL0) hR0,
    (mul_le_of_le_one_right (mul_nonneg hH hL0) hR1).trans (mul_le_of_le_one_right hH hL1)⟩

theorem closedEndRectangle_height_zero (m : ℕ) (hm : 0<m) (H : ℝ) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) :
    carrierHeight m hm H (endPhaseParameter m hm a q)=0 := by
  rcases closedEndRectangle_clock_gap m hm a q hq with hL | hR
  · exact carrierHeight_zero_left m hm H _ (hL.trans (leftZeroCut_bounds m hm).1).le
  · exact carrierHeight_zero_right m hm H _ ((rightZeroCut_bounds m hm).2.trans hR).le

theorem wholeLens_clock_between (m : ℕ) (hm : 0<m) (c : LensIndex m)
    (d : StandardDiskManifold.Disk) :
    (lensBandSourcePoint m hm c d) 0∈Ioo (firstClock m hm) (lastClock m hm) := by
  have hx:=lensPlanarDisk_axial_bounds m hm c d
  have hj0:=Nat.cast_nonneg (α:=ℝ) c.2.val
  have hj : (c.2.val:ℝ)+2≤2*(m:ℝ) := by
    exact_mod_cast (show c.2.val+2≤2*m from by have h:=c.2.isLt; omega)
  rw [firstClock_eq,lastClock_eq]
  change 1/2<lensPlanarDisk m hm c d 0-physicalTranslation m c.1 0 ∧
    lensPlanarDisk m hm c d 0-physicalTranslation m c.1 0<2*(m:ℝ)-1/2
  constructor <;> linarith [hx.1,hx.2]

theorem wholeLens_source_space (m : ℕ) (hm : 0<m) (H : ℝ) (c : LensIndex m)
    (d : StandardDiskManifold.Disk) :
    lensBandSourcePoint m hm c d∈trimmedBandSource m hm ∧
    familyRibbon m hm c.1 (carrierHeight m hm H) (lensBandSourcePoint m hm c d)=lensSpaceDisk m hm c H d := by
  refine ⟨wholeLens_source_retained m hm c d,?_⟩
  have hc:=wholeLens_clock_between m hm c d
  have hb:=carrierHeight_eq_H m hm H _ ⟨hc.1.le,hc.2.le⟩
  rw [←lensBandSourcePoint_space m hm c H d]
  ext k
  fin_cases k
  · rfl
  · rfl
  · change physicalTranslation m c.1 2+
      (carrierHeight m hm H (lensBandSourcePoint m hm c d 0)+
        lensBandSourcePoint m hm c d 1*(splitBeta m hm (lensBandSourcePoint m hm c d 0)*
          Real.sin (fullPhase m (lensBandSourcePoint m hm c d 0))))=
        physicalTranslation m c.1 2+(H+
        lensBandSourcePoint m hm c d 1*(splitBeta m hm (lensBandSourcePoint m hm c d 0)*
          Real.sin (fullPhase m (lensBandSourcePoint m hm c d 0))))
    rw [hb]

def trimmedBand (m : ℕ) (hm : 0<m) (p : Fin 2) (H : ℝ) :
    ↥(trimmedBandSource m hm)→Space :=
  fun x=>familyRibbon m hm p (carrierHeight m hm H) x.val

/-- Genuine topology only: the source can cusp and is not a native compact handle. -/
theorem trimmedBand_isEmbedding (m : ℕ) (hm : 0<m) (p : Fin 2) (H : ℝ) :
    IsEmbedding (trimmedBand m hm p H) :=
  (familyRibbon_isSmoothEmbedding m hm p _ (carrierHeight_smooth m hm H)).isEmbedding.comp
    Topology.IsEmbedding.subtypeVal

/-- Literal finite carrier; compactness does not assert a globally embedded surface. -/
def candidateCarrier (m : ℕ) (hm : 0<m) (H : ℝ) : Set Space :=
  range (flattenedDisk m hm) ∪
    ⋃p:Fin 2, familyRibbon m hm p (carrierHeight m hm H) '' trimmedBandSource m hm

theorem candidateCarrier_isCompact (m : ℕ) (hm : 0<m) (H : ℝ) :
    IsCompact (candidateCarrier m hm H) :=
  (flattenedDisk_isCompact_range m hm).union (isCompact_iUnion (fun p:Fin 2=>
    (trimmedBandSource_isCompact m hm).image (familyRibbon_smooth m hm p _
      (carrierHeight_smooth m hm H)).continuous))



theorem endCoordinates_phase (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    endCoordinates m hm a q 0=endPhaseParameter m hm a q := by
  rw [endCoordinates_formula]; rfl

theorem endCoordinates_forward (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) :
    boxPlanarForward m (endBox m hm a) (endCoordinates m hm a q)=endPlaneForward m hm a q := by
  have hc:=(closedEndRectangle_valid m hm a q hq).1.2.2
  have hb : q∈(endBaseDiffeomorph m hm a).source := by rw [endBaseDiffeomorph_source]; exact hc
  change q∈univ ∧endPlaneForward m hm a q∈boxPlanarTarget m (endBox m hm a) at hb
  exact (boxPlanarChart m (endBox m hm a)).right_inv hb.2

theorem endPlaneForward_projection_frame (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) (z : ℝ) :
    endPlaneForward m hm a q=PlanarLift.projection
      (DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z]) := by
  ext k
  fin_cases k
  · change physicalTranslation m (endBox m hm a) 0+endClock m hm a q.1+
      strandSign (attachingSides a)*q.2=
      DoubleTwistSeifertGlobalPortSources.portX m hm a q.1+strandSign (attachingSides a)*q.2
    unfold endClock
    ring
  · rfl

/-- Literal whole 2D spatial matching after BOTH beta and b plateaus were actually proved. -/
theorem actual_two_dimensional_port_match (m : ℕ) (hm : 0<m) (H : ℝ)
    (a : Fin 4) (q : ℝ×ℝ) (hq : q∈closedEndRectangle m hm a) :
    familyRibbon m hm (endBox m hm a) (carrierHeight m hm H) (endCoordinates m hm a q)=
      DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,0] := by
  have hproj:=familyRibbon_projection m hm (endBox m hm a) (carrierHeight m hm H) (endCoordinates m hm a q)
  rw [endCoordinates_forward m hm a q hq,endPlaneForward_projection_frame m hm a q 0] at hproj
  have hβ:=closedEndRectangle_beta_zero m hm a q hq
  have hb:=closedEndRectangle_height_zero m hm H a q hq
  rw [←endCoordinates_phase m hm a q] at hb
  ext k
  fin_cases k
  · exact congrArg (fun w:KnotHolonomy.Unknotting.DiagramEquivalence.Plane=>w 0) hproj
  · exact congrArg (fun w:Plane=>w 1) hproj
  · change physicalTranslation m (endBox m hm a) 2+
      (carrierHeight m hm H (endCoordinates m hm a q 0)+
       endCoordinates m hm a q 1*(splitBeta m hm (endCoordinates m hm a q 0)*
          Real.sin (fullPhase m (endCoordinates m hm a q 0))))=0
    rw [physicalTranslation_height,hβ,hb]
    ring

theorem endCoordinateChart_space_match (m : ℕ) (hm : 0<m) (H : ℝ)
    (a : Fin 4) (q : ℝ×ℝ) (hq : q∈(endCoordinateChart m hm a).source) :
    familyRibbon m hm (endBox m hm a) (carrierHeight m hm H) (endCoordinateChart m hm a q)=
      DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,0] := by
  rw [endCoordinateChart_source] at hq
  exact actual_two_dimensional_port_match m hm H a q (endRectangle_subset_closed m hm a hq)

private theorem endCoord_s_y (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    HasDerivAt (fun y=>endCoordinates m hm a (y,q.2) 0) (deriv (endClock m hm a) q.1) q.1 := by
  have he : (fun y=>endCoordinates m hm a (y,q.2) 0)=
      (fun y=>endClock m hm a y+strandSign (attachingSides a)*q.2) := by
    funext y; rw [endCoordinates_formula]; rfl
  rw [he]
  exact (((endClock_smooth m hm a).differentiable (by simp) q.1).hasDerivAt).add_const _

private theorem endPhase_r (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    HasDerivAt (fun r=>endPhaseParameter m hm a (q.1,r)) (strandSign (attachingSides a)) q.2 := by
  convert! (((hasDerivAt_id q.2).const_mul (strandSign (attachingSides a))).const_add
    (endClock m hm a q.1)) using 1
  simp

private theorem endCoord_s_r (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) :
    HasDerivAt (fun r=>endCoordinates m hm a (q.1,r) 0) (strandSign (attachingSides a)) q.2 := by
  convert! endPhase_r m hm a q using 1
  funext r; rw [endCoordinates_formula]; rfl

private theorem endCoord_u_y (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hc : cosineCoordinate m (endPhaseParameter m hm a q)≠0) :
    HasDerivAt (fun y=>endCoordinates m hm a (y,q.2) 1)
      ((1*cosineCoordinate m (endPhaseParameter m hm a q)-
        q.1*(deriv (cosineCoordinate m) (endPhaseParameter m hm a q)*deriv (endClock m hm a) q.1))/
        (cosineCoordinate m (endPhaseParameter m hm a q))^2) q.1 := by
  have hS : HasDerivAt (fun y=>endPhaseParameter m hm a (y,q.2))
      (deriv (endClock m hm a) q.1) q.1 :=
    by
      change HasDerivAt (fun y=>endClock m hm a y+strandSign (attachingSides a)*q.2) _ _
      exact (((endClock_smooth m hm a).differentiable (by simp) q.1).hasDerivAt).add_const _
  have hC:=(((cosineCoordinate_smooth m).differentiable (by simp) (endPhaseParameter m hm a q)).hasDerivAt).comp q.1 hS
  convert! (hasDerivAt_id q.1).div hC hc using 1
  funext y; rw [endCoordinates_formula]; rfl

private theorem endCoord_u_r (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hc : cosineCoordinate m (endPhaseParameter m hm a q)≠0) :
    HasDerivAt (fun r=>endCoordinates m hm a (q.1,r) 1)
      ((0*cosineCoordinate m (endPhaseParameter m hm a q)-
        q.1*(deriv (cosineCoordinate m) (endPhaseParameter m hm a q)*strandSign (attachingSides a)))/
        (cosineCoordinate m (endPhaseParameter m hm a q))^2) q.2 := by
  have hC:=(((cosineCoordinate_smooth m).differentiable (by simp) (endPhaseParameter m hm a q)).hasDerivAt).comp
    q.2 (endPhase_r m hm a q)
  convert! (hasDerivAt_const q.2 q.1).div hC hc using 1
  funext r; rw [endCoordinates_formula]; rfl

/-- Actual raw(y,r) Jacobian; native(r,y) changes its sign. -/
def endCoordinateJacobian (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ) : ℝ :=
  deriv (fun y=>endCoordinates m hm a (y,q.2) 0) q.1*
    deriv (fun r=>endCoordinates m hm a (q.1,r) 1) q.2-
  deriv (fun r=>endCoordinates m hm a (q.1,r) 0) q.2*
    deriv (fun y=>endCoordinates m hm a (y,q.2) 1) q.1

theorem endCoordinateJacobian_eq (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) :
    endCoordinateJacobian m hm a q=
      -strandSign (attachingSides a)/cosineCoordinate m (endPhaseParameter m hm a q) := by
  have hc:=(closedEndRectangle_valid m hm a q hq).1.2.2
  rw [endCoordinateJacobian,(endCoord_s_y m hm a q).deriv,(endCoord_s_r m hm a q).deriv,
    (endCoord_u_y m hm a q hc).deriv,(endCoord_u_r m hm a q hc).deriv]
  field_simp [hc]
  ring


open DoubleTwistSeifertPortFlattening DoubleTwistSeifertGlobalPortSeparation DoubleTwistSeifertGlobalPortSources

def flatPortData (m : ℕ) (hm : 0<m) (a : Fin 4) := selectedPortData m hm attachingSides a

def nativePortPatch (m : ℕ) (hm : 0<m) (a : Fin 4) (Ω : Set (ℝ×ℝ)) : Set StandardDiskManifold.Disk :=
  collarToDisk m hm a '' {q : ↥(collarSource m hm a) |
    (q:ℝ×ℝ)∈(flatPortData m hm a).e.source ∧ (flatPortData m hm a).e (q:ℝ×ℝ)∈Ω}

theorem nativePortPatch_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) (Ω : Set (ℝ×ℝ)) (hΩ : IsOpen Ω) :
    IsOpen (nativePortPatch m hm a Ω) := by
  apply (collarToDisk_isOpenEmbedding m hm a).isOpenMap
  exact (((flatPortData m hm a).e.continuousOn.isOpen_inter_preimage
    (flatPortData m hm a).e.open_source hΩ).preimage continuous_subtype_val)

private theorem commonPoint_mem_nativePatch (m : ℕ) (hm : 0<m) (a : Fin 4)
    (Ω : Set (ℝ×ℝ)) (q : ↥(commonHalfStrip m hm attachingSides a)) (hq : (q:ℝ×ℝ)∈Ω) :
    commonDiskPoint m hm attachingSides a q ∈ nativePortPatch m hm a Ω := by
  let P:=flatPortData m hm a
  have ht : (q:ℝ×ℝ)∈targetRectangle P := halfStrip_subset_target P (commonHalfStrip_subset m hm attachingSides a q.property)
  have hg:=inverse_mem_graphSource P q ht
  have hv:=(P.projection_inverse q ht).2.2.2.mpr q.property.2.1
  let u : ↥(collarSource m hm a):=⟨P.e.symm q,hg.1,hv,hg.2.2⟩
  refine ⟨u,⟨(P.projection_inverse q ht).1,?_⟩,?_⟩
  · change P.e (P.e.symm q)∈Ω
    rw [P.e.right_inv (P.target_subset ht)]
    exact hq
  · apply Subtype.ext
    rfl

private theorem nativePatch_decode (m : ℕ) (hm : 0<m) (a : Fin 4)
    (Ω : Set (ℝ×ℝ)) (hΩ : Ω⊆targetRectangle (flatPortData m hm a))
    (hstrip : ∀q∈Ω, q.1∈Icc (capLower m hm a) (capUpper m hm a) ∧q.2≤commonWidth m hm attachingSides)
    (d : StandardDiskManifold.Disk) (hd : d∈nativePortPatch m hm a Ω) :
    ∃q : ↥(commonHalfStrip m hm attachingSides a), (q:ℝ×ℝ)∈Ω ∧
      d=commonDiskPoint m hm attachingSides a q := by
  rcases hd with ⟨u,hu,rfl⟩
  let P:=flatPortData m hm a
  let q:=P.e (u:ℝ×ℝ)
  have ht : q∈targetRectangle P := hΩ hu.2
  have hi : P.e.symm q=(u:ℝ×ℝ) := P.e.left_inv hu.1
  have hv : 0≤q.2 := (P.projection_inverse q ht).2.2.2.mp (by rw [hi]; exact u.property.2.1)
  have hs : q∈commonHalfStrip m hm attachingSides a := ⟨(hstrip q hu.2).1,hv,(hstrip q hu.2).2⟩
  refine ⟨⟨q,hs⟩,hu.2,?_⟩
  apply Subtype.ext
  change sourceCollar m hm a (u:ℝ×ℝ)=sourceCollar m hm a (P.e.symm q)
  rw [hi]

def portPatchWidth (m : ℕ) (hm : 0<m) : ℝ := commonWidth m hm attachingSides/4

theorem portPatchWidth_pos (m : ℕ) (hm : 0<m) : 0<portPatchWidth m hm := by
  unfold portPatchWidth
  exact div_pos (commonWidth_pos m hm attachingSides) (by norm_num)

def largePortRectangle (m : ℕ) (hm : 0<m) (a : Fin 4) : Set (ℝ×ℝ) :=
  Ioo (-(endRadius m hm a+endRadius m hm a/4)) (endRadius m hm a+endRadius m hm a/4) ×ˢ
    Ioo (-portPatchWidth m hm) (portPatchWidth m hm)

def smallPortRectangle (m : ℕ) (hm : 0<m) (a : Fin 4) : Set (ℝ×ℝ) :=
  Ioo (-(endRadius m hm a+endRadius m hm a/8)) (endRadius m hm a+endRadius m hm a/8) ×ˢ
    Ioo (-(portPatchWidth m hm/2)) (portPatchWidth m hm/2)

def smallPortCompact (m : ℕ) (hm : 0<m) (a : Fin 4) : Set (ℝ×ℝ) :=
  Icc (-(endRadius m hm a+endRadius m hm a/8)) (endRadius m hm a+endRadius m hm a/8) ×ˢ
    Icc 0 (portPatchWidth m hm/2)

private theorem largePortRectangle_target (m : ℕ) (hm : 0<m) (a : Fin 4) :
    largePortRectangle m hm a⊆targetRectangle (flatPortData m hm a) := by
  intro q hq
  let P:=flatPortData m hm a
  have hR:=endRadius_pos m hm a
  have hw:=portPatchWidth_pos m hm
  have hbase : ((0:ℝ),portPatchWidth m hm)∈halfStrip P := by
    refine ⟨?_,?_,?_⟩
    · change -(3*endRadius m hm a/2)≤0 ∧0≤3*endRadius m hm a/2
      constructor <;> linarith
    · exact hw.le
    · have he:=commonWidth_le m hm attachingSides a
      change commonWidth m hm attachingSides≤P.shearData.R/2 at he
      change commonWidth m hm attachingSides/4≤_
      linarith [commonWidth_pos m hm attachingSides]
  have hη:=(halfStrip_subset_target P hbase).2.2
  change (q.1∈Ioo P.c P.d) ∧q.2∈Ioo (-P.η) P.η
  have hc:=P.c_cap
  have hd:=P.d_cap
  change P.c< -(3*endRadius m hm a/2) at hc
  change 3*endRadius m hm a/2<P.d at hd
  rcases hq with ⟨hy,hr⟩
  constructor <;> constructor <;> linarith [hy.1,hy.2,hr.1,hr.2]

private theorem largePortRectangle_strip (m : ℕ) (hm : 0<m) (a : Fin 4)
    (q : ℝ×ℝ) (hq : q∈largePortRectangle m hm a) :
    q.1∈Icc (capLower m hm a) (capUpper m hm a) ∧q.2≤commonWidth m hm attachingSides := by
  have hR:=endRadius_pos m hm a
  have hw:=commonWidth_pos m hm attachingSides
  change (-(3*endRadius m hm a/2)≤q.1 ∧q.1≤3*endRadius m hm a/2) ∧q.2≤_
  rcases hq with ⟨hy,hr⟩
  constructor
  · constructor <;> linarith [hy.1,hy.2]
  · have hru:=hr.2
    change q.2<commonWidth m hm attachingSides/4 at hru
    linarith

private theorem smallPortCompact_subset_large (m : ℕ) (hm : 0<m) (a : Fin 4) :
    smallPortCompact m hm a⊆largePortRectangle m hm a := by
  intro q hq
  have hR:=endRadius_pos m hm a
  have hw:=portPatchWidth_pos m hm
  rcases hq with ⟨hy,hr⟩
  constructor <;> constructor <;> linarith [hy.1,hy.2,hr.1,hr.2]

private theorem smallPortRectangle_subset_large (m : ℕ) (hm : 0<m) (a : Fin 4) :
    smallPortRectangle m hm a⊆largePortRectangle m hm a := by
  intro q hq
  have hR:=endRadius_pos m hm a
  have hw:=portPatchWidth_pos m hm
  rcases hq with ⟨hy,hr⟩
  constructor <;> constructor <;> linarith [hy.1,hy.2,hr.1,hr.2]

def largeNativePortPatch (m : ℕ) (hm : 0<m) (a : Fin 4) := nativePortPatch m hm a (largePortRectangle m hm a)
def smallNativePortPatch (m : ℕ) (hm : 0<m) (a : Fin 4) := nativePortPatch m hm a (smallPortRectangle m hm a)

theorem largeNativePortPatch_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : IsOpen (largeNativePortPatch m hm a) :=
  nativePortPatch_isOpen m hm a _ (isOpen_Ioo.prod isOpen_Ioo)

theorem smallNativePortPatch_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : IsOpen (smallNativePortPatch m hm a) :=
  nativePortPatch_isOpen m hm a _ (isOpen_Ioo.prod isOpen_Ioo)

theorem largeNativePortPatch_decode (m : ℕ) (hm : 0<m) (a : Fin 4)
    (d : StandardDiskManifold.Disk) (hd : d∈largeNativePortPatch m hm a) :
    ∃q : ↥(commonHalfStrip m hm attachingSides a), (q:ℝ×ℝ)∈largePortRectangle m hm a ∧
      d=commonDiskPoint m hm attachingSides a q ∧
      flattenedDisk m hm d=DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![(q:ℝ×ℝ).1,(q:ℝ×ℝ).2,0] := by
  obtain ⟨q,hq,rfl⟩:=nativePatch_decode m hm a _ (largePortRectangle_target m hm a) (largePortRectangle_strip m hm a) d hd
  exact ⟨q,hq,rfl,modifiedDisk_flat_commonHalfStrip m hm attachingSides a q⟩

private def compactPortPoint (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ↥(smallPortCompact m hm a)) : StandardDiskManifold.Disk :=
  commonDiskPoint m hm attachingSides a ⟨q,by
    have h:=largePortRectangle_strip m hm a q (smallPortCompact_subset_large m hm a q.property)
    exact ⟨h.1,q.property.2.1,h.2⟩⟩

private theorem compactPortPoint_continuous (m : ℕ) (hm : 0<m) (a : Fin 4) :
    Continuous (compactPortPoint m hm a) := by
  apply Continuous.subtype_mk
  exact ((sourcePoint_smooth (flatPortData m hm a)).continuousOn.comp_continuous continuous_subtype_val
    (fun q=>largePortRectangle_target m hm a (smallPortCompact_subset_large m hm a q.property)))

theorem closure_smallNativePortPatch_subset_large (m : ℕ) (hm : 0<m) (a : Fin 4) :
    closure (smallNativePortPatch m hm a)⊆largeNativePortPatch m hm a := by
  let K:=range (compactPortPoint m hm a)
  have hK : IsCompact K := by
    have hc : IsCompact (smallPortCompact m hm a) := isCompact_Icc.prod isCompact_Icc
    let : CompactSpace ↥(smallPortCompact m hm a):=isCompact_iff_compactSpace.mp hc
    simpa only [image_univ] using isCompact_univ.image (compactPortPoint_continuous m hm a)
  have hsmall : smallNativePortPatch m hm a⊆K := by
    intro d hd
    obtain ⟨q,hq,he⟩:=nativePatch_decode m hm a _
      ((smallPortRectangle_subset_large m hm a).trans (largePortRectangle_target m hm a))
      (fun q hq=>largePortRectangle_strip m hm a q (smallPortRectangle_subset_large m hm a hq)) d hd
    have hs : (q:ℝ×ℝ)∈smallPortCompact m hm a :=
      ⟨⟨hq.1.1.le,hq.1.2.le⟩,q.property.2.1,hq.2.2.le⟩
    refine ⟨⟨q,hs⟩,?_⟩
    exact he.symm
  have hlarge : K⊆largeNativePortPatch m hm a := by
    rintro d ⟨q,rfl⟩
    exact commonPoint_mem_nativePatch m hm a _ _ (smallPortCompact_subset_large m hm a q.property)
  exact (closure_minimal hsmall hK.isClosed).trans hlarge


def portAxisInterval (m : ℕ) (hm : 0<m) (a : Fin 4) : Set ℝ :=
  Icc (-(endRadius m hm a+endRadius m hm a/16)) (endRadius m hm a+endRadius m hm a/16)

def flatPortAxis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) : Space :=
  DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,0,0]

private theorem axis_commonStrip (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈portAxisInterval m hm a) : (y,(0:ℝ))∈commonHalfStrip m hm attachingSides a := by
  have hR:=endRadius_pos m hm a
  have hw:=commonWidth_pos m hm attachingSides
  change (-(3*endRadius m hm a/2)≤y ∧y≤3*endRadius m hm a/2) ∧0≤0 ∧0≤_
  exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,le_rfl,hw.le⟩

def nativeAxisPoint (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) (hy : y∈portAxisInterval m hm a) :
    StandardDiskManifold.Disk := commonDiskPoint m hm attachingSides a ⟨(y,0),axis_commonStrip m hm a y hy⟩

theorem nativeAxisPoint_mem_smallPatch (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈portAxisInterval m hm a) : nativeAxisPoint m hm a y hy∈smallNativePortPatch m hm a := by
  apply commonPoint_mem_nativePatch
  have hR:=endRadius_pos m hm a
  have hw:=portPatchWidth_pos m hm
  change (-(endRadius m hm a+endRadius m hm a/8)<y ∧y<endRadius m hm a+endRadius m hm a/8) ∧
    -(portPatchWidth m hm/2)<0 ∧0<portPatchWidth m hm/2
  exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,by linarith,by linarith⟩

theorem nativeAxisPoint_flattened (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈portAxisInterval m hm a) : flattenedDisk m hm (nativeAxisPoint m hm a y hy)=flatPortAxis m hm a y :=
  modifiedDisk_flat_commonHalfStrip m hm attachingSides a _

def flatAxisAnchor (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Space :=
  flatPortAxis m hm a '' portAxisInterval m hm a

theorem flatAxisAnchor_isCompact (m : ℕ) (hm : 0<m) (a : Fin 4) : IsCompact (flatAxisAnchor m hm a) := by
  apply isCompact_Icc.image
  exact (DoubleTwistSeifertGlobalPortSources.frame_smooth m hm a (attachingSides a)).continuous.comp
    (by apply continuous_pi; intro i; fin_cases i; exact continuous_id; exact continuous_const; exact continuous_const)

def farNativePortSource (m : ℕ) (hm : 0<m) (a : Fin 4) : Set StandardDiskManifold.Disk :=
  (smallNativePortPatch m hm a)ᶜ

def farFlattenedPortImage (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Space :=
  flattenedDisk m hm '' farNativePortSource m hm a

theorem farNativePortSource_isCompact (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsCompact (farNativePortSource m hm a) := (smallNativePortPatch_isOpen m hm a).isClosed_compl.isCompact

theorem farFlattenedPortImage_isCompact (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsCompact (farFlattenedPortImage m hm a) :=
  (farNativePortSource_isCompact m hm a).image (flattenedDisk_isSmoothEmbedding m hm).isEmbedding.continuous

theorem flatAxisAnchor_disjoint_farImage (m : ℕ) (hm : 0<m) (a : Fin 4) :
    Disjoint (flatAxisAnchor m hm a) (farFlattenedPortImage m hm a) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨y,hy,he⟩ ⟨d,hd,hde⟩
  have hsame : nativeAxisPoint m hm a y hy=d :=
    (flattenedDisk_isSmoothEmbedding m hm).isEmbedding.injective
      ((nativeAxisPoint_flattened m hm a y hy).trans (he.trans hde.symm))
  exact hd (hsame ▸ nativeAxisPoint_mem_smallPatch m hm a y hy)

theorem exists_flatPortGap (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ∃g:ℝ,0<g ∧Disjoint (Metric.cthickening g (flatAxisAnchor m hm a))
      (Metric.cthickening g (farFlattenedPortImage m hm a)) :=
  (flatAxisAnchor_disjoint_farImage m hm a).exists_cthickenings
    (flatAxisAnchor_isCompact m hm a) (farFlattenedPortImage_isCompact m hm a).isClosed

def flatPortGap (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ := (exists_flatPortGap m hm a).choose

theorem flatPortGap_spec (m : ℕ) (hm : 0<m) (a : Fin 4) :
    0<flatPortGap m hm a ∧Disjoint (Metric.cthickening (flatPortGap m hm a) (flatAxisAnchor m hm a))
      (Metric.cthickening (flatPortGap m hm a) (farFlattenedPortImage m hm a)) :=
  (exists_flatPortGap m hm a).choose_spec

def actualPortTubeRadius (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ :=
  min (flatPortGap m hm a/4) (min (portPatchWidth m hm/4) (fullEndRWidth m hm a/4))

theorem actualPortTubeRadius_pos (m : ℕ) (hm : 0<m) (a : Fin 4) : 0<actualPortTubeRadius m hm a := by
  unfold actualPortTubeRadius
  exact lt_min (div_pos (flatPortGap_spec m hm a).1 (by norm_num))
    (lt_min (div_pos (portPatchWidth_pos m hm) (by norm_num)) (div_pos (fullEndWindow_spec m hm a).2.2.1 (by norm_num)))

theorem actualPortTubeRadius_le (m : ℕ) (hm : 0<m) (a : Fin 4) :
    actualPortTubeRadius m hm a≤flatPortGap m hm a/4 ∧
    actualPortTubeRadius m hm a≤portPatchWidth m hm/4 ∧
    actualPortTubeRadius m hm a≤fullEndRWidth m hm a/4 := by
  exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩

private theorem portFrame_dist_axis_le (m : ℕ) (hm : 0<m) (a : Fin 4) (y r z : ℝ) :
    dist (DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,z])
      (flatPortAxis m hm a y)≤|r|+|z| := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · fin_cases a <;> simp [DoubleTwistSeifertGlobalPortSources.frame,flatPortAxis,attachingSides,strandSign,Real.norm_eq_abs]
  · simpa [DoubleTwistSeifertGlobalPortSources.frame,flatPortAxis] using add_nonneg (abs_nonneg r) (abs_nonneg z)
  · simp [DoubleTwistSeifertGlobalPortSources.frame,flatPortAxis]

/-- Whole unchanged native Disk, not merely its boundary or a supplied local image. The y interval is genuinely open past both core endpoints. -/
theorem flattenedDisk_whole_port_range_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (y r z : ℝ)
    (hy : |y|<endRadius m hm a+endRadius m hm a/16)
    (hr : |r|<actualPortTubeRadius m hm a) (hz : |z|<actualPortTubeRadius m hm a) :
    DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,z]∈range (flattenedDisk m hm) ↔
      z=0 ∧0≤r := by
  have hyI : y∈portAxisInterval m hm a := ⟨(abs_lt.mp hy).1.le,(abs_lt.mp hy).2.le⟩
  have hR:=endRadius_pos m hm a
  have hw:=portPatchWidth_pos m hm
  have hη:=actualPortTubeRadius_le m hm a
  constructor
  · rintro ⟨d,hd⟩
    have hs : d∈smallNativePortPatch m hm a := by
      by_contra hn
      have hfar : DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,z]∈farFlattenedPortImage m hm a := ⟨d,hn,hd⟩
      have haxis : flatPortAxis m hm a y∈flatAxisAnchor m hm a := ⟨y,hyI,rfl⟩
      have hdist : dist (DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,z]) (flatPortAxis m hm a y)≤flatPortGap m hm a := by
        have he:=portFrame_dist_axis_le m hm a y r z
        linarith [hr,hz,hη.1,(flatPortGap_spec m hm a).1]
      exact Set.disjoint_left.mp (flatPortGap_spec m hm a).2
        (Metric.mem_cthickening_of_dist_le _ _ _ _ haxis hdist)
        (Metric.mem_cthickening_of_dist_le _ _ _ _ hfar (by simp [le_of_lt (flatPortGap_spec m hm a).1]))
    have hl : d∈largeNativePortPatch m hm a :=
      closure_smallNativePortPatch_subset_large m hm a (subset_closure hs)
    obtain ⟨q,hq,he,hflat⟩:=largeNativePortPatch_decode m hm a d hl
    have hf:=congrArg (DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a)) (hd.symm.trans hflat)
    simp only [DoubleTwistSeifertGlobalPortSources.frameInverse_frame] at hf
    have hyq:=congrArg (fun p:Space=>p 0) hf
    have hrq:=congrArg (fun p:Space=>p 1) hf
    have hzq:=congrArg (fun p:Space=>p 2) hf
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hyq hrq hzq
    exact ⟨hzq,hrq ▸ q.property.2.1⟩
  · rintro ⟨rfl,hr0⟩
    have hq : (y,r)∈commonHalfStrip m hm attachingSides a := by
      refine ⟨?_,hr0,?_⟩
      · change -(3*endRadius m hm a/2)≤y ∧y≤3*endRadius m hm a/2
        constructor <;> linarith [(abs_lt.mp hy).1,(abs_lt.mp hy).2]
      · have he:=le_abs_self r
        unfold portPatchWidth at hη
        linarith [hr,hη.2.1]
    exact ⟨commonDiskPoint m hm attachingSides a ⟨(y,r),hq⟩,modifiedDisk_flat_commonHalfStrip m hm attachingSides a _⟩


private theorem tube_endRectangle (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|<endRadius m hm a+endRadius m hm a/16)
    (hr : |r|<actualPortTubeRadius m hm a) : (y,r)∈endRectangle m hm a := by
  have hR:=endRadius_pos m hm a
  have hδ:=(fullEndWindow_spec m hm a).1
  have hη:=(fullEndWindow_spec m hm a).2.2.1
  have he:=(actualPortTubeRadius_le m hm a).2.2
  change (-(3*endRadius m hm a/2+fullEndYPad m hm a/2)<y ∧
    y<3*endRadius m hm a/2+fullEndYPad m hm a/2) ∧
    -(fullEndRWidth m hm a/2)<r ∧r<fullEndRWidth m hm a/2
  constructor <;> constructor <;> linarith [(abs_lt.mp hy).1,(abs_lt.mp hy).2,(abs_lt.mp hr).1,(abs_lt.mp hr).2]

private theorem endCosine_order_nonpos (m : ℕ) (hm : 0<m) (a : Fin 4) (s t : ℝ)
    (hs : s∈(cosineChart m (endRoot m hm a)).source) (hc0 : 0<cosineCoordinate m s)
    (hc : cosineCoordinate m s<4*endRadius m hm a) (ht0 : 0<t) (ht : t<4*endRadius m hm a) :
    strandSign (attachingSides a)*(s-actualInverse m (endRoot m hm a) t)≤0 ↔cosineCoordinate m s≤t := by
  have hInv:=endInverse_of_cosine m hm a s hs hc0 hc
  have htI : t∈Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)) := by
    change t∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    constructor <;> linarith [endRadius_pos m hm a]
  have hcI : cosineCoordinate m s∈Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)) := by
    change cosineCoordinate m s∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    constructor <;> linarith [endRadius_pos m hm a]
  have he:=(normalizedInverse_strictMonoOn m (endRoot m hm a)).le_iff_le hcI htI
  dsimp [normalizedInverse] at he
  rw [hInv,endSlope_eq] at he
  have hpi : 0<2*Real.pi := by positivity
  constructor
  · intro h
    apply he.mp
    have hh:=mul_nonpos_of_nonneg_of_nonpos hpi.le h
    nlinarith
  · intro h
    have hh:=he.mpr h
    nlinarith

private theorem endCosine_order_nonneg (m : ℕ) (hm : 0<m) (a : Fin 4) (s t : ℝ)
    (hs : s∈(cosineChart m (endRoot m hm a)).source) (hc0 : 0<cosineCoordinate m s)
    (hc : cosineCoordinate m s<4*endRadius m hm a) (ht0 : 0<t) (ht : t<4*endRadius m hm a) :
    0≤strandSign (attachingSides a)*(s-actualInverse m (endRoot m hm a) t) ↔t≤cosineCoordinate m s := by
  have hInv:=endInverse_of_cosine m hm a s hs hc0 hc
  have htI : t∈Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)) := by
    change t∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    constructor <;> linarith [endRadius_pos m hm a]
  have hcI : cosineCoordinate m s∈Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)) := by
    change cosineCoordinate m s∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    constructor <;> linarith [endRadius_pos m hm a]
  have he:=(normalizedInverse_strictMonoOn m (endRoot m hm a)).le_iff_le htI hcI
  dsimp [normalizedInverse] at he
  rw [hInv,endSlope_eq] at he
  have hpi : 0<2*Real.pi := by positivity
  constructor
  · intro h
    apply he.mp
    have hh:=mul_nonneg hpi.le h
    nlinarith
  · intro h
    have hh:=he.mpr h
    nlinarith

theorem endDiskSide_cosine_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) :
    0≤q.2 ↔capGap (endRadius m hm a) (endRadius m hm a/2) q.1≤cosineCoordinate m (endPhaseParameter m hm a q) := by
  have hc:=closedEndRectangle_valid m hm a q hq
  have hR:=endRadius_pos m hm a
  have hy : |q.1|<2*endRadius m hm a := hc.1.1
  have hG:=capGap_window_bound (endRadius m hm a) (endRadius m hm a/2) hR (by linarith) (by linarith) q.1 hy
  have hG0:=capGap_pos (endRadius m hm a) (endRadius m hm a/2) (by linarith) q.1
  have he:=endCosine_order_nonneg m hm a (endPhaseParameter m hm a q) _ hc.1.2.1
    (by have hg:=footprintGap_pos m hm; linarith [hc.2.1]) hc.2.2 hG0 (by linarith)
  rw [←endClock_formula] at he
  have hs : strandSign (attachingSides a)*(endPhaseParameter m hm a q-endClock m hm a q.1)=q.2 := by
    fin_cases a <;> simp [endPhaseParameter,attachingSides,strandSign]
  rw [hs] at he
  exact he

private theorem capGap_core_lt_A (R : ℝ) (hR : 0<R) (y : ℝ) (hy : |y|≤R) : capGap R (R/2) y<3*R/2 := by
  have hs:=capGap_sq R (R/2) (by linarith) y
  have hb:=capBump_le_one R y
  have hG:=capGap_pos R (R/2) (by linarith) y
  change capGap R (R/2) y^2=y^2+(R/2)^2*capBump R y at hs
  have hys : y^2≤R^2 := by
    have hh:=mul_nonneg (sub_nonneg.mpr hy) (add_nonneg hR.le (abs_nonneg y))
    nlinarith [sq_abs y]
  have hbs:=mul_le_mul_of_nonneg_left hb (sq_nonneg (R/2))
  nlinarith


theorem endRadius_eq_vector (m : ℕ) (hm : 0<m) (a : Fin 4) :
    endRadius m hm a=(![lastRadius m hm,firstRadius m hm,firstRadius m hm,lastRadius m hm] : Fin 4→ℝ) a := by
  unfold endRadius DoubleTwistSeifertGlobalPortSources.portRadius
  rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
  fin_cases a <;> rfl

private theorem first_lt_last (m : ℕ) (hm : 0<m) : firstClock m hm<lastClock m hm := by
  have h1 : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m from hm)
  rw [firstClock_eq,lastClock_eq]
  linarith

private theorem endPhase_outward (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) :
    0<strandSign (attachingSides a)*(endPhaseParameter m hm a q-rootParameter m (endRoot m hm a)) := by
  have hc:=closedEndRectangle_valid m hm a q hq
  have hc0 : 0<cosineCoordinate m (endPhaseParameter m hm a q) := by
    have hg:=footprintGap_pos m hm
    linarith [hc.2.1]
  have hInv:=endInverse_of_cosine m hm a _ hc.1.2.1 hc0 hc.2.2
  have hsmall : |cosineCoordinate m (endPhaseParameter m hm a q)|<4*targetRadius m (endRoot m hm a) := by
    rw [abs_of_pos hc0]
    exact hc.2.2
  have he:=actualInverse_sub_root_product_pos m (endRoot m hm a) _ hsmall hc0.ne'
  rw [hInv,endSlope_eq] at he
  have hpi:=Real.pi_pos
  by_contra hn
  have hn':=le_of_not_gt hn
  have hp:=mul_nonpos_of_nonpos_of_nonneg hn' hc0.le
  have hp':=mul_nonpos_of_nonneg_of_nonpos (show 0≤2*Real.pi by positivity) hp
  apply not_lt_of_ge hp'
  convert he using 1; ring

private theorem endCoordinates_physicalY (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) : physicalY m (endCoordinates m hm a q)=q.1 := by
  have hc:=(closedEndRectangle_valid m hm a q hq).1.2.2
  rw [physicalY,endCoordinates_formula]
  change (q.1/cosineCoordinate m (endPhaseParameter m hm a q))*cosineCoordinate m (endPhaseParameter m hm a q)=q.1
  exact div_mul_cancel₀ _ hc

private theorem endCoordinates_clock_bounds (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) : -1<endCoordinates m hm a q 0 ∧endCoordinates m hm a q 0<width m-1 := by
  have hs:=cosineChart_source_range m (endRoot m hm a) (closedEndRectangle_valid m hm a q hq).1.2.1
  have h1 : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m from hm)
  rw [endCoordinates_formula]
  change -1<endPhaseParameter m hm a q ∧endPhaseParameter m hm a q<width m-1
  rw [endRoot_eq_vector] at hs
  fin_cases a
  all_goals
    change rootParameter m _-1/4<endPhaseParameter m hm _ q ∧endPhaseParameter m hm _ q<rootParameter m _+1/4 at hs
    norm_num [rootParameter,lastHalf,zeroHalf,Nat.cast_sub (show 1≤2*m by omega)] at hs
    dsimp [width]
    constructor <;> linarith [hs.1,hs.2]

private theorem endCoordinates_box_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) :
    endCoordinates m hm a q∈boxBandSource m ↔|q.1|≤cosineCoordinate m (endPhaseParameter m hm a q) := by
  have hc:=closedEndRectangle_valid m hm a q hq
  have hc0 : 0<cosineCoordinate m (endPhaseParameter m hm a q) := by
    have hg:=footprintGap_pos m hm
    linarith [hc.2.1]
  have hs:=endCoordinates_clock_bounds m hm a q hq
  change (endCoordinates m hm a q 0∈Icc (-1) (width m-1) ∧|endCoordinates m hm a q 1|≤1)↔_
  rw [and_iff_right ⟨hs.1.le,hs.2.le⟩,endCoordinates_formula]
  change |q.1/cosineCoordinate m (endPhaseParameter m hm a q)|≤1↔_
  rw [abs_div,abs_of_pos hc0,div_le_iff₀ hc0,one_mul]

private theorem endCoordinates_clockStrip_of_core (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) (hy : |q.1|≤endRadius m hm a)
    (hG : cosineCoordinate m (endPhaseParameter m hm a q)≤capGap (endRadius m hm a) (endRadius m hm a/2) q.1) :
    endCoordinates m hm a q∈trimClockStrip m hm := by
  have hc:=closedEndRectangle_valid m hm a q hq
  have hR:=endRadius_pos m hm a
  have hc0 : 0<cosineCoordinate m (endPhaseParameter m hm a q) := by
    have hg:=footprintGap_pos m hm
    linarith [hc.2.1]
  have he:=endCosine_order_nonpos m hm a (endPhaseParameter m hm a q) (3*endRadius m hm a/2)
    hc.1.2.1 hc0 hc.2.2 (by linarith) (by linarith)
  have hn:=he.mpr (hG.trans (capGap_core_lt_A _ hR _ hy).le)
  have ho:=endPhase_outward m hm a q hq
  have hfl:=first_lt_last m hm
  have hL:=coarseLower_lt_first m hm
  have hU:=last_lt_coarseUpper m hm
  rw [endRoot_eq_vector] at hn ho
  rw [endRadius_eq_vector] at hn
  change coarseLower m hm≤endCoordinates m hm a q 0 ∧endCoordinates m hm a q 0≤coarseUpper m hm
  rw [endCoordinates_phase]
  generalize hs : endPhaseParameter m hm a q=s at hn ho ⊢
  fin_cases a
  all_goals
    norm_num [attachingSides,strandSign] at hn ho
    dsimp [coarseLower,coarseUpper,firstRadius,lastRadius] at hn
    change rootParameter m (zeroHalf m hm)<rootParameter m (lastHalf m hm) at hfl
    change actualInverse m (zeroHalf m hm) (3*targetRadius m (zeroHalf m hm)/2)<rootParameter m (zeroHalf m hm) at hL
    change rootParameter m (lastHalf m hm)<actualInverse m (lastHalf m hm) (3*targetRadius m (lastHalf m hm)/2) at hU
    change actualInverse m (zeroHalf m hm) (3*targetRadius m (zeroHalf m hm)/2)≤_ ∧
      _≤actualInverse m (lastHalf m hm) (3*targetRadius m (lastHalf m hm)/2)
    constructor <;> linarith



/-- Literal compact-trim source classification on the actual root-confined two-sided end rectangle. -/
theorem endCoordinates_trim_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) :
    endCoordinates m hm a q∈trimmedBandSource m hm ↔
      |q.1|≤endRadius m hm a ∧|q.1|≤cosineCoordinate m (endPhaseParameter m hm a q) ∧
      cosineCoordinate m (endPhaseParameter m hm a q)≤capGap (endRadius m hm a) (endRadius m hm a/2) q.1 := by
  have hY:=endCoordinates_physicalY m hm a q hq
  have hphase:=endCoordinates_phase m hm a q
  have ho:=endPhase_outward m hm a q hq
  have hfl:=first_lt_last m hm
  rw [endRoot_eq_vector] at ho
  constructor
  · intro hx
    have hb:=(endCoordinates_box_iff m hm a q hq).mp hx.1.1.1
    have hfirst:=hx.1.2
    have hlast:=hx.2
    change firstClock m hm≤endCoordinates m hm a q 0 ∨
      |physicalY m (endCoordinates m hm a q)|≤firstRadius m hm ∧
      cosineCoordinate m (endCoordinates m hm a q 0)≤capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m (endCoordinates m hm a q)) at hfirst
    change endCoordinates m hm a q 0≤lastClock m hm ∨
      |physicalY m (endCoordinates m hm a q)|≤lastRadius m hm ∧
      cosineCoordinate m (endCoordinates m hm a q 0)≤capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m (endCoordinates m hm a q)) at hlast
    rw [hY,hphase] at hfirst hlast
    rw [endRadius_eq_vector]
    fin_cases a
    · norm_num [attachingSides,strandSign] at ho
      change lastClock m hm<endPhaseParameter m hm 0 q at ho
      have h:=hlast.resolve_left (not_le.mpr ho)
      change |q.1|≤lastRadius m hm ∧|q.1|≤cosineCoordinate m (endPhaseParameter m hm 0 q) ∧cosineCoordinate m (endPhaseParameter m hm 0 q)≤capGap (lastRadius m hm) (lastRadius m hm/2) q.1
      exact ⟨h.1,hb,h.2⟩
    · norm_num [attachingSides,strandSign] at ho
      change endPhaseParameter m hm 1 q<firstClock m hm at ho
      have h:=hfirst.resolve_left (not_le.mpr ho)
      change |q.1|≤firstRadius m hm ∧|q.1|≤cosineCoordinate m (endPhaseParameter m hm 1 q) ∧cosineCoordinate m (endPhaseParameter m hm 1 q)≤capGap (firstRadius m hm) (firstRadius m hm/2) q.1
      exact ⟨h.1,hb,h.2⟩
    · norm_num [attachingSides,strandSign] at ho
      change endPhaseParameter m hm 2 q<firstClock m hm at ho
      have h:=hfirst.resolve_left (not_le.mpr ho)
      change |q.1|≤firstRadius m hm ∧|q.1|≤cosineCoordinate m (endPhaseParameter m hm 2 q) ∧cosineCoordinate m (endPhaseParameter m hm 2 q)≤capGap (firstRadius m hm) (firstRadius m hm/2) q.1
      exact ⟨h.1,hb,h.2⟩
    · norm_num [attachingSides,strandSign] at ho
      change lastClock m hm<endPhaseParameter m hm 3 q at ho
      have h:=hlast.resolve_left (not_le.mpr ho)
      change |q.1|≤lastRadius m hm ∧|q.1|≤cosineCoordinate m (endPhaseParameter m hm 3 q) ∧cosineCoordinate m (endPhaseParameter m hm 3 q)≤capGap (lastRadius m hm) (lastRadius m hm/2) q.1
      exact ⟨h.1,hb,h.2⟩
  · rintro ⟨hy,hb,hG⟩
    have hbox:=(endCoordinates_box_iff m hm a q hq).mpr hb
    have hstrip:=endCoordinates_clockStrip_of_core m hm a q hq hy hG
    rw [endRadius_eq_vector] at hy hG
    refine ⟨⟨⟨hbox,hstrip⟩,?_⟩,?_⟩
    · change firstClock m hm≤endCoordinates m hm a q 0 ∨
        |physicalY m (endCoordinates m hm a q)|≤firstRadius m hm ∧
        cosineCoordinate m (endCoordinates m hm a q 0)≤capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m (endCoordinates m hm a q))
      rw [hY,hphase]
      fin_cases a
      · left
        norm_num [attachingSides,strandSign] at ho
        change lastClock m hm<endPhaseParameter m hm 0 q at ho
        change firstClock m hm≤endPhaseParameter m hm 0 q
        exact hfl.le.trans ho.le
      · right
        change |q.1|≤firstRadius m hm at hy
        change cosineCoordinate m (endPhaseParameter m hm 1 q)≤capGap (firstRadius m hm) (firstRadius m hm/2) q.1 at hG
        exact ⟨hy,hG⟩
      · right
        change |q.1|≤firstRadius m hm at hy
        change cosineCoordinate m (endPhaseParameter m hm 2 q)≤capGap (firstRadius m hm) (firstRadius m hm/2) q.1 at hG
        exact ⟨hy,hG⟩
      · left
        norm_num [attachingSides,strandSign] at ho
        change lastClock m hm<endPhaseParameter m hm 3 q at ho
        change firstClock m hm≤endPhaseParameter m hm 3 q
        exact hfl.le.trans ho.le
    · change endCoordinates m hm a q 0≤lastClock m hm ∨
        |physicalY m (endCoordinates m hm a q)|≤lastRadius m hm ∧
        cosineCoordinate m (endCoordinates m hm a q 0)≤capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m (endCoordinates m hm a q))
      rw [hY,hphase]
      fin_cases a
      · right
        change |q.1|≤lastRadius m hm at hy
        change cosineCoordinate m (endPhaseParameter m hm 0 q)≤capGap (lastRadius m hm) (lastRadius m hm/2) q.1 at hG
        exact ⟨hy,hG⟩
      · left
        norm_num [attachingSides,strandSign] at ho
        change endPhaseParameter m hm 1 q<firstClock m hm at ho
        change endPhaseParameter m hm 1 q≤lastClock m hm
        exact ho.le.trans hfl.le
      · left
        norm_num [attachingSides,strandSign] at ho
        change endPhaseParameter m hm 2 q<firstClock m hm at ho
        change endPhaseParameter m hm 2 q≤lastClock m hm
        exact ho.le.trans hfl.le
      · right
        change |q.1|≤lastRadius m hm at hy
        change cosineCoordinate m (endPhaseParameter m hm 3 q)≤capGap (lastRadius m hm) (lastRadius m hm/2) q.1 at hG
        exact ⟨hy,hG⟩



private theorem physicalBox_unique_of_clocks (m : ℕ) (p p' : Fin 2) (s t : ℝ)
    (hs : s∈Icc (-1) (width m-1)) (ht : t∈Ioo (-1) (width m-1))
    (he : physicalTranslation m p 0+s=physicalTranslation m p' 0+t) : p=p' := by
  fin_cases p <;>fin_cases p'
  · rfl
  · simp [physicalTranslation] at he
    linarith [hs.2,ht.1]
  · simp [physicalTranslation] at he
    linarith [hs.1,ht.2]
  · rfl

private theorem ribbon_port_source_unique (m : ℕ) (hm : 0<m) (H : ℝ) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) (z : ℝ) (p : Fin 2) (x : E2) (hx : x∈trimmedBandSource m hm)
    (he : familyRibbon m hm p (carrierHeight m hm H) x=
      DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z]) :
    p=endBox m hm a ∧x=endCoordinates m hm a q ∧z=0 := by
  have hpr : boxPlanarForward m p x=endPlaneForward m hm a q :=
    (familyRibbon_projection m hm p _ x).symm.trans
      ((congrArg PlanarLift.projection he).trans (endPlaneForward_projection_frame m hm a q z).symm)
  have hxfirst:=congrArg (fun w:KnotHolonomy.Unknotting.DiagramEquivalence.Plane=>w 0) hpr
  change physicalTranslation m p 0+x 0=physicalTranslation m (endBox m hm a) 0+
    endClock m hm a q.1+strandSign (attachingSides a)*q.2 at hxfirst
  have he0 : physicalTranslation m p 0+x 0=physicalTranslation m (endBox m hm a) 0+endPhaseParameter m hm a q := by
    unfold endPhaseParameter
    linarith
  have hS:=endCoordinates_clock_bounds m hm a q hq
  rw [endCoordinates_phase] at hS
  have hp:=physicalBox_unique_of_clocks m p (endBox m hm a) _ _
    (trimmedBandSource_subset_boxBand m hm hx).1 hS he0
  subst p
  have hx0 : x 0=endPhaseParameter m hm a q := by linarith
  have hc:=(closedEndRectangle_valid m hm a q hq).1.2.2
  have hxs : x∈(boxPlanarChart m (endBox m hm a)).source := by
    change cosineCoordinate m (x 0)≠0
    rw [hx0]
    exact hc
  have hcs : endCoordinates m hm a q∈(boxPlanarChart m (endBox m hm a)).source := by
    change cosineCoordinate m (endCoordinates m hm a q 0)≠0
    rw [endCoordinates_phase]
    exact hc
  have hinv:=congrArg (boxPlanarChart m (endBox m hm a)).symm (hpr.trans (endCoordinates_forward m hm a q hq).symm)
  change (boxPlanarChart m (endBox m hm a)).symm ((boxPlanarChart m (endBox m hm a)) x)=
    (boxPlanarChart m (endBox m hm a)).symm ((boxPlanarChart m (endBox m hm a)) (endCoordinates m hm a q)) at hinv
  have hxcoord : x=endCoordinates m hm a q :=
    ((boxPlanarChart m (endBox m hm a)).left_inv hxs).symm.trans
      (hinv.trans ((boxPlanarChart m (endBox m hm a)).left_inv hcs))
  have hfr : DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z]=
      DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,0] := by
    rw [hxcoord] at he
    exact he.symm.trans (actual_two_dimensional_port_match m hm H a q hq)
  have hf:=congrArg (DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a)) hfr
  simp only [DoubleTwistSeifertGlobalPortSources.frameInverse_frame] at hf
  have hz:=congrArg (fun w:Space=>w 2) hf
  exact ⟨rfl,hxcoord,by simpa using hz⟩

def candidateBands (m : ℕ) (hm : 0<m) (H : ℝ) : Set Space :=
  ⋃p : Fin 2, familyRibbon m hm p (carrierHeight m hm H) ''trimmedBandSource m hm

theorem candidateBands_whole_port_range_iff (m : ℕ) (hm : 0<m) (H : ℝ) (a : Fin 4) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) (z : ℝ) :
    DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z]∈candidateBands m hm H ↔
      z=0 ∧endCoordinates m hm a q∈trimmedBandSource m hm := by
  constructor
  · intro h
    obtain ⟨p,hp⟩:=mem_iUnion.mp h
    rcases hp with ⟨x,hx,he⟩
    obtain ⟨hp,hxx,hz⟩:=ribbon_port_source_unique m hm H a q hq z p x hx he
    exact ⟨hz,hxx ▸ hx⟩
  · rintro ⟨rfl,hx⟩
    exact mem_iUnion.mpr ⟨endBox m hm a,endCoordinates m hm a q,hx,actual_two_dimensional_port_match m hm H a q hq⟩

/-- Literal full finite union in an actual padded ambient tube. Both whole Disk and whole trimmed preband images are exhausted. -/
theorem candidateCarrier_whole_port_range_iff (m : ℕ) (hm : 0<m) (H : ℝ) (a : Fin 4) (y r z : ℝ)
    (hy : |y|<endRadius m hm a+endRadius m hm a/16)
    (hr : |r|<actualPortTubeRadius m hm a) (hz : |z|<actualPortTubeRadius m hm a) :
    DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,z]∈candidateCarrier m hm H ↔
      z=0 ∧|y|≤cosineCoordinate m (endPhaseParameter m hm a (y,r)) := by
  have hq:=endRectangle_subset_closed m hm a (tube_endRectangle m hm a y r hy hr)
  have hD:=flattenedDisk_whole_port_range_iff m hm a y r z hy hr hz
  have hB:=candidateBands_whole_port_range_iff m hm H a (y,r) hq z
  have hT:=endCoordinates_trim_iff m hm a (y,r) hq
  have hside:=endDiskSide_cosine_iff m hm a (y,r) hq
  have hG:=capGap_ge_abs (endRadius m hm a) (endRadius_pos m hm a) y
  change (_∈range (flattenedDisk m hm) ∨_∈candidateBands m hm H)↔_
  rw [hD,hB,hT,hside]
  constructor
  · rintro (⟨hz0,hc⟩|⟨hz0,_,hyc,_⟩)
    · exact ⟨hz0,hG.trans hc⟩
    · exact ⟨hz0,hyc⟩
  · rintro ⟨hz0,hyc⟩
    by_cases hc : capGap (endRadius m hm a) (endRadius m hm a/2) y≤cosineCoordinate m (endPhaseParameter m hm a (y,r))
    · exact Or.inl ⟨hz0,hc⟩
    · right
      have hyR : |y|≤endRadius m hm a := by
        by_contra hn
        have hout:=capGap_outside (endRadius m hm a) (endRadius m hm a/2) (endRadius_pos m hm a) y (le_of_not_ge hn)
        exact hc (hout ▸ hyc)
      exact ⟨hz0,hyR,hyc,(le_of_not_ge hc)⟩



def corePortNeighborhood (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Space :=
  {p | let q:=DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p
    |q 0|<endRadius m hm a+endRadius m hm a/16 ∧|q 1|<actualPortTubeRadius m hm a ∧
    |q 2|<actualPortTubeRadius m hm a ∧|q 0|<cosineCoordinate m (endPhaseParameter m hm a (q 0,q 1))}

theorem corePortNeighborhood_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : IsOpen (corePortNeighborhood m hm a) := by
  have hI:=(DoubleTwistSeifertGlobalPortSources.frameInverse_smooth m hm a (attachingSides a)).continuous
  have hy:=(continuous_apply (0:Fin 3)).comp hI
  have hr:=(continuous_apply (1:Fin 3)).comp hI
  have hz:=(continuous_apply (2:Fin 3)).comp hI
  have hC:=(cosineCoordinate_smooth m).continuous.comp ((endPhaseParameter_smooth m hm a).continuous.comp (hy.prodMk hr))
  exact (isOpen_lt hy.abs continuous_const).inter ((isOpen_lt hr.abs continuous_const).inter
    ((isOpen_lt hz.abs continuous_const).inter (isOpen_lt hy.abs hC)))

private theorem portFrame_reconstruction (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Space) :
    DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a)
      ![DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p 0,
        DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p 1,
        DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p 2]=p := by
  have he : (![DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p 0,
    DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p 1,
    DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p 2]:Space)=
      DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p := by
    ext i;fin_cases i <;>rfl
  rw [he,DoubleTwistSeifertGlobalPortSources.frame_frameInverse]

/-- The actual FULL finite carrier has a plane germ at every point of the open attaching core. -/
theorem candidateCarrier_core_plane_germ (m : ℕ) (hm : 0<m) (H : ℝ) (a : Fin 4) (y : ℝ)
    (hy : |y|<endRadius m hm a) :
    ∃U : Set Space,IsOpen U ∧flatPortAxis m hm a y∈U ∧
      ∀p∈U,p∈candidateCarrier m hm H ↔p 2=0 := by
  have hR:=endRadius_pos m hm a
  have hη:=actualPortTubeRadius_pos m hm a
  have hC : cosineCoordinate m (endPhaseParameter m hm a (y,0))=capGap (endRadius m hm a) (endRadius m hm a/2) y := by
    simpa only [endPhaseParameter,mul_zero,add_zero] using endClock_cosine m hm a y (by linarith)
  have hgap:=capGap_gt_abs (endRadius m hm a) hR y hy
  refine ⟨corePortNeighborhood m hm a,corePortNeighborhood_isOpen m hm a,?_,?_⟩
  · have hInv : DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) (flatPortAxis m hm a y)=(![y,0,0]:Space) :=
      DoubleTwistSeifertGlobalPortSources.frameInverse_frame m hm a (attachingSides a) _
    change |DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) (flatPortAxis m hm a y) 0|<endRadius m hm a+endRadius m hm a/16 ∧_
    rw [hInv]
    change |y|<endRadius m hm a+endRadius m hm a/16 ∧|0|<actualPortTubeRadius m hm a ∧|0|<actualPortTubeRadius m hm a ∧_
    refine ⟨by linarith,by simpa using hη,by simpa using hη,?_⟩
    change |y|<cosineCoordinate m (endPhaseParameter m hm a (y,0))
    rw [hC]
    exact hgap
  · intro p hp
    rcases hp with ⟨hyP,hrP,hzP,hmargin⟩
    have he:=candidateCarrier_whole_port_range_iff m hm H a _ _ _ hyP hrP hzP
    rw [portFrame_reconstruction] at he
    constructor
    · intro hp
      have hz0:=(he.mp hp).1
      exact hz0
    · intro hz0
      exact he.mpr ⟨hz0,hmargin.le⟩

def endFreeBoundaryFunction (m : ℕ) (hm : 0<m) (a : Fin 4) (η : Fin 2) (q : ℝ×ℝ) : ℝ :=
  cosineCoordinate m (endPhaseParameter m hm a q)-strandSign η*q.1

theorem endFreeBoundaryFunction_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) (η : Fin 2) :
    ContDiff ℝ ∞ (endFreeBoundaryFunction m hm a η) :=
  ((cosineCoordinate_smooth m).comp (endPhaseParameter_smooth m hm a)).sub (contDiff_const.mul contDiff_fst)

theorem endFreeBoundaryFunction_hasDerivAt_r (m : ℕ) (hm : 0<m) (a : Fin 4) (η : Fin 2) (q : ℝ×ℝ) :
    HasDerivAt (fun r=>endFreeBoundaryFunction m hm a η (q.1,r))
      (deriv (cosineCoordinate m) (endPhaseParameter m hm a q)*strandSign (attachingSides a)) q.2 := by
  convert! ((((cosineCoordinate_smooth m).differentiable (by simp) (endPhaseParameter m hm a q)).hasDerivAt).comp q.2
    (endPhase_r m hm a q)).sub_const (strandSign η*q.1) using 1

theorem endFreeBoundaryFunction_radial_fderiv_pos (m : ℕ) (hm : 0<m) (a : Fin 4) (η : Fin 2) (q : ℝ×ℝ)
    (hq : q∈closedEndRectangle m hm a) : 0<fderiv ℝ (endFreeBoundaryFunction m hm a η) q (0,1) := by
  have hF:=((endFreeBoundaryFunction_smooth m hm a η).differentiable (by simp) q).hasFDerivAt
  have hraw : HasDerivAt (fun r=>endFreeBoundaryFunction m hm a η (q.1,r))
      (fderiv ℝ (endFreeBoundaryFunction m hm a η) q (0,1)) q.2 := by
    rcases q with ⟨y,r⟩
    convert! hF.comp_hasDerivAt r ((hasDerivAt_const r y).prodMk (hasDerivAt_id r)) using 1
  have he:=hraw.unique (endFreeBoundaryFunction_hasDerivAt_r m hm a η q)
  rw [he,mul_comm]
  exact endCosine_signed_deriv_pos m hm a _ (closedEndRectangle_valid m hm a q hq).1.2.1

def endTransitionAnchor (m : ℕ) (hm : 0<m) (a : Fin 4) (η : Fin 2) : ℝ×ℝ :=
  (strandSign η*endRadius m hm a,0)

def endTransitionWindow (m : ℕ) (hm : 0<m) (a : Fin 4) (η : Fin 2) : Set (ℝ×ℝ) :=
  {q | |q.1|<endRadius m hm a+endRadius m hm a/16 ∧|q.2|<actualPortTubeRadius m hm a ∧0<strandSign η*q.1}

theorem endTransitionWindow_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) (η : Fin 2) :
    IsOpen (endTransitionWindow m hm a η) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_snd.abs continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst)))

theorem endTransitionAnchor_mem_window (m : ℕ) (hm : 0<m) (a : Fin 4) (η : Fin 2) :
    endTransitionAnchor m hm a η∈endTransitionWindow m hm a η := by
  have hR:=endRadius_pos m hm a
  have hη:=actualPortTubeRadius_pos m hm a
  have hab : |strandSign η*endRadius m hm a|=endRadius m hm a := by fin_cases η <;>simp [strandSign,abs_of_pos hR]
  have hp : 0<strandSign η*(strandSign η*endRadius m hm a) := by fin_cases η <;>simpa [strandSign] using hR
  change |strandSign η*endRadius m hm a|<endRadius m hm a+endRadius m hm a/16 ∧|0|<actualPortTubeRadius m hm a ∧_
  rw [hab,abs_zero]
  exact ⟨by linarith,hη,hp⟩

theorem endFreeBoundaryFunction_anchor_zero (m : ℕ) (hm : 0<m) (a : Fin 4) (η : Fin 2) :
    endFreeBoundaryFunction m hm a η (endTransitionAnchor m hm a η)=0 := by
  have hR:=endRadius_pos m hm a
  have hab : |strandSign η*endRadius m hm a|=endRadius m hm a := by fin_cases η <;>simp [strandSign,abs_of_pos hR]
  have hC:=endClock_cosine m hm a (strandSign η*endRadius m hm a) (by rw [hab]; linarith)
  rw [capGap_outside _ _ hR _ (by rw [hab])] at hC
  unfold endFreeBoundaryFunction endTransitionAnchor endPhaseParameter
  simp only [mul_zero,add_zero]
  rw [hC,hab]
  fin_cases η <;>simp [strandSign]

private theorem carrier_local_smooth_inverse_chart {g : (ℝ×ℝ)→(ℝ×ℝ)} {U : Set (ℝ×ℝ)}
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

private theorem carrier_pairFunctional_expansion (ℓ : (ℝ×ℝ)→L[ℝ]ℝ) (q : ℝ×ℝ) :
    ℓ q=q.1*ℓ (1,0)+q.2*ℓ (0,1) := by
  have he : q=q.1 • (1,0)+q.2 • (0,1) := by ext <;> simp
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg ℓ he

private theorem carrier_edgeChartDerivative_bijective (ℓ : (ℝ×ℝ)→L[ℝ]ℝ)
    (hℓ : ℓ (0,1)≠0) :
    Bijective (ℓ.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  constructor
  · intro q r he
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    change q.1=r.1 at h2
    change ℓ q=ℓ r at h1
    rw [carrier_pairFunctional_expansion ℓ q,carrier_pairFunctional_expansion ℓ r,h2] at h1
    have h3 : q.2=r.2 := by
      apply mul_right_cancel₀ hℓ
      linarith
    exact Prod.ext h2 h3
  · intro w
    refine ⟨(w.2,(w.1-w.2*ℓ (1,0))/ℓ (0,1)),?_⟩
    apply Prod.ext
    · change ℓ (w.2,(w.1-w.2*ℓ (1,0))/ℓ (0,1))=w.1
      rw [carrier_pairFunctional_expansion]
      dsimp
      field_simp [hℓ]
      ring
    · rfl


/-- A genuine actual (F,y) inverse chart at each ±R endpoint, with full finitecarrier half-plane germ on a truly padded open source. No native handle is asserted for the trimmed band alone. -/
theorem exists_candidateCarrier_transition_halfplane_chart (m : ℕ) (hm : 0<m) (H : ℝ) (a : Fin 4) (η : Fin 2) :
    ∃e : PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) (ℝ×ℝ) (ℝ×ℝ) ∞,
      endTransitionAnchor m hm a η∈e.source ∧e.source⊆endTransitionWindow m hm a η ∧
      (∀q,e q=(endFreeBoundaryFunction m hm a η q,q.1)) ∧
      e (endTransitionAnchor m hm a η)=(0,(endTransitionAnchor m hm a η).1) ∧
      (∀q∈e.source,∀z:ℝ,|z|<actualPortTubeRadius m hm a →
        (DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z]∈candidateCarrier m hm H ↔
          z=0 ∧0≤(e q).1)) := by
  let q0:=endTransitionAnchor m hm a η
  let N:=endTransitionWindow m hm a η
  have hN:=endTransitionWindow_isOpen m hm a η
  have hN0:=endTransitionAnchor_mem_window m hm a η
  have hclosed : ∀q∈N,q∈closedEndRectangle m hm a :=fun q hq=>
    endRectangle_subset_closed m hm a (tube_endRectangle m hm a q.1 q.2 hq.1 hq.2.1)
  let F:=endFreeBoundaryFunction m hm a η
  let G : (ℝ×ℝ)→(ℝ×ℝ):=fun q=>(F q,q.1)
  have hG : ContDiffOn ℝ ∞ G N := (endFreeBoundaryFunction_smooth m hm a η).contDiffOn.prodMk contDiff_fst.contDiffOn
  let ℓ:=fderiv ℝ F q0
  have hℓ : 0<ℓ (0,1):=endFreeBoundaryFunction_radial_fderiv_pos m hm a η q0 (hclosed q0 hN0)
  let L : (ℝ×ℝ)≃L[ℝ](ℝ×ℝ):=ContinuousLinearEquiv.ofBijective
    (ℓ.prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (LinearMap.ker_eq_bot.mpr (carrier_edgeChartDerivative_bijective ℓ hℓ.ne').1)
    (LinearMap.range_eq_top.mpr (carrier_edgeChartDerivative_bijective ℓ hℓ.ne').2)
  have hF' : HasFDerivAt F ℓ q0 := ((endFreeBoundaryFunction_smooth m hm a η).differentiable (by simp) q0).hasFDerivAt
  have hG' : HasFDerivAt G (L : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)) q0 := by
    simpa only [L,ContinuousLinearEquiv.coe_ofBijective] using hF'.prodMk hasFDerivAt_fst
  obtain ⟨e,he,he0,heN,hes,het⟩:=carrier_local_smooth_inverse_chart hG hN hN0 L hG'
  let d : PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) (ℝ×ℝ) (ℝ×ℝ) ∞ :=
    {toFun:=e, invFun:=e.symm, source:=e.source,target:=e.target,
      map_source':=fun _ hx=>e.map_source hx,map_target':=fun _ hx=>e.map_target hx,
      left_inv':=fun _ hx=>e.left_inv hx,right_inv':=fun _ hx=>e.right_inv hx,
      open_source:=e.open_source,open_target:=e.open_target,
      contMDiffOn_toFun:=hes.contMDiffOn,contMDiffOn_invFun:=het.contMDiffOn}
  refine ⟨d,he0,heN,he,?_,?_⟩
  · change e q0=(0,q0.1)
    rw [he]
    exact Prod.ext (endFreeBoundaryFunction_anchor_zero m hm a η) rfl
  · intro q hq z hz
    have hqn:=heN hq
    have hwhole:=candidateCarrier_whole_port_range_iff m hm H a q.1 q.2 z hqn.1 hqn.2.1 hz
    have hab : |q.1|=strandSign η*q.1 := by
      have hs:=hqn.2.2
      fin_cases η
      · simp [strandSign] at hs ⊢
        exact hs.le
      · simp [strandSign] at hs ⊢
        exact hs.le
    change (_∈candidateCarrier m hm H ↔z=0 ∧0≤(e q).1)
    rw [hwhole,he,hab]
    change (z=0 ∧strandSign η*q.1≤cosineCoordinate m (endPhaseParameter m hm a q))↔
      z=0 ∧0≤cosineCoordinate m (endPhaseParameter m hm a q)-strandSign η*q.1
    simp only [sub_nonneg]



@[simp] theorem coarseLower_cosine (m : ℕ) (hm : 0<m) : cosineCoordinate m (coarseLower m hm)=3*firstRadius m hm/2 := by
  have hR:=firstRadius_pos m hm
  rw [coarseLower,cosineCoordinate_actualInverse]
  apply safeClamp_identity _ (targetRadius_pos m (zeroHalf m hm))
  have hA : 0<3*firstRadius m hm/2 := by positivity
  rw [abs_of_pos hA]
  change 3*firstRadius m hm/2≤4*firstRadius m hm
  linarith

@[simp] theorem coarseUpper_cosine (m : ℕ) (hm : 0<m) : cosineCoordinate m (coarseUpper m hm)=3*lastRadius m hm/2 := by
  have hR:=lastRadius_pos m hm
  rw [coarseUpper,cosineCoordinate_actualInverse]
  apply safeClamp_identity _ (targetRadius_pos m (lastHalf m hm))
  have hA : 0<3*lastRadius m hm/2 := by positivity
  rw [abs_of_pos hA]
  change 3*lastRadius m hm/2≤4*lastRadius m hm
  linarith

/-- Neither newly chosen coarse trimming wall is ever reached by ANY retained source. The compact cutoff introduces no additional free end. -/
theorem trimmedBandSource_strict_clock_strip (m : ℕ) (hm : 0<m) (x : E2)
    (hx : x∈trimmedBandSource m hm) : coarseLower m hm<x 0 ∧x 0<coarseUpper m hm := by
  have ht:=hx.1.1.2
  constructor
  · apply lt_of_le_of_ne ht.1
    intro he
    have hg:=hx.1.2
    change firstClock m hm≤x 0 ∨|physicalY m x|≤firstRadius m hm ∧
      cosineCoordinate m (x 0)≤capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m x) at hg
    have hn : ¬firstClock m hm≤x 0 := by rw [←he];exact not_le.mpr (coarseLower_lt_first m hm)
    have hactive:=hg.resolve_left hn
    have hc : cosineCoordinate m (x 0)=3*firstRadius m hm/2 := by rw [←he];exact coarseLower_cosine m hm
    have hbound:=hactive.2
    rw [hc] at hbound
    exact not_lt_of_ge hbound (capGap_core_lt_A _ (firstRadius_pos m hm) _ hactive.1)
  · apply lt_of_le_of_ne ht.2
    intro he
    have hg:=hx.2
    change x 0≤lastClock m hm ∨|physicalY m x|≤lastRadius m hm ∧
      cosineCoordinate m (x 0)≤capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m x) at hg
    have hn : ¬x 0≤lastClock m hm := by rw [he];exact not_le.mpr (last_lt_coarseUpper m hm)
    have hactive:=hg.resolve_left hn
    have hc : cosineCoordinate m (x 0)=3*lastRadius m hm/2 := by rw [he];exact coarseUpper_cosine m hm
    have hbound:=hactive.2
    rw [hc] at hbound
    exact not_lt_of_ge hbound (capGap_core_lt_A _ (lastRadius_pos m hm) _ hactive.1)

end KnotHolonomy.Family.DoubleTwistSeifertCarrierEndTrimming
