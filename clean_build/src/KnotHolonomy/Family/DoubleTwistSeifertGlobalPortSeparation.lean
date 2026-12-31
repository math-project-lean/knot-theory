import KnotHolonomy.Family.DoubleTwistSeifertGlobalPortRotation
import KnotHolonomy.Family.DoubleTwistSeifertLensFilling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Actual compact support separation of the four complete global disk ports

The actual open source collar and polar inverse identify every original
boundary point inside a sufficiently small reserved tube with the real cap
axis. Compact metric separation constructs one genuine positive radius.
No desired chart, gap, support-avoidance or boundary-fix certificate is input.
All full cap intervals and the whole padded cutoff support are retained.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace KnotHolonomy.Family.DoubleTwistSeifertGlobalPortSeparation
open SmoothTwistBox DoubleTwistCrossingIndex DoubleTwistSeifertPermutation DoubleTwistSeifertCircles
open DoubleTwistSeifertGlobalBridgeCut DoubleTwistSeifertGlobalFilling DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertGlobalPortRotation DoubleTwistSeifertLensFilling
open KnotHolonomy.Geometry KnotHolonomy.Dots.SharedGeometry
open StandardDiskManifold OrientedCrossingSmoothing OrientedSmoothingClockOrder
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace

/-- Literal global inverse for the actual real angular source clock. -/
def angleInverse (m : ℕ) (hm : 0 < m) (a : Fin 4) (u : ℝ) : ℝ :=
  portDirection m hm a * (capArcClock m (portDart m hm a)).symm
    (u / omega m hm - (data m hm).clock (portIndex a).val)

@[simp] theorem angleInverse_portAngle (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    angleInverse m hm a (portAngle m hm a y) = y := by
  have harg : portAngle m hm a y / omega m hm - (data m hm).clock (portIndex a).val =
      capArcClock m (portDart m hm a) (portParameter m hm a y) := by
    dsimp [portAngle, portClock]
    field_simp [(omega_pos m hm).ne']
    ring
  rw [angleInverse, harg, Diffeomorph.symm_apply_apply]
  unfold portParameter
  field_simp [portDirection_ne_zero m hm a]

@[simp] theorem portAngle_angleInverse (m : ℕ) (hm : 0 < m) (a : Fin 4) (u : ℝ) :
    portAngle m hm a (angleInverse m hm a u) = u := by
  have hdiv : angleInverse m hm a u / portDirection m hm a =
      (capArcClock m (portDart m hm a)).symm (u / omega m hm - (data m hm).clock (portIndex a).val) := by
    unfold angleInverse
    field_simp [portDirection_ne_zero m hm a]
  unfold portAngle portClock portParameter
  rw [hdiv, Diffeomorph.apply_symm_apply]
  field_simp [(omega_pos m hm).ne']
  ring

/-- The source angle homeomorphism is constructed from its actual inverse. -/
def angleHomeomorph (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ ≃ₜ ℝ where
  toEquiv :=
    { toFun := portAngle m hm a
      invFun := angleInverse m hm a
      left_inv := angleInverse_portAngle m hm a
      right_inv := portAngle_angleInverse m hm a }
  continuous_toFun := (portAngle_smooth m hm a).continuous
  continuous_invFun := continuous_const.mul
    ((capArcClock m (portDart m hm a)).symm.toHomeomorph.continuous.comp
      ((continuous_id.div_const _).sub continuous_const))

@[simp] theorem angleHomeomorph_apply (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    angleHomeomorph m hm a y = portAngle m hm a y := rfl

theorem portSource_isOpenMap (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsOpenMap (portSource m hm a) :=
  Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp (angleHomeomorph m hm a).isOpenMap

/-- Actual restriction to the proved padded interval, retaining the wrap. -/
def sourceRestriction (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ↥(portNeighborhood m hm a)) : Circle :=
  portSource m hm a y

theorem sourceRestriction_isOpenEmbedding (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsOpenEmbedding (sourceRestriction m hm a) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (Circle.exp.continuous.comp (portAngle_smooth m hm a).continuous).comp continuous_subtype_val
  · intro x y he
    exact Subtype.ext (portSource_injOn m hm a x.property y.property he)
  · exact (portSource_isOpenMap m hm a).comp (portNeighborhood_isOpen m hm a).isOpenMap_subtype_val

/-- Genuine open Circle arc, defined as the actual restricted source range. -/
def sourceArc (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set Circle := range (sourceRestriction m hm a)

theorem sourceArc_eq_image (m : ℕ) (hm : 0 < m) (a : Fin 4) : sourceArc m hm a = portSource m hm a '' portNeighborhood m hm a := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.property, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

theorem sourceArc_isOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsOpen (sourceArc m hm a) :=
  (sourceRestriction_isOpenEmbedding m hm a).isOpen_range

/-- Actual branch inverse, from the proved open embedding rather than global arg. -/
def sourceArcHomeomorph (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    ↥(portNeighborhood m hm a) ≃ₜ ↥(sourceArc m hm a) :=
  (sourceRestriction_isOpenEmbedding m hm a).isEmbedding.toHomeomorph

@[simp] theorem sourceArcHomeomorph_apply (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ↥(portNeighborhood m hm a)) :
    (sourceArcHomeomorph m hm a y : Circle) = portSource m hm a y := rfl

/-- One concrete inward depth below the frozen standard polar collar width. -/
def collarDepth (m : ℕ) (hm : 0 < m) : ℝ := collarMargin m hm / 2

theorem collarDepth_pos (m : ℕ) (hm : 0 < m) : 0 < collarDepth m hm := half_pos (collarMargin_pos m hm)

theorem collarDepth_lt_margin (m : ℕ) (hm : 0 < m) : collarDepth m hm < collarMargin m hm := half_lt_self (collarMargin_pos m hm)

theorem collarDepth_lt_epsilon (m : ℕ) (hm : 0 < m) : collarDepth m hm < epsilon := by
  dsimp [collarDepth, epsilon]
  linarith [collarMargin_le_half m hm]

/-- The actual relative-open half-strip, including v=0. -/
def collarSource (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set (ℝ × ℝ) :=
  portNeighborhood m hm a ×ˢ Ico 0 (collarDepth m hm)

theorem collarSource_subset_strip (m : ℕ) (hm : 0 < m) (a : Fin 4) : collarSource m hm a ⊆ collarStrip m hm := by
  intro p hp
  change |p.2| < collarMargin m hm
  rw [abs_of_nonneg hp.2.1]
  exact hp.2.2.trans (collarDepth_lt_margin m hm)

/-- Literal radial source map into the unchanged actual native closed disk. -/
def collarToDisk (m : ℕ) (hm : 0 < m) (a : Fin 4) (q : ↥(collarSource m hm a)) : Disk :=
  ⟨sourceCollar m hm a q, (sourceCollar_mem_closedD2_iff m hm a q (collarSource_subset_strip m hm a q.property)).mpr q.property.2.1⟩

@[simp] theorem collarToDisk_coe (m : ℕ) (hm : 0 < m) (a : Fin 4) (q : ↥(collarSource m hm a)) :
    (collarToDisk m hm a q : E2) = sourceCollar m hm a q := rfl

theorem collarToDisk_continuous (m : ℕ) (hm : 0 < m) (a : Fin 4) : Continuous (collarToDisk m hm a) :=
  ((sourceCollar_smooth m hm a).continuous.comp continuous_subtype_val).subtype_mk _

/-- Open subset of the frozen genuine polar collar; it keeps the entire source arc. -/
def polarPortOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set CollarDomain :=
  {q | q.val.1 ∈ sourceArc m hm a ∧ (q.val.2 : ℝ) < collarDepth m hm}

theorem polarPortOpen_isOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsOpen (polarPortOpen m hm a) :=
  ((sourceArc_isOpen m hm a).preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_Iio.preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))

/-- Actual image of the open part of the constructed frozen polar collar. -/
def sourceCollarOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set Disk :=
  collarDomainMap '' polarPortOpen m hm a

theorem sourceCollarOpen_isOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsOpen (sourceCollarOpen m hm a) :=
  collarDomainMap_isOpenEmbedding.isOpenMap _ (polarPortOpen_isOpen m hm a)

/-- Equality with the literal radial port half-strip, not an abstract collar alias. -/
theorem sourceCollarOpen_eq_range (m : ℕ) (hm : 0 < m) (a : Fin 4) : sourceCollarOpen m hm a = range (collarToDisk m hm a) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq.1 with ⟨y, hy⟩
    let v : ℝ := q.val.2
    let t : ↥(collarSource m hm a) := ⟨(y, v), ⟨y.property, q.val.2.property.1, hq.2⟩⟩
    refine ⟨t, ?_⟩
    apply Subtype.ext
    change (1 - v) • circlePoint (portSource m hm a y) = (1 - v) • circlePoint q.val.1
    exact congrArg (fun z => (1 - v) • circlePoint z) hy
  · rintro ⟨q, rfl⟩
    let v : Icc (0 : ℝ) epsilon := ⟨q.val.2, q.property.2.1, (q.property.2.2.trans (collarDepth_lt_epsilon m hm)).le⟩
    let p : CollarDomain := ⟨(portSource m hm a q.val.1, v), q.property.2.2.trans (collarDepth_lt_epsilon m hm)⟩
    refine ⟨p, ⟨?_, q.property.2.2⟩, ?_⟩
    · exact ⟨⟨q.val.1, q.property.1⟩, rfl⟩
    · apply Subtype.ext
      rfl

/-- The actual ambient polar inverse on every literal inward source point. -/
theorem ambientInverse_sourceCollar (m : ℕ) (hm : 0 < m) (a : Fin 4) (q : ↥(collarSource m hm a)) :
    ambientInverse (sourceCollar m hm a q) = (portSource m hm a q.val.1, q.val.2) := by
  let v : Icc (0 : ℝ) epsilon := ⟨q.val.2, q.property.2.1, (q.property.2.2.trans (collarDepth_lt_epsilon m hm)).le⟩
  exact ambientInverse_closedCollarAmbient (portSource m hm a q.val.1, v)

/-- Genuine inverse data of W obtained from its literal polar image. -/
theorem sourceCollarOpen_inverse_mem (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : Disk) (hp : p ∈ sourceCollarOpen m hm a) :
    (ambientInverse (p : E2)).1 ∈ sourceArc m hm a ∧ (ambientInverse (p : E2)).2 ∈ Ico 0 (collarDepth m hm) := by
  rcases hp with ⟨q, hq, rfl⟩
  change (ambientInverse (closedCollarAmbient q.val)).1 ∈ sourceArc m hm a ∧
    (ambientInverse (closedCollarAmbient q.val)).2 ∈ Ico 0 (collarDepth m hm)
  rw [ambientInverse_closedCollarAmbient]
  exact ⟨hq.1, q.val.2.property.1, hq.2⟩

theorem sourceCollarOpen_nonzero (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : Disk) (hp : p ∈ sourceCollarOpen m hm a) : (p : E2) ≠ 0 := by
  rcases hp with ⟨q, hq, rfl⟩
  intro hn
  have h := congrArg norm hn
  change ‖closedCollarAmbient q.val‖ = ‖(0 : E2)‖ at h
  rw [closedCollarAmbient_norm, norm_zero] at h
  linarith [closedCollar_radius_pos q.val]
/-- Boundary norm one forces the actual inward coordinate to zero. -/
theorem sourceCollarOpen_boundary_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (z : Circle) :
    boundaryCircle z ∈ sourceCollarOpen m hm a ↔ z ∈ sourceArc m hm a := by
  constructor
  · intro hz
    rw [sourceCollarOpen_eq_range] at hz
    rcases hz with ⟨q, he⟩
    have hnorm := congrArg (fun p : Disk => ‖(p : E2)‖) he
    simp only [collarToDisk_coe, sourceCollar_norm, abs_of_pos (sourceCollar_radius_pos m hm q (collarSource_subset_strip m hm a q.property)), boundaryCircle, circlePoint_norm] at hnorm
    have hv : q.val.2 = 0 := by linarith
    have hcp := congrArg Subtype.val he
    change (1 - q.val.2) • circlePoint (portSource m hm a q.val.1) = circlePoint z at hcp
    simp only [hv, sub_zero, one_smul] at hcp
    have hs := KnotBoundaryTorus.circleCoordinates_injective hcp
    exact ⟨⟨q.val.1, q.property.1⟩, hs⟩
  · rintro ⟨y, hy⟩
    rw [sourceCollarOpen_eq_range]
    refine ⟨⟨(y, 0), y.property, le_rfl, collarDepth_pos m hm⟩, ?_⟩
    apply Subtype.ext
    change (1 - (0 : ℝ)) • circlePoint (portSource m hm a y) = circlePoint z
    rw [sub_zero, one_smul]
    exact congrArg circlePoint hy

/-- Literal polar/source-arc inverse on the actual relative-open disk collar. -/
def collarInverse (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : ↥(sourceCollarOpen m hm a)) : ↥(collarSource m hm a) :=
  ⟨(((sourceArcHomeomorph m hm a).symm
      ⟨(ambientInverse (p.val : E2)).1, (sourceCollarOpen_inverse_mem m hm a p p.property).1⟩ : ℝ),
    (ambientInverse (p.val : E2)).2),
    ((sourceArcHomeomorph m hm a).symm _).property, (sourceCollarOpen_inverse_mem m hm a p p.property).2⟩

@[simp] theorem collarInverse_time (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : ↥(sourceCollarOpen m hm a)) :
    (collarInverse m hm a p).val.2 = 1 - ‖(p.val : E2)‖ := rfl

theorem collarInverse_continuous (m : ℕ) (hm : 0 < m) (a : Fin 4) : Continuous (collarInverse m hm a) := by
  have hc : Continuous (fun p : ↥(sourceCollarOpen m hm a) => ambientInverse (p.val : E2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hinc : Continuous (fun q : ↥(sourceCollarOpen m hm a) => (q.val : E2)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have ha := (ambientInverse_contMDiffAt _ (sourceCollarOpen_nonzero m hm a p p.property)).continuousAt
    exact ContinuousAt.comp' (f := fun q : ↥(sourceCollarOpen m hm a) => (q.val : E2)) (x := p) ha hinc.continuousAt
  have hz : Continuous (fun p : ↥(sourceCollarOpen m hm a) =>
      (⟨(ambientInverse (p.val : E2)).1, (sourceCollarOpen_inverse_mem m hm a p p.property).1⟩ : ↥(sourceArc m hm a))) :=
    hc.fst.subtype_mk _
  exact ((continuous_subtype_val.comp ((sourceArcHomeomorph m hm a).symm.continuous.comp hz)).prodMk hc.snd).subtype_mk _

/-- Actual map into the proved image W, retaining exactly the radial formula. -/
def collarToOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) (q : ↥(collarSource m hm a)) : ↥(sourceCollarOpen m hm a) :=
  ⟨collarToDisk m hm a q, by rw [sourceCollarOpen_eq_range]; exact mem_range_self q⟩

@[simp] theorem collarInverse_collarToOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) (q : ↥(collarSource m hm a)) :
    collarInverse m hm a (collarToOpen m hm a q) = q := by
  have hp := ambientInverse_sourceCollar m hm a q
  apply Subtype.ext
  apply Prod.ext
  · let z : ↥(sourceArc m hm a) :=
      ⟨(ambientInverse (sourceCollar m hm a q)).1, (sourceCollarOpen_inverse_mem m hm a _ (collarToOpen m hm a q).property).1⟩
    have hz : z = sourceArcHomeomorph m hm a ⟨q.val.1, q.property.1⟩ := by
      apply Subtype.ext
      change (ambientInverse (sourceCollar m hm a q)).1 = portSource m hm a q.val.1
      rw [hp]
    change (((sourceArcHomeomorph m hm a).symm z : ↥(portNeighborhood m hm a)) : ℝ) = q.val.1
    rw [hz, Homeomorph.symm_apply_apply]
  · change (ambientInverse (sourceCollar m hm a q)).2 = q.val.2
    rw [hp]

@[simp] theorem collarToOpen_collarInverse (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : ↥(sourceCollarOpen m hm a)) :
    collarToOpen m hm a (collarInverse m hm a p) = p := by
  have hp : p.val ∈ range (collarToDisk m hm a) :=
    (congrArg (fun S : Set Disk => p.val ∈ S) (sourceCollarOpen_eq_range m hm a)).mp p.property
  rcases hp with ⟨q, hq⟩
  have he : p = collarToOpen m hm a q := Subtype.ext hq.symm
  rw [he, collarInverse_collarToOpen]

/-- Actual homeomorphism of the real inward half-strip with the proved disk collar. -/
def collarHomeomorph (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    ↥(collarSource m hm a) ≃ₜ ↥(sourceCollarOpen m hm a) where
  toEquiv :=
    { toFun := collarToOpen m hm a
      invFun := collarInverse m hm a
      left_inv := collarInverse_collarToOpen m hm a
      right_inv := collarToOpen_collarInverse m hm a }
  continuous_toFun := (collarToDisk_continuous m hm a).subtype_mk _
  continuous_invFun := collarInverse_continuous m hm a

@[simp] theorem collarHomeomorph_apply (m : ℕ) (hm : 0 < m) (a : Fin 4) (q : ↥(collarSource m hm a)) :
    (collarHomeomorph m hm a q : Disk) = collarToDisk m hm a q := rfl

theorem collarToDisk_isOpenEmbedding (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsOpenEmbedding (collarToDisk m hm a) := by
  refine ⟨?_, ?_⟩
  · exact IsEmbedding.subtypeVal.comp (collarHomeomorph m hm a).isEmbedding
  · rw [← sourceCollarOpen_eq_range]
    exact sourceCollarOpen_isOpen m hm a

/-- The full cutoff support axis, not merely the original cap interval. -/
def axisAnchor (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set Space := portGraph m hm a '' supportInterval m hm a

def farSource (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set Disk := (sourceCollarOpen m hm a)ᶜ

def farImage (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set Space := diskFilling m hm '' farSource m hm a

theorem portGraph_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) : ContDiff ℝ ∞ (portGraph m hm a) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact portX_smooth m hm a
  · exact contDiff_const.add contDiff_id
  · exact contDiff_const

theorem axisAnchor_isCompact (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsCompact (axisAnchor m hm a) :=
  isCompact_Icc.image (portGraph_smooth m hm a).continuous

theorem farSource_isCompact (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsCompact (farSource m hm a) :=
  (sourceCollarOpen_isOpen m hm a).isClosed_compl.isCompact

theorem farImage_isCompact (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsCompact (farImage m hm a) :=
  (farSource_isCompact m hm a).image (diskFilling_isSmoothEmbedding m hm).contMDiff.continuous

theorem axisAnchor_disjoint_farImage (m : ℕ) (hm : 0 < m) (a : Fin 4) : Disjoint (axisAnchor m hm a) (farImage m hm a) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨y, hy, hY⟩ ⟨q, hq, hQ⟩
  have hJ := supportInterval_subset_J m hm a hy
  have hB : diskFilling m hm (boundaryCircle (portSource m hm a y)) = portGraph m hm a y :=
    (diskFilling_boundary m hm _).trans (portSource_eq m hm a y hJ)
  have he : boundaryCircle (portSource m hm a y) = q :=
    (diskFilling_isSmoothEmbedding m hm).isEmbedding.injective (hB.trans (hY.trans hQ.symm))
  have hw : boundaryCircle (portSource m hm a y) ∈ sourceCollarOpen m hm a :=
    (sourceCollarOpen_boundary_iff m hm a _).mpr ⟨⟨y, hJ⟩, rfl⟩
  exact hq (he ▸ hw)

/-- The actual source advance is the swapped next dart of the real Seifert cycle. -/
theorem portDart_eq_next_swap (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    portDart m hm a = crossingSwap m (globalCycleDart m hm (finRotate 4 a)) := by
  have h := globalCycleDart_step m hm a
  change crossingSwap m (portDart m hm a) = globalCycleDart m hm (finRotate 4 a) at h
  have hs := congrArg (crossingSwap m) h
  simpa only [crossingSwap_apply, Fin.rev_rev] using hs

private theorem rotateFour (a : Fin 4) : finRotate 4 a = (![1, 2, 3, 0] : Fin 4 → Fin 4) a := by
  fin_cases a
  · exact finRotate_of_lt (n := 3) (k := 0) (by omega)
  · exact finRotate_of_lt (n := 3) (k := 1) (by omega)
  · exact finRotate_of_lt (n := 3) (k := 2) (by omega)
  · exact finRotate_last'
/-- Literal four incoming ports: L-last, K-first, L-first, K-last. -/
theorem portDart_eq_vector (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    portDart m hm a = (![((1, lastHalf m hm), 0), ((0, zeroHalf m hm), 0),
      ((1, zeroHalf m hm), 1), ((0, lastHalf m hm), 1)] : Fin 4 → CrossingDart m) a := by
  rw [portDart_eq_next_swap, rotateFour]
  fin_cases a <;> norm_num [globalCycleDart, dartCycleEquiv_apply, dartCycleMap, globalDart,
    crossingSwap_apply]

/-- Actual crossing labels are distinct, not inferred from distinct darts alone. -/
theorem portCrossing_injective (m : ℕ) (hm : 0 < m) : Injective (fun a : Fin 4 => (portDart m hm a).1) := by
  intro a b he
  change (portDart m hm a).1 = (portDart m hm b).1 at he
  rw [portDart_eq_vector, portDart_eq_vector] at he
  fin_cases a <;> fin_cases b <;> solve
  | rfl
  | have hbox := congrArg (fun q : CrossingIndex m => q.1.val) he
    norm_num at hbox
  | have hroot := congrArg (fun q : CrossingIndex m => q.2.val) he
    norm_num [zeroHalf, lastHalf] at hroot
    omega
theorem portGraph_projected_cap (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection (portGraph m hm a y) =
      actualCap m (portDart m hm a).1 (capForIncoming m (portDart m hm a).1 (portDart m hm a).2) y := by
  ext i
  fin_cases i <;> rfl

/-- Padded cap images remain separated on their WHOLE J windows. -/
theorem portGraph_ne (m : ℕ) (hm : 0 < m) (a b : Fin 4) (hab : a ≠ b) (y z : ℝ)
    (hy : y ∈ portNeighborhood m hm a) (hz : z ∈ portNeighborhood m hm b) :
    portGraph m hm a y ≠ portGraph m hm b z := by
  have hq : (portDart m hm a).1 ≠ (portDart m hm b).1 := fun h => hab (portCrossing_injective m hm h)
  have hY := portNeighborhood_subset_radius m hm a hy
  have hZ := portNeighborhood_subset_radius m hm b hz
  dsimp only [portRadius] at hY hZ
  have hy' : |y| < 2 * targetRadius m (portDart m hm a).1.2 := abs_lt.mpr ⟨by linarith [hY.1], hY.2⟩
  have hz' : |z| < 2 * targetRadius m (portDart m hm b).1.2 := abs_lt.mpr ⟨by linarith [hZ.1], hZ.2⟩
  intro he
  have hp := congrArg KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection he
  rw [portGraph_projected_cap, portGraph_projected_cap] at hp
  exact actualCaps_distinct_crossings_ne m _ _ hq _ _ y z hy' hz' hp

theorem sourceArc_pairwise_disjoint (m : ℕ) (hm : 0 < m) :
    Pairwise (fun a b : Fin 4 => Disjoint (sourceArc m hm a) (sourceArc m hm b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z ⟨y, hy⟩ ⟨w, hw⟩
  have he := congrArg (spatialCurve m hm) (hy.trans hw.symm)
  dsimp only [sourceRestriction] at he
  rw [portSource_eq m hm a y y.property, portSource_eq m hm b w w.property] at he
  exact portGraph_ne m hm a b hab y w y.property w.property he

theorem sourceCollarOpen_pairwise_disjoint (m : ℕ) (hm : 0 < m) :
    Pairwise (fun a b : Fin 4 => Disjoint (sourceCollarOpen m hm a) (sourceCollarOpen m hm b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact Set.disjoint_left.mp (sourceArc_pairwise_disjoint m hm hab)
    (sourceCollarOpen_inverse_mem m hm a p hp).1 (sourceCollarOpen_inverse_mem m hm b p hq).1

theorem axisAnchor_pairwise_disjoint (m : ℕ) (hm : 0 < m) :
    Pairwise (fun a b : Fin 4 => Disjoint (axisAnchor m hm a) (axisAnchor m hm b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro p ⟨y, hy, hY⟩ ⟨z, hz, hZ⟩
  exact portGraph_ne m hm a b hab y z (supportInterval_subset_J m hm a hy) (supportInterval_subset_J m hm b hz) (hY.trans hZ.symm)

/-- Other actual Seifert curves at literal height zero, not their disk interiors. -/
def otherCurve (m : ℕ) (hm : 0 < m) (c : LensIndex m) (z : Circle) : Space :=
  ![actualSeifertCircle m hm (some c) z 0, actualSeifertCircle m hm (some c) z 1, 0]

def otherCurves0 (m : ℕ) (hm : 0 < m) : Set Space := ⋃ c : LensIndex m, range (otherCurve m hm c)

theorem otherCurve_continuous (m : ℕ) (hm : 0 < m) (c : LensIndex m) : Continuous (otherCurve m hm c) := by
  have hc := (actualSeifertCircle_isSmoothEmbedding m hm (some c)).contMDiff.continuous
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z => actualSeifertCircle m hm (some c) z 0)
    exact (continuous_apply 0).comp hc
  · change Continuous (fun z => actualSeifertCircle m hm (some c) z 1)
    exact (continuous_apply 1).comp hc
  · exact continuous_const

theorem otherCurves0_isCompact (m : ℕ) (hm : 0 < m) : IsCompact (otherCurves0 m hm) := by
  apply isCompact_iUnion
  intro c
  simpa only [image_univ] using isCompact_univ.image (otherCurve_continuous m hm c)

private theorem projection_spatialCurve (m : ℕ) (hm : 0 < m) (z : Circle) :
    KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection (spatialCurve m hm z) = actualSeifertCircle m hm none z := by
  ext i
  fin_cases i <;> rfl

private theorem projection_otherCurve (m : ℕ) (hm : 0 < m) (c : LensIndex m) (z : Circle) :
    KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection (otherCurve m hm c z) = actualSeifertCircle m hm (some c) z := by
  ext i
  fin_cases i <;> rfl
theorem axisAnchor_disjoint_otherCurves0 (m : ℕ) (hm : 0 < m) (a : Fin 4) : Disjoint (axisAnchor m hm a) (otherCurves0 m hm) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨y, hy, hY⟩ hp
  rcases mem_iUnion.mp hp with ⟨c, z, hz⟩
  have hN : p ∈ range (spatialCurve m hm) :=
    ⟨portSource m hm a y, (portSource_eq m hm a y (supportInterval_subset_J m hm a hy)).trans hY⟩
  rcases hN with ⟨w, hw⟩
  have hn := congrArg KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection hw
  have hs := congrArg KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift.projection hz
  rw [projection_spatialCurve] at hn
  rw [projection_otherCurve] at hs
  exact Set.disjoint_left.mp (actualSeifertCircle_images_disjoint m hm none (some c) (by simp)) ⟨w, hn⟩ ⟨z, hs⟩

/-- Squared physical offset from the actual same-y cap graph, independent of side. -/
def physicalRadiusSq (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : Space) : ℝ :=
  (p 0 - portX m hm a (p 1 - portY m hm a)) ^ 2 + (p 2) ^ 2

/-- One larger literal closed reserve, covering both actual strandSign choices. -/
def reservedTube (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) : Set Space :=
  {p | p 1 - portY m hm a ∈ supportInterval m hm a ∧ physicalRadiusSq m hm a p ≤ ρ ^ 2}

theorem physicalRadiusSq_frameInverse (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : Space) :
    SupportedNormalTubeRotation.radiusSq (frameInverse m hm a side p) = physicalRadiusSq m hm a p := by
  fin_cases side
  · simp [SupportedNormalTubeRotation.radiusSq, frameInverse, physicalRadiusSq, strandSign]
  · simp [SupportedNormalTubeRotation.radiusSq, frameInverse, physicalRadiusSq, strandSign]
    ring

private def rawReserve (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) : Set Space :=
  {p | p 0 ∈ supportInterval m hm a ∧ SupportedNormalTubeRotation.radiusSq p ≤ ρ ^ 2}

private theorem rawReserve_isCompact (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) (hρ : 0 < ρ) : IsCompact (rawReserve m hm a ρ) := by
  let B : Fin 3 → Set ℝ := ![supportInterval m hm a, Icc (-ρ) ρ, Icc (-ρ) ρ]
  have hB : IsCompact {p : Space | ∀ i, p i ∈ B i} := by
    apply isCompact_pi_infinite
    intro i
    fin_cases i <;> exact isCompact_Icc
  have hclosed : IsClosed (rawReserve m hm a ρ) :=
    (isClosed_Icc.preimage (SupportedNormalTubeRotation.coordinate 0).continuous).inter
      (isClosed_le SupportedNormalTubeRotation.radiusSq_smooth.continuous continuous_const)
  apply hB.of_isClosed_subset hclosed
  intro p hp i
  fin_cases i
  · exact hp.1
  · change p 1 ∈ Icc (-ρ) ρ
    have h := hp.2
    dsimp [SupportedNormalTubeRotation.radiusSq] at h
    constructor <;> nlinarith [sq_nonneg (p 2)]
  · change p 2 ∈ Icc (-ρ) ρ
    have h := hp.2
    dsimp [SupportedNormalTubeRotation.radiusSq] at h
    constructor <;> nlinarith [sq_nonneg (p 1)]

private theorem reservedTube_raw_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (p : Space) :
    p ∈ reservedTube m hm a ρ ↔ frameInverse m hm a side p ∈ rawReserve m hm a ρ := by
  change (p 1 - portY m hm a ∈ supportInterval m hm a ∧ physicalRadiusSq m hm a p ≤ ρ ^ 2) ↔
    (frameInverse m hm a side p 0 ∈ supportInterval m hm a ∧ SupportedNormalTubeRotation.radiusSq (frameInverse m hm a side p) ≤ ρ ^ 2)
  rw [physicalRadiusSq_frameInverse]
  rfl

private theorem reservedTube_eq_image (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) :
    reservedTube m hm a ρ = frame m hm a side '' rawReserve m hm a ρ := by
  ext p
  constructor
  · intro hp
    exact ⟨_, (reservedTube_raw_iff m hm a side ρ p).mp hp, frame_frameInverse m hm a side p⟩
  · rintro ⟨q, hq, rfl⟩
    apply (reservedTube_raw_iff m hm a side ρ _).mpr
    simpa only [frameInverse_frame] using hq

theorem reservedTube_isCompact (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) (hρ : 0 < ρ) : IsCompact (reservedTube m hm a ρ) := by
  rw [reservedTube_eq_image m hm a 0 ρ]
  exact (rawReserve_isCompact m hm a ρ hρ).image (frame_smooth m hm a 0).continuous

/-- The full compact cutoff support lies in the genuine closed y interval. -/
theorem cutoffAngle_tsupport_subset_interval (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) :
    tsupport (cutoffAngle m hm a side) ⊆ supportInterval m hm a :=
  tsupport_mul_subset_left.trans (axialCutoff_tsupport_subset_interval m hm a)

theorem physicalSupport_subset_reservedTube (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) :
    physicalSupport m hm a side ρ ⊆ reservedTube m hm a ρ := by
  intro p hp
  apply (reservedTube_raw_iff m hm a side ρ p).mpr
  have hr := (mem_physicalSupport_iff m hm a side ρ p).mp hp
  exact ⟨cutoffAngle_tsupport_subset_interval m hm a side hr.1, hr.2⟩

/-- Actual Pi-space distance is bounded directly by the round normal radius. -/
theorem reservedTube_dist_axis_le (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) (hρ : 0 < ρ) (p : Space)
    (hp : p ∈ reservedTube m hm a ρ) : dist p (portGraph m hm a (p 1 - portY m hm a)) ≤ ρ := by
  have hr := hp.2
  dsimp [physicalRadiusSq] at hr
  have hx : |p 0 - portX m hm a (p 1 - portY m hm a)| ≤ ρ := abs_le.mpr ⟨by nlinarith [sq_nonneg (p 2)], by nlinarith [sq_nonneg (p 2)]⟩
  have hz : |p 2| ≤ ρ := abs_le.mpr ⟨by nlinarith [sq_nonneg (p 0 - portX m hm a (p 1 - portY m hm a))], by nlinarith [sq_nonneg (p 0 - portX m hm a (p 1 - portY m hm a))]⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hρ.le).mpr
  intro i
  fin_cases i
  · simpa [portGraph, Real.norm_eq_abs] using hx
  · simp [portGraph]
    exact hρ.le
  · simpa [portGraph, Real.norm_eq_abs] using hz

theorem reservedTube_subset_cthickening (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) (hρ : 0 < ρ) :
    reservedTube m hm a ρ ⊆ Metric.cthickening ρ (axisAnchor m hm a) := by
  intro p hp
  apply Metric.mem_cthickening_iff.mpr
  have hanchor : portGraph m hm a (p 1 - portY m hm a) ∈ axisAnchor m hm a := ⟨_, hp.1, rfl⟩
  apply (Metric.infEDist_le_edist_of_mem hanchor).trans
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (reservedTube_dist_axis_le m hm a ρ hρ p hp)

theorem reservedTube_height_bound (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) (hρ : 0 < ρ) (p : Space)
    (hp : p ∈ reservedTube m hm a ρ) : |p 2| ≤ ρ := by
  have hr := hp.2
  dsimp [physicalRadiusSq] at hr
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (p 0 - portX m hm a (p 1 - portY m hm a))]

/-- Reserve invariance is an actual all-time radius/y calculation. -/
theorem forward_mem_reservedTube_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) (p : Space) :
    forward m hm a side ρ t p ∈ reservedTube m hm a ρ ↔ p ∈ reservedTube m hm a ρ := by
  rw [reservedTube_raw_iff m hm a side, reservedTube_raw_iff m hm a side]
  simp only [forward, frameInverse_frame, rawReserve, mem_ofPred_eq, SupportedNormalTubeRotation.rotate_y,
    SupportedNormalTubeRotation.rotate_radiusSq]

private theorem finite_positive_lower_bound {ι : Type} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ r i := by
  classical
  let ε := (Finset.univ : Finset ι).inf' Finset.univ_nonempty r
  refine ⟨ε, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff (f := r) Finset.univ_nonempty).mpr (fun i _ => hr i)
  · intro i
    exact Finset.inf'_le r (Finset.mem_univ i)

/-- Actual compact separations, chosen uniformly over every port and actual side. -/
theorem exists_uniform_safe_radius (m : ℕ) (hm : 0 < m) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 ≤ 1 / 8 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 →
        (∀ a, Disjoint (reservedTube m hm a ρ) (farImage m hm a)) ∧
        Pairwise (fun a b : Fin 4 => Disjoint (reservedTube m hm a ρ) (reservedTube m hm b ρ)) ∧
        (∀ a, Disjoint (reservedTube m hm a ρ) (otherCurves0 m hm)) := by
  classical
  choose δF hFpos hFsep using (fun a : Fin 4 =>
    (axisAnchor_disjoint_farImage m hm a).exists_cthickenings (axisAnchor_isCompact m hm a) (farImage_isCompact m hm a).isClosed)
  choose δO hOpos hOsep using (fun a : Fin 4 =>
    (axisAnchor_disjoint_otherCurves0 m hm a).exists_cthickenings (axisAnchor_isCompact m hm a) (otherCurves0_isCompact m hm).isClosed)
  have hPair : ∀ a b : Fin 4, ∃ δ : ℝ, 0 < δ ∧ (a ≠ b →
      Disjoint (Metric.cthickening δ (axisAnchor m hm a)) (Metric.cthickening δ (axisAnchor m hm b))) := by
    intro a b
    by_cases hab : a = b
    · exact ⟨1, by norm_num, fun h => False.elim (h hab)⟩
    · obtain ⟨δ, hδ, hs⟩ := (axisAnchor_pairwise_disjoint m hm hab).exists_cthickenings
        (axisAnchor_isCompact m hm a) (axisAnchor_isCompact m hm b).isClosed
      exact ⟨δ, hδ, fun _ => hs⟩
  choose δP hPpos hPsep using hPair
  let gap : Fin 4 ⊕ (Fin 4 ⊕ (Fin 4 × Fin 4)) → ℝ :=
    Sum.elim δF (Sum.elim δO (fun q => δP q.1 q.2))
  have hgap : ∀ i, 0 < gap i := by
    rintro (a | a | ⟨a, b⟩)
    · exact hFpos a
    · exact hOpos a
    · exact hPpos a b
  obtain ⟨ε, hε, hεle⟩ := finite_positive_lower_bound gap hgap
  let ρ0 := min (1 / 8) ε
  have hρ0 : 0 < ρ0 := lt_min (by norm_num) hε
  refine ⟨ρ0, hρ0, min_le_left _ _, ?_⟩
  intro ρ hρ hsmall
  have hρF : ∀ a, ρ ≤ δF a := fun a => hsmall.trans ((min_le_right _ _).trans (hεle (Sum.inl a)))
  have hρO : ∀ a, ρ ≤ δO a := fun a => hsmall.trans ((min_le_right _ _).trans (hεle (Sum.inr (Sum.inl a))))
  have hρP : ∀ a b, ρ ≤ δP a b := fun a b => hsmall.trans ((min_le_right _ _).trans (hεle (Sum.inr (Sum.inr (a, b)))))
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact (hFsep a).mono
      ((reservedTube_subset_cthickening m hm a ρ hρ).trans (Metric.cthickening_mono (hρF a) _))
      (Metric.self_subset_cthickening _)
  · intro a b hab
    exact (hPsep a b hab).mono
      ((reservedTube_subset_cthickening m hm a ρ hρ).trans (Metric.cthickening_mono (hρP a b) _))
      ((reservedTube_subset_cthickening m hm b ρ hρ).trans (Metric.cthickening_mono (hρP a b) _))
  · intro a
    exact (hOsep a).mono
      ((reservedTube_subset_cthickening m hm a ρ hρ).trans (Metric.cthickening_mono (hρO a) _))
      (Metric.self_subset_cthickening _)

/-- Chosen only from the proved actual finite compact separation. -/
def safeRadius (m : ℕ) (hm : 0 < m) : ℝ := (exists_uniform_safe_radius m hm).choose

theorem safeRadius_pos (m : ℕ) (hm : 0 < m) : 0 < safeRadius m hm := (exists_uniform_safe_radius m hm).choose_spec.1

theorem safeRadius_le_eighth (m : ℕ) (hm : 0 < m) : safeRadius m hm ≤ 1 / 8 := (exists_uniform_safe_radius m hm).choose_spec.2.1

theorem reservedTube_disjoint_farImage (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) :
    Disjoint (reservedTube m hm a ρ) (farImage m hm a) := ((exists_uniform_safe_radius m hm).choose_spec.2.2 ρ hρ hsmall).1 a

theorem reservedTube_pairwise_disjoint (m : ℕ) (hm : 0 < m) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) :
    Pairwise (fun a b : Fin 4 => Disjoint (reservedTube m hm a ρ) (reservedTube m hm b ρ)) :=
  ((exists_uniform_safe_radius m hm).choose_spec.2.2 ρ hρ hsmall).2.1

theorem reservedTube_disjoint_otherCurves0 (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) :
    Disjoint (reservedTube m hm a ρ) (otherCurves0 m hm) := ((exists_uniform_safe_radius m hm).choose_spec.2.2 ρ hρ hsmall).2.2 a

/-- Every ORIGINAL boundary point inside a selected reserve is the actual cap axis. -/
theorem boundary_mem_tube_is_axis (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ) (hρ : 0 < ρ)
    (hsmall : ρ ≤ safeRadius m hm) (z : Circle) (hz : spatialCurve m hm z ∈ reservedTube m hm a ρ) :
    ∃ y ∈ supportInterval m hm a, portSource m hm a y = z ∧ spatialCurve m hm z = portGraph m hm a y := by
  have hw : boundaryCircle z ∈ sourceCollarOpen m hm a := by
    by_contra hn
    have hf : spatialCurve m hm z ∈ farImage m hm a := ⟨boundaryCircle z, hn, diskFilling_boundary m hm z⟩
    exact Set.disjoint_left.mp (reservedTube_disjoint_farImage m hm a ρ hρ hsmall) hz hf
  rcases (sourceCollarOpen_boundary_iff m hm a z).mp hw with ⟨y, hy⟩
  have hS : portSource m hm a y = z := hy
  have hG : spatialCurve m hm z = portGraph m hm a y := by
    rw [← hS]
    exact portSource_eq m hm a y y.property
  have hK := hz.1
  rw [hG] at hK
  have hyK : (y : ℝ) ∈ supportInterval m hm a := by simpa [portGraph] using hK
  exact ⟨y, hyK, hS, hG⟩

/-- Actual whole-boundary pointwise fixation for all REAL times, after real radius selection. -/
theorem forward_whole_boundary_fixed (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ)
    (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) (t : ℝ) (z : Circle) :
    forward m hm a side ρ t (spatialCurve m hm z) = spatialCurve m hm z := by
  by_cases hp : spatialCurve m hm z ∈ physicalSupport m hm a side ρ
  · obtain ⟨y, _, _, hG⟩ := boundary_mem_tube_is_axis m hm a ρ hρ hsmall z (physicalSupport_subset_reservedTube m hm a side ρ hp)
    rw [hG, forward_portGraph]
  · exact forward_off_support m hm a side ρ hρ t _ hp

theorem portMotion_whole_boundary_fixed (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ)
    (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) (t : unitInterval) (z : Circle) :
    portMotion m hm a side ρ (t, spatialCurve m hm z) = spatialCurve m hm z :=
  forward_whole_boundary_fixed m hm a side ρ hρ hsmall (t : ℝ) z

/-- Actual far-disk source images are pointwise unchanged throughout every real time. -/
theorem forward_farSource_fixed (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ)
    (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) (t : ℝ) (p : Disk) (hp : p ∉ sourceCollarOpen m hm a) :
    forward m hm a side ρ t (diskFilling m hm p) = diskFilling m hm p := by
  apply forward_off_support m hm a side ρ hρ t
  intro hn
  have hT := physicalSupport_subset_reservedTube m hm a side ρ hn
  exact Set.disjoint_left.mp (reservedTube_disjoint_farImage m hm a ρ hρ hsmall) hT ⟨p, hp, rfl⟩

theorem forward_farImage_fixed (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ)
    (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) (t : ℝ) (p : Space) (hp : p ∈ farImage m hm a) :
    forward m hm a side ρ t p = p := by
  rcases hp with ⟨q, hq, rfl⟩
  exact forward_farSource_fixed m hm a side ρ hρ hsmall t q hq

/-- Actual other Seifert curves at height zero are fixed; no disk interior is inferred. -/
theorem forward_otherCurve_fixed (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ)
    (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) (t : ℝ) (c : LensIndex m) (z : Circle) :
    forward m hm a side ρ t (otherCurve m hm c z) = otherCurve m hm c z := by
  apply forward_off_support m hm a side ρ hρ t
  intro hn
  have hT := physicalSupport_subset_reservedTube m hm a side ρ hn
  have hO : otherCurve m hm c z ∈ otherCurves0 m hm := mem_iUnion.mpr ⟨c, z, rfl⟩
  exact Set.disjoint_left.mp (reservedTube_disjoint_otherCurves0 m hm a ρ hρ hsmall) hT hO

/-- A real tube does not affect a distinct reserved port, uniformly over both actual signs. -/
theorem forward_other_reservedTube_fixed (m : ℕ) (hm : 0 < m) (a b : Fin 4) (hab : a ≠ b) (side : Fin 2) (ρ : ℝ)
    (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) (t : ℝ) (p : Space) (hp : p ∈ reservedTube m hm b ρ) :
    forward m hm a side ρ t p = p := by
  apply forward_off_support m hm a side ρ hρ t
  intro hn
  exact Set.disjoint_left.mp (reservedTube_pairwise_disjoint m hm ρ hρ hsmall hab)
    (physicalSupport_subset_reservedTube m hm a side ρ hn) hp

theorem reservedTube_low_height (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ)
    (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) (p : Space) (hp : p ∈ reservedTube m hm a ρ) : |p 2| ≤ 1 / 8 :=
  (reservedTube_height_bound m hm a ρ hρ p hp).trans (hsmall.trans (safeRadius_le_eighth m hm))

/-- Entire actual high little disks are outside every low reserve. -/
theorem highLensDisk_disjoint_reservedTube (m : ℕ) (hm : 0 < m) (a : Fin 4) (ρ : ℝ)
    (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) (c : LensIndex m) (H : ℝ) (hH : 1 / 8 < H) :
    Disjoint (range (lensSpaceDisk m hm c H)) (reservedTube m hm a ρ) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨q, hq⟩ hp
  have hheight : p 2 = H := by rw [← hq]; exact lensSpaceDisk_height m hm c H q
  have hlow := reservedTube_low_height m hm a ρ hρ hsmall p hp
  rw [hheight] at hlow
  linarith [le_abs_self H]

/-- Actual whole closed high little disks, not just their boundaries, are fixed at all real times. -/
theorem forward_highLensDisk_fixed (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ)
    (hρ : 0 < ρ) (hsmall : ρ ≤ safeRadius m hm) (t : ℝ) (c : LensIndex m) (H : ℝ) (hH : 1 / 8 < H) (q : Disk) :
    forward m hm a side ρ t (lensSpaceDisk m hm c H q) = lensSpaceDisk m hm c H q := by
  apply forward_off_support m hm a side ρ hρ t
  intro hn
  exact Set.disjoint_left.mp (highLensDisk_disjoint_reservedTube m hm a ρ hρ hsmall c H hH)
    ⟨q, rfl⟩ (physicalSupport_subset_reservedTube m hm a side ρ hn)

end KnotHolonomy.Family.DoubleTwistSeifertGlobalPortSeparation