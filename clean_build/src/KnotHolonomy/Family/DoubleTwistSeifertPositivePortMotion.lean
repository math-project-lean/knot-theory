import KnotHolonomy.Family.DoubleTwistSeifertPositiveBandPreparation
import KnotHolonomy.Family.DoubleTwistSeifertGlobalPortRotation
import KnotHolonomy.Family.DoubleTwistSeifertGlobalPortSeparation

/-! Actual generated positive signed quarter rotations and quadratic port shears.
This module is the full second preparation; whole glued surface/genus are separate.
All family geometry is generated from m/hm, never input as desired certificates. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 200000
set_option autoImplicit false
namespace KnotHolonomy.Family.DoubleTwistSeifertPositivePortMotion
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistCrossingIndex
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertLensFilling DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertPositiveBandPreparation
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

abbrev Space := DoubleTwistSeifertPositiveBandPreparation.Space
abbrev E2 := DoubleTwistSeifertPositiveBandPreparation.E2
abbrev PairPlane := ℝ×ℝ

/-- Actual axial padding, bounded simultaneously by the true source padding and radius. -/
def axialPad (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ :=
  min (DoubleTwistSeifertGlobalPortSources.paddingRadius m hm a/8) (endRadius m hm a/64)

theorem axialPad_pos (m : ℕ) (hm : 0<m) (a : Fin 4) : 0<axialPad m hm a := by
  unfold axialPad
  exact lt_min (by linarith [DoubleTwistSeifertGlobalPortSources.paddingRadius_pos m hm a]) (by linarith [endRadius_pos m hm a])

theorem axialPad_le_padding (m : ℕ) (hm : 0<m) (a : Fin 4) :
    axialPad m hm a≤DoubleTwistSeifertGlobalPortSources.paddingRadius m hm a/8 := min_le_left _ _

theorem axialPad_le_radius (m : ℕ) (hm : 0<m) (a : Fin 4) :
    axialPad m hm a≤endRadius m hm a/64 := min_le_right _ _

def axialPlateauRadius (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ :=
  3*endRadius m hm a/2+axialPad m hm a

def axialSupportRadius (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ :=
  3*endRadius m hm a/2+2*axialPad m hm a

theorem axialSupportRadius_pos (m : ℕ) (hm : 0<m) (a : Fin 4) :
    0<axialSupportRadius m hm a := by
  unfold axialSupportRadius
  linarith [endRadius_pos m hm a,axialPad_pos m hm a]

theorem axialSupportRadius_lt_sevenQuarter (m : ℕ) (hm : 0<m) (a : Fin 4) :
    axialSupportRadius m hm a<7*endRadius m hm a/4 := by
  unfold axialSupportRadius
  linarith [axialPad_le_radius m hm a,endRadius_pos m hm a]

/-- No identification of the old reserve with the smaller new active support. -/
def axialSupport (m : ℕ) (hm : 0<m) (a : Fin 4) : Set ℝ :=
  Icc (-axialSupportRadius m hm a) (axialSupportRadius m hm a)

theorem axialSupport_isCompact (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsCompact (axialSupport m hm a) := isCompact_Icc

theorem axialSupport_subset_oldSupport (m : ℕ) (hm : 0<m) (a : Fin 4) :
    axialSupport m hm a⊆DoubleTwistSeifertGlobalPortRotation.supportInterval m hm a := by
  intro y hy
  change -(3*endRadius m hm a/2+2*axialPad m hm a)≤y ∧
    y≤3*endRadius m hm a/2+2*axialPad m hm a at hy
  change -(3*endRadius m hm a/2)-3*DoubleTwistSeifertGlobalPortSources.paddingRadius m hm a/4≤y ∧
    y≤3*endRadius m hm a/2+3*DoubleTwistSeifertGlobalPortSources.paddingRadius m hm a/4
  constructor <;>linarith [hy.1,hy.2,axialPad_le_padding m hm a,DoubleTwistSeifertGlobalPortSources.paddingRadius_pos m hm a]

/-- Both smooth factors have a genuine full-cap plateau and compact wider support. -/
def axialCutoff (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) : ℝ :=
  Real.smoothTransition ((y+axialSupportRadius m hm a)/axialPad m hm a)*
    Real.smoothTransition ((axialSupportRadius m hm a-y)/axialPad m hm a)

theorem axialCutoff_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (axialCutoff m hm a) := by
  unfold axialCutoff
  fun_prop

theorem axialCutoff_bounds (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    axialCutoff m hm a y∈Icc (0:ℝ) 1 := by
  have hL0:=Real.smoothTransition.nonneg ((y+axialSupportRadius m hm a)/axialPad m hm a)
  have hL1:=Real.smoothTransition.le_one ((y+axialSupportRadius m hm a)/axialPad m hm a)
  have hR0:=Real.smoothTransition.nonneg ((axialSupportRadius m hm a-y)/axialPad m hm a)
  have hR1:=Real.smoothTransition.le_one ((axialSupportRadius m hm a-y)/axialPad m hm a)
  exact ⟨mul_nonneg hL0 hR0,(mul_le_mul_of_nonneg_left hR1 hL0).trans (by simpa using hL1)⟩

theorem axialCutoff_one (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤axialPlateauRadius m hm a) : axialCutoff m hm a y=1 := by
  have hp:=axialPad_pos m hm a
  have hb:=abs_le.mp hy
  have hL:1≤(y+axialSupportRadius m hm a)/axialPad m hm a :=by
    apply (le_div_iff₀ hp).mpr
    dsimp [axialSupportRadius,axialPlateauRadius] at hb ⊢
    linarith [hb.1]
  have hR:1≤(axialSupportRadius m hm a-y)/axialPad m hm a :=by
    apply (le_div_iff₀ hp).mpr
    dsimp [axialSupportRadius,axialPlateauRadius] at hb ⊢
    linarith [hb.2]
  simp [axialCutoff,Real.smoothTransition.one_of_one_le hL,Real.smoothTransition.one_of_one_le hR]

theorem axialCutoff_zero_left (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y≤-axialSupportRadius m hm a) : axialCutoff m hm a y=0 := by
  have hL:(y+axialSupportRadius m hm a)/axialPad m hm a≤0:=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (axialPad_pos m hm a).le
  simp [axialCutoff,Real.smoothTransition.zero_of_nonpos hL]

theorem axialCutoff_zero_right (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : axialSupportRadius m hm a≤y) : axialCutoff m hm a y=0 := by
  have hR:(axialSupportRadius m hm a-y)/axialPad m hm a≤0:=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (axialPad_pos m hm a).le
  simp [axialCutoff,Real.smoothTransition.zero_of_nonpos hR]

theorem axialCutoff_tsupport (m : ℕ) (hm : 0<m) (a : Fin 4) :
    tsupport (axialCutoff m hm a)⊆axialSupport m hm a := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  constructor
  · by_contra hn
    exact hy (axialCutoff_zero_left m hm a y (le_of_lt (lt_of_not_ge hn)))
  · by_contra hn
    exact hy (axialCutoff_zero_right m hm a y (le_of_lt (lt_of_not_ge hn)))

def quarterAngle (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) : ℝ :=
  (Real.pi/2)*axialCutoff m hm a y

theorem quarterAngle_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (quarterAngle m hm a) := contDiff_const.mul (axialCutoff_smooth m hm a)

theorem quarterAngle_bounds (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    quarterAngle m hm a y∈Icc (0:ℝ) (Real.pi/2) := by
  have hb:=axialCutoff_bounds m hm a y
  exact ⟨mul_nonneg (by positivity) hb.1,by dsimp [quarterAngle];nlinarith [Real.pi_pos,hb.2]⟩

/-- The actual adjacent-lens gap extends over the ENTIRE new support, including its padding. -/
theorem cap_gap_whole_support (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (_hy : y∈axialSupport m hm a) :
    footprintGap m hm≤capGap (endRadius m hm a) (endRadius m hm a/2) y := by
  by_cases hc:|y|≤3*endRadius m hm a/2
  · exact endCap_gap_from_actual_lens m hm a y hc
  · have hR:=endRadius_pos m hm a
    have hlarge:endRadius m hm a≤|y|:=by linarith [lt_of_not_ge hc]
    rw [capGap_outside (endRadius m hm a) (endRadius m hm a/2) hR y hlarge]
    linarith [footprintGap_le_endRadius_half m hm a]

/-- Actual root-chart validity on every new axial support point, before uniform thickening. -/
theorem support_axis_chart (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈axialSupport m hm a) :
    (y,0)∈endChartWindow m hm a ∧
      footprintGap m hm/2<cosineCoordinate m (endPhaseParameter m hm a (y,0)) := by
  have hY:|y|≤axialSupportRadius m hm a:=abs_le.mpr hy
  have hsmall:|y|<2*endRadius m hm a:=by
    linarith [axialSupportRadius_lt_sevenQuarter m hm a,endRadius_pos m hm a]
  have hc:cosineCoordinate m (endPhaseParameter m hm a (y,0))=
      capGap (endRadius m hm a) (endRadius m hm a/2) y:=by
    simpa only [endPhaseParameter,mul_zero,add_zero] using endClock_cosine m hm a y hsmall
  have hgap:=cap_gap_whole_support m hm a y hy
  have hg:=footprintGap_pos m hm
  refine ⟨⟨hsmall,?_,?_⟩,?_⟩
  · simpa only [endPhaseParameter,mul_zero,add_zero] using endClock_mem_source m hm a y
  · rw [hc]
    exact (lt_of_lt_of_le hg hgap).ne'
  · rw [hc]
    linarith

/-- The actual geometric open inequalities required by every low support point. -/
def rootTubeOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : Set PairPlane :=
  endChartWindow m hm a ∩{q | footprintGap m hm/2<cosineCoordinate m (endPhaseParameter m hm a q) ∧
    cosineCoordinate m (endPhaseParameter m hm a q)<4*endRadius m hm a}

theorem rootTubeOpen_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) : IsOpen (rootTubeOpen m hm a) := by
  have hC:=((cosineCoordinate_smooth m).comp (endPhaseParameter_smooth m hm a)).continuous
  exact (endChartWindow_isOpen m hm a).inter
    ((isOpen_lt continuous_const hC).inter (isOpen_lt hC continuous_const))

theorem support_axis_rootTube (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : y∈axialSupport m hm a) : (y,0)∈rootTubeOpen m hm a := by
  have h:=support_axis_chart m hm a y hy
  have hR:=endRadius_pos m hm a
  have hsmall:|y|<2*endRadius m hm a:=by
    have hb:=abs_le.mpr hy
    linarith [axialSupportRadius_lt_sevenQuarter m hm a]
  have hc:=endClock_cosine m hm a y hsmall
  have hG:=capGap_window_bound (endRadius m hm a) (endRadius m hm a/2) hR
    (by linarith) (by linarith) y hsmall
  refine ⟨h.1,h.2,?_⟩
  change cosineCoordinate m (endClock m hm a y+strandSign (attachingSides a)*0)<4*endRadius m hm a
  rw [mul_zero,add_zero,hc]
  linarith

/-- A positive closed normal width is GENERATED over the whole compact padded support. -/
theorem exists_port_root_radius (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ∃ρ : ℝ,0<ρ ∧∀y r : ℝ,y∈axialSupport m hm a→|r|≤ρ→(y,r)∈rootTubeOpen m hm a := by
  have hsub:axialSupport m hm a ×ˢ ({0}:Set ℝ)⊆rootTubeOpen m hm a:=by
    rintro ⟨y,r⟩ ⟨hy,hr⟩
    have he:r=0:=mem_singleton_iff.mp hr
    subst r
    exact support_axis_rootTube m hm a y hy
  obtain ⟨U,V,hU,hV,hAU,h0V,hUV⟩:=generalized_tube_lemma
    (axialSupport_isCompact m hm a) isCompact_singleton (rootTubeOpen_isOpen m hm a) hsub
  obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp hV (0:ℝ) (h0V (mem_singleton 0))
  refine ⟨δ/2,by linarith,?_⟩
  intro y r hy hr
  apply hUV
  refine ⟨hAU hy,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  linarith

def portRootRadius (m : ℕ) (hm : 0<m) (a : Fin 4) : ℝ :=
  (exists_port_root_radius m hm a).choose

theorem portRootRadius_pos (m : ℕ) (hm : 0<m) (a : Fin 4) : 0<portRootRadius m hm a :=
  (exists_port_root_radius m hm a).choose_spec.1

theorem portRootRadius_spec (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : y∈axialSupport m hm a) (hr : |r|≤portRootRadius m hm a) :
    (y,r)∈rootTubeOpen m hm a := (exists_port_root_radius m hm a).choose_spec.2 y r hy hr

/-- All four actual root widths and actual separated reserves have one positive common radius. -/
theorem exists_common_root_radius (m : ℕ) (hm : 0<m) :
    ∃ρ : ℝ,0<ρ ∧ρ≤DoubleTwistSeifertGlobalPortSeparation.safeRadius m hm ∧
      ∀a : Fin 4,ρ≤portRootRadius m hm a := by
  let ε:=(Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty (portRootRadius m hm)
  have hε:0<ε:=(Finset.lt_inf'_iff (f:=portRootRadius m hm) Finset.univ_nonempty).mpr
    (fun a _=>portRootRadius_pos m hm a)
  refine ⟨min (DoubleTwistSeifertGlobalPortSeparation.safeRadius m hm) ε,
    lt_min (DoubleTwistSeifertGlobalPortSeparation.safeRadius_pos m hm) hε,min_le_left _ _,?_⟩
  intro a
  exact (min_le_right _ _).trans (Finset.inf'_le (portRootRadius m hm) (Finset.mem_univ a))

def rootRadius (m : ℕ) (hm : 0<m) : ℝ := (exists_common_root_radius m hm).choose

theorem rootRadius_pos (m : ℕ) (hm : 0<m) : 0<rootRadius m hm :=
  (exists_common_root_radius m hm).choose_spec.1

theorem rootRadius_le_safe (m : ℕ) (hm : 0<m) :
    rootRadius m hm≤DoubleTwistSeifertGlobalPortSeparation.safeRadius m hm :=
  (exists_common_root_radius m hm).choose_spec.2.1

theorem rootRadius_spec (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : y∈axialSupport m hm a) (hr : |r|≤rootRadius m hm) :
    (y,r)∈rootTubeOpen m hm a :=
  portRootRadius_spec m hm a y r hy (hr.trans ((exists_common_root_radius m hm).choose_spec.2.2 a))

theorem rootRadius_le_eighth (m : ℕ) (hm : 0<m) : rootRadius m hm≤1/8 :=
  (rootRadius_le_safe m hm).trans (DoubleTwistSeifertGlobalPortSeparation.safeRadius_le_eighth m hm)

/-- The actual narrower active tube; this is not the entire old selected reserve. -/
def activeTube (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Space :=
  {w | w 1-DoubleTwistSeifertGlobalPortSources.portY m hm a∈axialSupport m hm a ∧
    DoubleTwistSeifertGlobalPortSeparation.physicalRadiusSq m hm a w≤(rootRadius m hm)^2}

theorem activeTube_subset_reserved (m : ℕ) (hm : 0<m) (a : Fin 4) :
    activeTube m hm a⊆DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) := by
  intro w hw
  exact ⟨axialSupport_subset_oldSupport m hm a hw.1,hw.2⟩

theorem activeTube_pairwise_disjoint (m : ℕ) (hm : 0<m) :
    Pairwise (fun a b : Fin 4=>Disjoint (activeTube m hm a) (activeTube m hm b)) := by
  intro a b hab
  exact (DoubleTwistSeifertGlobalPortSeparation.reservedTube_pairwise_disjoint m hm
    (rootRadius m hm) (rootRadius_pos m hm) (rootRadius_le_safe m hm) hab).mono
      (activeTube_subset_reserved m hm a) (activeTube_subset_reserved m hm b)

/-- The literal signed polynomial used in the SWAPPED actual normal coordinates (y,z,r). -/
def shearGraph (a : Fin 4) (q : PairPlane) : ℝ := -insideSign a*q.2^2

theorem shearGraph_smooth (a : Fin 4) : ContDiff ℝ ∞ (shearGraph a) := by
  unfold shearGraph
  fun_prop

theorem shearGraph_axis (a : Fin 4) (y : ℝ) : shearGraph a (y,0)=0 := by
  simp [shearGraph]

/-- This type is the OUTPUT of the already-proved generic producer, not a family input. -/
abbrev PortShearData (m : ℕ) (hm : 0<m) (a : Fin 4) :=
  KnotHolonomy.Geometry.SupportedGraphShear.Realization (shearGraph a)
    (-axialPlateauRadius m hm a) (-(3*endRadius m hm a/2)) (3*endRadius m hm a/2)
    (axialPlateauRadius m hm a) (rootRadius m hm/2) (rootRadius m hm/2)

theorem portShearData_nonempty (m : ℕ) (hm : 0<m) (a : Fin 4) : Nonempty (PortShearData m hm a) := by
  apply KnotHolonomy.Geometry.SupportedGraphShear.exists_supported_graph_shear
  · dsimp [axialPlateauRadius];linarith [axialPad_pos m hm a]
  · linarith [endRadius_pos m hm a]
  · dsimp [axialPlateauRadius];linarith [axialPad_pos m hm a]
  · linarith [rootRadius_pos m hm]
  · linarith [rootRadius_pos m hm]
  · exact (shearGraph_smooth a).contDiffOn
  · intro y _
    exact shearGraph_axis a y

def portShearData (m : ℕ) (hm : 0<m) (a : Fin 4) : PortShearData m hm a :=
  Classical.choice (portShearData_nonempty m hm a)

theorem portShear_radius_pos (m : ℕ) (hm : 0<m) (a : Fin 4) : 0<(portShearData m hm a).R :=
  (portShearData m hm a).R_pos

theorem portShear_radius_le (m : ℕ) (hm : 0<m) (a : Fin 4) :
    (portShearData m hm a).R≤rootRadius m hm/8 := by
  have h:=(portShearData m hm a).R_normal
  change (portShearData m hm a).R≤(rootRadius m hm/2)/4 at h
  linarith

/-- One fixed genuine linear adapter, not a norm/isometry identification: (y,r,z)->(y,z,r). -/
def swapNormalsLinear : Space≃ₗ[ℝ]Space where
  toFun p:=![p 0,p 2,p 1]
  invFun p:=![p 0,p 2,p 1]
  left_inv p:=by ext i;fin_cases i <;>rfl
  right_inv p:=by ext i;fin_cases i <;>rfl
  map_add' p q:=by ext i;fin_cases i <;>rfl
  map_smul' c p:=by ext i;fin_cases i <;>rfl

def swapNormals : Space≃L[ℝ]Space:=swapNormalsLinear.toContinuousLinearEquiv

@[simp] theorem swapNormals_apply (p : Space) : swapNormals p=![p 0,p 2,p 1] :=rfl
@[simp] theorem swapNormals_symm_apply (p : Space) : swapNormals.symm p=![p 0,p 2,p 1] :=rfl

/-- Literal round raw support before applying the actual nonlinear cap frame. -/
def rawActiveTube (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Space :=
  {p | p 0∈axialSupport m hm a ∧KnotHolonomy.Geometry.SupportedNormalTubeRotation.radiusSq p≤(rootRadius m hm)^2}

/-- Both signed normal coordinates are controlled by the genuine round bound. -/
theorem rawActiveTube_normal_bounds (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Space)
    (hp : p∈rawActiveTube m hm a) : |p 1|≤rootRadius m hm ∧|p 2|≤rootRadius m hm := by
  have hr:=hp.2
  dsimp [KnotHolonomy.Geometry.SupportedNormalTubeRotation.radiusSq] at hr
  have hρ:=rootRadius_pos m hm
  constructor <;>apply abs_le.mpr <;>constructor <;>nlinarith [sq_nonneg (p 1),sq_nonneg (p 2)]

/-- Every raw active point has its actual, unclipped local source and positive cosine margin. -/
theorem rawActiveTube_root_margin (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Space)
    (hp : p∈rawActiveTube m hm a) : (p 0,p 1)∈rootTubeOpen m hm a :=
  rootRadius_spec m hm a (p 0) (p 1) hp.1 (rawActiveTube_normal_bounds m hm a p hp).1

/-- TRUE inverse identity only on the actual bounded root chart, never globally extrapolated. -/
theorem bounded_end_inverse (m : ℕ) (hm : 0<m) (a : Fin 4) (s : ℝ)
    (hs : s∈(cosineChart m (endRoot m hm a)).source)
    (hc0 : 0<cosineCoordinate m s) (hc : cosineCoordinate m s<4*endRadius m hm a) :
    actualInverse m (endRoot m hm a) (cosineCoordinate m s)=s := by
  have hab:|cosineCoordinate m s|≤4*targetRadius m (endRoot m hm a):=by
    rw [abs_of_pos hc0]
    exact hc.le
  unfold actualInverse
  rw [safeClamp_identity _ (targetRadius_pos m (endRoot m hm a)) _ hab]
  simpa only [cosineChart_apply] using (cosineChart m (endRoot m hm a)).left_inv hs

/-- The actual normal-coordinate root margin forces a strict first/last gap order. -/
theorem rootTube_clock_gap (m : ℕ) (hm : 0<m) (a : Fin 4) (q : PairPlane)
    (hq : q∈rootTubeOpen m hm a) :
    endPhaseParameter m hm a q<firstGapClock m hm ∨lastGapClock m hm<endPhaseParameter m hm a q := by
  let s:=endPhaseParameter m hm a q
  let t:=footprintGap m hm/2
  have ht:0<t:=by dsimp [t];linarith [footprintGap_pos m hm]
  have hc0:0<cosineCoordinate m s:=ht.trans hq.2.1
  have hInv:=bounded_end_inverse m hm a s hq.1.2.1 hc0 hq.2.2
  have htI:t∈Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)):=by
    change t∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    have htR:t≤endRadius m hm a/4:=by
      dsimp [t]
      linarith [footprintGap_le_endRadius_half m hm a]
    constructor <;>linarith [htR,endRadius_pos m hm a]
  have hcI:cosineCoordinate m s∈Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)):=by
    change cosineCoordinate m s∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    constructor <;>linarith [hq.2.2,endRadius_pos m hm a]
  have hmono:=normalizedInverse_strictMonoOn m (endRoot m hm a) htI hcI hq.2.1
  dsimp [normalizedInverse] at hmono
  rw [hInv,endSlope_eq] at hmono
  have hp:0<strandSign (attachingSides a)*(s-actualInverse m (endRoot m hm a) t):=by
    have hpi:0<2*Real.pi:=by positivity
    by_contra hn
    have he:(2*Real.pi)*(strandSign (attachingSides a)*(s-actualInverse m (endRoot m hm a) t))=
        (2*Real.pi*strandSign (attachingSides a))*s-
          (2*Real.pi*strandSign (attachingSides a))*actualInverse m (endRoot m hm a) t:=by ring
    have hz:=mul_nonpos_of_nonneg_of_nonpos hpi.le (le_of_not_gt hn)
    rw [he] at hz
    exact not_lt_of_ge hz (sub_pos.mpr hmono)
  rw [endRoot_eq_vector] at hp
  fin_cases a
  · right;dsimp [attachingSides,strandSign,lastGapClock,s,t] at hp ⊢;linarith
  · left;dsimp [attachingSides,strandSign,firstGapClock,s,t] at hp ⊢;linarith
  · left;dsimp [attachingSides,strandSign,firstGapClock,s,t] at hp ⊢;linarith
  · right;dsimp [attachingSides,strandSign,lastGapClock,s,t] at hp ⊢;linarith

/-- The whole new support, not merely old closedEndRectangle, has actual zero profiles. -/
theorem rootTube_profiles_zero (m : ℕ) (hm : 0<m) (a : Fin 4) (q : PairPlane)
    (hq : q∈rootTubeOpen m hm a) :
    carrierHeight m hm (heightLevel m hm) (endPhaseParameter m hm a q)=0 ∧
      positiveHeight m hm (endPhaseParameter m hm a q)=0 ∧
      splitBeta m hm (endPhaseParameter m hm a q)=0 := by
  have hβ:splitBeta m hm (endPhaseParameter m hm a q)=0:=by
    apply splitBeta_eq_zero
    change splitThreshold m hm≤|cosineCoordinate m (endPhaseParameter m hm a q)|
    have hC:0<cosineCoordinate m (endPhaseParameter m hm a q):=by linarith [hq.2.1,footprintGap_pos m hm]
    rw [abs_of_pos hC]
    linarith [hq.2.1,splitThreshold_le_gap m hm,footprintGap_pos m hm]
  rcases rootTube_clock_gap m hm a q hq with hL|hR
  · exact ⟨carrierHeight_zero_left m hm _ _ (hL.le.trans (leftZeroCut_bounds m hm).1.le),
      positiveHeight_zero_left m hm _ hL.le,hβ⟩
  · exact ⟨carrierHeight_zero_right m hm _ _ ((rightZeroCut_bounds m hm).2.le.trans hR.le),
      positiveHeight_zero_right m hm _ hR.le,hβ⟩

/-- Strict-root monotonicity derives the true radial sign from the actual end gate. -/
theorem rootTube_radial_nonpos (m : ℕ) (hm : 0<m) (a : Fin 4) (q : PairPlane)
    (hy : q.1∈axialSupport m hm a) (hq : q∈rootTubeOpen m hm a)
    (hle : cosineCoordinate m (endPhaseParameter m hm a q)≤
      capGap (endRadius m hm a) (endRadius m hm a/2) q.1) : q.2≤0 := by
  have ha:=support_axis_rootTube m hm a q.1 hy
  have hsmall:|q.1|<2*endRadius m hm a:=ha.1.1
  have haxis:cosineCoordinate m (endPhaseParameter m hm a (q.1,0))=
      capGap (endRadius m hm a) (endRadius m hm a/2) q.1:=by
    simpa only [endPhaseParameter,mul_zero,add_zero] using endClock_cosine m hm a q.1 hsmall
  have hS0:0<cosineCoordinate m (endPhaseParameter m hm a q):=by linarith [hq.2.1,footprintGap_pos m hm]
  have hA0:0<cosineCoordinate m (endPhaseParameter m hm a (q.1,0)):=by linarith [ha.2.1,footprintGap_pos m hm]
  have hInvS:=bounded_end_inverse m hm a _ hq.1.2.1 hS0 hq.2.2
  have hInvA:=bounded_end_inverse m hm a _ ha.1.2.1 hA0 ha.2.2
  have hSI:cosineCoordinate m (endPhaseParameter m hm a q)∈
      Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)):=by
    change cosineCoordinate m (endPhaseParameter m hm a q)∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    exact ⟨by linarith [endRadius_pos m hm a],hq.2.2⟩
  have hAI:cosineCoordinate m (endPhaseParameter m hm a (q.1,0))∈
      Ioo (-(4*targetRadius m (endRoot m hm a))) (4*targetRadius m (endRoot m hm a)):=by
    change cosineCoordinate m (endPhaseParameter m hm a (q.1,0))∈Ioo (-(4*endRadius m hm a)) (4*endRadius m hm a)
    exact ⟨by linarith [endRadius_pos m hm a],ha.2.2⟩
  have hmono:=(normalizedInverse_strictMonoOn m (endRoot m hm a)).monotoneOn hSI hAI (by rwa [haxis])
  dsimp [normalizedInverse] at hmono
  rw [hInvS,hInvA,endSlope_eq] at hmono
  have he:(2*Real.pi*strandSign (attachingSides a))*endPhaseParameter m hm a q-
      (2*Real.pi*strandSign (attachingSides a))*endPhaseParameter m hm a (q.1,0)=(2*Real.pi)*q.2:=by
    unfold endPhaseParameter
    calc _=2*Real.pi*(strandSign (attachingSides a))^2*q.2:=by ring
         _=(2*Real.pi)*q.2:=by rw [strandSign_sq];ring
  have hn:=sub_nonpos.mpr hmono
  rw [he] at hn
  by_contra hg
  exact not_lt_of_ge hn (mul_pos (by positivity) (lt_of_not_ge hg))

/-- Literal finite translated strip separation, proved without private decoder access. -/
theorem physicalBox_unique_on_strip (m : ℕ) (p q : Fin 2) (s t : ℝ)
    (hs : s∈Icc (-1) (width m-1)) (ht : t∈Icc (-1) (width m-1))
    (he : physicalTranslation m p 0+s=physicalTranslation m q 0+t) : p=q := by
  fin_cases p <;>fin_cases q
  · rfl
  · exfalso
    change (1:ℝ)+s=width m+5+t at he
    linarith [hs.2,ht.1]
  · exfalso
    change width m+5+s=(1:ℝ)+t at he
    linarith [hs.1,ht.2]
  · rfl

theorem rootTube_phase_in_box_strip (m : ℕ) (hm : 0<m) (a : Fin 4) (q : PairPlane)
    (hq : q∈rootTubeOpen m hm a) : endPhaseParameter m hm a q∈Icc (-1) (width m-1) := by
  have hs:=cosineChart_source_range m (endRoot m hm a) hq.1.2.1
  have h0:0≤((endRoot m hm a).val:ℝ):=Nat.cast_nonneg _
  have htop:((endRoot m hm a).val:ℝ)+1≤2*(m:ℝ):=by
    exact_mod_cast (show (endRoot m hm a).val+1≤2*m from by have h:=(endRoot m hm a).isLt;omega)
  dsimp [rootParameter] at hs
  dsimp [width]
  constructor <;>linarith [hs.1,hs.2]

/-- These are the actual global cap-frame coordinates of the literal positive ribbon point. -/
def bandPortCoordinates (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Fin 2) (x : E2) : Space :=
  DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a)
    (familyRibbon m hm p (positiveHeight m hm) x)

theorem bandPortCoordinates_mem_raw (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Fin 2) (x : E2)
    (hw : familyRibbon m hm p (positiveHeight m hm) x∈activeTube m hm a) :
    bandPortCoordinates m hm a p x∈rawActiveTube m hm a := by
  constructor
  · exact hw.1
  · change KnotHolonomy.Geometry.SupportedNormalTubeRotation.radiusSq
      (DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a)
        (familyRibbon m hm p (positiveHeight m hm) x))≤(rootRadius m hm)^2
    rw [DoubleTwistSeifertGlobalPortSeparation.physicalRadiusSq_frameInverse]
    exact hw.2

/-- First coordinate reconstruction proves the ACTUAL box and clock on the WHOLE active support. -/
theorem bandPort_box_clock (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm)
    (hw : familyRibbon m hm p (positiveHeight m hm) x∈activeTube m hm a) :
    p=endBox m hm a ∧x 0=endPhaseParameter m hm a
      (bandPortCoordinates m hm a p x 0,bandPortCoordinates m hm a p x 1) := by
  let q:=bandPortCoordinates m hm a p x
  have hq:=rawActiveTube_root_margin m hm a q (bandPortCoordinates_mem_raw m hm a p x hw)
  have hs:=rootTube_phase_in_box_strip m hm a (q 0,q 1) hq
  have hxb:=(trimmedBandSource_subset_boxBand m hm hx).1
  have hrec:=DoubleTwistSeifertGlobalPortSources.frame_frameInverse m hm a (attachingSides a)
    (familyRibbon m hm p (positiveHeight m hm) x)
  have hX:=congrArg (fun w : Space=>w 0) hrec
  change DoubleTwistSeifertGlobalPortSources.portX m hm a (q 0)+strandSign (attachingSides a)*q 1=
    familyRibbon m hm p (positiveHeight m hm) x 0 at hX
  rw [familyRibbon_coordinate_zero] at hX
  have hclock:physicalTranslation m p 0+x 0=physicalTranslation m (endBox m hm a) 0+
      endPhaseParameter m hm a (q 0,q 1):=by
    unfold endPhaseParameter endClock
    linarith [hX]
  have hp:=physicalBox_unique_on_strip m p (endBox m hm a) (x 0) _ hxb hs hclock
  refine ⟨hp,?_⟩
  rw [hp] at hclock
  linarith [hclock]

/-- The reconstructed axial coordinate is the real physicalY of the actual E2 source. -/
theorem bandPort_axial_eq (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm)
    (hw : familyRibbon m hm p (positiveHeight m hm) x∈activeTube m hm a) :
    bandPortCoordinates m hm a p x 0=physicalY m x := by
  have hp:=(bandPort_box_clock m hm a p x hx hw).1
  have hY:DoubleTwistSeifertGlobalPortSources.portY m hm a=physicalTranslation m p 1:=by
    change physicalTranslation m (endBox m hm a) 1=physicalTranslation m p 1
    rw [hp]
  change familyRibbon m hm p (positiveHeight m hm) x 1-DoubleTwistSeifertGlobalPortSources.portY m hm a=physicalY m x
  rw [familyRibbon_coordinate_one,hY]
  dsimp [physicalY]
  ring

/-- Whole active-support source profiles and actual physical height vanish by the generated root margin. -/
theorem bandPort_profiles_height_zero (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm)
    (hw : familyRibbon m hm p (positiveHeight m hm) x∈activeTube m hm a) :
    carrierHeight m hm (heightLevel m hm) (x 0)=0 ∧positiveHeight m hm (x 0)=0 ∧
      splitBeta m hm (x 0)=0 ∧familyRibbon m hm p (positiveHeight m hm) x 2=0 ∧
      bandPortCoordinates m hm a p x 2=0 := by
  have hq:=rawActiveTube_root_margin m hm a _ (bandPortCoordinates_mem_raw m hm a p x hw)
  have hp:=rootTube_profiles_zero m hm a _ hq
  have hs:=(bandPort_box_clock m hm a p x hx hw).2
  rw [←hs] at hp
  have hZ:familyRibbon m hm p (positiveHeight m hm) x 2=0:=by
    rw [familyRibbon_coordinate_two,hp.2.1,hp.2.2]
    simp
  exact ⟨hp.1,hp.2.1,hp.2.2,hZ,hZ⟩

/-- Positive cosine and the TRUE local inverse force actual root-source outward order. -/
theorem rootTube_outward (m : ℕ) (hm : 0<m) (a : Fin 4) (q : PairPlane)
    (hq : q∈rootTubeOpen m hm a) :
    0<strandSign (attachingSides a)*(endPhaseParameter m hm a q-rootParameter m (endRoot m hm a)) := by
  have hc0 : 0<cosineCoordinate m (endPhaseParameter m hm a q) := by
    linarith [hq.2.1,footprintGap_pos m hm]
  have hInv:=bounded_end_inverse m hm a _ hq.1.2.1 hc0 hq.2.2
  have hsmall : |cosineCoordinate m (endPhaseParameter m hm a q)|<4*targetRadius m (endRoot m hm a) := by
    rw [abs_of_pos hc0]
    exact hq.2.2
  have he:=actualInverse_sub_root_product_pos m (endRoot m hm a) _ hsmall hc0.ne'
  rw [hInv,endSlope_eq] at he
  by_contra hn
  have hp:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hc0.le
  have hp':=mul_nonpos_of_nonneg_of_nonpos (show 0≤2*Real.pi by positivity) hp
  apply not_lt_of_ge hp'
  convert he using 1; ring

/-- The actual first/last trimmed gate controls the WHOLE support, without a rectangle premise. -/
theorem bandPort_actual_gate (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm)
    (hw : familyRibbon m hm p (positiveHeight m hm) x∈activeTube m hm a) :
    |bandPortCoordinates m hm a p x 0|≤endRadius m hm a ∧
      cosineCoordinate m (x 0)≤capGap (endRadius m hm a) (endRadius m hm a/2)
        (bandPortCoordinates m hm a p x 0) := by
  have hq:=rawActiveTube_root_margin m hm a _ (bandPortCoordinates_mem_raw m hm a p x hw)
  have ho:=rootTube_outward m hm a _ hq
  have hs:=(bandPort_box_clock m hm a p x hx hw).2
  have hy:=bandPort_axial_eq m hm a p x hx hw
  rw [←hs,endRoot_eq_vector] at ho
  have hfirst:=hx.1.2
  have hlast:=hx.2
  change firstClock m hm≤x 0 ∨ |physicalY m x|≤firstRadius m hm ∧
    cosineCoordinate m (x 0)≤capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m x) at hfirst
  change x 0≤lastClock m hm ∨ |physicalY m x|≤lastRadius m hm ∧
    cosineCoordinate m (x 0)≤capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m x) at hlast
  rw [←hy] at hfirst hlast
  rw [endRadius_eq_vector]
  fin_cases a
  · norm_num [attachingSides,strandSign] at ho
    change lastClock m hm<x 0 at ho
    exact hlast.resolve_left (not_le.mpr ho)
  · norm_num [attachingSides,strandSign] at ho
    change x 0<firstClock m hm at ho
    exact hfirst.resolve_left (not_le.mpr ho)
  · norm_num [attachingSides,strandSign] at ho
    change x 0<firstClock m hm at ho
    exact hfirst.resolve_left (not_le.mpr ho)
  · norm_num [attachingSides,strandSign] at ho
    change lastClock m hm<x 0 at ho
    exact hlast.resolve_left (not_le.mpr ho)

theorem bandPort_radial_nonpos (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm)
    (hw : familyRibbon m hm p (positiveHeight m hm) x∈activeTube m hm a) :
    bandPortCoordinates m hm a p x 1≤0 := by
  have hraw:=bandPortCoordinates_mem_raw m hm a p x hw
  have hgate:=(bandPort_actual_gate m hm a p x hx hw).2
  rw [(bandPort_box_clock m hm a p x hx hw).2] at hgate
  exact rootTube_radial_nonpos m hm a _ hraw.1
    (rawActiveTube_root_margin m hm a _ hraw) hgate

/-- Bounded actual quarter rotation for every real tau. -/
def rawRotation (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) : Space :=
  SupportedNormalTubeRotation.rotate (quarterAngle m hm a)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (Real.smoothTransition (2*tau)) p

def rawRotationInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) : Space :=
  SupportedNormalTubeRotation.rotate (quarterAngle m hm a)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (-Real.smoothTransition (2*tau)) p

@[simp] theorem rawRotation_inverse_left (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    rawRotationInverse m hm a tau (rawRotation m hm a tau p)=p :=
  SupportedNormalTubeRotation.rotate_inverse _ _ _ p

@[simp] theorem rawRotation_inverse_right (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    rawRotation m hm a tau (rawRotationInverse m hm a tau p)=p := by
  simpa only [rawRotation,rawRotationInverse,neg_neg] using SupportedNormalTubeRotation.rotate_inverse (quarterAngle m hm a)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm)) (-Real.smoothTransition (2*tau)) p

theorem rawRotation_joint_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>rawRotation m hm a q.1 q.2) := by
  have ht : ContDiff ℝ ∞ (fun q : ℝ×Space=>Real.smoothTransition (2*q.1)) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun q : ℝ×Space=>SupportedNormalTubeRotation.rotate (quarterAngle m hm a)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm)) q.1 q.2) :=
    SupportedNormalTubeRotation.joint_smooth _ _ (quarterAngle_smooth m hm a)
      (DoubleTwistSeifertGlobalPortRotation.radialCutoff_smooth _)
  exact hr.comp (ht.prodMk contDiff_snd)

theorem rawRotationInverse_joint_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>rawRotationInverse m hm a q.1 q.2) := by
  have ht : ContDiff ℝ ∞ (fun q : ℝ×Space=>-Real.smoothTransition (2*q.1)) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun q : ℝ×Space=>SupportedNormalTubeRotation.rotate (quarterAngle m hm a)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm)) q.1 q.2) :=
    SupportedNormalTubeRotation.joint_smooth _ _ (quarterAngle_smooth m hm a)
      (DoubleTwistSeifertGlobalPortRotation.radialCutoff_smooth _)
  exact hr.comp (ht.prodMk contDiff_snd)
/-- Literal (y,z,r) shear, distinct from the old unrotated graph. -/
def rawShear (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) : Space :=
  swapNormals (SupportedGraphShear.shear (portShearData m hm a).H (portShearData m hm a).ηw
    (2*tau-1) (swapNormals p))

def rawShearInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) : Space :=
  swapNormals (SupportedGraphShear.inverse (portShearData m hm a).H (portShearData m hm a).ηw
    (2*tau-1) (swapNormals p))

@[simp] theorem swapNormals_twice (p : Space) : swapNormals (swapNormals p)=p := by
  ext i
  fin_cases i <;>rfl

@[simp] theorem rawShear_inverse_left (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    rawShearInverse m hm a tau (rawShear m hm a tau p)=p := by
  rw [rawShearInverse,rawShear,swapNormals_twice,(portShearData m hm a).inverse_left,swapNormals_twice]

@[simp] theorem rawShear_inverse_right (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    rawShear m hm a tau (rawShearInverse m hm a tau p)=p := by
  rw [rawShearInverse,rawShear,swapNormals_twice,(portShearData m hm a).inverse_right,swapNormals_twice]

theorem rawShear_joint_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>rawShear m hm a q.1 q.2) :=
  swapNormals.contDiff.comp ((SupportedGraphShear.shear_joint_smooth _ _
    (portShearData m hm a).H_smooth (portShearData m hm a).ηw_smooth).comp
    ((contDiff_const.mul contDiff_fst |>.sub contDiff_const).prodMk (swapNormals.contDiff.comp contDiff_snd)))

theorem rawShearInverse_joint_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>rawShearInverse m hm a q.1 q.2) :=
  swapNormals.contDiff.comp ((portShearData m hm a).inverse_smooth.comp
    ((contDiff_const.mul contDiff_fst |>.sub contDiff_const).prodMk (swapNormals.contDiff.comp contDiff_snd)))

/-- The whole swapped SG support box lies in the actual smaller round tube. -/
theorem shearBox_subset_rawTube (m : ℕ) (hm : 0<m) (a : Fin 4) (D : PortShearData m hm a) :
    SupportedGraphShear.box D.yL D.yR D.R (rootRadius m hm/2) ⊆
      {p : Space | swapNormals p∈rawActiveTube m hm a} := by
  intro p hp
  have hL:=D.yL_between.1
  have hR:=D.yR_between.2
  have hnorm:=D.R_normal
  change D.R≤(rootRadius m hm/2)/4 at hnorm
  have hρ:=rootRadius_pos m hm
  have hsq1 : (p 1)^2≤D.R^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (p 1)) D.R_pos.le).mpr hp.2.1
  have hsq2 : (p 2)^2≤(rootRadius m hm/2)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (p 2)) (by positivity : 0≤rootRadius m hm/2)).mpr hp.2.2
  constructor
  · change -axialSupportRadius m hm a≤p 0 ∧p 0≤axialSupportRadius m hm a
    dsimp [axialPlateauRadius,axialSupportRadius] at hL hR ⊢
    constructor <;>linarith [hp.1.1,hp.1.2,axialPad_pos m hm a]
  · change (p 2)^2+(p 1)^2≤(rootRadius m hm)^2
    nlinarith [D.R_pos]

/-- Invariance is proved for BOTH directions from the genuine invariant box. -/
theorem rawShear_invariant (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space)
    (hp : p∈rawActiveTube m hm a) :
    rawShear m hm a tau p∈rawActiveTube m hm a ∧
      rawShearInverse m hm a tau p∈rawActiveTube m hm a := by
  let T : Set Space:={q | swapNormals q∈rawActiveTube m hm a}
  have hB:=shearBox_subset_rawTube m hm a (portShearData m hm a)
  have hi:=SupportedGraphShear.Realization.container_invariant _ _ _ _ _ _ _ (portShearData m hm a) (2*tau-1) T hB
  have hswap : swapNormals p∈T := by simpa only [T,mem_ofPred_eq,swapNormals_twice] using hp
  constructor
  · change SupportedGraphShear.shear (portShearData m hm a).H (portShearData m hm a).ηw (2*tau-1) (swapNormals p)∈T
    exact hi.1 ▸ (show SupportedGraphShear.shear (portShearData m hm a).H
      (portShearData m hm a).ηw (2*tau-1) (swapNormals p)∈
      SupportedGraphShear.shear (portShearData m hm a).H (portShearData m hm a).ηw (2*tau-1) ''T
      from ⟨swapNormals p,hswap,rfl⟩)
  · change SupportedGraphShear.inverse (portShearData m hm a).H (portShearData m hm a).ηw (2*tau-1) (swapNormals p)∈T
    exact hi.2 ▸ (show SupportedGraphShear.inverse (portShearData m hm a).H
      (portShearData m hm a).ηw (2*tau-1) (swapNormals p)∈
      SupportedGraphShear.inverse (portShearData m hm a).H (portShearData m hm a).ηw (2*tau-1) ''T
      from ⟨swapNormals p,hswap,rfl⟩)

theorem rawShear_off_tube (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space)
    (hp : p∉rawActiveTube m hm a) : rawShear m hm a tau p=p ∧rawShearInverse m hm a tau p=p := by
  have hn : swapNormals p∉SupportedGraphShear.box (portShearData m hm a).yL
      (portShearData m hm a).yR (portShearData m hm a).R (rootRadius m hm/2) := by
    intro h
    have hraw : swapNormals (swapNormals p)∈rawActiveTube m hm a := shearBox_subset_rawTube m hm a (portShearData m hm a) h
    exact hp (by simpa only [swapNormals_twice] using hraw)
  have hi:=(portShearData m hm a).off_box (2*tau-1) (swapNormals p) hn
  constructor
  · rw [rawShear,hi.1,swapNormals_twice]
  · rw [rawShearInverse,hi.2,swapNormals_twice]

theorem rawRotation_invariant (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space)
    (hp : p∈rawActiveTube m hm a) :
    rawRotation m hm a tau p∈rawActiveTube m hm a ∧
      rawRotationInverse m hm a tau p∈rawActiveTube m hm a := by
  constructor <;>simpa only [rawActiveTube,mem_ofPred_eq,rawRotation,rawRotationInverse,
    SupportedNormalTubeRotation.rotate_y,SupportedNormalTubeRotation.rotate_radiusSq] using hp

theorem rawRotation_off_tube (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space)
    (hp : p∉rawActiveTube m hm a) : rawRotation m hm a tau p=p ∧rawRotationInverse m hm a tau p=p := by
  have hz : quarterAngle m hm a (p 0)=0 ∨
      DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm) (SupportedNormalTubeRotation.radiusSq p)=0 := by
    by_cases hy : p 0∈axialSupport m hm a
    · right
      exact DoubleTwistSeifertGlobalPortRotation.radialCutoff_zero _ (rootRadius_pos m hm) _
        (le_of_lt (lt_of_not_ge (fun hr=>hp ⟨hy,hr⟩)))
    · left
      have hc : axialCutoff m hm a (p 0)=0 := by
        by_contra hn
        exact hy (axialCutoff_tsupport m hm a (subset_tsupport _ hn))
      simp [quarterAngle,hc]
  constructor <;>apply SupportedNormalTubeRotation.rotate_eq_self_of_angle_zero
  all_goals
    rcases hz with hz|hz <;>simp [SupportedNormalTubeRotation.angle,hz]

/-- Generated sequential port maps on raw coordinates. -/
def rawPort (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) : Space :=
  rawShear m hm a tau (rawRotation m hm a tau p)

def rawPortInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) : Space :=
  rawRotationInverse m hm a tau (rawShearInverse m hm a tau p)

@[simp] theorem rawPort_inverse_left (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    rawPortInverse m hm a tau (rawPort m hm a tau p)=p := by
  rw [rawPortInverse,rawPort,rawShear_inverse_left,rawRotation_inverse_left]

@[simp] theorem rawPort_inverse_right (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    rawPort m hm a tau (rawPortInverse m hm a tau p)=p := by
  rw [rawPortInverse,rawPort,rawRotation_inverse_right,rawShear_inverse_right]

theorem rawPort_joint_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>rawPort m hm a q.1 q.2) :=
  (rawShear_joint_smooth m hm a).comp (contDiff_fst.prodMk (rawRotation_joint_smooth m hm a))

theorem rawPortInverse_joint_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>rawPortInverse m hm a q.1 q.2) :=
  (rawRotationInverse_joint_smooth m hm a).comp (contDiff_fst.prodMk (rawShearInverse_joint_smooth m hm a))

/-- The actual nonlinear physical cap-frame conjugation. -/
def portMap (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) : Space :=
  DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a)
    (rawPort m hm a tau (DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p))

def portInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) : Space :=
  DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a)
    (rawPortInverse m hm a tau (DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p))

@[simp] theorem port_inverse_left (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    portInverse m hm a tau (portMap m hm a tau p)=p := by
  rw [portInverse,portMap,DoubleTwistSeifertGlobalPortSources.frameInverse_frame,
    rawPort_inverse_left,DoubleTwistSeifertGlobalPortSources.frame_frameInverse]

@[simp] theorem port_inverse_right (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    portMap m hm a tau (portInverse m hm a tau p)=p := by
  rw [portInverse,portMap,DoubleTwistSeifertGlobalPortSources.frameInverse_frame,
    rawPort_inverse_right,DoubleTwistSeifertGlobalPortSources.frame_frameInverse]

theorem port_joint_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>portMap m hm a q.1 q.2) :=
  (DoubleTwistSeifertGlobalPortSources.frame_smooth m hm a (attachingSides a)).comp
    ((rawPort_joint_smooth m hm a).comp
      (contDiff_fst.prodMk ((DoubleTwistSeifertGlobalPortSources.frameInverse_smooth m hm a (attachingSides a)).comp contDiff_snd)))

theorem portInverse_joint_smooth (m : ℕ) (hm : 0<m) (a : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>portInverse m hm a q.1 q.2) :=
  (DoubleTwistSeifertGlobalPortSources.frame_smooth m hm a (attachingSides a)).comp
    ((rawPortInverse_joint_smooth m hm a).comp
      (contDiff_fst.prodMk ((DoubleTwistSeifertGlobalPortSources.frameInverse_smooth m hm a (attachingSides a)).comp contDiff_snd)))

/-- Actual native all-real slice, constructed from the two proved inverse identities. -/
def portSlice (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) : Space≃ₘ[ℝ]Space where
  toEquiv :=
    { toFun := portMap m hm a tau
      invFun := portInverse m hm a tau
      left_inv := port_inverse_left m hm a tau
      right_inv := port_inverse_right m hm a tau }
  contMDiff_toFun := ((port_joint_smooth m hm a).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((portInverse_joint_smooth m hm a).comp (contDiff_const.prodMk contDiff_id)).contMDiff
/-- Literal bridge for this new actual tube; no private Separation equivalence is accessed. -/
theorem mem_activeTube_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (p : Space) :
    p∈activeTube m hm a ↔
      DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p∈rawActiveTube m hm a := by
  change (p 1-DoubleTwistSeifertGlobalPortSources.portY m hm a∈axialSupport m hm a ∧
    DoubleTwistSeifertGlobalPortSeparation.physicalRadiusSq m hm a p≤(rootRadius m hm)^2) ↔
    (_∈axialSupport m hm a ∧_≤(rootRadius m hm)^2)
  rw [DoubleTwistSeifertGlobalPortSeparation.physicalRadiusSq_frameInverse]
  rfl

theorem port_off_active (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space)
    (hp : p∉activeTube m hm a) : portMap m hm a tau p=p ∧portInverse m hm a tau p=p := by
  have hn : DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p∉rawActiveTube m hm a :=
    fun h=>hp ((mem_activeTube_iff m hm a p).mpr h)
  have hr:=rawRotation_off_tube m hm a tau _ hn
  have hs:=rawShear_off_tube m hm a tau _ hn
  constructor
  · rw [portMap,rawPort,hr.1,hs.1,DoubleTwistSeifertGlobalPortSources.frame_frameInverse]
  · rw [portInverse,rawPortInverse,hs.2,hr.2,DoubleTwistSeifertGlobalPortSources.frame_frameInverse]

theorem port_active_invariant (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space)
    (hp : p∈activeTube m hm a) : portMap m hm a tau p∈activeTube m hm a ∧
      portInverse m hm a tau p∈activeTube m hm a := by
  have hr:=(mem_activeTube_iff m hm a p).mp hp
  constructor
  · apply (mem_activeTube_iff m hm a _).mpr
    rw [portMap,DoubleTwistSeifertGlobalPortSources.frameInverse_frame]
    exact (rawShear_invariant m hm a tau _ (rawRotation_invariant m hm a tau _ hr).1).1
  · apply (mem_activeTube_iff m hm a _).mpr
    rw [portInverse,DoubleTwistSeifertGlobalPortSources.frameInverse_frame]
    exact (rawRotation_invariant m hm a tau _ (rawShear_invariant m hm a tau _ hr).2).2

/-- Both actual inverse directions preserve the WHOLE old reserve. -/
theorem port_reserved_invariant (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space)
    (hp : p∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)) :
    portMap m hm a tau p∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) ∧
      portInverse m hm a tau p∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) := by
  by_cases ha : p∈activeTube m hm a
  · have hi:=port_active_invariant m hm a tau p ha
    exact ⟨activeTube_subset_reserved m hm a hi.1,activeTube_subset_reserved m hm a hi.2⟩
  · have hi:=port_off_active m hm a tau p ha
    exact ⟨hi.1.symm ▸ hp,hi.2.symm ▸ hp⟩

theorem port_off_reserved (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space)
    (hp : p∉DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)) :
    portMap m hm a tau p=p ∧portInverse m hm a tau p=p :=
  port_off_active m hm a tau p (fun h=>hp (activeTube_subset_reserved m hm a h))

/-- Every one of the six actual reserve pairs fixes the other reserve, at all independent real times. -/
theorem port_other_reserved_fixed (m : ℕ) (hm : 0<m) (a b : Fin 4) (hab : a≠b) (tau : ℝ) (p : Space)
    (hp : p∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm b (rootRadius m hm)) :
    portMap m hm a tau p=p ∧portInverse m hm a tau p=p := by
  apply port_off_reserved m hm a tau p
  intro ha
  exact Set.disjoint_left.mp (DoubleTwistSeifertGlobalPortSeparation.reservedTube_pairwise_disjoint m hm
    (rootRadius m hm) (rootRadius_pos m hm) (rootRadius_le_safe m hm) hab) ha hp

theorem port_axis_fixed (m : ℕ) (hm : 0<m) (a : Fin 4) (tau y : ℝ) :
    portMap m hm a tau (DoubleTwistSeifertGlobalPortSources.portGraph m hm a y)=
      DoubleTwistSeifertGlobalPortSources.portGraph m hm a y := by
  rw [portMap,DoubleTwistSeifertGlobalPortRotation.frameInverse_portGraph]
  have hr : rawRotation m hm a tau (SupportedNormalTubeRotation.axis y)=SupportedNormalTubeRotation.axis y :=
    SupportedNormalTubeRotation.rotate_axis _ _ _ y
  rw [rawPort,hr,rawShear]
  change DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a)
    (swapNormals (SupportedGraphShear.shear (portShearData m hm a).H (portShearData m hm a).ηw
      (2*tau-1) ![y,0,0]))=DoubleTwistSeifertGlobalPortSources.portGraph m hm a y
  rw [(portShearData m hm a).axis_fixed]
  exact DoubleTwistSeifertGlobalPortRotation.frame_axis m hm a (attachingSides a) y

/-- WHOLE original outer boundary fixed pointwise; no normal derivative identity is asserted here. -/
theorem port_whole_outer_fixed (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (z : Circle) :
    portMap m hm a tau (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z)=
      DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z := by
  by_cases hp : DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z∈activeTube m hm a
  · obtain ⟨y,_,_,hy⟩:=DoubleTwistSeifertGlobalPortSeparation.boundary_mem_tube_is_axis m hm a
      (rootRadius m hm) (rootRadius_pos m hm) (rootRadius_le_safe m hm) z
      (activeTube_subset_reserved m hm a hp)
    rw [hy,port_axis_fixed]
  · exact (port_off_active m hm a tau _ hp).1

/-- Literal fixed-order composition of four independently specified REAL times. -/
abbrev Times := Fin 4→ℝ

def independentPortMap (m : ℕ) (hm : 0<m) (q : Times×Space) : Space :=
  portMap m hm 3 (q.1 3) (portMap m hm 2 (q.1 2) (portMap m hm 1 (q.1 1) (portMap m hm 0 (q.1 0) q.2)))

def independentPortInverse (m : ℕ) (hm : 0<m) (q : Times×Space) : Space :=
  portInverse m hm 0 (q.1 0) (portInverse m hm 1 (q.1 1) (portInverse m hm 2 (q.1 2) (portInverse m hm 3 (q.1 3) q.2)))

theorem independent_inverse_left (m : ℕ) (hm : 0<m) (t : Times) (p : Space) :
    independentPortInverse m hm (t,independentPortMap m hm (t,p))=p := by
  simp only [independentPortInverse,independentPortMap,port_inverse_left]

theorem independent_inverse_right (m : ℕ) (hm : 0<m) (t : Times) (p : Space) :
    independentPortMap m hm (t,independentPortInverse m hm (t,p))=p := by
  simp only [independentPortInverse,independentPortMap,port_inverse_right]

private theorem fourJoint_smooth (f : Fin 4→ℝ×Space→Space)
    (hf : ∀a,ContDiff ℝ ∞ (f a)) :
    ContDiff ℝ ∞ (fun q : Times×Space=>f 3 (q.1 3,f 2 (q.1 2,f 1 (q.1 1,f 0 (q.1 0,q.2))))) := by
  have ht (a : Fin 4) : ContDiff ℝ ∞ (fun q : Times×Space=>q.1 a) :=
    (ContinuousLinearMap.proj a : Times→L[ℝ]ℝ).contDiff.comp contDiff_fst
  have h0 : ContDiff ℝ ∞ (fun q : Times×Space=>f 0 (q.1 0,q.2)) :=(hf 0).comp ((ht 0).prodMk contDiff_snd)
  have h1 : ContDiff ℝ ∞ (fun q : Times×Space=>f 1 (q.1 1,f 0 (q.1 0,q.2))) :=(hf 1).comp ((ht 1).prodMk h0)
  have h2 : ContDiff ℝ ∞ (fun q : Times×Space=>f 2 (q.1 2,f 1 (q.1 1,f 0 (q.1 0,q.2)))) :=(hf 2).comp ((ht 2).prodMk h1)
  exact (hf 3).comp ((ht 3).prodMk h2)

private theorem reverseFourJoint_smooth (f : Fin 4→ℝ×Space→Space)
    (hf : ∀a,ContDiff ℝ ∞ (f a)) :
    ContDiff ℝ ∞ (fun q : Times×Space=>f 0 (q.1 0,f 1 (q.1 1,f 2 (q.1 2,f 3 (q.1 3,q.2))))) := by
  have ht (a : Fin 4) : ContDiff ℝ ∞ (fun q : Times×Space=>q.1 a) :=
    (ContinuousLinearMap.proj a : Times→L[ℝ]ℝ).contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ (fun q : Times×Space=>f 3 (q.1 3,q.2)) :=(hf 3).comp ((ht 3).prodMk contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun q : Times×Space=>f 2 (q.1 2,f 3 (q.1 3,q.2))) :=(hf 2).comp ((ht 2).prodMk h3)
  have h1 : ContDiff ℝ ∞ (fun q : Times×Space=>f 1 (q.1 1,f 2 (q.1 2,f 3 (q.1 3,q.2)))) :=(hf 1).comp ((ht 1).prodMk h2)
  exact (hf 0).comp ((ht 0).prodMk h1)

theorem independentPortMap_joint_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (independentPortMap m hm) :=
  fourJoint_smooth (fun a q=>portMap m hm a q.1 q.2) (port_joint_smooth m hm)

theorem independentPortInverse_joint_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (independentPortInverse m hm) :=
  reverseFourJoint_smooth (fun a q=>portInverse m hm a q.1 q.2) (portInverse_joint_smooth m hm)
/-- Native ambient bijection for each independent four-time choice. -/
def independentPortSlice (m : ℕ) (hm : 0<m) (t : Times) : Space≃ₘ[ℝ]Space where
  toEquiv :=
    { toFun := fun p=>independentPortMap m hm (t,p)
      invFun := fun p=>independentPortInverse m hm (t,p)
      left_inv := independent_inverse_left m hm t
      right_inv := independent_inverse_right m hm t }
  contMDiff_toFun := ((independentPortMap_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((independentPortInverse_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).contMDiff

/-- One genuine fixed compact set for all independent real times. -/
def portSupport (m : ℕ) (hm : 0<m) : Set Space :=
  ⋃a : Fin 4,DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)

theorem portSupport_isCompact (m : ℕ) (hm : 0<m) : IsCompact (portSupport m hm) :=
  isCompact_iUnion (fun a=>DoubleTwistSeifertGlobalPortSeparation.reservedTube_isCompact m hm a
    (rootRadius m hm) (rootRadius_pos m hm))

theorem independent_off_support (m : ℕ) (hm : 0<m) (t : Times) (p : Space) (hp : p∉portSupport m hm) :
    independentPortMap m hm (t,p)=p ∧independentPortInverse m hm (t,p)=p := by
  have hn (a : Fin 4) : p∉DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) :=
    fun h=>hp (mem_iUnion.mpr ⟨a,h⟩)
  have hf (a : Fin 4) :=port_off_reserved m hm a (t a) p (hn a)
  constructor
  · simp only [independentPortMap,(hf 0).1,(hf 1).1,(hf 2).1,(hf 3).1]
  · simp only [independentPortInverse,(hf 0).2,(hf 1).2,(hf 2).2,(hf 3).2]

/-- Finite actual shear and end-chart widths generate one positive signed cap width. -/
theorem exists_common_fold_width (m : ℕ) (hm : 0<m) :
    ∃e : ℝ,0<e ∧e≤rootRadius m hm/4 ∧e≤(1:ℝ)/32 ∧
      ∀a : Fin 4,e≤(portShearData m hm a).R/4 ∧e≤fullEndRWidth m hm a/4 := by
  let v : Fin 4→ℝ:=fun a=>min ((portShearData m hm a).R/4) (fullEndRWidth m hm a/4)
  let b:=(Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty v
  have hb : 0<b :=(Finset.lt_inf'_iff (f:=v) Finset.univ_nonempty).mpr (fun a _=>
    lt_min (by linarith [portShear_radius_pos m hm a]) (by linarith [(fullEndWindow_spec m hm a).2.2.1]))
  refine ⟨min b (min (rootRadius m hm/4) (1/32)),
    lt_min hb (lt_min (by linarith [rootRadius_pos m hm]) (by norm_num)),
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro a
  have he: min b (min (rootRadius m hm/4) (1/32))≤v a :=
    (min_le_left _ _).trans (Finset.inf'_le v (Finset.mem_univ a))
  exact ⟨he.trans (min_le_left _ _),he.trans (min_le_right _ _)⟩

def commonFoldWidth (m : ℕ) (hm : 0<m) : ℝ := (exists_common_fold_width m hm).choose

theorem commonFoldWidth_spec (m : ℕ) (hm : 0<m) :
    0<commonFoldWidth m hm ∧commonFoldWidth m hm≤rootRadius m hm/4 ∧
      commonFoldWidth m hm≤(1:ℝ)/32 ∧∀a : Fin 4,
      commonFoldWidth m hm≤(portShearData m hm a).R/4 ∧
      commonFoldWidth m hm≤fullEndRWidth m hm a/4 :=
  (exists_common_fold_width m hm).choose_spec

/-- All CLOSED y endpoints and both signs of the normal coordinate have genuine root-chart source. -/
theorem fullSignedCap_mem_closedEndRectangle (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    (y,r)∈closedEndRectangle m hm a := by
  have hp:=(fullEndWindow_spec m hm a).1
  have hR:=(fullEndWindow_spec m hm a).2.2.1
  have hb:=(commonFoldWidth_spec m hm).2.2.2 a
  have hyb:=abs_le.mp hy
  have hrb:=abs_le.mp hr
  constructor <;>constructor <;>linarith [hyb.1,hyb.2,hrb.1,hrb.2,hb.2]

theorem fullSignedCap_mem_rawTube (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    (![y,r,0] : Space)∈rawActiveTube m hm a := by
  have hyb:=abs_le.mp hy
  have hrb:=abs_le.mp hr
  have hρ:=rootRadius_pos m hm
  have hb:=(commonFoldWidth_spec m hm).2.1
  constructor
  · change -axialSupportRadius m hm a≤y ∧y≤axialSupportRadius m hm a
    dsimp [axialSupportRadius]
    constructor <;>linarith [hyb.1,hyb.2,axialPad_pos m hm a]
  · change r^2+0^2≤(rootRadius m hm)^2
    nlinarith [hrb.1,hrb.2]

/-- Exact clockwise quarter turn on the WHOLE closed signed cap, including both y endpoints. -/
theorem rawRotation_final_signedCap (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    rawRotation m hm a 1 ![y,r,0]=![y,0,-r] := by
  have hA:axialCutoff m hm a y=1:=axialCutoff_one m hm a y (by
    dsimp [axialPlateauRadius];linarith [axialPad_pos m hm a])
  have hcut : DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm)
      (SupportedNormalTubeRotation.radiusSq (![y,r,0] : Space))=1 := by
    apply DoubleTwistSeifertGlobalPortRotation.radialCutoff_one _ (rootRadius_pos m hm)
    change r^2+0^2≤(rootRadius m hm)^2/4
    have hrb:=abs_le.mp hr
    nlinarith [(commonFoldWidth_spec m hm).2.1,rootRadius_pos m hm]
  ext i
  fin_cases i <;>simp [rawRotation,SupportedNormalTubeRotation.rotate,SupportedNormalTubeRotation.angle,
    quarterAngle,hA,hcut,Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ)≤2)]

/-- Symmetric SG plateau proves the signed cap; the nonnegative flat_half_strip theorem is not used. -/
theorem rawShear_final_signedCap (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    rawShear m hm a 1 ![y,0,-r]=![y,insideSign a*r^2,-r] := by
  have hq : (y,-r)∈Icc (-(3*endRadius m hm a/2)) (3*endRadius m hm a/2) ×ˢ
      Icc (-(portShearData m hm a).R/2) ((portShearData m hm a).R/2) := by
    have hyb:=abs_le.mp hy
    have hrb:=abs_le.mp hr
    have hb:=((commonFoldWidth_spec m hm).2.2.2 a).1
    constructor <;>constructor <;>linarith [hyb.1,hyb.2,hrb.1,hrb.2,portShear_radius_pos m hm a]
  have hH:=(portShearData m hm a).height_plateau hq
  have hη:=(portShearData m hm a).ηw_one 0 (by rw [abs_zero];linarith [rootRadius_pos m hm])
  ext i
  fin_cases i <;>norm_num [rawShear,swapNormals_apply,SupportedGraphShear.shear,SupportedGraphShear.fiber,
    hH,hη,shearGraph]

/-- Literal family port final image, on both signed sides and the full closed cap. -/
theorem port_final_signedCap (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    portMap m hm a 1 (DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,0])=
      DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,r) := by
  rw [portMap,DoubleTwistSeifertGlobalPortSources.frameInverse_frame,rawPort,
    rawRotation_final_signedCap m hm a y r hy hr,rawShear_final_signedCap m hm a y r hy hr]
  rfl

/-- The actual physical z coordinate is unchanged by the swapped shear. -/
@[simp] theorem rawShear_height (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    rawShear m hm a tau p 2=p 2 := rfl

theorem radialCutoff_bounds (ρ s : ℝ) :
    DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ s∈Icc (0:ℝ) 1 := by
  have hS : Real.smoothTransition ((s-ρ^2/4)/(3*ρ^2/4))∈Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  constructor <;>dsimp [DoubleTwistSeifertGlobalPortRotation.radialCutoff] <;>linarith [hS.1,hS.2]

/-- The bounded actual angle, rather than arbitrary time-times-angle, is always clockwise by at most pi/2. -/
theorem rawRotation_angle_bounds (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Space) :
    SupportedNormalTubeRotation.angle (quarterAngle m hm a)
      (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
      (Real.smoothTransition (2*tau)) p∈Icc (-Real.pi/2) 0 := by
  have ht : Real.smoothTransition (2*tau)∈Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hA:=quarterAngle_bounds m hm a (p 0)
  have hψ:=radialCutoff_bounds (rootRadius m hm) (SupportedNormalTubeRotation.radiusSq p)
  have hSA0:=mul_nonneg ht.1 hA.1
  have hSA:=mul_le_mul_of_nonneg_right ht.2 hA.1
  have hSψ:=mul_le_mul_of_nonneg_left hψ.2 hSA0
  dsimp [SupportedNormalTubeRotation.angle]
  constructor
  · nlinarith [hSA,hSψ,hA.2]
  · nlinarith [mul_nonneg hSA0 hψ.1]

/-- On the WHOLE support the real compact source decoder, not a rectangle-only model, forces nonnegative z. -/
theorem port_positiveRibbon_nonneg (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) :
    0≤portMap m hm a tau (familyRibbon m hm p (positiveHeight m hm) x) 2 := by
  by_cases hw : familyRibbon m hm p (positiveHeight m hm) x∈activeTube m hm a
  · let q:=bandPortCoordinates m hm a p x
    have hr:=bandPort_radial_nonpos m hm a p x hx hw
    have hz:=(bandPort_profiles_height_zero m hm a p x hx hw).2.2.2.2
    have hA:=rawRotation_angle_bounds m hm a tau q
    have hsin:=Real.sin_nonpos_of_nonpos_of_neg_pi_le hA.2 (by linarith [hA.1,Real.pi_pos])
    change 0≤rawShear m hm a tau (rawRotation m hm a tau q) 2
    rw [rawShear_height]
    change 0≤Real.sin (SupportedNormalTubeRotation.angle (quarterAngle m hm a)
      (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
      (Real.smoothTransition (2*tau)) q)*q 1+Real.cos _*q 2
    change q 2=0 at hz
    rw [hz,mul_zero,add_zero]
    exact mul_nonneg_of_nonpos_of_nonpos hsin hr
  · rw [(port_off_active m hm a tau _ hw).1]
    exact positive_ribbon_nonneg m hm p x (trimmedBandSource_subset_boxBand m hm hx).2

/-- Each seed in its actual reserve is affected only by its OWN port, despite independent real times. -/
theorem independent_on_reserved (m : ℕ) (hm : 0<m) (t : Times) (a : Fin 4) (p : Space)
    (hp : p∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)) :
    independentPortMap m hm (t,p)=portMap m hm a (t a) p := by
  have hown:=(port_reserved_invariant m hm a (t a) p hp).1
  have hf (b : Fin 4) (hba : b≠a) :=(port_other_reserved_fixed m hm b a hba (t b) p hp).1
  have hg (b : Fin 4) (hba : b≠a) :=(port_other_reserved_fixed m hm b a hba (t b) _ hown).1
  fin_cases a
  · change portMap m hm 3 (t 3) (portMap m hm 2 (t 2) (portMap m hm 1 (t 1) (portMap m hm 0 (t 0) p)))=portMap m hm 0 (t 0) p
    have h1 : portMap m hm 1 (t 1) (portMap m hm 0 (t 0) p)=portMap m hm 0 (t 0) p :=hg 1 (by decide)
    have h2 : portMap m hm 2 (t 2) (portMap m hm 0 (t 0) p)=portMap m hm 0 (t 0) p :=hg 2 (by decide)
    have h3 : portMap m hm 3 (t 3) (portMap m hm 0 (t 0) p)=portMap m hm 0 (t 0) p :=hg 3 (by decide)
    rw [h1,h2,h3]
  · change portMap m hm 3 (t 3) (portMap m hm 2 (t 2) (portMap m hm 1 (t 1) (portMap m hm 0 (t 0) p)))=portMap m hm 1 (t 1) p
    have h0 : portMap m hm 0 (t 0) p=p :=hf 0 (by decide)
    have h2 : portMap m hm 2 (t 2) (portMap m hm 1 (t 1) p)=portMap m hm 1 (t 1) p :=hg 2 (by decide)
    have h3 : portMap m hm 3 (t 3) (portMap m hm 1 (t 1) p)=portMap m hm 1 (t 1) p :=hg 3 (by decide)
    rw [h0,h2,h3]
  · change portMap m hm 3 (t 3) (portMap m hm 2 (t 2) (portMap m hm 1 (t 1) (portMap m hm 0 (t 0) p)))=portMap m hm 2 (t 2) p
    have h0 : portMap m hm 0 (t 0) p=p :=hf 0 (by decide)
    have h1 : portMap m hm 1 (t 1) p=p :=hf 1 (by decide)
    have h3 : portMap m hm 3 (t 3) (portMap m hm 2 (t 2) p)=portMap m hm 2 (t 2) p :=hg 3 (by decide)
    rw [h0,h1,h3]
  · change portMap m hm 3 (t 3) (portMap m hm 2 (t 2) (portMap m hm 1 (t 1) (portMap m hm 0 (t 0) p)))=portMap m hm 3 (t 3) p
    have h0 : portMap m hm 0 (t 0) p=p :=hf 0 (by decide)
    have h1 : portMap m hm 1 (t 1) p=p :=hf 1 (by decide)
    have h2 : portMap m hm 2 (t 2) p=p :=hf 2 (by decide)
    rw [h0,h1,h2]
/-- Independent-time images of different actual reserves remain disjoint in all six pairs. -/
theorem independent_reserved_images_disjoint (m : ℕ) (hm : 0<m) (t s : Times) (a b : Fin 4) (hab : a≠b) :
    Disjoint ((fun p=>independentPortMap m hm (t,p)) ''DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm))
      ((fun p=>independentPortMap m hm (s,p)) ''DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm b (rootRadius m hm)) := by
  apply (DoubleTwistSeifertGlobalPortSeparation.reservedTube_pairwise_disjoint m hm
    (rootRadius m hm) (rootRadius_pos m hm) (rootRadius_le_safe m hm) hab).mono
  · rintro w ⟨p,hp,rfl⟩
    change independentPortMap m hm (t,p)∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)
    rw [independent_on_reserved m hm t a p hp]
    exact (port_reserved_invariant m hm a (t a) p hp).1
  · rintro w ⟨p,hp,rfl⟩
    change independentPortMap m hm (s,p)∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm b (rootRadius m hm)
    rw [independent_on_reserved m hm s b p hp]
    exact (port_reserved_invariant m hm b (s b) p hp).1

/-- WHOLE actual compact BS has nonnegative z under every independent four-time choice. -/
theorem independent_positiveRibbon_nonneg (m : ℕ) (hm : 0<m) (t : Times) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) :
    0 ≤ independentPortMap m hm (t,familyRibbon m hm p (positiveHeight m hm) x) 2 := by
  by_cases h : ∃a : Fin 4,familyRibbon m hm p (positiveHeight m hm) x∈activeTube m hm a
  · obtain ⟨a,ha⟩:=h
    rw [independent_on_reserved m hm t a _ (activeTube_subset_reserved m hm a ha)]
    exact port_positiveRibbon_nonneg m hm a (t a) p x hx
  · have hf (a : Fin 4) : portMap m hm a (t a) (familyRibbon m hm p (positiveHeight m hm) x)=
        familyRibbon m hm p (positiveHeight m hm) x :=
      (port_off_active m hm a (t a) _ (fun ha=>h ⟨a,ha⟩)).1
    simp only [independentPortMap,hf 0,hf 1,hf 2,hf 3]
    exact positive_ribbon_nonneg m hm p x (trimmedBandSource_subset_boxBand m hm hx).2

/-- Full signed-cap seed is in its OWN reserve before applying any of the other three motions. -/
theorem fullSignedCap_mem_reserved (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,0]∈
      DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) := by
  apply activeTube_subset_reserved m hm a
  apply (mem_activeTube_iff m hm a _).mpr
  rw [DoubleTwistSeifertGlobalPortSources.frameInverse_frame]
  exact fullSignedCap_mem_rawTube m hm a y r hy hr

/-- The WHOLE four-port composition has the exact closed signed-cap fold, not just four endpoints. -/
theorem independent_final_signedCap (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    independentPortMap m hm ((fun _=>1),DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,0])=
      DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,r) := by
  rw [independent_on_reserved m hm (fun _=>1) a _ (fullSignedCap_mem_reserved m hm a y r hy hr)]
  exact port_final_signedCap m hm a y r hy hr

/-- On the full genuine signed end chart, the actual positive ribbon has the literal physical cap coordinates. -/
theorem positiveRibbon_fullSignedCap (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    familyRibbon m hm (endBox m hm a) (positiveHeight m hm) (endCoordinates m hm a (y,r))=
      DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,0] := by
  have hc:=fullSignedCap_mem_closedEndRectangle m hm a y r hy hr
  have hp:=paddedCap_zero_profiles m hm a (y,r) hc
  have hold:=actual_two_dimensional_port_match m hm (heightLevel m hm) a (y,r) hc
  rw [←hold]
  ext i
  fin_cases i
  · change familyRibbon m hm (endBox m hm a) (positiveHeight m hm) (endCoordinates m hm a (y,r)) 0=familyRibbon m hm (endBox m hm a) (carrierHeight m hm (heightLevel m hm)) (endCoordinates m hm a (y,r)) 0
    rw [familyRibbon_coordinate_zero,familyRibbon_coordinate_zero]
  · change familyRibbon m hm (endBox m hm a) (positiveHeight m hm) (endCoordinates m hm a (y,r)) 1=familyRibbon m hm (endBox m hm a) (carrierHeight m hm (heightLevel m hm)) (endCoordinates m hm a (y,r)) 1
    rw [familyRibbon_coordinate_one,familyRibbon_coordinate_one]
  · change familyRibbon m hm (endBox m hm a) (positiveHeight m hm) (endCoordinates m hm a (y,r)) 2=familyRibbon m hm (endBox m hm a) (carrierHeight m hm (heightLevel m hm)) (endCoordinates m hm a (y,r)) 2
    rw [familyRibbon_coordinate_two,familyRibbon_coordinate_two]
    rw [endCoordinates_formula]
    change positiveHeight m hm (endPhaseParameter m hm a (y,r))+_=carrierHeight m hm (heightLevel m hm) (endPhaseParameter m hm a (y,r))+_
    rw [hp.1,hp.2.1]

/-- Literal actual ribbon caller for the closed signed cap (both endpoints and both sides included). -/
theorem independent_final_actualRibbon_cap (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    independentPortMap m hm ((fun _=>1),familyRibbon m hm (endBox m hm a) (positiveHeight m hm)
      (endCoordinates m hm a (y,r)))=DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,r) := by
  rw [positiveRibbon_fullSignedCap m hm a y r hy hr]
  exact independent_final_signedCap m hm a y r hy hr

/-- Independent inverse also reduces to the own-port inverse on each whole actual reserve. -/
theorem independent_inverse_on_reserved (m : ℕ) (hm : 0<m) (t : Times) (a : Fin 4) (p : Space)
    (hp : p∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)) :
    independentPortInverse m hm (t,p)=portInverse m hm a (t a) p := by
  have hq:=(port_reserved_invariant m hm a (t a) p hp).2
  have hi:=independent_inverse_left m hm t (portInverse m hm a (t a) p)
  rw [independent_on_reserved m hm t a _ hq,port_inverse_right] at hi
  exact hi

/-- Scalar-time specialization of the actual independent four-real-time movie. -/
def positivePortMap (m : ℕ) (hm : 0<m) (q : ℝ×Space) : Space :=
  independentPortMap m hm ((fun _=>q.1),q.2)

def positivePortInverse (m : ℕ) (hm : 0<m) (q : ℝ×Space) : Space :=
  independentPortInverse m hm ((fun _=>q.1),q.2)

theorem positivePort_joint_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (positivePortMap m hm) := by
  have ht : ContDiff ℝ ∞ (fun q : ℝ×Space=>fun _ : Fin 4=>q.1) :=contDiff_pi.mpr (fun _=>contDiff_fst)
  exact (independentPortMap_joint_smooth m hm).comp (ht.prodMk contDiff_snd)

theorem positivePortInverse_joint_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (positivePortInverse m hm) := by
  have ht : ContDiff ℝ ∞ (fun q : ℝ×Space=>fun _ : Fin 4=>q.1) :=contDiff_pi.mpr (fun _=>contDiff_fst)
  exact (independentPortInverse_joint_smooth m hm).comp (ht.prodMk contDiff_snd)

@[simp] theorem positivePort_inverse_left (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    positivePortInverse m hm (tau,positivePortMap m hm (tau,p))=p :=independent_inverse_left m hm (fun _=>tau) p

@[simp] theorem positivePort_inverse_right (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    positivePortMap m hm (tau,positivePortInverse m hm (tau,p))=p :=independent_inverse_right m hm (fun _=>tau) p

theorem port_nonpos (m : ℕ) (hm : 0<m) (a : Fin 4) (tau : ℝ) (ht : tau≤0) (p : Space) :
    portMap m hm a tau p=p := by
  have hr : rawRotation m hm a tau (DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p)=
      DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) p := by
    simp only [rawRotation,Real.smoothTransition.zero_of_nonpos (by linarith : 2*tau≤0),SupportedNormalTubeRotation.rotate_zero]
  rw [portMap,rawPort,hr,rawShear]
  rw [SupportedGraphShear.shear_of_nonpos _ _ _ (by linarith : 2*tau-1≤0),swapNormals_twice,
    DoubleTwistSeifertGlobalPortSources.frame_frameInverse]

theorem positivePort_nonpos (m : ℕ) (hm : 0<m) (tau : ℝ) (ht : tau≤0) (p : Space) :
    positivePortMap m hm (tau,p)=p := by
  simp only [positivePortMap,independentPortMap,port_nonpos m hm _ tau ht]

@[simp] theorem positivePort_zero (m : ℕ) (hm : 0<m) (p : Space) : positivePortMap m hm (0,p)=p :=
  positivePort_nonpos m hm 0 le_rfl p

theorem positivePort_off_support (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) (hp : p∉portSupport m hm) :
    positivePortMap m hm (tau,p)=p ∧positivePortInverse m hm (tau,p)=p :=independent_off_support m hm (fun _=>tau) p hp

/-- A fixed genuine open high region contains every actual high-core and high-lens seed. -/
theorem portSupport_height_bound (m : ℕ) (hm : 0<m) (p : Space) (hp : p∈portSupport m hm) : |p 2|≤(1:ℝ)/8 := by
  obtain ⟨a,ha⟩:=mem_iUnion.mp hp
  exact DoubleTwistSeifertGlobalPortSeparation.reservedTube_low_height m hm a (rootRadius m hm)
    (rootRadius_pos m hm) (rootRadius_le_safe m hm) p ha

theorem positivePort_high_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) (hp : (1:ℝ)/8<p 2) :
    (fun w=>positivePortMap m hm (tau,w))=ᶠ[𝓝 p](fun w : Space=>w) ∧
      (fun w=>positivePortInverse m hm (tau,w))=ᶠ[𝓝 p](fun w : Space=>w) := by
  have hn : ∀w : Space,(1:ℝ)/8<w 2→w∉portSupport m hm := by
    intro w hw hs
    exact not_lt_of_ge ((le_abs_self (w 2)).trans (portSupport_height_bound m hm w hs)) hw
  have he : ∀ᶠw : Space in 𝓝 p,(1:ℝ)/8<w 2 :=
    (isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hp
  constructor <;>filter_upwards [he] with w hw
  · exact (positivePort_off_support m hm tau w (hn w hw)).1
  · exact (positivePort_off_support m hm tau w (hn w hw)).2

theorem positivePort_high_jets (m : ℕ) (hm : 0<m) (tau : ℝ) (k : ℕ) (p : Space) (hp : (1:ℝ)/8<p 2) :
    iteratedFDeriv ℝ k (fun w=>positivePortMap m hm (tau,w)) p=iteratedFDeriv ℝ k (fun w : Space=>w) p :=
  (((positivePort_high_germ m hm tau p hp).1).iteratedFDeriv ℝ k).eq_of_nhds

theorem positivePort_high_fderiv (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) (hp : (1:ℝ)/8<p 2) :
    fderiv ℝ (fun w=>positivePortMap m hm (tau,w)) p=ContinuousLinearMap.id ℝ Space := by
  have he:=(positivePort_high_germ m hm tau p hp).1
  exact he.fderiv_eq.trans (hasFDerivAt_id p).fderiv

/-- Whole outer pointwise equality holds for the independent4 movie. -/
theorem independent_whole_outer_fixed (m : ℕ) (hm : 0<m) (t : Times) (z : Circle) :
    independentPortMap m hm (t,DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z)=
      DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z := by
  simp only [independentPortMap,port_whole_outer_fixed]

/-- Actual preparation first, followed by actual port motion; all real times have literal smooth inverses. -/
def stagedMap (m : ℕ) (hm : 0<m) (q : ℝ×Space) : Space :=
  positivePortMap m hm (2*q.1-1,preparationMap m hm (2*q.1,q.2))

def stagedInverse (m : ℕ) (hm : 0<m) (q : ℝ×Space) : Space :=
  preparationInverse m hm (2*q.1,positivePortInverse m hm (2*q.1-1,q.2))

theorem staged_joint_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (stagedMap m hm) := by
  have ht : ContDiff ℝ ∞ (fun q : ℝ×Space=>2*q.1) :=contDiff_const.mul contDiff_fst
  have hP : ContDiff ℝ ∞ (fun q : ℝ×Space=>preparationMap m hm (2*q.1,q.2)) :=
    (preparation_joint_smooth m hm).comp (ht.prodMk contDiff_snd)
  exact (positivePort_joint_smooth m hm).comp ((ht.sub contDiff_const).prodMk hP)

theorem stagedInverse_joint_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (stagedInverse m hm) := by
  have ht : ContDiff ℝ ∞ (fun q : ℝ×Space=>2*q.1) :=contDiff_const.mul contDiff_fst
  have hP : ContDiff ℝ ∞ (fun q : ℝ×Space=>positivePortInverse m hm (2*q.1-1,q.2)) :=
    (positivePortInverse_joint_smooth m hm).comp ((ht.sub contDiff_const).prodMk contDiff_snd)
  exact (preparation_inverse_joint_smooth m hm).comp (ht.prodMk hP)

@[simp] theorem staged_inverse_left (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    stagedInverse m hm (tau,stagedMap m hm (tau,p))=p := by
  simp only [stagedInverse,stagedMap,positivePort_inverse_left,preparation_inverse_left]

@[simp] theorem staged_inverse_right (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    stagedMap m hm (tau,stagedInverse m hm (tau,p))=p := by
  simp only [stagedInverse,stagedMap,preparation_inverse_right,positivePort_inverse_right]

@[simp] theorem staged_zero (m : ℕ) (hm : 0<m) (p : Space) : stagedMap m hm (0,p)=p := by
  simp only [stagedMap,mul_zero,zero_sub,preparation_zero]
  exact positivePort_nonpos m hm (-1) (by norm_num) p

def stagedSlice (m : ℕ) (hm : 0<m) (tau : ℝ) : Space≃ₘ[ℝ]Space where
  toEquiv :=
    { toFun := fun p=>stagedMap m hm (tau,p)
      invFun := fun p=>stagedInverse m hm (tau,p)
      left_inv := staged_inverse_left m hm tau
      right_inv := staged_inverse_right m hm tau }
  contMDiff_toFun := ((staged_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((stagedInverse_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).contMDiff

/-- True full native interval movie, from proved joint maps and actual inverse laws. -/
def stagedMotion (m : ℕ) (hm : 0<m) : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun q=>(q.1,stagedMap m hm ((q.1:ℝ),q.2))
          invFun := fun q=>(q.1,stagedInverse m hm ((q.1:ℝ),q.2))
          left_inv := fun q=>Prod.ext rfl (staged_inverse_left m hm (q.1:ℝ) q.2)
          right_inv := fun q=>Prod.ext rfl (staged_inverse_right m hm (q.1:ℝ) q.2) }
      contMDiff_toFun := by
        have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,ℝ) ∞ (fun q : unitInterval×Space=>(q.1:ℝ)) :=
          contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have hq:=ht.prodMk_space (contMDiff_snd : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞ (fun q : unitInterval×Space=>q.2))
        exact contMDiff_fst.prodMk ((staged_joint_smooth m hm).contMDiff.comp hq)
      contMDiff_invFun := by
        have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,ℝ) ∞ (fun q : unitInterval×Space=>(q.1:ℝ)) :=
          contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have hq:=ht.prodMk_space (contMDiff_snd : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞ (fun q : unitInterval×Space=>q.2))
        exact contMDiff_fst.prodMk ((stagedInverse_joint_smooth m hm).contMDiff.comp hq) }
  fst_apply := fun _=>rfl
  snd_apply_zero' := staged_zero m hm

@[simp] theorem stagedMotion_apply (m : ℕ) (hm : 0<m) (q : unitInterval×Space) :
    stagedMotion m hm q=stagedMap m hm ((q.1:ℝ),q.2) :=rfl

def stagedSupport (m : ℕ) (hm : 0<m) : Set Space :=preparationSupport m hm∪portSupport m hm

theorem stagedSupport_isCompact (m : ℕ) (hm : 0<m) : IsCompact (stagedSupport m hm) :=
  (preparationSupport_isCompact m hm).union (portSupport_isCompact m hm)

theorem staged_off_support (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) (hp : p∉stagedSupport m hm) :
    stagedMap m hm (tau,p)=p ∧stagedInverse m hm (tau,p)=p := by
  have hP : p∉preparationSupport m hm:=fun h=>hp (Or.inl h)
  have hQ : p∉portSupport m hm:=fun h=>hp (Or.inr h)
  have hport:=positivePort_off_support m hm (2*tau-1) p hQ
  constructor
  · rw [stagedMap,preparation_off_support m hm (2*tau) p hP,hport.1]
  · rw [stagedInverse,hport.2,preparation_inverse_off_support m hm (2*tau) p hP]

/-- SAME original Circle/source clock through the whole staged movie. -/
def stagedCurve (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : Space :=
  stagedMap m hm (q.1,DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,q.2))

theorem stagedCurve_as_prepared (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    stagedCurve m hm (tau,z)=positivePortMap m hm (2*tau-1,preparedCurve m hm (2*tau,z)) :=rfl

theorem stagedCurve_joint_smooth (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ (stagedCurve m hm) :=
  (staged_joint_smooth m hm).contMDiff.comp
    (contMDiff_fst.prodMk_space ((DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_slice_smooth m hm 1).comp contMDiff_snd))

theorem stagedCurve_native_embedding (m : ℕ) (hm : 0<m) (tau : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,Space) ∞ (fun z=>stagedCurve m hm (tau,z)) := by
  have hΓ:=DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_slice_isSmoothEmbedding m hm 1
  exact ⟨hΓ.isImmersion.comp_diffeomorph (stagedSlice m hm tau),
    (stagedSlice m hm tau).toHomeomorph.isEmbedding.comp hΓ.isEmbedding⟩

@[simp] theorem stagedCurve_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    stagedCurve m hm (0,z)=DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,z) :=staged_zero m hm _

def stagedSpaceEmbedding (m : ℕ) (hm : 0<m) (tau : ℝ) : TauCeti.SmoothCircleEmbedding 𝓘(ℝ,Space) Space :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun z=>stagedCurve m hm (tau,z)) (stagedCurve_native_embedding m hm tau)

@[simp] theorem stagedSpaceEmbedding_apply (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    stagedSpaceEmbedding m hm tau z=stagedCurve m hm (tau,z) :=rfl

def stagedV2Representative (m : ℕ) (hm : 0<m) (tau : ℝ) : KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding (stagedSpaceEmbedding m hm tau)

theorem stagedV2Representative_coordinates (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    stagedV2Representative m hm tau z=SphereChart.embedding (OrientedSphereChart.coordinateChange (stagedCurve m hm (tau,z))) :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding_frozen_coordinates (stagedSpaceEmbedding m hm tau) z
/-- Literal fixed C conjugation of our actual native motion, preserving its SAME time. -/
def correctedStagedMotion (m : ℕ) (hm : 0<m) : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space :=
  (stagedMotion m hm).transDiffeomorph OrientedSphereChart.coordinateChange.toDiffeomorph

@[simp] theorem correctedStagedMotion_apply (m : ℕ) (hm : 0<m) (q : unitInterval×Space) :
    correctedStagedMotion m hm q=OrientedSphereChart.coordinateChange
      (stagedMap m hm ((q.1:ℝ),OrientedSphereChart.coordinateChange.symm q.2)) := by
  rw [correctedStagedMotion,TauCeti.Diffeotopy.transDiffeomorph_apply,stagedMotion_apply]
  rfl
def correctedStagedSupport (m : ℕ) (hm : 0<m) : Set Space :=
  OrientedSphereChart.coordinateChange ''stagedSupport m hm

theorem correctedStagedSupport_isCompact (m : ℕ) (hm : 0<m) : IsCompact (correctedStagedSupport m hm) :=
  (stagedSupport_isCompact m hm).image OrientedSphereChart.coordinateChange.continuous

theorem correctedStagedMotion_off_support (m : ℕ) (hm : 0<m) (tau : unitInterval) (p : Space)
    (hp : p∉correctedStagedSupport m hm) : correctedStagedMotion m hm (tau,p)=p := by
  have hi:OrientedSphereChart.coordinateChange.symm p∉stagedSupport m hm:=by
    intro h
    exact hp ⟨OrientedSphereChart.coordinateChange.symm p,h,OrientedSphereChart.coordinateChange.apply_symm_apply p⟩
  rw [correctedStagedMotion_apply,(staged_off_support m hm (tau:ℝ) _ hi).1,
    OrientedSphereChart.coordinateChange.apply_symm_apply]

local instance : Fact (Module.finrank ℝ SphereChart.E4=3+1) := ⟨finrank_euclideanSpace_fin⟩

/-- Actual compact sphere extension of this very same-time native motion. -/
def stagedSphereMotion (m : ℕ) (hm : 0<m) : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3 :=
  chartDiffeotopy SphereChart.northPole (correctedStagedMotion m hm)
    (correctedStagedSupport m hm) (correctedStagedSupport_isCompact m hm)
    (correctedStagedMotion_off_support m hm)

theorem stagedSphereMotion_whole_track (m : ℕ) (hm : 0<m) (tau : unitInterval) (z : Circle) :
    stagedSphereMotion m hm (tau,DoubleTwistSeifertBoundaryHeightTrack.finalV2Representative m hm z)=
      stagedV2Representative m hm (tau:ℝ) z := by
  have hH:=OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding_frozen_coordinates
    (DoubleTwistSeifertBoundaryHeightTrack.finalSpaceEmbedding m hm) z
  change DoubleTwistSeifertBoundaryHeightTrack.finalV2Representative m hm z=
    SphereChart.embedding (OrientedSphereChart.coordinateChange
      (DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,z))) at hH
  rw [hH,stagedV2Representative_coordinates]
  change chartDiffeotopy SphereChart.northPole (correctedStagedMotion m hm)
    (correctedStagedSupport m hm) (correctedStagedSupport_isCompact m hm)
    (correctedStagedMotion_off_support m hm)
    (tau,SphereChart.embeddingAt SphereChart.northPole (OrientedSphereChart.coordinateChange
      (DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,z))))=_
  rw [chartDiffeotopy_apply_embedding,correctedStagedMotion_apply,
    OrientedSphereChart.coordinateChange.symm_apply_apply]
  rfl

theorem stagedV2_endpoint_motion (m : ℕ) (hm : 0<m) :
    ∀z, (stagedSphereMotion m hm).final (DoubleTwistSeifertBoundaryHeightTrack.finalV2Representative m hm z)=
      stagedV2Representative m hm 1 z := stagedSphereMotion_whole_track m hm 1

theorem stagedV2_ambientEquiv (m : ℕ) (hm : 0<m) :
    KnotType.AmbientEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) (stagedV2Representative m hm 1) := by
  have h1 : KnotType.AmbientEquiv (DoubleTwistSeifertBoundaryHeightTrack.finalV2Representative m hm)
      (stagedV2Representative m hm 1):=
    KnotType.AmbientEquiv.of_diffeotopy (stagedSphereMotion m hm) (stagedV2_endpoint_motion m hm)
  exact (DoubleTwistSeifertBoundaryHeightTrack.finalV2_ambientEquiv m hm).trans h1

theorem stagedV2_knot_eq (m : ℕ) (hm : 0<m) :
    KnotType.mk (stagedV2Representative m hm 1)=OrientedDoubleTwistEmbedding.actualKnot m :=
  ((KnotType.mk_eq_mk_iff _ _).mpr (stagedV2_ambientEquiv m hm)).symm


/-- Actual all-real scalar native slices, not merely smooth plus injective maps. -/
def positivePortSlice (m : ℕ) (hm : 0<m) (tau : ℝ) : Space≃ₘ[ℝ]Space where
  toEquiv :=
    { toFun := fun p=>positivePortMap m hm (tau,p)
      invFun := fun p=>positivePortInverse m hm (tau,p)
      left_inv := positivePort_inverse_left m hm tau
      right_inv := positivePort_inverse_right m hm tau }
  contMDiff_toFun := ((positivePort_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((positivePortInverse_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).contMDiff

def positivePortMotion (m : ℕ) (hm : 0<m) : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun q=>(q.1,positivePortMap m hm ((q.1:ℝ),q.2))
          invFun := fun q=>(q.1,positivePortInverse m hm ((q.1:ℝ),q.2))
          left_inv := fun q=>Prod.ext rfl (positivePort_inverse_left m hm (q.1:ℝ) q.2)
          right_inv := fun q=>Prod.ext rfl (positivePort_inverse_right m hm (q.1:ℝ) q.2) }
      contMDiff_toFun := by
        have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,ℝ) ∞ (fun q : unitInterval×Space=>(q.1:ℝ)) :=contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have hq:=ht.prodMk_space (contMDiff_snd : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞ (fun q : unitInterval×Space=>q.2))
        exact contMDiff_fst.prodMk ((positivePort_joint_smooth m hm).contMDiff.comp hq)
      contMDiff_invFun := by
        have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,ℝ) ∞ (fun q : unitInterval×Space=>(q.1:ℝ)) :=contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have hq:=ht.prodMk_space (contMDiff_snd : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞ (fun q : unitInterval×Space=>q.2))
        exact contMDiff_fst.prodMk ((positivePortInverse_joint_smooth m hm).contMDiff.comp hq) }
  fst_apply :=fun _=>rfl
  snd_apply_zero' :=positivePort_zero m hm

@[simp] theorem positivePortMotion_apply (m : ℕ) (hm : 0<m) (q : unitInterval×Space) :
    positivePortMotion m hm q=positivePortMap m hm ((q.1:ℝ),q.2) :=rfl

/-- Whole actual positive-band CLOSED core has height above two, including both core walls. -/
theorem positiveRibbon_core_height (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    2<familyRibbon m hm p (positiveHeight m hm) x 2 := by
  rw [familyRibbon_coordinate_two,positiveHeight_core m hm _ hs]
  have ht:=ribbon_transverse_height_abs_le_one m hm (x 0) (x 1) hu
  linarith [(abs_le.mp ht).1,heightLevel_gt_three m hm]

theorem positivePort_highcore_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    (fun w=>positivePortMap m hm (tau,w))=ᶠ[𝓝 (familyRibbon m hm p (positiveHeight m hm) x)](fun w : Space=>w) :=
  (positivePort_high_germ m hm tau _ (by linarith [positiveRibbon_core_height m hm p x hs hu])).1

theorem positivePort_highcore_jets (m : ℕ) (hm : 0<m) (tau : ℝ) (k : ℕ) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    iteratedFDeriv ℝ k (fun w=>positivePortMap m hm (tau,w)) (familyRibbon m hm p (positiveHeight m hm) x)=
      iteratedFDeriv ℝ k (fun w : Space=>w) (familyRibbon m hm p (positiveHeight m hm) x) :=
  ((positivePort_highcore_germ m hm tau p x hs hu).iteratedFDeriv ℝ k).eq_of_nhds

theorem positivePort_highcore_fderiv (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    fderiv ℝ (fun w=>positivePortMap m hm (tau,w)) (familyRibbon m hm p (positiveHeight m hm) x)=ContinuousLinearMap.id ℝ Space :=
  positivePort_high_fderiv m hm tau _ (by linarith [positiveRibbon_core_height m hm p x hs hu])

theorem positivePort_wholeLens_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (c : LensIndex m) (q : StandardDiskManifold.Disk) :
    (fun w=>positivePortMap m hm (tau,w))=ᶠ[𝓝 (lensSpaceDisk m hm c (heightLevel m hm) q)](fun w : Space=>w) :=
  (positivePort_high_germ m hm tau _ (by rw [lensSpaceDisk_height];linarith [heightLevel_gt_three m hm])).1

theorem positivePort_wholeLens_fderiv (m : ℕ) (hm : 0<m) (tau : ℝ) (c : LensIndex m) (q : StandardDiskManifold.Disk) :
    fderiv ℝ (fun w=>positivePortMap m hm (tau,w)) (lensSpaceDisk m hm c (heightLevel m hm) q)=ContinuousLinearMap.id ℝ Space :=
  (positivePort_wholeLens_germ m hm tau c q).fderiv_eq.trans (hasFDerivAt_id _).fderiv

/-- Actual whole outer remains fixed by preparation followed by the new port motion. -/
theorem staged_whole_outer_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    stagedMap m hm (tau,DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z)=DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z := by
  rw [stagedMap,preparation_outer_fixed]
  exact independent_whole_outer_fixed m hm (fun _=>2*tau-1) z

/-- Original CLOSED raw source clock, including 0 and the full wrap endpoint. -/
theorem stagedCurve_rawClock (m : ℕ) (hm : 0<m) (tau t : ℝ) (ht : t∈Icc (0:ℝ) (period m)) :
    stagedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=
      positivePortMap m hm (2*tau-1,rawPreparedCurve m hm (2*tau) t) := by
  rw [stagedCurve_as_prepared,preparedCurve_rawClock m hm (2*tau) t ht]

theorem stagedCurve_rawClock_formula (m : ℕ) (hm : 0<m) (tau t : ℝ) (ht : t∈Icc (0:ℝ) (period m)) :
    stagedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=
      positivePortMap m hm (2*tau-1,preparationMap m hm (2*tau,rawCurve m t+
        DoubleTwistSeifertBoundaryHeightTrack.rawDisplacement m hm t)) := by
  rw [stagedCurve_as_prepared,preparedCurve_rawClock_formula m hm (2*tau) t ht]

/-- The full original box/source label and direction survive in the actual ambient image. -/
theorem stagedCurve_box_clock (m : ℕ) (hm : 0<m) (tau : ℝ) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (-1) (width m-1)) :
    stagedCurve m hm (tau,Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s))=
      positivePortMap m hm (2*tau-1,familyRibbon m hm p (profileAt m hm (2*tau)) (ribbonEdge i s)) := by
  rw [stagedCurve_as_prepared,preparedCurve_box_clock m hm (2*tau) p i s hs]

theorem stagedCurve_raw_box (m : ℕ) (hm : 0<m) (tau : ℝ) (b : Fin 4) (t : ℝ)
    (ht : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    stagedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=
      positivePortMap m hm (2*tau-1,boxTranslation m b+SplitTwistRibbon.ribbonMap (fullPhase m)
        (profileAt m hm (2*tau)) (splitBeta m hm) (ribbonEdge (boxLabel b) (boxParameter m b t))) := by
  rw [stagedCurve_as_prepared,preparedCurve_raw_box m hm (2*tau) b t ht]

/-- Every original exterior/return clock is its ACTUAL ambient image, not a new arbitrary lane. -/
theorem stagedCurve_off_active_clock (m : ℕ) (hm : 0<m) (tau t : ℝ)
    (ht : t∈Ico (0:ℝ) (period m)) (ho : t∉DoubleTwistSeifertBoundaryHeightTrack.activeSourceClocks m) :
    stagedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=positivePortMap m hm (2*tau-1,rawCurve m t) := by
  rw [stagedCurve_as_prepared,preparedCurve_off_active_clock m hm (2*tau) t ht ho]

theorem stagedCurve_whole_corner (m : ℕ) (hm : 0<m) (tau : ℝ) (j : Fin 8) (t : ℝ)
    (ht : t∈DoubleTwistIntervals.cornerInterval m j) :
    stagedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=positivePortMap m hm (2*tau-1,rawCurve m t) := by
  rw [stagedCurve_as_prepared,preparedCurve_whole_corner m hm (2*tau) j t ht]

/-- Every CLOSED labelled high core is pointwise fixed by the actual port motion at all real times. -/
theorem stagedCurve_highcore (m : ℕ) (hm : 0<m) (tau : ℝ) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    stagedCurve m hm (tau,Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s))=
      constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s) := by
  rw [stagedCurve_as_prepared,preparedCurve_highcore m hm (2*tau) p i s hs]
  apply ((positivePort_high_germ m hm (2*tau-1) _ ?_).1).eq_of_nhds
  change (1:ℝ)/8<familyRibbon m hm p (fun _=>heightLevel m hm) (ribbonEdge i s) 2
  rw [familyRibbon_coordinate_two]
  have hu:|ribbonEdge i s 1|≤1 :=by fin_cases i <;>norm_num [ribbonEdge,strandSign]
  have ht:=ribbon_transverse_height_abs_le_one m hm s (ribbonEdge i s 1) hu
  change |ribbonEdge i s 1*(splitBeta m hm s*Real.sin (fullPhase m s))|≤1 at ht
  change (1:ℝ)/8<heightLevel m hm+ribbonEdge i s 1*(splitBeta m hm s*Real.sin (fullPhase m s))
  linarith [(abs_le.mp ht).1,heightLevel_gt_three m hm]

/-- Actual far point supplied by the fixed generated height cutoff is outside the SAME uniform support. -/
theorem staged_farSupportPoint_not_mem (m : ℕ) (hm : 0<m) : farSupportPoint m hm∉stagedSupport m hm := by
  rintro (h|h)
  · exact farSupportPoint_not_mem m hm h
  · have hb:=portSupport_height_bound m hm _ h
    change |2*verticalScale m hm+1|≤(1:ℝ)/8 at hb
    rw [abs_of_pos (by linarith [verticalScale_pos m hm])] at hb
    linarith [verticalScale_pos m hm]

theorem staged_farSupportPoint_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) :
    stagedMap m hm (tau,farSupportPoint m hm)=farSupportPoint m hm ∧
      stagedInverse m hm (tau,farSupportPoint m hm)=farSupportPoint m hm :=
  staged_off_support m hm tau _ (staged_farSupportPoint_not_mem m hm)

/-- The actual independent forward AND inverse maps carry each whole reserve onto itself. -/
theorem independent_reserved_image (m : ℕ) (hm : 0<m) (t : Times) (a : Fin 4) :
    (fun p=>independentPortMap m hm (t,p)) ''DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)=
      DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) ∧
    (fun p=>independentPortInverse m hm (t,p)) ''DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)=
      DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) := by
  have hf (p : Space) (hp : p∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)) :
      independentPortMap m hm (t,p)∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) := by
    rw [independent_on_reserved m hm t a p hp]
    exact (port_reserved_invariant m hm a (t a) p hp).1
  have hg (p : Space) (hp : p∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)) :
      independentPortInverse m hm (t,p)∈DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) := by
    rw [independent_inverse_on_reserved m hm t a p hp]
    exact (port_reserved_invariant m hm a (t a) p hp).2
  constructor
  · apply Subset.antisymm
    · rintro p ⟨q,hq,rfl⟩
      exact hf q hq
    · intro p hp
      exact ⟨independentPortInverse m hm (t,p),hg p hp,independent_inverse_right m hm t p⟩
  · apply Subset.antisymm
    · rintro p ⟨q,hq,rfl⟩
      exact hg q hq
    · intro p hp
      exact ⟨independentPortMap m hm (t,p),hf p hp,independent_inverse_left m hm t p⟩

/-- Original prepared CLOSED core itself is high; no endpoint open-zero hypothesis is invented. -/
theorem originalCore_height_gt_two (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    2<familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 2 := by
  rw [familyRibbon_coordinate_two,carrierHeight_eq_H m hm _ _ hs]
  have ht:=ribbon_transverse_height_abs_le_one m hm (x 0) (x 1) hu
  linarith [(abs_le.mp ht).1,heightLevel_gt_three m hm]

/-- On a true neighborhood of every original high-core point, stagedMap equals the ACTUAL preparation map.
The preparation itself only has CLOSED-core jet identities at the endpoints. -/
theorem staged_highcore_preparation_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    (fun w=>stagedMap m hm (tau,w))=ᶠ[𝓝 (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x)]
      (fun w=>preparationMap m hm (2*tau,w)) := by
  let w:=familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x
  have hcore : w∈coreSlab m hm p :=by
    change w 0∈Icc (physicalTranslation m p 0+firstClock m hm) (physicalTranslation m p 0+lastClock m hm)
    dsimp [w]
    rw [familyRibbon_coordinate_zero]
    constructor <;>linarith [hs.1,hs.2]
  have hfix : preparationMap m hm (2*tau,w)=w :=preparation_core_slab m hm (2*tau) p w hcore
  have hg :=(positivePort_high_germ m hm (2*tau-1) w (by linarith [originalCore_height_gt_two m hm p x hs hu])).1
  have hc : ContinuousAt (fun q=>preparationMap m hm (2*tau,q)) w :=
    (((preparation_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).continuous).continuousAt
  have ht : Tendsto (fun q=>preparationMap m hm (2*tau,q)) (𝓝 w) (𝓝 w) :=by
    simpa only [hfix] using hc.tendsto
  exact hg.comp_tendsto ht

/-- Every finite ambient jet on the full original CLOSED high core, including first/last endpoints. -/
theorem staged_highcore_jets (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (k : ℕ) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    iteratedFDeriv ℝ k (fun w=>stagedMap m hm (tau,w))
      (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x)=
      iteratedFDeriv ℝ k (fun w : Space=>w) (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x) :=
  (((staged_highcore_preparation_germ m hm tau p x hs hu).iteratedFDeriv ℝ k).eq_of_nhds).trans
    (preparation_highcore_jets m hm (2*tau) p k x hs)

theorem staged_highcore_fderiv (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    fderiv ℝ (fun w=>stagedMap m hm (tau,w))
      (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x)=ContinuousLinearMap.id ℝ Space :=
  (staged_highcore_preparation_germ m hm tau p x hs hu).fderiv_eq.trans
    (preparation_highcore_fderiv m hm (2*tau) p x hs)

/-- Actual WHOLE high-lens image is fixed on ambient OPEN neighborhoods at every real time. -/
theorem staged_wholeLens_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (c : LensIndex m) (q : StandardDiskManifold.Disk) :
    (fun w=>stagedMap m hm (tau,w))=ᶠ[𝓝 (lensSpaceDisk m hm c (heightLevel m hm) q)](fun w : Space=>w) := by
  filter_upwards [preparation_wholeLens_germ m hm (2*tau) c q,positivePort_wholeLens_germ m hm (2*tau-1) c q] with w hP hQ
  change positivePortMap m hm (2*tau-1,preparationMap m hm (2*tau,w))=w
  rw [hP]
  exact hQ

theorem staged_wholeLens_jets (m : ℕ) (hm : 0<m) (tau : ℝ) (c : LensIndex m) (q : StandardDiskManifold.Disk) (k : ℕ) :
    iteratedFDeriv ℝ k (fun w=>stagedMap m hm (tau,w)) (lensSpaceDisk m hm c (heightLevel m hm) q)=
      iteratedFDeriv ℝ k (fun w : Space=>w) (lensSpaceDisk m hm c (heightLevel m hm) q) :=
  ((staged_wholeLens_germ m hm tau c q).iteratedFDeriv ℝ k).eq_of_nhds

theorem staged_wholeLens_fderiv (m : ℕ) (hm : 0<m) (tau : ℝ) (c : LensIndex m) (q : StandardDiskManifold.Disk) :
    fderiv ℝ (fun w=>stagedMap m hm (tau,w)) (lensSpaceDisk m hm c (heightLevel m hm) q)=ContinuousLinearMap.id ℝ Space :=
  (staged_wholeLens_germ m hm tau c q).fderiv_eq.trans (hasFDerivAt_id _).fderiv

/-- Final staged map sends the original actual closed signed cap to the literal bowl fold. -/
theorem staged_final_signedCap (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤commonFoldWidth m hm) :
    stagedMap m hm (1,DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,r,0])=
      DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,r) := by
  dsimp only [stagedMap,positivePortMap]
  rw [preparation_paddedCap_fixed m hm (2*1) a (y,r)
    (fullSignedCap_mem_closedEndRectangle m hm a y r hy hr) 0]
  norm_num only
  exact independent_final_signedCap m hm a y r hy hr

/-- Closed wrap endpoint is the SAME Circle point and the SAME actual image at every real time. -/
theorem stagedCurve_closed_wrap (m : ℕ) (hm : 0<m) (tau : ℝ) :
    stagedCurve m hm (tau,Circle.exp (2*Real.pi/period m*period m))=
      stagedCurve m hm (tau,Circle.exp (2*Real.pi/period m*0)) := by
  apply congrArg (fun z : Circle=>stagedCurve m hm (tau,z))
  simpa only [zero_add] using (AddCircle.scaled_exp_map_periodic (T:=period m)) (0:ℝ)

/-- One actual compact support simultaneously controls all four independent REAL parameters and both inverse directions. -/
theorem independent_uniform_compact_support (m : ℕ) (hm : 0<m) :
    ∃K : Set Space,IsCompact K ∧∀(t : Times)(p : Space),p∉K→
      independentPortMap m hm (t,p)=p ∧independentPortInverse m hm (t,p)=p :=
  ⟨portSupport m hm,portSupport_isCompact m hm,independent_off_support m hm⟩

theorem positivePort_uniform_compact_support (m : ℕ) (hm : 0<m) :
    ∃K : Set Space,IsCompact K ∧∀(t : ℝ)(p : Space),p∉K→
      positivePortMap m hm (t,p)=p ∧positivePortInverse m hm (t,p)=p :=
  ⟨portSupport m hm,portSupport_isCompact m hm,positivePort_off_support m hm⟩

theorem staged_uniform_compact_support (m : ℕ) (hm : 0<m) :
    ∃K : Set Space,IsCompact K ∧∀(t : ℝ)(p : Space),p∉K→stagedMap m hm (t,p)=p ∧stagedInverse m hm (t,p)=p :=
  ⟨stagedSupport m hm,stagedSupport_isCompact m hm,staged_off_support m hm⟩

end KnotHolonomy.Family.DoubleTwistSeifertPositivePortMotion
