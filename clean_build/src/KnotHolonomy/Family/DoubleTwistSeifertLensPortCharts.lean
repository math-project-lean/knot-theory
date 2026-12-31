import KnotHolonomy.Family.DoubleTwistSeifertLensFilling

/-! Actual full-cap radial collars of the unchanged little Seifert disks.
All clocks, endpoint germs and charts below are constructed from the literal
frozen cap and disk. No surface or attachment conclusion is an input. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace KnotHolonomy.Family.DoubleTwistSeifertLensPortCharts
open SmoothTwistBox DoubleTwistCrossingIndex DoubleTwistSeifertPermutation
open DoubleTwistSeifertCircles DoubleTwistSeifertSourcePieces DoubleTwistSeifertLensRadialCoordinates
open DoubleTwistSeifertLensFilling TwistCrossings
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder StandardDiskManifold
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace

/-- A full local arc formula also at the last wrap endpoint. -/
theorem periodic_arc_germ {n : ℕ} (D : FiniteRegularArcCircle.Data n EuclideanPlane)
    (i : Fin n) (s : ℝ) (hs : s ∈ Icc 0 (D.length i)) :
    (fun t => D.periodicCurve (D.clock i.val + t)) =ᶠ[𝓝 s] D.arc i := by
  have hstart (j : Fin n) : D.periodicCurve =ᶠ[𝓝 (D.clock j.val)] D.piece j.val := by
    obtain ⟨δ,hδ,hseam⟩ := D.rawCurve_seam
    have hj : D.clock j.val ∈ Ico 0 D.period :=
      ⟨by simpa only [D.clock_zero] using D.clock_mono (Nat.zero_le _),
       D.clock_strict j.isLt le_rfl⟩
    exact (PeriodicCircleCurve.periodize_eventuallyEq_raw D.period_pos hδ hseam hj).trans
      (D.rawCurve_eventuallyEq_piece_start j)
  by_cases hlt : s < D.length i
  · have ht : D.clock i.val + s ∈ Ico (D.clock i.val) (D.clock (i.val+1)) := by
      rw [D.clock_succ,D.lengthAt_eq i.val i.isLt]
      constructor <;> linarith [hs.1]
    obtain ⟨δ,hδ,hseam⟩ := D.rawCurve_seam
    have hper := PeriodicCircleCurve.periodize_eventuallyEq_raw D.period_pos hδ hseam
      (show D.clock i.val+s∈Ico 0 D.period from
        ⟨(D.arc_clock_mem i s hs).1, ht.2.trans_le (D.clock_mono (by omega))⟩)
    have hg := hper.trans (D.rawCurve_eventuallyEq_piece i _ ht)
    have hc : Tendsto (fun t : ℝ => D.clock i.val+t) (𝓝 s) (𝓝 (D.clock i.val+s)) :=
      (continuous_const.add continuous_id).continuousAt.tendsto
    filter_upwards [hg.comp_tendsto hc] with t he
    simpa only [FiniteRegularArcCircle.Data.piece, D.arcAt_eq i.val i.isLt,
      Function.comp_def, add_sub_cancel_left] using! he
  · have he : s = D.length i := le_antisymm hs.2 (le_of_not_gt hlt)
    subst s
    have hc : Tendsto (fun t : ℝ => t-D.length i) (𝓝 (D.length i)) (𝓝 0) := by
      simpa only [sub_self] using ((show Continuous (fun t : ℝ => t-D.length i) from continuous_id.sub continuous_const).continuousAt (x := D.length i)).tendsto
    have hseam := (D.seam i).comp_tendsto hc
    by_cases hn : i.val+1<n
    · let j : Fin n := ⟨i.val+1,hn⟩
      have hj : finRotate n i=j := FiniteRegularArcCircle.Data.next_of_lt i.val hn
      rw [hj] at hseam
      have hshift : Tendsto (fun t : ℝ => D.clock i.val+t)
          (𝓝 (D.length i)) (𝓝 (D.clock j.val)) := by
        have hclock : D.clock i.val+D.length i=D.clock j.val := by
          rw [show j.val=i.val+1 from rfl,D.clock_succ,D.lengthAt_eq i.val i.isLt]
        simpa only [hclock] using ((show Continuous (fun t : ℝ => D.clock i.val+t) from continuous_const.add continuous_id).continuousAt (x := D.length i)).tendsto
      filter_upwards [(hstart j).comp_tendsto hshift,hseam] with t hp ha
      dsimp only [Function.comp_def] at hp ha
      rw [hp,FiniteRegularArcCircle.Data.piece,D.arcAt_eq j.val j.isLt]
      have hclock : D.clock j.val=D.clock i.val+D.length i := by
        rw [show j.val=i.val+1 from rfl,D.clock_succ,D.lengthAt_eq i.val i.isLt]
      rw [hclock]
      have hsub : D.clock i.val+t-(D.clock i.val+D.length i)=t-D.length i := by ring
      rw [hsub]
      have hid : D.length i+(t-D.length i)=t := by ring
      simpa only [hid] using! ha.symm
    · have hi : i=D.last := by apply Fin.ext; change i.val=n-1; have h:=i.isLt; omega
      have hclock : D.clock i.val+D.length i=D.period := by
        rw [hi,D.period_last]; rfl
      have hnext : finRotate n i=D.first := by rw [hi,D.next_last]
      rw [hnext] at hseam
      have hz : D.periodicCurve =ᶠ[𝓝 0] D.arc D.first := by
        have hh := hstart D.first
        filter_upwards [hh] with t he
        change D.periodicCurve t=D.arcAt 0 (t-D.clock 0) at he
        simpa only [D.arcAt_eq 0 D.first.isLt,D.clock_zero,sub_zero] using! he
      filter_upwards [hz.comp_tendsto hc,hseam] with t hp ha
      dsimp only [Function.comp_def] at hp ha
      have harg : D.clock i.val+t=(t-D.length i)+D.period := by rw [←hclock]; ring
      rw [harg,D.periodicCurve_periodic (t-D.length i),hp]
      have hid : D.length i+(t-D.length i)=t := by ring
      simpa only [hid] using! ha.symm

/-- The actual incoming cap following the selected little old piece. -/
def portIncoming (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : CrossingDart m :=
  sourceSuccessor m (smallCycleDart m hm c.1 c.2 b)
def portRadius (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : ℝ :=
  targetRadius m (portIncoming m hm c b).1.2
def portHalfWidth (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : ℝ :=
  3*portRadius m hm c b/2
def portCap (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : ℝ → Plane :=
  actualCap m (portIncoming m hm c b).1
    (capForIncoming m (portIncoming m hm c b).1 (portIncoming m hm c b).2)
def portIndex (b : Fin 2) : Fin 4 := finProdFinEquiv (b,(1 : Fin 2))
def portClock (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ) : ℝ :=
  (smallCircleData m hm c.1 c.2).clock (portIndex b).val +
    capArcClock m (portIncoming m hm c b)
      (y/capSourceDirection m (portIncoming m hm c b).1)
def portSource (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ) : Circle :=
  Circle.exp (2*Real.pi/(smallCircleData m hm c.1 c.2).period*portClock m hm c b y)
def portDirection (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ) : Circle :=
  lensDirection m hm c.1 c.2 (portSource m hm c b y)

theorem portRadius_pos (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    0<portRadius m hm c b := targetRadius_pos m _
theorem portHalfWidth_pos (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    0<portHalfWidth m hm c b := by unfold portHalfWidth; have h:=portRadius_pos m hm c b; positivity

theorem portCap_smooth (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ContDiff ℝ ∞ (portCap m hm c b) := actualCap_smooth _ _ _
@[simp] theorem portCap_y (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ) :
    portCap m hm c b y 1=physicalTranslation m c.1 1+y := by
  have hp : (portIncoming m hm c b).1.1=c.1 := by
    unfold portIncoming; rw [sourceSuccessor_smallCycleDart]
  simp only [portCap,actualCap,Matrix.cons_val_one,Matrix.cons_val_zero,hp]

theorem portClock_smooth (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ContDiff ℝ ∞ (portClock m hm c b) :=
  contDiff_const.add ((capArcClock m (portIncoming m hm c b)).contMDiff.contDiff.comp
    (contDiff_id.div_const _))
theorem portSource_contMDiff (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (portSource m hm c b) :=
  contMDiff_circleExp.comp ((contDiff_const.mul (portClock_smooth m hm c b)).contMDiff)
theorem portDirection_contMDiff (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (portDirection m hm c b) :=
  (lensDirection m hm c.1 c.2).contMDiff.comp (portSource_contMDiff m hm c b)

theorem port_parameter_mem (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ)
    (hy : |y|≤portHalfWidth m hm c b) :
    y/capSourceDirection m (portIncoming m hm c b).1 ∈
      Icc (-portalTime m (portIncoming m hm c b).1) (portalTime m (portIncoming m hm c b).1) := by
  rw [Set.mem_Icc,←abs_le,abs_div,div_le_iff₀ (abs_pos.mpr (capSourceDirection_ne_zero m _))]
  have hT : portalTime m (portIncoming m hm c b).1 *
      |capSourceDirection m (portIncoming m hm c b).1|=portHalfWidth m hm c b := by
    unfold portalTime portHalfWidth portRadius
    field_simp [capSourceDirection_ne_zero m _,abs_ne_zero.mpr (capSourceDirection_ne_zero m _)]
  rwa [hT]

theorem portSource_cap_germ (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ)
    (hy : |y|≤portHalfWidth m hm c b) :
    (fun t => actualSeifertCircle m hm (some c) (portSource m hm c b t)) =ᶠ[𝓝 y] portCap m hm c b := by
  let D := smallCircleData m hm c.1 c.2
  let e := portIncoming m hm c b
  let t := y/capSourceDirection m e.1
  have ht : t ∈ Icc (-portalTime m e.1) (portalTime m e.1) := port_parameter_mem m hm c b y hy
  have hs : capArcClock m e t ∈ Icc 0 (capArcLength m e) := by
    constructor
    · simpa only [capArcClock_base] using (capArcClock_strictMono m e).monotone ht.1
    · exact (capArcClock_strictMono m e).monotone ht.2
  have hlen : D.length (portIndex b)=capArcLength m e := by
    change alternatingLength m 2 (smallCycleDart m hm c.1 c.2) (finProdFinEquiv (b,1))=_
    rw [alternatingLength_cap]; rfl
  have hArc (s : ℝ) : D.arc (portIndex b) s=normalizedCapArc m e s := by
    change alternatingArc m 2 (smallCycleDart m hm c.1 c.2) (finProdFinEquiv (b,1)) s=_
    rw [alternatingArc_cap]; rfl
  have hG := periodic_arc_germ D (portIndex b) (capArcClock m e t) (by rwa [hlen])
  have hc : Tendsto (fun u : ℝ => capArcClock m e (u/capSourceDirection m e.1))
      (𝓝 y) (𝓝 (capArcClock m e t)) :=
    ((capArcClock m e).continuous.comp (continuous_id.div_const _)).continuousAt.tendsto
  filter_upwards [hG.comp_tendsto hc] with u he
  dsimp only [Function.comp_def] at he
  rw [portSource,lensCircle_scaled_exp]
  change planeCoordinateMap (D.periodicCurve (D.clock (portIndex b).val+
    capArcClock m e (u/capSourceDirection m e.1)))=portCap m hm c b u
  rw [he,hArc,normalizedCapArc_clock]
  change capArc m e (u/capSourceDirection m e.1)=_
  simp only [capArc,orientedActualCap,portCap,e,mul_div_cancel₀ _ (capSourceDirection_ne_zero m _)]

theorem portSource_cap (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ)
    (hy : |y|≤portHalfWidth m hm c b) :
    actualSeifertCircle m hm (some c) (portSource m hm c b y)=portCap m hm c b y :=
  (portSource_cap_germ m hm c b y hy).self_of_nhds

/-- A genuinely small two-sided cap extension, extracted only from actual endpoint germs. -/
theorem exists_port_extension (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ∃ δ : ℝ, 0<δ ∧ δ≤portRadius m hm c b/4 ∧
      ∀ y∈Ioo (-portHalfWidth m hm c b-δ) (portHalfWidth m hm c b+δ),
        actualSeifertCircle m hm (some c) (portSource m hm c b y)=portCap m hm c b y := by
  let A := portHalfWidth m hm c b
  obtain ⟨dl,hdl,hl⟩ := Metric.eventually_nhds_iff.mp
    (portSource_cap_germ m hm c b (-A) (by rw [abs_neg,abs_of_pos (portHalfWidth_pos m hm c b)]))
  obtain ⟨dr,hdr,hr⟩ := Metric.eventually_nhds_iff.mp
    (portSource_cap_germ m hm c b A (by rw [abs_of_pos (portHalfWidth_pos m hm c b)]))
  let δ := min (portRadius m hm c b/4) (min dl dr)
  have hd : 0<δ := lt_min (div_pos (portRadius_pos m hm c b) (by norm_num)) (lt_min hdl hdr)
  refine ⟨δ,hd,min_le_left _ _,fun y hy=>?_⟩
  by_cases hyL : y < -A
  · apply hl
    rw [Real.dist_eq,abs_of_neg (by linarith)]
    have hh:=min_le_left dl dr
    have hh':=min_le_right (portRadius m hm c b/4) (min dl dr)
    dsimp [δ,A] at *
    linarith [hy.1]
  · by_cases hyR : A<y
    · apply hr
      rw [Real.dist_eq,abs_of_pos (by linarith)]
      have hh:=min_le_right dl dr
      have hh':=min_le_right (portRadius m hm c b/4) (min dl dr)
      dsimp [δ,A] at *
      linarith [hy.2]
    · exact portSource_cap m hm c b y (abs_le.mpr ⟨le_of_not_gt hyL,le_of_not_gt hyR⟩)




/-- The chosen enlargement is proved from two-sided actual germs, not from a 2R guess. -/
def portExtension (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : ℝ :=
  (exists_port_extension m hm c b).choose

theorem portExtension_pos (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    0<portExtension m hm c b := (exists_port_extension m hm c b).choose_spec.1

theorem portExtension_le (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    portExtension m hm c b≤portRadius m hm c b/4 := (exists_port_extension m hm c b).choose_spec.2.1

def portWindow (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : Set ℝ :=
  Ioo (-portHalfWidth m hm c b-portExtension m hm c b)
    (portHalfWidth m hm c b+portExtension m hm c b)

theorem closed_cap_subset_portWindow (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    Icc (-portHalfWidth m hm c b) (portHalfWidth m hm c b) ⊆ portWindow m hm c b := by
  intro y hy
  constructor <;> linarith [hy.1,hy.2,portExtension_pos m hm c b]

theorem portSource_cap_on_window (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ)
    (hy : y∈portWindow m hm c b) :
    actualSeifertCircle m hm (some c) (portSource m hm c b y)=portCap m hm c b y :=
  (exists_port_extension m hm c b).choose_spec.2.2 y hy

/-- Literal smooth inverse ordinate on the actual direction-circle image. -/
def portOrdinate (m : ℕ) (hm : 0<m) (c : LensIndex m) (z : Circle) : ℝ :=
  actualSeifertCircle m hm (some c) ((lensDirection m hm c.1 c.2).symm z) 1-
    physicalTranslation m c.1 1

theorem portOrdinate_contMDiff (m : ℕ) (hm : 0<m) (c : LensIndex m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (portOrdinate m hm c) := by
  have h := (actualSeifertCircle_isSmoothEmbedding m hm (some c)).contMDiff.comp
    (lensDirection m hm c.1 c.2).symm.contMDiff
  exact ((ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).contMDiff.comp h).sub contMDiff_const

theorem portOrdinate_direction (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ)
    (hy : y∈portWindow m hm c b) : portOrdinate m hm c (portDirection m hm c b y)=y := by
  unfold portOrdinate portDirection
  rw [Diffeomorph.symm_apply_apply,portSource_cap_on_window m hm c b y hy,portCap_y]
  ring

theorem portDirection_injOn (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    InjOn (portDirection m hm c b) (portWindow m hm c b) := by
  intro y hy t ht he
  have hh := congrArg (portOrdinate m hm c) he
  simpa only [portOrdinate_direction m hm c b y hy,portOrdinate_direction m hm c b t ht] using hh

/-- The actual map is open because its clock is a global scalar homeomorphism followed by exp. -/
theorem portDirection_isOpenMap (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    IsOpenMap (portDirection m hm c b) := by
  let e := portIncoming m hm c b
  let D := smallCircleData m hm c.1 c.2
  let A : ℝ ≃ₜ ℝ := (Homeomorph.mulRight₀ (capSourceDirection m e.1)⁻¹
      (inv_ne_zero (capSourceDirection_ne_zero m e.1))).trans
    ((capArcClock m e).toHomeomorph.trans ((Homeomorph.addLeft (D.clock (portIndex b).val)).trans
      (Homeomorph.mulLeft₀ (2*Real.pi/D.period) (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) D.period_pos.ne'))))
  have heq : portDirection m hm c b = (lensDirection m hm c.1 c.2) ∘ Circle.exp ∘ A := by
    funext y
    simp only [portDirection,portSource,portClock,A,Homeomorph.trans_apply,
      Homeomorph.coe_mulRight₀,Homeomorph.coe_addLeft,Homeomorph.coe_mulLeft₀,Diffeomorph.coe_toHomeomorph,Function.comp_def,div_eq_mul_inv]
    rfl
  rw [heq]
  exact (lensDirection m hm c.1 c.2).toHomeomorph.isOpenMap.comp
    (isLocalHomeomorph_circleExp.isOpenMap.comp A.isOpenMap)

def portDirections (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : Set Circle :=
  portDirection m hm c b '' portWindow m hm c b

theorem portDirections_isOpen (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    IsOpen (portDirections m hm c b) := portDirection_isOpenMap m hm c b _ isOpen_Ioo

theorem portDirection_ordinate (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (z : Circle)
    (hz : z∈portDirections m hm c b) : portDirection m hm c b (portOrdinate m hm c z)=z := by
  obtain ⟨y,hy,rfl⟩ := hz
  rw [portOrdinate_direction m hm c b y hy]

/-- Literal two-sided ambient source coordinates, radial inward at positive v. -/
def portAmbientSource (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (yv : ℝ×ℝ) : E2 :=
  (1-yv.2) • circlePoint (portDirection m hm c b yv.1)

def portAmbientImage (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (yv : ℝ×ℝ) : Plane :=
  lensCenter m c.1 c.2 + (1-yv.2) • (portCap m hm c b yv.1-lensCenter m c.1 c.2)

def portRectangle (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : Set (ℝ×ℝ) :=
  portWindow m hm c b ×ˢ Ioo (-1/8:ℝ) (1/8)

theorem portAmbientSource_smooth (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ContDiff ℝ ∞ (portAmbientSource m hm c b) :=
  (contDiff_const.sub contDiff_snd).smul
    ((KnotBoundaryTorus.circleCoordinates_contMDiff.comp (portDirection_contMDiff m hm c b)).contDiff.comp contDiff_fst)

theorem portAmbientImage_smooth (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ContDiff ℝ ∞ (portAmbientImage m hm c b) :=
  contDiff_const.add ((contDiff_const.sub contDiff_snd).smul
    ((portCap_smooth m hm c b).comp contDiff_fst |>.sub contDiff_const))

theorem portAmbientSource_norm (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hv : v<1) : ‖portAmbientSource m hm c b (y,v)‖=1-v := by
  rw [portAmbientSource,norm_smul,Real.norm_eq_abs,circlePoint_norm,mul_one,abs_of_pos (by linarith)]

theorem portAmbientSource_mem_closed_iff (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hv : v<1) : portAmbientSource m hm c b (y,v)∈closedD2 ↔ 0≤v := by
  simp only [closedD2,Metric.mem_closedBall,dist_zero_right,portAmbientSource_norm m hm c b y v hv]
  constructor <;> intro h <;> linarith

theorem portAmbientSource_mem_interior_iff (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hv : v<1) : portAmbientSource m hm c b (y,v)∈Metric.ball 0 1 ↔ 0<v := by
  simp only [Metric.mem_ball,dist_zero_right,portAmbientSource_norm m hm c b y v hv]
  constructor <;> intro h <;> linarith

theorem portAmbientSource_injOn (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    InjOn (portAmbientSource m hm c b) (portRectangle m hm c b) := by
  rintro ⟨y,v⟩ ⟨hy,hv⟩ ⟨t,w⟩ ⟨ht,hw⟩ he
  have hn := congrArg norm he
  rw [portAmbientSource_norm m hm c b y v (by linarith [hv.2]),
    portAmbientSource_norm m hm c b t w (by linarith [hw.2])] at hn
  have hVW : v=w := by linarith
  subst w
  have hcp : circlePoint (portDirection m hm c b y)=circlePoint (portDirection m hm c b t) := by
    have hh := congrArg (fun z : E2 => (1-v)⁻¹ • z) he
    simpa only [portAmbientSource,smul_smul,inv_mul_cancel₀ (show 1-v≠0 by linarith [hv.2]),one_smul] using hh
  exact Prod.ext (portDirection_injOn m hm c b hy ht (KnotBoundaryTorus.circleCoordinates_injective hcp)) rfl

/-- The actual norm-squared cutoff is one on the entire two-sided port rectangle. -/
theorem portAmbientSource_cutoff_one (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hv : v∈Ioo (-1/8:ℝ) (1/8)) :
    PositiveRadialDiskFilling.eta (‖portAmbientSource m hm c b (y,v)‖^2)=1 := by
  apply PositiveRadialDiskFilling.eta_one
  rw [portAmbientSource_norm m hm c b y v (by linarith [hv.2])]
  nlinarith [hv.2]

/-- Literal collar formula for the unchanged ambient radial diffeomorphism. -/
theorem portAmbientImage_eq (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hy : y∈portWindow m hm c b) (hv : v∈Ioo (-1/8:ℝ) (1/8)) :
    lensCenter m c.1 c.2 + planeCoordinateMap
      (lensRadialDiffeomorph m hm c (portAmbientSource m hm c b (y,v)))=portAmbientImage m hm c b (y,v) := by
  have hr : 0<1-v := by linarith [hv.2]
  have hrad : lensRadialDiffeomorph m hm c (portAmbientSource m hm c b (y,v))=
      (1-v) • (lensRadius m hm c.1 c.2 (portDirection m hm c b y) • circlePoint (portDirection m hm c b y)) := by
    rw [lensRadialDiffeomorph,PositiveRadialDiskFilling.radialDiffeomorph_apply,
      PositiveRadialDiskFilling.radialMap_formula,portAmbientSource_cutoff_one m hm c b y v hv]
    rw [show KnotHolonomy.Geometry.CollaredCrossingAttachment.polarCircle (portAmbientSource m hm c b (y,v))=
      portDirection m hm c b y from KnotHolonomy.Geometry.CollaredCrossingAttachment.polarCircle_radial hr _]
    simp only [one_mul,add_sub_cancel,portAmbientSource,smul_smul,mul_comm]
  have hb := lensPlanarDisk_boundary_source m hm c (portSource m hm c b y)
  rw [portSource_cap_on_window m hm c b y hy] at hb
  rw [lensPlanarDisk,lensRadialDisk_boundary] at hb
  change lensCenter m c.1 c.2+planeCoordinateMap
    (lensRadius m hm c.1 c.2 (portDirection m hm c b y) • circlePoint (portDirection m hm c b y))=portCap m hm c b y at hb
  rw [hrad,map_smul]
  have hh : planeCoordinateMap (lensRadius m hm c.1 c.2 (portDirection m hm c b y) •
      circlePoint (portDirection m hm c b y))=portCap m hm c b y-lensCenter m c.1 c.2 := by rw [←hb]; abel
  rw [hh]; rfl

theorem portAmbientImage_injOn (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    InjOn (portAmbientImage m hm c b) (portRectangle m hm c b) := by
  intro q hq r hr he
  rw [←portAmbientImage_eq m hm c b q.1 q.2 hq.1 hq.2,
    ←portAmbientImage_eq m hm c b r.1 r.2 hr.1 hr.2] at he
  apply portAmbientSource_injOn m hm c b hq hr
  apply (lensRadialDiffeomorph m hm c).injective
  exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective (add_left_cancel he)


/-- The first-order cap derivative is the actual frozen velocity. -/
theorem portCap_hasDerivAt (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ) :
    HasDerivAt (portCap m hm c b)
      (actualCapVelocity m (portIncoming m hm c b).1
        (capForIncoming m (portIncoming m hm c b).1 (portIncoming m hm c b).2) y) y :=
  actualCap_hasDerivAt _ _ _ _

theorem portAmbientImage_hasDerivAt_y (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ) :
    HasDerivAt (fun t => portAmbientImage m hm c b (t,v))
      ((1-v) • deriv (portCap m hm c b) y) y := by
  exact (((portCap_smooth m hm c b).differentiable (by simp) y).hasDerivAt.sub_const _).const_smul (1-v) |>.const_add _

theorem portAmbientImage_hasDerivAt_v (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ) :
    HasDerivAt (fun t => portAmbientImage m hm c b (y,t))
      (-(portCap m hm c b y-lensCenter m c.1 c.2)) v := by
  convert! (((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id v)).smul_const
    (portCap m hm c b y-lensCenter m c.1 c.2)).const_add (lensCenter m c.1 c.2) using 1
  simp

/-- Actual ordered (y,v) planar Jacobian, defined from both genuine partial derivatives. -/
def portJacobian (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ) : ℝ :=
  radialFrame (deriv (fun t=>portAmbientImage m hm c b (t,v)) y)
    (deriv (fun t=>portAmbientImage m hm c b (y,t)) v)

theorem portJacobian_eq (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ) :
    portJacobian m hm c b y v=(1-v)*radialFrame
      (portCap m hm c b y-lensCenter m c.1 c.2) (deriv (portCap m hm c b) y) := by
  rw [portJacobian,(portAmbientImage_hasDerivAt_y m hm c b y v).deriv,
    (portAmbientImage_hasDerivAt_v m hm c b y v).deriv]
  simp only [radialFrame,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
  ring

theorem portCap_radial_eq (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ) :
    radialFrame (portCap m hm c b y-lensCenter m c.1 c.2) (deriv (portCap m hm c b) y)=
      capRadialDet m (portIncoming m hm c b).1
        (capForIncoming m (portIncoming m hm c b).1 (portIncoming m hm c b).2)
        ((c.2.val:ℝ)+1) y := by
  have hp : (portIncoming m hm c b).1.1=c.1 := by unfold portIncoming; rw [sourceSuccessor_smallCycleDart]
  rw [(portCap_hasDerivAt m hm c b y).deriv]
  simp only [radialFrame,capRadialDet,portCap,lensCenter,Pi.sub_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,hp]
  ring

/-- The frozen ±5/32 determinant margin holds on the ENTIRE selected closed cap. -/
theorem portCap_radial_margin (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ)
    (hy : |y|≤portHalfWidth m hm c b) :
    5/32 < |radialFrame (portCap m hm c b y-lensCenter m c.1 c.2) (deriv (portCap m hm c b) y)| := by
  rw [portCap_radial_eq]
  rcases c with ⟨p,j⟩
  by_cases hb : p=b
  · have hd := capRadialDet_center_left_pos m (p,rightHalf m j)
      (capForIncoming m (p,rightHalf m j) b) y
      (show |y|≤3*targetRadius m (rightHalf m j)/2 from by
        simpa only [portHalfWidth,portRadius,portIncoming,sourceSuccessor_smallCycleDart,ite_eq_left hb] using hy)
    simp only [portIncoming,sourceSuccessor_smallCycleDart,ite_eq_left hb] at *
    have hd' : 5/32<capRadialDet m (p,rightHalf m j) (capForIncoming m (p,rightHalf m j) b)
        ((j.val:ℝ)+1) y := by simpa [rightHalf,Nat.cast_add] using hd
    exact hd'.trans_le (le_abs_self _)
  · have hd := capRadialDet_center_right_neg m (p,leftHalf m j)
      (capForIncoming m (p,leftHalf m j) b) y
      (show |y|≤3*targetRadius m (leftHalf m j)/2 from by
        simpa only [portHalfWidth,portRadius,portIncoming,sourceSuccessor_smallCycleDart,ite_eq_right hb] using hy)
    simp only [portIncoming,sourceSuccessor_smallCycleDart,ite_eq_right hb] at *
    have hd' : capRadialDet m (p,leftHalf m j) (capForIncoming m (p,leftHalf m j) b)
        ((j.val:ℝ)+1) y< -(5/32) := by simpa [leftHalf] using hd
    exact (show 5/32< -capRadialDet m (p,leftHalf m j) (capForIncoming m (p,leftHalf m j) b)
      ((j.val:ℝ)+1) y by linarith).trans_le (neg_le_abs _)

theorem portJacobian_margin (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hy : |y|≤portHalfWidth m hm c b) (hv : v∈Ioo (-1/8:ℝ) (1/8)) :
    35/256 < |portJacobian m hm c b y v| := by
  rw [portJacobian_eq,abs_mul,abs_of_pos (show 0<1-v by linarith [hv.2])]
  have hd := portCap_radial_margin m hm c b y hy
  have ha := abs_nonneg (radialFrame (portCap m hm c b y-lensCenter m c.1 c.2) (deriv (portCap m hm c b) y))
  nlinarith [hv.2]

theorem portJacobian_ne_zero (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hy : |y|≤portHalfWidth m hm c b) (hv : v∈Ioo (-1/8:ℝ) (1/8)) :
    portJacobian m hm c b y v≠0 := by
  have hh:=portJacobian_margin m hm c b y v hy hv
  intro he; rw [he,abs_zero] at hh; norm_num at hh

/-- Exact zero-inward boundary and source match on the full enlarged cap. -/
theorem portAmbientImage_boundary (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ) :
    portAmbientImage m hm c b (y,0)=portCap m hm c b y := by
  simp only [portAmbientImage,sub_zero,one_smul]; abel

def portCosine (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (yv : ℝ×ℝ) : ℝ :=
  |Real.cos (fullPhase m (portAmbientImage m hm c b yv 0-physicalTranslation m c.1 0))|

theorem portCosine_continuous (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    Continuous (portCosine m hm c b) :=
  ((cosineCoordinate_smooth m).continuous.comp
    (((continuous_apply 0).comp (portAmbientImage_smooth m hm c b).continuous).sub continuous_const)).abs

theorem portCosine_boundary_gap (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ)
    (hy : |y|≤portHalfWidth m hm c b) : footprintGap m hm≤portCosine m hm c b (y,0) := by
  have hg := footprintGap_le m hm c (boundaryCircle (portDirection m hm c b y))
  rw [closedLensCosine,portDirection,lensPlanarDisk_boundary_source,portSource_cap m hm c b y hy] at hg
  simpa only [portCosine,portAmbientImage_boundary,portDirection] using hg

/-- Actual compact full-cap tube: the cosine gap persists also for negative inward time. -/
theorem exists_port_cosine_gap (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1/8 ∧ ∀ y∈Icc (-portHalfWidth m hm c b) (portHalfWidth m hm c b),
      ∀ v : ℝ, |v|<ε → footprintGap m hm/2<portCosine m hm c b (y,v) := by
  let W : Set (ℝ×ℝ) := {q | footprintGap m hm/2<portCosine m hm c b q}
  have hW : IsOpen W := isOpen_lt continuous_const (portCosine_continuous m hm c b)
  have hsub : Icc (-portHalfWidth m hm c b) (portHalfWidth m hm c b) ×ˢ ({0}:Set ℝ) ⊆ W := by
    rintro ⟨y,v⟩ ⟨hy,hv⟩
    have hv0 : v=0 := mem_singleton_iff.mp hv
    subst v
    have hg := portCosine_boundary_gap m hm c b y (abs_le.mpr hy)
    dsimp [W]
    linarith [footprintGap_pos m hm]
  obtain ⟨U,V,hU,hV,hKU,h0V,hUV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hW hsub
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  refine ⟨min (1/8) r,lt_min (by norm_num) hr,min_le_left _ _,fun y hy v hv=>?_⟩
  apply hUV ⟨hKU hy,hB ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact hv.trans_le (min_le_right _ _)


open KnotHolonomy.Geometry.CollaredCrossingAttachment

/-- A native disk map is proved smooth from its actual ambient formula through
its constructed standard boundary/interior atlas. No new atlas is assumed. -/
theorem diskMap_contMDiffAt_of_ambient (f : HalfSpace → Disk) (x : HalfSpace)
    (hc : Continuous f) (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,E2) ∞ (fun t => (f t:E2)) x) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ f x := by
  let a := selectedIndex (f x)
  let e := actualChart a
  have hx : f x∈e.source := selectedIndex_mem_source (f x)
  have he : e∈IsManifold.maximalAtlas (𝓡∂ 2) ∞ Disk :=
    IsManifold.subset_maximalAtlas (StandardDiskAmbientSmooth.actualChart_mem_atlas a)
  let N : Set HalfSpace := f ⁻¹' e.source
  have hN : IsOpen N := e.open_source.preimage hc
  have hxn : x∈N := hx
  have hxf := actualChart_source_ambient a (f x) hx
  have hcoord : ContMDiffWithinAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (fun t => actualAmbientForward a (f t:E2)) N x :=
    (actualAmbientForward_contMDiffOn a _ hxf).comp x hf.contMDiffWithinAt
      (fun t ht=>actualChart_source_ambient a (f t) ht)
  have hchart : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun t => e (f t)) x := by
    apply (hcoord.contMDiffAt (hN.mem_nhds hxn)).congr_of_eventuallyEq
    filter_upwards [hN.mem_nhds hxn] with t ht
    exact actualChart_ambient_formula a (f t) ht
  have hs := (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)).comp x hchart
  apply hs.congr_of_eventuallyEq
  filter_upwards [hN.mem_nhds hxn] with t ht
  exact (e.left_inv ht).symm

def eucCoordinate (i : Fin 2) : E2 →L[ℝ] ℝ := (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).comp planeCoordinateMap
@[simp] theorem eucCoordinate_apply (i : Fin 2) (x : E2) : eucCoordinate i x=x i := rfl

/-- Literal radial-first half-space coordinate function on the actual disk. -/
def portChartForward (m : ℕ) (hm : 0<m) (c : LensIndex m) (_b : Fin 2) (u : Disk) : HalfSpace :=
  ⟨PuncturedTorusCharts.planeCoordinates (1-‖(u:E2)‖,portOrdinate m hm c (polarCircle u)),by
    rw [PuncturedTorusCharts.planeCoordinates_apply]
    exact sub_nonneg.mpr (disk_norm_le_one u)⟩

@[simp] theorem portChartForward_radial (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (u : Disk) :
    (portChartForward m hm c b u).val 0=1-‖(u:E2)‖ := rfl
@[simp] theorem portChartForward_ordinate (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (u : Disk) :
    (portChartForward m hm c b u).val 1=portOrdinate m hm c (polarCircle u) := rfl

/-- The inverse is total with an explicit clamp; smoothness is only claimed
on the actual target, where the clamp is literally the identity. -/
def portChartInverse (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (w : HalfSpace) : Disk :=
  let v := Set.projIcc 0 epsilon epsilon_pos.le (w.val 0)
  ⟨portAmbientSource m hm c b (w.val 1,(v:ℝ)),
    (portAmbientSource_mem_closed_iff m hm c b _ _ (by linarith [v.property.2,epsilon_lt_one])).mpr v.property.1⟩

def portChartSource (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : Set Disk :=
  {u | 1-1/8<‖(u:E2)‖ ∧ polarCircle u∈portDirections m hm c b}
def portChartTarget (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : Set HalfSpace :=
  {w | w.val 1∈portWindow m hm c b ∧ w.val 0<1/8}

theorem portChartSource_ne_zero (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (u : Disk)
    (hu : u∈portChartSource m hm c b) : (u:E2)≠0 := by
  intro hz
  have h:=hu.1; rw [hz,norm_zero] at h; norm_num at h

theorem portChartSource_isOpen (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    IsOpen (portChartSource m hm c b) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have hn : {p:Disk | 1-1/8<‖(p:E2)‖}∈𝓝 u :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).mem_nhds hu.1
  have hd : {p:Disk | polarCircle p∈portDirections m hm c b}∈𝓝 u :=
    ((polarCircle_contMDiffAt (portChartSource_ne_zero m hm c b u hu)).continuousAt.comp
      continuous_subtype_val.continuousAt).preimage_mem_nhds
        ((portDirections_isOpen m hm c b).mem_nhds hu.2)
  exact inter_mem hn hd

theorem portChartTarget_isOpen (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    IsOpen (portChartTarget m hm c b) :=
  (isOpen_Ioo.preimage ((eucCoordinate 1).continuous.comp continuous_subtype_val)).inter
    (isOpen_Iio.preimage ((eucCoordinate 0).continuous.comp continuous_subtype_val))

theorem portChartInverse_formula (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (w : HalfSpace)
    (hw : w.val 0<1/8) : (portChartInverse m hm c b w:E2)=portAmbientSource m hm c b (w.val 1,w.val 0) := by
  change portAmbientSource m hm c b (w.val 1,↑(Set.projIcc 0 epsilon epsilon_pos.le (w.val 0)))=_
  rw [Set.projIcc_of_mem epsilon_pos.le ⟨w.property,by linarith [show epsilon=(1/2:ℝ) from rfl]⟩]

theorem portChartInverse_continuous (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    Continuous (portChartInverse m hm c b) := by
  apply Continuous.subtype_mk
  exact (portAmbientSource_smooth m hm c b).continuous.comp
    (((eucCoordinate 1).continuous.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp ((eucCoordinate 0).continuous.comp continuous_subtype_val))))

theorem portChartForward_smooth_on (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (portChartForward m hm c b) (portChartSource m hm c b) := by
  have hcoord : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,E2) ∞
      (fun u:Disk => PuncturedTorusCharts.planeCoordinates
        (1-‖(u:E2)‖,portOrdinate m hm c (polarCircle u))) (portChartSource m hm c b) := by
    intro u hu
    have hI := StandardDiskAmbientSmooth.inclusion_contMDiff.contMDiffAt (x:=u)
    have hn := (contDiffAt_norm ℝ (portChartSource_ne_zero m hm c b u hu)).contMDiffAt.comp u hI
    have hd := (portOrdinate_contMDiff m hm c).contMDiffAt.comp u
      ((polarCircle_contMDiffAt (portChartSource_ne_zero m hm c b u hu)).comp u hI)
    exact (PuncturedTorusCharts.planeCoordinates.toContinuousLinearMap.contMDiff.contMDiffAt.comp u
      ((contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_const.sub hn,hd⟩)).contMDiffWithinAt
  have hr : MapsTo (fun u:Disk => PuncturedTorusCharts.planeCoordinates
      (1-‖(u:E2)‖,portOrdinate m hm c (polarCircle u))) (portChartSource m hm c b) (range (𝓡∂ 2)) := by
    intro u hu
    exact ⟨portChartForward m hm c b u,rfl⟩
  apply ((𝓡∂ 2).contMDiffOn_symm.comp hcoord hr).congr
  intro u hu
  exact ((𝓡∂ 2).left_inv (portChartForward m hm c b u)).symm

theorem portChartInverse_smooth_on (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (portChartInverse m hm c b) (portChartTarget m hm c b) := by
  intro w hw
  have hambient : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,E2) ∞ (fun x:HalfSpace => (portChartInverse m hm c b x:E2)) w := by
    have hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ (fun x:HalfSpace => x.val 1) :=
      by simpa only [Function.comp_def,eucCoordinate_apply] using! ((eucCoordinate 1).contMDiff.comp (𝓡∂ 2).contMDiff)
    have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ (fun x:HalfSpace => x.val 0) :=
      by simpa only [Function.comp_def,eucCoordinate_apply] using! ((eucCoordinate 0).contMDiff.comp (𝓡∂ 2).contMDiff)
    apply ((portAmbientSource_smooth m hm c b).contMDiff.comp ((contMDiff_prod_module_iff (fun x:HalfSpace => (x.val 1,x.val 0))).mpr ⟨hy,hv⟩)).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(portChartTarget_isOpen m hm c b).mem_nhds hw] with x hx
    exact portChartInverse_formula m hm c b x hx.2
  exact (diskMap_contMDiffAt_of_ambient _ w (portChartInverse_continuous m hm c b) hambient).contMDiffWithinAt

theorem portChart_map_source (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (u : Disk)
    (hu : u∈portChartSource m hm c b) : portChartForward m hm c b u∈portChartTarget m hm c b := by
  refine ⟨?_,by change 1-‖(u:E2)‖<1/8; linarith [hu.1]⟩
  obtain ⟨y,hy,he⟩ := hu.2
  change portOrdinate m hm c (polarCircle u)∈_
  rw [←he,portOrdinate_direction m hm c b y hy]
  exact hy

theorem portChart_map_target (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (w : HalfSpace)
    (hw : w∈portChartTarget m hm c b) : portChartInverse m hm c b w∈portChartSource m hm c b := by
  have hv : w.val 0<1 := by linarith [hw.2]
  refine ⟨?_,?_⟩
  · rw [portChartInverse_formula m hm c b w hw.2,portAmbientSource_norm m hm c b _ _ hv]
    linarith [hw.2]
  · rw [portChartInverse_formula m hm c b w hw.2,portAmbientSource,
      polarCircle_radial (show 0<1-w.val 0 by linarith [hw.2])]
    exact ⟨w.val 1,hw.1,rfl⟩

theorem portChart_left_inv (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (u : Disk)
    (hu : u∈portChartSource m hm c b) : portChartInverse m hm c b (portChartForward m hm c b u)=u := by
  apply Subtype.ext
  rw [portChartInverse_formula m hm c b _ (portChart_map_source m hm c b u hu).2]
  simp only [portChartForward_radial,portChartForward_ordinate,portAmbientSource,sub_sub_cancel]
  rw [portDirection_ordinate m hm c b _ hu.2]
  exact norm_smul_circlePoint_polarCircle (portChartSource_ne_zero m hm c b u hu)

theorem portChart_right_inv (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (w : HalfSpace)
    (hw : w∈portChartTarget m hm c b) : portChartForward m hm c b (portChartInverse m hm c b w)=w := by
  apply Subtype.ext
  apply (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 2)).injective
  ext k; fin_cases k
  · change (portChartForward m hm c b (portChartInverse m hm c b w)).val 0=w.val 0
    rw [portChartForward_radial,portChartInverse_formula m hm c b w hw.2,
      portAmbientSource_norm m hm c b _ _ (by linarith [hw.2])]
    ring
  · change (portChartForward m hm c b (portChartInverse m hm c b w)).val 1=w.val 1
    rw [portChartForward_ordinate,portChartInverse_formula m hm c b w hw.2,portAmbientSource,
      polarCircle_radial (show 0<1-w.val 0 by linarith [hw.2]),portOrdinate_direction m hm c b _ hw.1]

/-- A constructed actual native half-space chart covering the ENTIRE enlarged
cap, with positive inward radial coordinate and a genuine smooth inverse. -/
def portDiskChart (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) : OpenPartialHomeomorph Disk HalfSpace where
  toFun := portChartForward m hm c b
  invFun := portChartInverse m hm c b
  source := portChartSource m hm c b
  target := portChartTarget m hm c b
  map_source' := portChart_map_source m hm c b
  map_target' := portChart_map_target m hm c b
  left_inv' := portChart_left_inv m hm c b
  right_inv' := portChart_right_inv m hm c b
  continuousOn_toFun := (portChartForward_smooth_on m hm c b).continuousOn
  continuousOn_invFun := (portChartInverse_continuous m hm c b).continuousOn
  open_source := portChartSource_isOpen m hm c b
  open_target := portChartTarget_isOpen m hm c b

theorem portDiskChart_mem_maximalAtlas (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    portDiskChart m hm c b∈IsManifold.maximalAtlas (𝓡∂ 2) ∞ Disk :=
  (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨portChartForward_smooth_on m hm c b,portChartInverse_smooth_on m hm c b⟩


/-- Actual disk source on the full cap collar, with literal nonnegative inward time. -/
def portDiskSource (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2)
    (y v : ℝ) (hv0 : 0≤v) (hv : v<1/8) : Disk :=
  ⟨portAmbientSource m hm c b (y,v),(portAmbientSource_mem_closed_iff m hm c b y v (by linarith)).mpr hv0⟩

theorem portDiskSource_boundary (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y : ℝ) :
    portDiskSource m hm c b y 0 le_rfl (by norm_num)=boundaryCircle (portDirection m hm c b y) := by
  apply Subtype.ext
  simp only [portDiskSource,portAmbientSource,sub_zero,one_smul,boundaryCircle]

theorem portDiskSource_mem_chart (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hy : y∈portWindow m hm c b) (hv0 : 0≤v) (hv : v<1/8) :
    portDiskSource m hm c b y v hv0 hv∈(portDiskChart m hm c b).source := by
  refine ⟨?_,?_⟩
  · change 1-1/8<‖portAmbientSource m hm c b (y,v)‖
    rw [portAmbientSource_norm m hm c b y v (by linarith)]
    linarith
  · change polarCircle (portAmbientSource m hm c b (y,v))∈_
    rw [portAmbientSource,polarCircle_radial (show 0<1-v by linarith)]
    exact ⟨y,hy,rfl⟩

/-- One actual native chart contains the complete closed cap, not merely a pointwise subarc. -/
theorem portDiskChart_full_cap (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ∀ y : ℝ, |y|≤portHalfWidth m hm c b → ∀ v : ℝ, ∀ (hv0 : 0≤v) (hv : v<1/8),
      portDiskSource m hm c b y v hv0 hv∈(portDiskChart m hm c b).source := by
  intro y hy v hv0 hv
  exact portDiskSource_mem_chart m hm c b y v (closed_cap_subset_portWindow m hm c b (abs_le.mp hy)) hv0 hv

theorem portDiskChart_radial (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hv0 : 0≤v) (hv : v<1/8) :
    (portDiskChart m hm c b (portDiskSource m hm c b y v hv0 hv)).val 0=v := by
  rw [show (portDiskChart m hm c b (portDiskSource m hm c b y v hv0 hv)).val 0=
      1-‖portAmbientSource m hm c b (y,v)‖ from rfl,portAmbientSource_norm m hm c b y v (by linarith)]
  ring

theorem portDiskChart_ordinate (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hy : y∈portWindow m hm c b) (hv0 : 0≤v) (hv : v<1/8) :
    (portDiskChart m hm c b (portDiskSource m hm c b y v hv0 hv)).val 1=y := by
  change portOrdinate m hm c (polarCircle (portAmbientSource m hm c b (y,v)))=y
  rw [portAmbientSource,polarCircle_radial (show 0<1-v by linarith),portOrdinate_direction m hm c b y hy]

theorem portDiskSource_planar (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (y v : ℝ)
    (hy : y∈portWindow m hm c b) (hv0 : 0≤v) (hv : v<1/8) :
    lensPlanarDisk m hm c (portDiskSource m hm c b y v hv0 hv)=portAmbientImage m hm c b (y,v) := by
  exact portAmbientImage_eq m hm c b y v hy ⟨by linarith,hv⟩

theorem portDiskSource_space (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (H y v : ℝ)
    (hy : y∈portWindow m hm c b) (hv0 : 0≤v) (hv : v<1/8) :
    lensSpaceDisk m hm c H (portDiskSource m hm c b y v hv0 hv)=
      ![portAmbientImage m hm c b (y,v) 0,portAmbientImage m hm c b (y,v) 1,H] := by
  rw [lensSpaceDisk_formula,portDiskSource_planar m hm c b y v hy hv0 hv]

theorem portDiskSource_space_boundary (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (H y : ℝ)
    (hy : |y|≤portHalfWidth m hm c b) :
    lensSpaceDisk m hm c H (portDiskSource m hm c b y 0 le_rfl (by norm_num))=
      ![portCap m hm c b y 0,portCap m hm c b y 1,H] := by
  rw [portDiskSource_space m hm c b H y 0
    (closed_cap_subset_portWindow m hm c b (abs_le.mp hy)) le_rfl (by norm_num),portAmbientImage_boundary]

theorem portDiskSource_sphere_boundary (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (H y : ℝ)
    (hy : |y|≤portHalfWidth m hm c b) :
    lensSphereDisk m hm c H (portDiskSource m hm c b y 0 le_rfl (by norm_num))=
      OrientedSphereChart.embedding (![portCap m hm c b y 0,portCap m hm c b y 1,H] : Space) := by
  exact congrArg OrientedSphereChart.embedding (portDiskSource_space_boundary m hm c b H y hy)


/-- Literal ambient inverse coordinates on the whole port image. -/
def portAmbientInverse (m : ℕ) (hm : 0<m) (c : LensIndex m) (p : E2) : ℝ×ℝ :=
  (portOrdinate m hm c (polarCircle p),1-‖p‖)

theorem portAmbientInverse_source (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (q : ℝ×ℝ)
    (hq : q∈portRectangle m hm c b) : portAmbientInverse m hm c (portAmbientSource m hm c b q)=q := by
  apply Prod.ext
  · rw [portAmbientInverse,portAmbientSource,polarCircle_radial (show 0<1-q.2 by linarith [hq.2.2]),
      portOrdinate_direction m hm c b q.1 hq.1]
  · change 1-‖portAmbientSource m hm c b q‖=q.2
    rw [portAmbientSource_norm m hm c b q.1 q.2 (by linarith [hq.2.2])]
    ring

theorem portAmbientInverse_smoothAt (m : ℕ) (hm : 0<m) (c : LensIndex m) (p : E2) (hp : p≠0) :
    ContDiffAt ℝ ∞ (portAmbientInverse m hm c) p :=
  ((portOrdinate_contMDiff m hm c).contMDiffAt.comp p (polarCircle_contMDiffAt hp)).contDiffAt.prodMk
    (contDiffAt_const.sub (contDiffAt_norm ℝ hp))

/-- Actual ordinary rank2 throughout the entire two-sided enlarged source rectangle. -/
theorem portAmbientSource_fderiv_injective (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) (q : ℝ×ℝ)
    (hq : q∈portRectangle m hm c b) : Injective (fderiv ℝ (portAmbientSource m hm c b) q) := by
  have hp : portAmbientSource m hm c b q≠0 := by
    have hn := portAmbientSource_norm m hm c b q.1 q.2 (by linarith [hq.2.2])
    intro he; rw [he,norm_zero] at hn; linarith [hq.2.2]
  have hR : IsOpen (portRectangle m hm c b) := isOpen_Ioo.prod isOpen_Ioo
  have hEq : (portAmbientInverse m hm c ∘ portAmbientSource m hm c b) =ᶠ[𝓝 q] id := by
    filter_upwards [hR.mem_nhds hq] with r hr
    exact portAmbientInverse_source m hm c b r hr
  have hcomp : (fderiv ℝ (portAmbientInverse m hm c) (portAmbientSource m hm c b q)).comp
      (fderiv ℝ (portAmbientSource m hm c b) q)=ContinuousLinearMap.id ℝ (ℝ×ℝ) := by
    rw [←fderiv_comp q ((portAmbientInverse_smoothAt m hm c _ hp).differentiableAt (by simp))
      ((portAmbientSource_smooth m hm c b).differentiable (by simp) q),hEq.fderiv_eq,fderiv_id]
  intro a d he
  have hh := congrArg (fderiv ℝ (portAmbientInverse m hm c) (portAmbientSource m hm c b q)) he
  change ((fderiv ℝ (portAmbientInverse m hm c) (portAmbientSource m hm c b q)).comp
    (fderiv ℝ (portAmbientSource m hm c b) q)) a =
    ((fderiv ℝ (portAmbientInverse m hm c) (portAmbientSource m hm c b q)).comp
    (fderiv ℝ (portAmbientSource m hm c b) q)) d at hh
  simpa only [hcomp,ContinuousLinearMap.id_apply] using hh

/-- A whole closed cap admits one actual open y extension and two-sided v tube
with the same full-footprint cosine gap. Negative v is included literally. -/
theorem exists_port_safe_rectangle (m : ℕ) (hm : 0<m) (c : LensIndex m) (b : Fin 2) :
    ∃ δ ε : ℝ, 0<δ ∧ δ≤portExtension m hm c b ∧ 0<ε ∧ ε≤1/8 ∧
      ∀ y∈Ioo (-portHalfWidth m hm c b-δ) (portHalfWidth m hm c b+δ),
      ∀ v : ℝ, |v|<ε → footprintGap m hm/2<portCosine m hm c b (y,v) := by
  let A := portHalfWidth m hm c b
  let W : Set (ℝ×ℝ) := {q | footprintGap m hm/2<portCosine m hm c b q}
  have hW : IsOpen W := isOpen_lt continuous_const (portCosine_continuous m hm c b)
  have hsub : Icc (-A) A ×ˢ ({0}:Set ℝ) ⊆ W := by
    rintro ⟨y,v⟩ ⟨hy,hv⟩
    have hv0 : v=0 := mem_singleton_iff.mp hv
    subst v
    have hg := portCosine_boundary_gap m hm c b y (abs_le.mpr hy)
    dsimp [W]; linarith [footprintGap_pos m hm]
  obtain ⟨U,V,hU,hV,hKU,h0V,hUV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hW hsub
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  have ha : 0<A := portHalfWidth_pos m hm c b
  obtain ⟨dl,hdl,hL⟩ := Metric.isOpen_iff.mp hU (-A) (hKU ⟨le_rfl,by linarith⟩)
  obtain ⟨dr,hdr,hR⟩ := Metric.isOpen_iff.mp hU A (hKU ⟨by linarith,le_rfl⟩)
  let δ := min (portExtension m hm c b) (min dl dr)
  have hd : 0<δ := lt_min (portExtension_pos m hm c b) (lt_min hdl hdr)
  have hδL : δ≤dl := (min_le_right _ _).trans (min_le_left _ _)
  have hδR : δ≤dr := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,min (1/8) r,hd,min_le_left _ _,lt_min (by norm_num) hr,min_le_left _ _,?_⟩
  intro y hy v hv
  have hyU : y∈U := by
    by_cases hl : y< -A
    · apply hL
      rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (by linarith)]
      dsimp [A] at *; linarith [hy.1]
    · by_cases hh : A<y
      · apply hR
        rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith)]
        dsimp [A] at *; linarith [hy.2]
      · exact hKU ⟨le_of_not_gt hl,le_of_not_gt hh⟩
  apply hUV ⟨hyU,hB ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact hv.trans_le (min_le_right _ _)

end KnotHolonomy.Family.DoubleTwistSeifertLensPortCharts


