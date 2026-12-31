import KnotHolonomy.Family.DoubleTwistSeifertLensPortCharts
import KnotHolonomy.Geometry.SplitTwistRibbon
import KnotHolonomy.Family.DoubleTwistCrossingSigns

/-! Actual split coefficients and whole little-cap ribbon coordinates.
This module constructs its scalar cutoff from the actual full closed-disk
footprint gap. Local overlap does not assert a compact banded surface,
global ramp routing, source quotient, genus or Seifert pairing. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace KnotHolonomy.Family.DoubleTwistSeifertBandLocalGeometry
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistDiagram DoubleTwistCrossingSigns
open DoubleTwistSeifertCircles DoubleTwistSeifertLensRadialCoordinates
open DoubleTwistSeifertLensFilling DoubleTwistSeifertLensPortCharts TwistCrossings
open KnotHolonomy.Geometry OrientedCrossingSmoothing
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- A literal positive threshold chosen from the actual entire-disk gap. -/
def splitThreshold (m : ℕ) (hm : 0<m) : ℝ := min (1/4) (footprintGap m hm/8)

theorem splitThreshold_pos (m : ℕ) (hm : 0<m) : 0<splitThreshold m hm :=
  lt_min (by norm_num) (div_pos (footprintGap_pos m hm) (by norm_num))
theorem splitThreshold_le_quarter (m : ℕ) (hm : 0<m) : splitThreshold m hm≤1/4 := min_le_left _ _
theorem splitThreshold_le_gap (m : ℕ) (hm : 0<m) : splitThreshold m hm≤footprintGap m hm/8 := min_le_right _ _

/-- Actual global smooth split: one at every literal cosine root, zero outside its strict core. -/
def splitBeta (m : ℕ) (hm : 0<m) (s : ℝ) : ℝ :=
  1-Real.smoothTransition ((Real.cos (fullPhase m s)/splitThreshold m hm)^2)

theorem actualPhase_smooth (m : ℕ) : ContDiff ℝ ∞ (fullPhase m) := pairPhase_smooth m (-1) (-1)

theorem splitBeta_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (splitBeta m hm) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((actualPhase_smooth m).cos.div_const _).pow 2))

theorem splitBeta_mem_Icc (m : ℕ) (hm : 0<m) (s : ℝ) : splitBeta m hm s∈Icc (0:ℝ) 1 := by
  have hn := Real.smoothTransition.nonneg ((Real.cos (fullPhase m s)/splitThreshold m hm)^2)
  have hl := Real.smoothTransition.le_one ((Real.cos (fullPhase m s)/splitThreshold m hm)^2)
  unfold splitBeta
  constructor <;> linarith

theorem splitBeta_eq_one_of_cos_zero (m : ℕ) (hm : 0<m) (s : ℝ) (hs : Real.cos (fullPhase m s)=0) :
    splitBeta m hm s=1 := by simp [splitBeta,hs]

theorem splitBeta_eq_zero (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : splitThreshold m hm≤|Real.cos (fullPhase m s)|) : splitBeta m hm s=0 := by
  have hδ:=splitThreshold_pos m hm
  have hq : 1≤(Real.cos (fullPhase m s)/splitThreshold m hm)^2 := by
    have hAbs := (div_le_div_iff_of_pos_right hδ).mpr hs
    rw [div_self hδ.ne'] at hAbs
    have hAbs' : 1≤|Real.cos (fullPhase m s)/splitThreshold m hm| := by
      simpa only [abs_div,abs_of_pos hδ] using hAbs
    have hsq := sq_nonneg (|Real.cos (fullPhase m s)/splitThreshold m hm|-1)
    nlinarith [sq_abs (Real.cos (fullPhase m s)/splitThreshold m hm)]
  rw [splitBeta,Real.smoothTransition.one_of_one_le hq]
  ring

theorem splitBeta_support (m : ℕ) (hm : 0<m) :
    support (splitBeta m hm) ⊆ {s | |Real.cos (fullPhase m s)|<splitThreshold m hm} := by
  intro s hs
  by_contra hn
  exact hs (splitBeta_eq_zero m hm s (le_of_not_gt hn))

/-- The topological support uses a weak inequality; the nonzero support above is strict. -/
theorem splitBeta_tsupport (m : ℕ) (hm : 0<m) :
    tsupport (splitBeta m hm) ⊆ {s | |Real.cos (fullPhase m s)|≤splitThreshold m hm} := by
  apply closure_minimal
  · intro s hs
    change |Real.cos (fullPhase m s)|≤splitThreshold m hm
    have hh : |Real.cos (fullPhase m s)|<splitThreshold m hm := splitBeta_support m hm hs
    exact hh.le
  · exact isClosed_le ((actualPhase_smooth m).cos.continuous.abs) continuous_const

theorem splitBeta_root (m : ℕ) (hm : 0<m) (k : Fin (2*m)) :
    splitBeta m hm (rootParameter m k)=1 :=
  splitBeta_eq_one_of_cos_zero m hm _ (rootParameter_cos m k)

/-- The genuine ribbon denominator is positive from the constructed actual beta. -/
theorem splitDenominator_pos (m : ℕ) (hm : 0<m) (s : ℝ) :
    0<SplitTwistRibbon.denominator (fullPhase m) (splitBeta m hm) s := by
  by_cases hz : Real.cos (fullPhase m s)=0
  · rw [SplitTwistRibbon.denominator,hz,splitBeta_eq_one_of_cos_zero m hm s hz]
    have hh := Real.sin_sq_add_cos_sq (fullPhase m s)
    nlinarith
  · unfold SplitTwistRibbon.denominator
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem splitBeta_zero_on_lens (m : ℕ) (hm : 0<m) (c : LensIndex m) (u : StandardDiskManifold.Disk) :
    splitBeta m hm (lensPlanarDisk m hm c u 0-physicalTranslation m c.1 0)=0 := by
  apply splitBeta_eq_zero
  have hg := footprintGap_le m hm c u
  have hd := splitThreshold_le_gap m hm
  change footprintGap m hm≤|Real.cos (fullPhase m (lensPlanarDisk m hm c u 0-physicalTranslation m c.1 0))| at hg
  linarith [footprintGap_pos m hm]

/-- Actual target translation, with both genuine native smooth inverse laws. -/
def boxTranslationDiffeomorph (m : ℕ) (p : Fin 2) : Space≃ₘ[ℝ]Space where
  toFun x := physicalTranslation m p+x
  invFun x := x-physicalTranslation m p
  left_inv x := by ext k; change (physicalTranslation m p k+x k)-physicalTranslation m p k=x k; ring
  right_inv x := by ext k; change physicalTranslation m p k+(x k-physicalTranslation m p k)=x k; ring
  contMDiff_toFun := contMDiff_const.add contMDiff_id
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

/-- Literal physically translated ribbon. K/L use the SAME original decreasing phase and z convention. -/
def familyRibbon (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ) (x : E2) : Space :=
  physicalTranslation m p+SplitTwistRibbon.ribbonMap (fullPhase m) b (splitBeta m hm) x

theorem familyRibbon_smooth (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (familyRibbon m hm p b) :=
  contDiff_const.add (SplitTwistRibbon.ribbonMap_smooth _ _ _ (actualPhase_smooth m) hb (splitBeta_smooth m hm))

theorem familyRibbon_isImmersionOfComplement (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ)
    (hb : ContDiff ℝ ∞ b) :
    IsImmersionOfComplement ℝ 𝓘(ℝ,E2) 𝓘(ℝ,Space) ∞ (familyRibbon m hm p b) :=
  (SplitTwistRibbon.ribbonMap_isImmersionOfComplement _ _ _ (actualPhase_smooth m) hb
    (splitBeta_smooth m hm) (splitDenominator_pos m hm)).comp_diffeomorph (boxTranslationDiffeomorph m p)

theorem familyRibbon_isSmoothEmbedding (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ)
    (hb : ContDiff ℝ ∞ b) : IsSmoothEmbedding 𝓘(ℝ,E2) 𝓘(ℝ,Space) ∞ (familyRibbon m hm p b) :=
  ⟨(familyRibbon_isImmersionOfComplement m hm p b hb).isImmersion,
    (boxTranslationDiffeomorph m p).toHomeomorph.isEmbedding.comp
      (SplitTwistRibbon.ribbonMap_isEmbedding _ _ _ (actualPhase_smooth m) hb
        (splitBeta_smooth m hm) (splitDenominator_pos m hm))⟩

theorem familyRibbon_fderiv (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ)
    (hb : ContDiff ℝ ∞ b) (x : E2) :
    fderiv ℝ (familyRibbon m hm p b) x=fderiv ℝ (SplitTwistRibbon.ribbonMap (fullPhase m) b (splitBeta m hm)) x :=
  (((SplitTwistRibbon.ribbonMap_smooth _ _ _ (actualPhase_smooth m) hb (splitBeta_smooth m hm)).differentiable
    (by simp) x).hasFDerivAt.const_add _).fderiv

theorem familyRibbon_fderiv_injective (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ)
    (hb : ContDiff ℝ ∞ b) (x : E2) : Injective (fderiv ℝ (familyRibbon m hm p b) x) := by
  rw [familyRibbon_fderiv m hm p b hb]
  exact SplitTwistRibbon.ribbonMap_fderiv_injective _ _ _ (actualPhase_smooth m) hb
    (splitBeta_smooth m hm) (splitDenominator_pos m hm) x

theorem familyRibbon_rank_two (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ)
    (hb : ContDiff ℝ ∞ b) (x : E2) : Module.finrank ℝ (fderiv ℝ (familyRibbon m hm p b) x).range=2 := by
  rw [LinearMap.finrank_range_of_inj (familyRibbon_fderiv_injective m hm p b hb x)]
  simp [E2]

/-- A literal actual height plateau is constructed, rather than supplied as a future ramp. -/
def constantRibbon (m : ℕ) (hm : 0<m) (p : Fin 2) (H : ℝ) : E2→Space := familyRibbon m hm p (fun _=>H)

theorem constantRibbon_isSmoothEmbedding (m : ℕ) (hm : 0<m) (p : Fin 2) (H : ℝ) :
    IsSmoothEmbedding 𝓘(ℝ,E2) 𝓘(ℝ,Space) ∞ (constantRibbon m hm p H) :=
  familyRibbon_isSmoothEmbedding m hm p _ contDiff_const

/-- The actual two physical edge sources. -/
def ribbonEdge (i : Fin 2) (s : ℝ) : E2 := WithLp.toLp 2 ![s,strandSign i]

theorem familyRibbon_edge_projection (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ) (i : Fin 2) (s : ℝ) :
    PlanarLift.projection (familyRibbon m hm p b (ribbonEdge i s))=
      PlanarLift.projection (physicalTranslation m p+strand (fullPhase m) i s) := by
  ext k
  fin_cases k <;> rfl

theorem physicalTranslation_height (m : ℕ) (p : Fin 2) : physicalTranslation m p 2=0 := by fin_cases p <;> rfl

theorem familyRibbon_root_height (m : ℕ) (hm : 0<m) (q : CrossingIndex m) (b : ℝ→ℝ) (i : Fin 2) :
    familyRibbon m hm q.1 b (ribbonEdge i (rootParameter m q.2)) 2=
      b (rootParameter m q.2)+actualHeight m (sourcePoint m q i) := by
  change physicalTranslation m q.1 2+
    (b (rootParameter m q.2)+strandSign i*(splitBeta m hm (rootParameter m q.2)*
      Real.sin (fullPhase m (rootParameter m q.2))))=_
  rw [physicalTranslation_height,splitBeta_root,rootParameter_sin,actualHeight_sourcePoint]
  ring

theorem familyRibbon_root_over_iff (m : ℕ) (hm : 0<m) (q : CrossingIndex m) (b : ℝ→ℝ) :
    (actualDiagram m).over (actualCrossingDouble m q)=true ↔
      familyRibbon m hm q.1 b (ribbonEdge 0 (rootParameter m q.2)) 2 >
      familyRibbon m hm q.1 b (ribbonEdge 1 (rootParameter m q.2)) 2 := by
  rw [actualDiagram_over_crossing,familyRibbon_root_height,familyRibbon_root_height]
  simp only [decide_eq_true_eq,gt_iff_lt,add_lt_add_iff_left,actualHeight_order_iff]

/-- The actual positive sizes of one whole-cap safe rectangle. -/
def safePortYWidth (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : ℝ :=
  (exists_port_safe_rectangle m hm c i).choose
def safePortVWidth (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : ℝ :=
  (exists_port_safe_rectangle m hm c i).choose_spec.choose

theorem safePortYWidth_pos (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : 0<safePortYWidth m hm c i :=
  (exists_port_safe_rectangle m hm c i).choose_spec.choose_spec.1
theorem safePortYWidth_le (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    safePortYWidth m hm c i≤portExtension m hm c i := (exists_port_safe_rectangle m hm c i).choose_spec.choose_spec.2.1
theorem safePortVWidth_pos (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : 0<safePortVWidth m hm c i :=
  (exists_port_safe_rectangle m hm c i).choose_spec.choose_spec.2.2.1
theorem safePortVWidth_le (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    safePortVWidth m hm c i≤1/8 := (exists_port_safe_rectangle m hm c i).choose_spec.choose_spec.2.2.2.1

def safePortYInterval (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : Set ℝ :=
  Ioo (-portHalfWidth m hm c i-safePortYWidth m hm c i)
    (portHalfWidth m hm c i+safePortYWidth m hm c i)
def safePortRectangle (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : Set (ℝ×ℝ) :=
  safePortYInterval m hm c i ×ˢ Ioo (-safePortVWidth m hm c i) (safePortVWidth m hm c i)

theorem safePortRectangle_isOpen (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    IsOpen (safePortRectangle m hm c i) := isOpen_Ioo.prod isOpen_Ioo

theorem safePortRectangle_subset (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    safePortRectangle m hm c i⊆portRectangle m hm c i := by
  intro q hq
  constructor
  · constructor <;> linarith [hq.1.1,hq.1.2,safePortYWidth_le m hm c i]
  · constructor <;> linarith [hq.2.1,hq.2.2,safePortVWidth_le m hm c i]

theorem safePortRectangle_cosine_gap (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) : footprintGap m hm/2<portCosine m hm c i q :=
  (exists_port_safe_rectangle m hm c i).choose_spec.choose_spec.2.2.2.2 q.1 hq.1 q.2 (abs_lt.mpr hq.2)

theorem splitBeta_zero_on_safePort (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    splitBeta m hm (portAmbientImage m hm c i q 0-physicalTranslation m c.1 0)=0 := by
  apply splitBeta_eq_zero
  have hg:=safePortRectangle_cosine_gap m hm c i q hq
  have hd:=splitThreshold_le_gap m hm
  unfold portCosine at hg
  linarith [footprintGap_pos m hm]

theorem safePort_cosine_ne_zero (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    Real.cos (fullPhase m (portAmbientImage m hm c i q 0-physicalTranslation m c.1 0))≠0 := by
  have hg:=safePortRectangle_cosine_gap m hm c i q hq
  unfold portCosine at hg
  intro hz
  rw [hz,abs_zero] at hg
  linarith [footprintGap_pos m hm]


open KnotHolonomy.Geometry.CollaredCrossingAttachment

theorem safePortY_subset (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    safePortYInterval m hm c i⊆portWindow m hm c i := by
  intro y hy
  constructor <;> linarith [hy.1,hy.2,safePortYWidth_le m hm c i]

def safePortDirections (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : Set Circle :=
  portDirection m hm c i '' safePortYInterval m hm c i

theorem safePortDirections_isOpen (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    IsOpen (safePortDirections m hm c i) := portDirection_isOpenMap m hm c i _ isOpen_Ioo

theorem safePortDirections_subset (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    safePortDirections m hm c i⊆portDirections m hm c i :=
  image_mono (safePortY_subset m hm c i)

/-- Literal open image annulus of the ENTIRE two-sided safe port rectangle. -/
def safePortAmbientRange (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : Set E2 :=
  {p | ‖p‖∈Ioo (1-safePortVWidth m hm c i) (1+safePortVWidth m hm c i) ∧
    polarCircle p∈safePortDirections m hm c i}

theorem safePortAmbientRange_ne_zero (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (p : E2)
    (hp : p∈safePortAmbientRange m hm c i) : p≠0 := by
  intro he
  have hh:=hp.1.1
  rw [he,norm_zero] at hh
  linarith [safePortVWidth_le m hm c i]

theorem safePortAmbientRange_isOpen (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    IsOpen (safePortAmbientRange m hm c i) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hn : {x:E2 | ‖x‖∈Ioo (1-safePortVWidth m hm c i) (1+safePortVWidth m hm c i)}∈𝓝 p :=
    (isOpen_Ioo.preimage continuous_norm).mem_nhds hp.1
  have hd : {x:E2 | polarCircle x∈safePortDirections m hm c i}∈𝓝 p :=
    (polarCircle_contMDiffAt (safePortAmbientRange_ne_zero m hm c i p hp)).continuousAt.preimage_mem_nhds
      ((safePortDirections_isOpen m hm c i).mem_nhds hp.2)
  exact inter_mem hn hd

theorem safePortAmbient_map_source (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) : portAmbientSource m hm c i q∈safePortAmbientRange m hm c i := by
  have hv := (safePortRectangle_subset m hm c i hq).2
  constructor
  · rw [portAmbientSource_norm m hm c i q.1 q.2 (by linarith [hv.2])]
    constructor <;> linarith [hq.2.1,hq.2.2]
  · rw [portAmbientSource,polarCircle_radial (show 0<1-q.2 by linarith [hv.2])]
    exact ⟨q.1,hq.1,rfl⟩

theorem safePortAmbient_map_target (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (p : E2)
    (hp : p∈safePortAmbientRange m hm c i) : portAmbientInverse m hm c p∈safePortRectangle m hm c i := by
  constructor
  · obtain ⟨y,hy,he⟩ := hp.2
    change portOrdinate m hm c (polarCircle p)∈_
    rw [←he,portOrdinate_direction m hm c i y (safePortY_subset m hm c i hy)]
    exact hy
  · change 1-‖p‖∈Ioo (-safePortVWidth m hm c i) (safePortVWidth m hm c i)
    constructor <;> linarith [hp.1.1,hp.1.2]

theorem safePortAmbient_right_inv (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (p : E2)
    (hp : p∈safePortAmbientRange m hm c i) :
    portAmbientSource m hm c i (portAmbientInverse m hm c p)=p := by
  rw [portAmbientSource,portAmbientInverse]
  simp only [sub_sub_cancel]
  rw [portDirection_ordinate m hm c i _ (safePortDirections_subset m hm c i hp.2)]
  exact norm_smul_circlePoint_polarCircle (safePortAmbientRange_ne_zero m hm c i p hp)

/-- Constructed two-sided ordinary port chart, with the literal smooth polar inverse. -/
def safePortAmbientChart (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (ℝ×ℝ) E2 ∞ where
  toFun := portAmbientSource m hm c i
  invFun := portAmbientInverse m hm c
  source := safePortRectangle m hm c i
  target := safePortAmbientRange m hm c i
  map_source' := safePortAmbient_map_source m hm c i
  map_target' := safePortAmbient_map_target m hm c i
  left_inv' q hq := portAmbientInverse_source m hm c i q (safePortRectangle_subset m hm c i hq)
  right_inv' := safePortAmbient_right_inv m hm c i
  open_source := safePortRectangle_isOpen m hm c i
  open_target := safePortAmbientRange_isOpen m hm c i
  contMDiffOn_toFun := (portAmbientSource_smooth m hm c i).contMDiff.contMDiffOn
  contMDiffOn_invFun p hp :=
    (portAmbientInverse_smoothAt m hm c p (safePortAmbientRange_ne_zero m hm c i p hp)).contMDiffAt.contMDiffWithinAt

/-- The literal affine physical-plane coordinate shift, with genuine smooth inverse. -/
def planeTranslationDiffeomorph (C : Plane) : Plane≃ₘ[ℝ]Plane where
  toFun x := C+x
  invFun x := x-C
  left_inv x := by ext k; change (C k+x k)-C k=x k; ring
  right_inv x := by ext k; change C k+(x k-C k)=x k; ring
  contMDiff_toFun := contMDiff_const.add contMDiff_id
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

def lensPhysicalDiffeomorph (m : ℕ) (hm : 0<m) (c : LensIndex m) : E2≃ₘ⟮𝓘(ℝ,E2),𝓘(ℝ,Plane)⟯Plane :=
  ((lensRadialDiffeomorph m hm c).trans planeCoordinatesDiffeomorph).trans
    (planeTranslationDiffeomorph (lensCenter m c.1 c.2))

def physicalPortChart (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,Plane) (ℝ×ℝ) Plane ∞ :=
  (safePortAmbientChart m hm c i).trans (lensPhysicalDiffeomorph m hm c).toPartialDiffeomorph

theorem physicalPortChart_source (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    (physicalPortChart m hm c i).source=safePortRectangle m hm c i := by
  ext q
  change (q∈safePortRectangle m hm c i ∧ True) ↔ q∈safePortRectangle m hm c i
  simp

theorem physicalPortChart_apply (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    physicalPortChart m hm c i q=portAmbientImage m hm c i q := by
  change lensCenter m c.1 c.2+planeCoordinateMap
    (lensRadialDiffeomorph m hm c (portAmbientSource m hm c i q))=_
  exact portAmbientImage_eq m hm c i q.1 q.2 (safePortRectangle_subset m hm c i hq).1
    (safePortRectangle_subset m hm c i hq).2

/-- Actual projected box coordinates on its cosine-nonzero source. -/
def boxPlanarForward (m : ℕ) (p : Fin 2) (x : E2) : Plane :=
  ![physicalTranslation m p 0+x 0,physicalTranslation m p 1+x 1*Real.cos (fullPhase m (x 0))]
def boxPlanarInverse (m : ℕ) (p : Fin 2) (z : Plane) : E2 :=
  WithLp.toLp 2 ![z 0-physicalTranslation m p 0,
    (z 1-physicalTranslation m p 1)/Real.cos (fullPhase m (z 0-physicalTranslation m p 0))]
def boxPlanarSource (m : ℕ) : Set E2 := {x | Real.cos (fullPhase m (x 0))≠0}
def boxPlanarTarget (m : ℕ) (p : Fin 2) : Set Plane :=
  {z | Real.cos (fullPhase m (z 0-physicalTranslation m p 0))≠0}

theorem boxPlanarForward_smooth (m : ℕ) (p : Fin 2) : ContDiff ℝ ∞ (boxPlanarForward m p) := by
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact contDiff_const.add ((eucCoordinate 0).contDiff)
  · exact contDiff_const.add ((eucCoordinate 1).contDiff.mul ((actualPhase_smooth m).cos.comp (eucCoordinate 0).contDiff))

theorem boxPlanarInverse_smoothAt (m : ℕ) (p : Fin 2) (z : Plane) (hz : z∈boxPlanarTarget m p) :
    ContDiffAt ℝ ∞ (boxPlanarInverse m p) z := by
  have hs : ContDiff ℝ ∞ (fun w:Plane => w 0-physicalTranslation m p 0) :=
    (contDiff_apply ℝ ℝ 0).sub contDiff_const
  have hnum : ContDiff ℝ ∞ (fun w:Plane => w 1-physicalTranslation m p 1) :=
    (contDiff_apply ℝ ℝ 1).sub contDiff_const
  have hu := hnum.contDiffAt.div
    ((actualPhase_smooth m).cos.comp hs).contDiffAt hz
  exact PuncturedTorusCharts.planeCoordinates.contDiff.contDiffAt.comp z (hs.contDiffAt.prodMk hu)

theorem boxPlanarSource_isOpen (m : ℕ) : IsOpen (boxPlanarSource m) :=
  isOpen_ne.preimage (((actualPhase_smooth m).cos.comp (eucCoordinate 0).contDiff).continuous)
theorem boxPlanarTarget_isOpen (m : ℕ) (p : Fin 2) : IsOpen (boxPlanarTarget m p) :=
  isOpen_ne.preimage ((actualPhase_smooth m).cos.continuous.comp ((continuous_apply 0).sub continuous_const))

def boxPlanarChart (m : ℕ) (p : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,Plane) E2 Plane ∞ where
  toFun := boxPlanarForward m p
  invFun := boxPlanarInverse m p
  source := boxPlanarSource m
  target := boxPlanarTarget m p
  map_source' x hx := by
    change Real.cos (fullPhase m ((physicalTranslation m p 0+x 0)-physicalTranslation m p 0))≠0
    simpa only [add_sub_cancel_left] using (show Real.cos (fullPhase m (x 0))≠0 from hx)
  map_target' z hz := hz
  left_inv' x hx := by
    apply (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 2)).injective
    ext k; fin_cases k
    · change physicalTranslation m p 0+x 0-physicalTranslation m p 0=x 0; ring
    · change ((physicalTranslation m p 1+x 1*Real.cos (fullPhase m (x 0)))-physicalTranslation m p 1)/
        Real.cos (fullPhase m (physicalTranslation m p 0+x 0-physicalTranslation m p 0))=x 1
      rw [add_sub_cancel_left,add_sub_cancel_left,mul_div_cancel_right₀ _ hx]
  right_inv' z hz := by
    ext k; fin_cases k
    · change physicalTranslation m p 0+(z 0-physicalTranslation m p 0)=z 0; ring
    · change physicalTranslation m p 1+(z 1-physicalTranslation m p 1)/
        Real.cos (fullPhase m (z 0-physicalTranslation m p 0))*Real.cos (fullPhase m (z 0-physicalTranslation m p 0))=z 1
      rw [div_mul_cancel₀ _ hz]; ring
  open_source := boxPlanarSource_isOpen m
  open_target := boxPlanarTarget_isOpen m p
  contMDiffOn_toFun := (boxPlanarForward_smooth m p).contMDiff.contMDiffOn
  contMDiffOn_invFun z hz := (boxPlanarInverse_smoothAt m p z hz).contMDiffAt.contMDiffWithinAt



/-- Actual two-dimensional source change through the true physical radial
chart and the actual cosine-nonzero box inverse. -/
def portCoordinateDiffeomorph (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (ℝ×ℝ) E2 ∞ :=
  (physicalPortChart m hm c i).trans (boxPlanarChart m c.1).symm

def portCoordinateChange (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    OpenPartialHomeomorph (ℝ×ℝ) E2 := (portCoordinateDiffeomorph m hm c i).toOpenPartialHomeomorph

theorem portCoordinateChange_source (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    (portCoordinateChange m hm c i).source=safePortRectangle m hm c i := by
  ext q
  change (q∈(physicalPortChart m hm c i).source ∧ physicalPortChart m hm c i q∈boxPlanarTarget m c.1) ↔
    q∈safePortRectangle m hm c i
  rw [physicalPortChart_source]
  constructor
  · exact And.left
  · intro hq
    refine ⟨hq,?_⟩
    change Real.cos (fullPhase m (physicalPortChart m hm c i q 0-physicalTranslation m c.1 0))≠0
    rw [physicalPortChart_apply m hm c i q hq]
    exact safePort_cosine_ne_zero m hm c i q hq

theorem portCoordinateChange_apply (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    portCoordinateChange m hm c i q=boxPlanarInverse m c.1 (portAmbientImage m hm c i q) := by
  change boxPlanarInverse m c.1 (physicalPortChart m hm c i q)=_
  rw [physicalPortChart_apply m hm c i q hq]

theorem portCoordinateChange_formula (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    portCoordinateChange m hm c i q=
      WithLp.toLp 2 ![portAmbientImage m hm c i q 0-physicalTranslation m c.1 0,
        (portAmbientImage m hm c i q 1-physicalTranslation m c.1 1)/
          Real.cos (fullPhase m (portAmbientImage m hm c i q 0-physicalTranslation m c.1 0))] :=
  portCoordinateChange_apply m hm c i q hq

/-- Actual target range, with no supplied open-overlap field. -/
theorem portCoordinateChange_target (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    (portCoordinateChange m hm c i).target=boxPlanarInverse m c.1 ''
      (portAmbientImage m hm c i '' safePortRectangle m hm c i) := by
  rw [←(portCoordinateChange m hm c i).toPartialEquiv.image_source_eq_target,portCoordinateChange_source]
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨portAmbientImage m hm c i q,⟨q,hq,rfl⟩,(portCoordinateChange_apply m hm c i q hq).symm⟩
  · rintro ⟨z,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,hq,portCoordinateChange_apply m hm c i q hq⟩

theorem portCoordinateChange_target_isOpen (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    IsOpen (boxPlanarInverse m c.1 '' (portAmbientImage m hm c i '' safePortRectangle m hm c i)) := by
  rw [←portCoordinateChange_target]
  exact (portCoordinateChange m hm c i).open_target

theorem portCoordinateChange_smooth_on (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    ContDiffOn ℝ ∞ (portCoordinateChange m hm c i) (safePortRectangle m hm c i) := by
  rw [←portCoordinateChange_source]
  exact (portCoordinateDiffeomorph m hm c i).contMDiffOn_toFun.contDiffOn

theorem portCoordinateChange_symm_smooth_on (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    ContDiffOn ℝ ∞ (portCoordinateChange m hm c i).symm (portCoordinateChange m hm c i).target :=
  (portCoordinateDiffeomorph m hm c i).contMDiffOn_invFun.contDiffOn

theorem portCoordinateChange_symm_formula (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (x : E2) :
    (portCoordinateChange m hm c i).symm x=
      portAmbientInverse m hm c ((lensRadialDiffeomorph m hm c).symm
        (planeCoordinatesDiffeomorph.symm (boxPlanarForward m c.1 x-lensCenter m c.1 c.2))) := rfl

theorem portCoordinateChange_left_inv (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    (portCoordinateChange m hm c i).symm (portCoordinateChange m hm c i q)=q :=
  (portCoordinateChange m hm c i).left_inv (by rwa [portCoordinateChange_source])

theorem portCoordinateChange_forward (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    boxPlanarForward m c.1 (portCoordinateChange m hm c i q)=portAmbientImage m hm c i q := by
  rw [portCoordinateChange_apply m hm c i q hq]
  exact (boxPlanarChart m c.1).right_inv (safePort_cosine_ne_zero m hm c i q hq)

theorem familyRibbon_projection (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ) (x : E2) :
    PlanarLift.projection (familyRibbon m hm p b x)=boxPlanarForward m p x := by
  ext k; fin_cases k <;> rfl

/-- Conditional intermediate: an actual plateau equality is stated explicitly.
It does not claim that a global safe ramp has been constructed. -/
theorem portCoordinateChange_filling_of_plateau (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (b : ℝ→ℝ) (H : ℝ)
    (hB : ∀ q∈safePortRectangle m hm c i, b (portAmbientImage m hm c i q 0-physicalTranslation m c.1 0)=H)
    (q : ℝ×ℝ) (hq : q∈safePortRectangle m hm c i) :
    familyRibbon m hm c.1 b (portCoordinateChange m hm c i q)=
      ![portAmbientImage m hm c i q 0,portAmbientImage m hm c i q 1,H] := by
  have hplane := portCoordinateChange_forward m hm c i q hq
  have hs : (portCoordinateChange m hm c i q) 0=portAmbientImage m hm c i q 0-physicalTranslation m c.1 0 := by
    rw [portCoordinateChange_formula m hm c i q hq]; rfl
  have hβ := splitBeta_zero_on_safePort m hm c i q hq
  ext k
  fin_cases k
  · simpa only [familyRibbon,SplitTwistRibbon.ribbonMap,Pi.add_apply,Matrix.cons_val_zero,boxPlanarForward]
      using! congrArg (fun z:Plane=>z 0) hplane
  · simpa only [familyRibbon,SplitTwistRibbon.ribbonMap,SplitTwistRibbon.cosCoefficient,Pi.add_apply,
      Matrix.cons_val_one,Matrix.cons_val_zero,boxPlanarForward] using! congrArg (fun z:Plane=>z 1) hplane
  · change physicalTranslation m c.1 2+
      (b ((portCoordinateChange m hm c i q) 0)+(portCoordinateChange m hm c i q) 1*
        (splitBeta m hm ((portCoordinateChange m hm c i q) 0)*
          Real.sin (fullPhase m ((portCoordinateChange m hm c i q) 0))))=H
    rw [physicalTranslation_height,hs,hβ,hB q hq]
    ring

/-- Actual constant-height construction specializes the full two-sided overlap. -/
theorem portCoordinateChange_filling (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (H : ℝ)
    (q : ℝ×ℝ) (hq : q∈safePortRectangle m hm c i) :
    constantRibbon m hm c.1 H (portCoordinateChange m hm c i q)=
      ![portAmbientImage m hm c i q 0,portAmbientImage m hm c i q 1,H] :=
  portCoordinateChange_filling_of_plateau m hm c i (fun _=>H) H (fun _ _=>rfl) q hq

/-- Every negative inward point avoids the ENTIRE closed actual planar lens disk,
by the true global radial inverse and norm(chi)>1. -/
theorem negative_port_image_avoids_lens (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) (hv : q.2<0) :
    portAmbientImage m hm c i q∉range (lensPlanarDisk m hm c) := by
  rintro ⟨u,hu⟩
  have hf := portAmbientImage_eq m hm c i q.1 q.2 (safePortRectangle_subset m hm c i hq).1
    (safePortRectangle_subset m hm c i hq).2
  have he : (u:E2)=portAmbientSource m hm c i q := by
    apply (lensRadialDiffeomorph m hm c).injective
    apply (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 2)).injective
    exact add_left_cancel (hu.trans hf.symm)
  have hn := StandardDiskManifold.disk_norm_le_one u
  rw [he,portAmbientSource_norm m hm c i q.1 q.2 (by linarith [hv])] at hn
  linarith

theorem portCoordinateChange_exterior_avoids_disk (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (H : ℝ) (q : ℝ×ℝ) (hq : q∈safePortRectangle m hm c i) (hv : q.2<0) :
    constantRibbon m hm c.1 H (portCoordinateChange m hm c i q)∉range (lensSpaceDisk m hm c H) := by
  rintro ⟨u,hu⟩
  rw [portCoordinateChange_filling m hm c i H q hq,lensSpaceDisk_formula] at hu
  apply negative_port_image_avoids_lens m hm c i q hq hv
  refine ⟨u,?_⟩
  ext k; fin_cases k
  · exact congrArg (fun z:Space=>z 0) hu
  · exact congrArg (fun z:Space=>z 1) hu


/-- True box-projection derivative in the actual Euclidean source coordinates. -/
def boxPlanarDerivative (m : ℕ) (x : E2) : E2→L[ℝ]Plane :=
  ContinuousLinearMap.pi (fun k => ![eucCoordinate 0,
    (x 1*deriv (cosineCoordinate m) (x 0)) • eucCoordinate 0+
      cosineCoordinate m (x 0) • eucCoordinate 1] k)

theorem boxPlanarForward_hasFDerivAt (m : ℕ) (p : Fin 2) (x : E2) :
    HasFDerivAt (boxPlanarForward m p) (boxPlanarDerivative m x) x := by
  have hC := ((cosineCoordinate_smooth m).differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt.comp x
    (eucCoordinate 0).hasFDerivAt
  apply hasFDerivAt_pi''
  intro k
  fin_cases k
  · convert! (eucCoordinate 0).hasFDerivAt.const_add (physicalTranslation m p 0) using 1
  · convert! ((eucCoordinate 1).hasFDerivAt.mul hC).const_add (physicalTranslation m p 1) using 1
    ext w
    simp [boxPlanarDerivative,ContinuousLinearMap.toSpanSingleton_apply]
    ring

theorem boxPlanarDerivative_apply (m : ℕ) (x w : E2) :
    boxPlanarDerivative m x w=
      ![w 0,(x 1*deriv (cosineCoordinate m) (x 0))*w 0+cosineCoordinate m (x 0)*w 1] := by
  ext k; fin_cases k <;> simp [boxPlanarDerivative]

theorem portCoordinateChange_hasFDerivAt (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    HasFDerivAt (portCoordinateChange m hm c i) (fderiv ℝ (portCoordinateChange m hm c i) q) q :=
  ((portCoordinateChange_smooth_on m hm c i q hq).contDiffAt
    ((safePortRectangle_isOpen m hm c i).mem_nhds hq)).differentiableAt (by simp) |>.hasFDerivAt

/-- Actual derivative columns for the WHOLE two-dimensional port change. -/
theorem portCoordinateChange_y_derivative (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    deriv (fun t=>portAmbientImage m hm c i (t,q.2)) q.1=
      boxPlanarDerivative m (portCoordinateChange m hm c i q)
        (fderiv ℝ (portCoordinateChange m hm c i) q (1,0)) := by
  have hs : HasDerivAt (fun t:ℝ => (t,q.2)) (1,0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hθ := (portCoordinateChange_hasFDerivAt m hm c i q hq).comp_hasDerivAt q.1 hs
  have hΦ := (boxPlanarForward_hasFDerivAt m c.1 (portCoordinateChange m hm c i q)).comp_hasDerivAt q.1 hθ
  have hEq : (fun t=>portAmbientImage m hm c i (t,q.2)) =ᶠ[𝓝 q.1]
      (fun t=>boxPlanarForward m c.1 (portCoordinateChange m hm c i (t,q.2))) := by
    have hn : Tendsto (fun t:ℝ => (t,q.2)) (𝓝 q.1) (𝓝 q) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    filter_upwards [hn.eventually ((safePortRectangle_isOpen m hm c i).mem_nhds hq)] with t ht
    exact (portCoordinateChange_forward m hm c i (t,q.2) ht).symm
  exact (hΦ.congr_of_eventuallyEq hEq).deriv

theorem portCoordinateChange_v_derivative (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    deriv (fun t=>portAmbientImage m hm c i (q.1,t)) q.2=
      boxPlanarDerivative m (portCoordinateChange m hm c i q)
        (fderiv ℝ (portCoordinateChange m hm c i) q (0,1)) := by
  have hs : HasDerivAt (fun t:ℝ => (q.1,t)) (0,1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hθ := (portCoordinateChange_hasFDerivAt m hm c i q hq).comp_hasDerivAt q.2 hs
  have hΦ := (boxPlanarForward_hasFDerivAt m c.1 (portCoordinateChange m hm c i q)).comp_hasDerivAt q.2 hθ
  have hEq : (fun t=>portAmbientImage m hm c i (q.1,t)) =ᶠ[𝓝 q.2]
      (fun t=>boxPlanarForward m c.1 (portCoordinateChange m hm c i (q.1,t))) := by
    have hn : Tendsto (fun t:ℝ => (q.1,t)) (𝓝 q.2) (𝓝 q) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    filter_upwards [hn.eventually ((safePortRectangle_isOpen m hm c i).mem_nhds hq)] with t ht
    exact (portCoordinateChange_forward m hm c i (q.1,t) ht).symm
  exact (hΦ.congr_of_eventuallyEq hEq).deriv

@[simp] theorem planeCoordinateMap_coeff (x : E2) (k : Fin 2) : planeCoordinateMap x k=x k := rfl

/-- Raw ordered(y,v) determinant in the genuine target band coordinates (s,u). -/
def coordinateJacobian (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ) : ℝ :=
  radialFrame (planeCoordinateMap (fderiv ℝ (portCoordinateChange m hm c i) q (1,0)))
    (planeCoordinateMap (fderiv ℝ (portCoordinateChange m hm c i) q (0,1)))

theorem portCoordinateChange_jacobian_product (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    portJacobian m hm c i q.1 q.2=
      Real.cos (fullPhase m ((portCoordinateChange m hm c i q) 0))*coordinateJacobian m hm c i q := by
  rw [portJacobian,portCoordinateChange_y_derivative m hm c i q hq,portCoordinateChange_v_derivative m hm c i q hq,
    boxPlanarDerivative_apply,boxPlanarDerivative_apply]
  simp only [coordinateJacobian,radialFrame,cosineCoordinate,Matrix.cons_val_zero,Matrix.cons_val_one,
    planeCoordinateMap_coeff]
  ring

theorem portCoordinateChange_cosine_ne_zero (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) : Real.cos (fullPhase m ((portCoordinateChange m hm c i q) 0))≠0 := by
  rw [portCoordinateChange_formula m hm c i q hq]
  exact safePort_cosine_ne_zero m hm c i q hq

/-- Exact physical-J/cos formula, using RAW(y,v), not native radial-first(v,y). -/
theorem portCoordinateChange_jacobian (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    coordinateJacobian m hm c i q=portJacobian m hm c i q.1 q.2/
      Real.cos (fullPhase m ((portCoordinateChange m hm c i q) 0)) := by
  rw [portCoordinateChange_jacobian_product m hm c i q hq,mul_div_cancel_left₀ _
    (portCoordinateChange_cosine_ne_zero m hm c i q hq)]

/-- True global inverse laws imply ordinary DF rank on every enlarged safe source point. -/
theorem portCoordinateChange_fderiv_injective (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) : Injective (fderiv ℝ (portCoordinateChange m hm c i) q) := by
  let e:=portCoordinateChange m hm c i
  have hs : q∈e.source := by rwa [portCoordinateChange_source]
  have ht : e q∈e.target := e.map_source hs
  have hF := ((portCoordinateChange_smooth_on m hm c i q hq).contDiffAt
    ((safePortRectangle_isOpen m hm c i).mem_nhds hq)).differentiableAt (by simp)
  have hG := ((portCoordinateChange_symm_smooth_on m hm c i (e q) ht).contDiffAt
    (e.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hEq : (e.symm ∘ e)=ᶠ[𝓝 q] id := by
    filter_upwards [e.open_source.mem_nhds hs] with r hr
    exact e.left_inv hr
  have hD : (fderiv ℝ e.symm (e q)).comp (fderiv ℝ e q)=ContinuousLinearMap.id ℝ (ℝ×ℝ) := by
    rw [←fderiv_comp q hG hF,hEq.fderiv_eq,fderiv_id]
  intro a b hab
  have hh:=congrArg (fderiv ℝ e.symm (e q)) hab
  change ((fderiv ℝ e.symm (e q)).comp (fderiv ℝ e q)) a=
    ((fderiv ℝ e.symm (e q)).comp (fderiv ℝ e q)) b at hh
  simpa only [hD,ContinuousLinearMap.id_apply] using hh

theorem safePortRectangle_full_closed_cap (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y v : ℝ)
    (hy : |y|≤portHalfWidth m hm c i) (hv : |v|<safePortVWidth m hm c i) :
    (y,v)∈safePortRectangle m hm c i := by
  refine ⟨?_,abs_lt.mp hv⟩
  have hh:=abs_le.mp hy
  constructor <;> linarith [hh.1,hh.2,safePortYWidth_pos m hm c i]

theorem coordinateJacobian_full_cap_ne_zero (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (y v : ℝ)
    (hy : |y|≤portHalfWidth m hm c i) (hv : |v|<safePortVWidth m hm c i) :
    coordinateJacobian m hm c i (y,v)≠0 := by
  have hq:=safePortRectangle_full_closed_cap m hm c i y v hy hv
  rw [portCoordinateChange_jacobian m hm c i (y,v) hq]
  exact div_ne_zero (portJacobian_ne_zero m hm c i y v hy (safePortRectangle_subset m hm c i hq).2)
    (portCoordinateChange_cosine_ne_zero m hm c i (y,v) hq)


/-- The actual positive side is an interior point of the SAME native closed lens disk. -/
theorem positive_port_is_actual_lens_interior (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (H : ℝ) (q : ℝ×ℝ) (hq : q∈safePortRectangle m hm c i) (hv : 0<q.2) :
    ∃ u : StandardDiskManifold.Disk, (u:E2)∈Metric.ball 0 1 ∧
      constantRibbon m hm c.1 H (portCoordinateChange m hm c i q)=lensSpaceDisk m hm c H u := by
  have hq' := safePortRectangle_subset m hm c i hq
  let u := portDiskSource m hm c i q.1 q.2 hv.le hq'.2.2
  refine ⟨u,?_,?_⟩
  · exact (portAmbientSource_mem_interior_iff m hm c i q.1 q.2 (by linarith [hq'.2.2])).mpr hv
  · rw [portCoordinateChange_filling m hm c i H q hq]
    exact (portDiskSource_space m hm c i H q.1 q.2 hq'.1 hv.le hq'.2.2).symm

/-- Literal full-cap boundary matching with the direction-corrected existing Disk source. -/
theorem full_cap_band_boundary (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (H y : ℝ)
    (hy : |y|≤portHalfWidth m hm c i) :
    constantRibbon m hm c.1 H (portCoordinateChange m hm c i (y,0))=
      lensSpaceDisk m hm c H (StandardDiskManifold.boundaryCircle (portDirection m hm c i y)) ∧
    constantRibbon m hm c.1 H (portCoordinateChange m hm c i (y,0))=
      ![portCap m hm c i y 0,portCap m hm c i y 1,H] := by
  have hq := safePortRectangle_full_closed_cap m hm c i y 0 hy (by
    rw [abs_zero]; exact safePortVWidth_pos m hm c i)
  have hBand := portCoordinateChange_filling m hm c i H (y,0) hq
  rw [portAmbientImage_boundary] at hBand
  refine ⟨?_,hBand⟩
  rw [hBand,←portDiskSource_boundary m hm c i y]
  exact (portDiskSource_space_boundary m hm c i H y hy).symm

/-- The exterior band source is a genuine open image, using the full two-dimensional chart. -/
def portExteriorCoordinates (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : Set E2 :=
  portCoordinateChange m hm c i '' (safePortRectangle m hm c i ∩ {q:ℝ×ℝ | q.2<0})
def portInteriorCoordinates (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) : Set E2 :=
  portCoordinateChange m hm c i '' (safePortRectangle m hm c i ∩ {q:ℝ×ℝ | 0<q.2})

theorem portExteriorCoordinates_isOpen (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    IsOpen (portExteriorCoordinates m hm c i) := by
  apply (portCoordinateChange m hm c i).isOpen_image_of_subset_source
  · exact (safePortRectangle_isOpen m hm c i).inter (isOpen_lt continuous_snd continuous_const)
  · rw [portCoordinateChange_source]
    exact inter_subset_left

theorem portInteriorCoordinates_isOpen (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    IsOpen (portInteriorCoordinates m hm c i) := by
  apply (portCoordinateChange m hm c i).isOpen_image_of_subset_source
  · exact (safePortRectangle_isOpen m hm c i).inter (isOpen_lt continuous_const continuous_snd)
  · rw [portCoordinateChange_source]
    exact inter_subset_left

theorem port_opposite_sides_disjoint (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) :
    Disjoint (portExteriorCoordinates m hm c i) (portInteriorCoordinates m hm c i) := by
  rw [Set.disjoint_left]
  rintro x ⟨q,⟨hq,hneg⟩,hqX⟩ ⟨r,⟨hr,hpos⟩,hrX⟩
  have he : q=r := (portCoordinateChange m hm c i).injOn
    (by rwa [portCoordinateChange_source]) (by rwa [portCoordinateChange_source]) (hqX.trans hrX.symm)
  subst r
  exact (not_lt_of_gt (show 0<q.2 from hpos)) (show q.2<0 from hneg)

theorem exterior_coordinates_avoid_closed_disk (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (H : ℝ) (x : E2) (hx : x∈portExteriorCoordinates m hm c i) :
    constantRibbon m hm c.1 H x∉range (lensSpaceDisk m hm c H) := by
  obtain ⟨q,⟨hq,hv⟩,rfl⟩ := hx
  exact portCoordinateChange_exterior_avoids_disk m hm c i H q hq hv

theorem interior_coordinates_actual_disk (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2)
    (H : ℝ) (x : E2) (hx : x∈portInteriorCoordinates m hm c i) :
    ∃ u : StandardDiskManifold.Disk, (u:E2)∈Metric.ball 0 1 ∧
      constantRibbon m hm c.1 H x=lensSpaceDisk m hm c H u := by
  obtain ⟨q,⟨hq,hv⟩,rfl⟩ := hx
  exact positive_port_is_actual_lens_interior m hm c i H q hq hv


theorem splitBeta_pos_of_core (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : |Real.cos (fullPhase m s)|<splitThreshold m hm) : 0<splitBeta m hm s := by
  have hd:=splitThreshold_pos m hm
  have hab : |Real.cos (fullPhase m s)/splitThreshold m hm|<1 := by
    rw [abs_div,abs_of_pos hd,div_lt_one hd]
    exact hs
  have ha := abs_nonneg (Real.cos (fullPhase m s)/splitThreshold m hm)
  have hsq : (Real.cos (fullPhase m s)/splitThreshold m hm)^2<1 := by
    nlinarith [sq_abs (Real.cos (fullPhase m s)/splitThreshold m hm)]
  have hS := Real.smoothTransition.lt_one_of_lt_one hsq
  unfold splitBeta
  linarith

/-- Exact strict NONZERO support; tsupport is only asserted inside the weak closed core. -/
theorem splitBeta_support_eq (m : ℕ) (hm : 0<m) :
    support (splitBeta m hm)={s | |Real.cos (fullPhase m s)|<splitThreshold m hm} := by
  ext s
  constructor
  · intro hs
    exact splitBeta_support m hm hs
  · intro hs
    exact (splitBeta_pos_of_core m hm s hs).ne'

theorem splitBeta_zero_left (m : ℕ) (hm : 0<m) (s : ℝ) (hs : s≤0) : splitBeta m hm s=0 := by
  apply splitBeta_eq_zero
  rw [fullPhase,pairPhase_left_collar m (-1) (-1) hs,Real.cos_zero,abs_one]
  linarith [splitThreshold_le_quarter m hm]

theorem splitBeta_zero_right (m : ℕ) (hm : 0<m) (s : ℝ) (hs : 2*(m:ℝ)≤s) : splitBeta m hm s=0 := by
  apply splitBeta_eq_zero
  have hcos : Real.cos (fullPhase m s)=1 := by
    have h := congrArg (fun v:Space=>v 1) (full_strand_right_collar m 0 hs)
    simpa only [strand,Matrix.cons_val_one,Matrix.cons_val_zero,strandSign_zero,one_mul] using h
  rw [hcos,abs_one]
  linarith [splitThreshold_le_quarter m hm]

theorem splitBeta_support_clock_bounds (m : ℕ) (hm : 0<m) :
    support (splitBeta m hm)⊆Ioo (0:ℝ) (2*(m:ℝ)) := by
  intro s hs
  constructor
  · by_contra hn
    exact hs (splitBeta_zero_left m hm s (le_of_not_gt hn))
  · by_contra hn
    exact hs (splitBeta_zero_right m hm s (le_of_not_gt hn))

theorem splitBeta_tsupport_clock_bounds (m : ℕ) (hm : 0<m) :
    tsupport (splitBeta m hm)⊆Icc (0:ℝ) (2*(m:ℝ)) := by
  apply closure_minimal
  · exact (splitBeta_support_clock_bounds m hm).trans Ioo_subset_Icc_self
  · exact isClosed_Icc

theorem splitBeta_hasCompactSupport (m : ℕ) (hm : 0<m) : HasCompactSupport (splitBeta m hm) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (splitBeta_tsupport_clock_bounds m hm)

theorem lens_outside_split_tsupport (m : ℕ) (hm : 0<m) (c : LensIndex m) (u : StandardDiskManifold.Disk) :
    lensPlanarDisk m hm c u 0-physicalTranslation m c.1 0∉tsupport (splitBeta m hm) := by
  intro hs
  have hweak : |Real.cos (fullPhase m (lensPlanarDisk m hm c u 0-physicalTranslation m c.1 0))|≤
      splitThreshold m hm := splitBeta_tsupport m hm hs
  have hg:=footprintGap_le m hm c u
  change footprintGap m hm≤|Real.cos (fullPhase m (lensPlanarDisk m hm c u 0-physicalTranslation m c.1 0))| at hg
  linarith [splitThreshold_le_gap m hm,footprintGap_pos m hm]

theorem safePort_outside_split_tsupport (m : ℕ) (hm : 0<m) (c : LensIndex m) (i : Fin 2) (q : ℝ×ℝ)
    (hq : q∈safePortRectangle m hm c i) :
    portAmbientImage m hm c i q 0-physicalTranslation m c.1 0∉tsupport (splitBeta m hm) := by
  intro hs
  have hweak : |Real.cos (fullPhase m (portAmbientImage m hm c i q 0-physicalTranslation m c.1 0))|≤
      splitThreshold m hm := splitBeta_tsupport m hm hs
  have hg:=safePortRectangle_cosine_gap m hm c i q hq
  unfold portCosine at hg
  linarith [splitThreshold_le_gap m hm,footprintGap_pos m hm]

/-- Projection of the actual family edge is the IDENTICAL closed curve on the
ENTIRE physical box clock, including its straight endpoint collars. -/
theorem familyRibbon_edge_actual_box_source (m : ℕ) (hm : 0<m) (p i : Fin 2) (b : ℝ→ℝ) (s : ℝ)
    (hs : s∈Icc (-1) (width m-1)) :
    PlanarLift.projection (familyRibbon m hm p b (ribbonEdge i s))=
      PlanarLift.projection (circleCurve m (Circle.exp (2*Real.pi/period m*
        traversalClock m (physicalBoxTraversal p i) s))) := by
  let a:=physicalBoxTraversal p i
  have ht:=traversalClock_mem_box m a s hs
  rw [circleCurve_scaled_exp m _ (box_source_mem_Ico m a _ ht),rawCurve_box_source m a _ ht]
  simp only [a,physicalBoxTraversal_translation,physicalBoxTraversal_label,traversalClock_parameter]
  exact familyRibbon_edge_projection m hm p b i s

end KnotHolonomy.Family.DoubleTwistSeifertBandLocalGeometry
