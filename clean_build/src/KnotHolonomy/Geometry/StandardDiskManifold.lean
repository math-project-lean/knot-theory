import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.Geometry.PuncturedTorusManifold

/-!
# Actual standard closed two-disk: intrinsic smooth boundary atlas groundwork

The carrier is literally SharedGeometry.closedD2. Atlas data is named,
without registering a global charted-space instance on the shared carrier.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Geometry.StandardDiskManifold
open KnotHolonomy.Dots.SharedGeometry

abbrev Disk := ↥closedD2
abbrev HalfSpace := EuclideanHalfSpace 2
abbrev productBoundaryH := PuncturedTorusSmoothCoordinates.productBoundaryH
abbrev productBoundaryModel := PuncturedTorusSmoothCoordinates.productBoundaryModel

/-- A fixed actual inward-collar width, below the disk radius. -/
def epsilon : ℝ := 1 / 2
@[simp] theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon]
@[simp] theorem epsilon_lt_one : epsilon < 1 := by norm_num [epsilon]
local instance epsilon_fact : Fact ((0 : ℝ) < epsilon) := ⟨epsilon_pos⟩
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

/-- The actual center of the literal shared closed disk. -/
def center : Disk := ⟨0, by simp [closedD2]⟩

theorem disk_norm_le_one (p : Disk) : ‖(p : E2)‖ ≤ 1 := by
  simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using p.property

theorem disk_isCompact : IsCompact closedD2 := isCompact_closedBall 0 1

theorem diskCompactSpace : CompactSpace Disk := isCompact_iff_compactSpace.mp disk_isCompact
attribute [local instance] diskCompactSpace

theorem disk_isPathConnected : IsPathConnected closedD2 :=
  (convex_closedBall (0 : E2) 1).isPathConnected (by exact ⟨0, by simp⟩)

theorem diskPathConnectedSpace : PathConnectedSpace Disk :=
  isPathConnected_iff_pathConnectedSpace.mp disk_isPathConnected

abbrev ClosedSource := Circle × Icc (0 : ℝ) epsilon

/-- The literal inward radial extension in the fixed real/imaginary Euclidean coordinates. -/
def closedCollarAmbient (q : ClosedSource) : E2 := (1 - (q.2 : ℝ)) • circlePoint q.1

theorem closedCollar_radius_pos (q : ClosedSource) : 0 < 1 - (q.2 : ℝ) := by
  have ht := q.2.property.2
  linarith [epsilon_lt_one]

@[simp] theorem closedCollarAmbient_norm (q : ClosedSource) :
    ‖closedCollarAmbient q‖ = 1 - (q.2 : ℝ) := by
  rw [closedCollarAmbient, norm_smul, circlePoint_norm, mul_one, Real.norm_eq_abs,
    abs_of_pos (closedCollar_radius_pos q)]

/-- Actual map into the unchanged shared closed-disk subtype. -/
def closedCollarMap (q : ClosedSource) : Disk := ⟨closedCollarAmbient q, by
  simp only [closedD2, Metric.mem_closedBall, dist_zero_right, closedCollarAmbient_norm]
  linarith [q.2.property.1]⟩

theorem closedCollarAmbient_contMDiff :
    ContMDiff productBoundaryModel 𝓘(ℝ, E2) ∞ closedCollarAmbient := by
  have hr : ContMDiff productBoundaryModel 𝓘(ℝ, ℝ) ∞ (fun q : ClosedSource => 1 - (q.2 : ℝ)) :=
    contMDiff_const.sub (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  exact hr.smul (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp contMDiff_fst)

theorem closedCollarMap_continuous : Continuous closedCollarMap :=
  closedCollarAmbient_contMDiff.continuous.subtype_mk _

theorem closedCollarMap_injective : Function.Injective closedCollarMap := by
  intro p q hpq
  have hn : 1 - (p.2 : ℝ) = 1 - (q.2 : ℝ) := by
    simpa only [closedCollarMap, closedCollarAmbient_norm] using
      congrArg (fun d : Disk => ‖(d : E2)‖) hpq
  have ht : (p.2 : ℝ) = (q.2 : ℝ) := by linarith
  have h₂ : p.2 = q.2 := Subtype.ext ht
  have he : closedCollarAmbient p = closedCollarAmbient q := congrArg Subtype.val hpq
  have hs : (1 - (p.2 : ℝ)) • circlePoint p.1 = (1 - (p.2 : ℝ)) • circlePoint q.1 := by
    simpa only [closedCollarAmbient, ← ht] using he
  have hc : circlePoint p.1 = circlePoint q.1 := by
    have h := congrArg (fun v : E2 => (1 - (p.2 : ℝ))⁻¹ • v) hs
    simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt (closedCollar_radius_pos p)), one_smul] using h
  exact Prod.ext (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective hc) h₂

theorem closedCollarMap_isEmbedding : IsEmbedding closedCollarMap :=
  (closedCollarMap_continuous.isClosedEmbedding closedCollarMap_injective).isEmbedding


/-- The actual open part of the compact collar, excluding its inner edge. -/
def collarDomainOpen : TopologicalSpace.Opens ClosedSource :=
  ⟨{q | (q.2 : ℝ) < epsilon}, isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)⟩
abbrev CollarDomain := collarDomainOpen

def collarDomainMap (q : CollarDomain) : Disk := closedCollarMap q

theorem collarDomainMap_isEmbedding : IsEmbedding collarDomainMap :=
  closedCollarMap_isEmbedding.comp IsEmbedding.subtypeVal

/-- The actual annulus image is open relative to the shared closed disk. -/
theorem collarDomainMap_range : range collarDomainMap = {p : Disk | 1 - epsilon < ‖(p : E2)‖} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change 1 - epsilon < ‖closedCollarAmbient q.1‖
    rw [closedCollarAmbient_norm]
    have hq : (q.1.2 : ℝ) < epsilon := q.property
    linarith
  · intro hp
    change 1 - epsilon < ‖(p : E2)‖ at hp
    have hs : 0 < ‖(p : E2)‖ := by linarith [epsilon_lt_one]
    have hu : ‖‖(p : E2)‖⁻¹ • (p : E2)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (ne_of_gt hs)]
    obtain ⟨z, hz⟩ := exists_circlePoint_of_norm_eq_one _ hu
    have ht0 : 0 ≤ 1 - ‖(p : E2)‖ := sub_nonneg.mpr (disk_norm_le_one p)
    have ht1 : 1 - ‖(p : E2)‖ < epsilon := by linarith
    let t : Icc (0 : ℝ) epsilon := ⟨1 - ‖(p : E2)‖, ht0, ht1.le⟩
    let q : CollarDomain := ⟨(z, t), ht1⟩
    refine ⟨q, ?_⟩
    apply Subtype.ext
    change (1 - (1 - ‖(p : E2)‖)) • circlePoint z = (p : E2)
    rw [sub_sub_cancel, hz, smul_smul, mul_inv_cancel₀ (ne_of_gt hs), one_smul]

theorem collarDomainMap_isOpenEmbedding : IsOpenEmbedding collarDomainMap := by
  refine ⟨collarDomainMap_isEmbedding, ?_⟩
  rw [collarDomainMap_range]
  exact isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)

def collarDomainAmbient (q : CollarDomain) : E2 := (collarDomainMap q : E2)

theorem collarDomainAmbient_contMDiff :
    ContMDiff productBoundaryModel 𝓘(ℝ, E2) ∞ collarDomainAmbient :=
  closedCollarAmbient_contMDiff.comp contMDiff_subtype_val

/-- Literal polar inverse, normalized only on the actual nonzero complex domain. -/
def ambientInverse (p : E2) : Circle × ℝ :=
  (PuncturedTorusSmoothCoordinates.totalDirection (Complex.orthonormalBasisOneI.repr.symm p), 1 - ‖p‖)

theorem ambientInverse_contMDiffAt (p : E2) (hp : p ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ ambientInverse p := by
  have hw : Complex.orthonormalBasisOneI.repr.symm p ≠ 0 := by
    intro h
    apply hp
    have h' := congrArg Complex.orthonormalBasisOneI.repr h
    simpa only [LinearIsometryEquiv.apply_symm_apply, map_zero] using h'
  have hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ Complex.orthonormalBasisOneI.repr.symm :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff
  exact ((PuncturedTorusSmoothCoordinates.totalDirection_contMDiffAt _ hw).comp p hc.contMDiffAt).prodMk
    (contMDiffAt_const.sub (contDiffAt_norm ℝ hp).contMDiffAt)

@[simp] theorem ambientInverse_closedCollarAmbient (q : ClosedSource) :
    ambientInverse (closedCollarAmbient q) = (q.1, (q.2 : ℝ)) := by
  apply Prod.ext
  · change PuncturedTorusSmoothCoordinates.totalDirection
      (Complex.orthonormalBasisOneI.repr.symm ((1 - (q.2 : ℝ)) • circlePoint q.1)) = q.1
    change PuncturedTorusSmoothCoordinates.totalDirection
      (Complex.orthonormalBasisOneI.repr.symm ((1 - (q.2 : ℝ)) •
        Complex.orthonormalBasisOneI.repr (q.1 : ℂ))) = q.1
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply,
      PuncturedTorusSmoothCoordinates.totalDirection_pos_smul _ (closedCollar_radius_pos q)]
  · change 1 - ‖closedCollarAmbient q‖ = (q.2 : ℝ)
    rw [closedCollarAmbient_norm]
    ring

/-- Actual collar subset in ambient Euclidean coordinates; no global clamping smoothness is claimed. -/
def ambientCollarSet : Set E2 := closedD2 ∩ {p | 1 - epsilon < ‖p‖}

theorem ambientCollarSet_ne_zero (p : E2) (hp : p ∈ ambientCollarSet) : p ≠ 0 := by
  intro h
  have hn : 1 - epsilon < ‖p‖ := hp.2
  rw [h, norm_zero] at hn
  linarith [epsilon_lt_one]

theorem ambientInverse_time_mem (p : E2) (hp : p ∈ ambientCollarSet) :
    (ambientInverse p).2 ∈ Ico (0 : ℝ) epsilon := by
  have hn : ‖p‖ ≤ 1 := by simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hp.1
  change 0 ≤ 1 - ‖p‖ ∧ 1 - ‖p‖ < epsilon
  have hl : 1 - epsilon < ‖p‖ := hp.2
  constructor <;> linarith

/-- A total formula into the native closed-source model, smooth only within the actual collar set. -/
def ambientClosedInverse (p : E2) : ClosedSource :=
  ((ambientInverse p).1, Set.projIcc 0 epsilon epsilon_pos.le (ambientInverse p).2)

theorem ambientClosedInverse_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, E2) productBoundaryModel ∞ ambientClosedInverse ambientCollarSet := by
  have hc : ContMDiffOn 𝓘(ℝ, E2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ ambientInverse ambientCollarSet :=
    fun p hp => (ambientInverse_contMDiffAt p (ambientCollarSet_ne_zero p hp)).contMDiffWithinAt
  have ht : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (Set.projIcc 0 epsilon epsilon_pos.le) (Icc 0 epsilon) :=
    contMDiffOn_projIcc
  have hf : ContMDiffOn 𝓘(ℝ, E2) (𝓡 1) ∞ (fun p => (ambientInverse p).1) ambientCollarSet :=
    fun p hp => (hc p hp).fst
  exact hf.prodMk
    (ht.comp (fun p hp => (hc p hp).snd) (fun p hp =>
      ⟨(ambientInverse_time_mem p hp).1, (ambientInverse_time_mem p hp).2.le⟩))

@[simp] theorem ambientClosedInverse_collarDomain (q : CollarDomain) :
    ambientClosedInverse (collarDomainAmbient q) = (q : ClosedSource) := by
  rw [ambientClosedInverse]
  change ((ambientInverse (closedCollarAmbient q.1)).1,
    Set.projIcc 0 epsilon epsilon_pos.le (ambientInverse (closedCollarAmbient q.1)).2) = q.1
  rw [ambientInverse_closedCollarAmbient, Set.projIcc_of_mem epsilon_pos.le q.1.2.property]


/-- Actual boundary collar chart in the same radial-first standard half-space model. -/
def boundaryChart (q : CollarDomain) : OpenPartialHomeomorph Disk HalfSpace :=
  ((chartAt productBoundaryH q).lift_openEmbedding collarDomainMap_isOpenEmbedding).transHomeomorph
    PuncturedTorusSmoothCoordinates.productHalfSpaceHomeomorph

@[simp] theorem boundaryChart_source (q : CollarDomain) :
    (boundaryChart q).source = collarDomainMap '' (chartAt productBoundaryH q).source := rfl

@[simp] theorem boundaryChart_apply (q v : CollarDomain) :
    boundaryChart q (collarDomainMap v) =
      PuncturedTorusSmoothCoordinates.productHalfSpaceHomeomorph (chartAt productBoundaryH q v) := by
  exact congrArg PuncturedTorusSmoothCoordinates.productHalfSpaceHomeomorph
    (OpenPartialHomeomorph.lift_openEmbedding_apply (chartAt productBoundaryH q)
      collarDomainMap_isOpenEmbedding (x := v))

theorem boundaryChart_mem_source (q : CollarDomain) :
    collarDomainMap q ∈ (boundaryChart q).source :=
  mem_image_of_mem _ (mem_chart_source productBoundaryH q)

theorem boundaryChart_symm_ambient_contMDiffOn (q : CollarDomain) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun x : HalfSpace => ((boundaryChart q).symm x : E2))
      (boundaryChart q).target := by
  have hc : ContMDiffOn productBoundaryModel 𝓘(ℝ, E2) ∞
      (collarDomainAmbient ∘ (chartAt productBoundaryH q).symm) (chartAt productBoundaryH q).target :=
    collarDomainAmbient_contMDiff.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := productBoundaryModel) (n := ∞))
  exact hc.comp PuncturedTorusSmoothCoordinates.productHalfSpaceDiffeomorph.symm.contMDiff.contMDiffOn
    (fun x hx => hx)

def boundaryChartAmbient (q : CollarDomain) : E2 → HalfSpace :=
  PuncturedTorusSmoothCoordinates.productHalfSpaceHomeomorph ∘
    (chartAt productBoundaryH (q : ClosedSource)) ∘ ambientClosedInverse

theorem boundaryChart_ambient_formula (q : CollarDomain) (p : Disk)
    (hp : p ∈ (boundaryChart q).source) : boundaryChart q p = boundaryChartAmbient q (p : E2) := by
  obtain ⟨v, hv, rfl⟩ := hp
  rw [boundaryChart_apply]
  change PuncturedTorusSmoothCoordinates.productHalfSpaceHomeomorph (chartAt productBoundaryH q v) =
    PuncturedTorusSmoothCoordinates.productHalfSpaceHomeomorph
      (chartAt productBoundaryH (q : ClosedSource) (ambientClosedInverse (collarDomainAmbient v)))
  rw [ambientClosedInverse_collarDomain]
  rfl

theorem boundaryChart_source_ambient (q : CollarDomain) (p : Disk)
    (hp : p ∈ (boundaryChart q).source) :
    (p : E2) ∈ ambientCollarSet ∩ ambientClosedInverse ⁻¹'
      (chartAt productBoundaryH (q : ClosedSource)).source := by
  obtain ⟨v, hv, rfl⟩ := hp
  refine ⟨⟨(collarDomainMap v).property, ?_⟩, ?_⟩
  · change 1 - epsilon < ‖closedCollarAmbient v.1‖
    rw [closedCollarAmbient_norm]
    have ht : (v.1.2 : ℝ) < epsilon := v.property
    linarith
  · change ambientClosedInverse (collarDomainAmbient v) ∈
      (chartAt productBoundaryH (q : ClosedSource)).source
    rw [ambientClosedInverse_collarDomain]
    exact hv.2

theorem boundaryChartAmbient_contMDiffOn (q : CollarDomain) :
    ContMDiffOn 𝓘(ℝ, E2) (𝓡∂ 2) ∞ (boundaryChartAmbient q)
      (ambientCollarSet ∩ ambientClosedInverse ⁻¹'
        (chartAt productBoundaryH (q : ClosedSource)).source) :=
  PuncturedTorusSmoothCoordinates.productHalfSpaceDiffeomorph.contMDiff.comp_contMDiffOn
    ((contMDiffOn_chart (I := productBoundaryModel) (n := ∞)).comp
      (ambientClosedInverse_contMDiffOn.mono inter_subset_left) (fun _ hy => hy.2))

/-- Fixed positive normal-coordinate vector in the shared actual Euclidean source plane. -/
def positiveUnit : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]

/-- Actual affine interior coordinate chart, centered so its normal coordinate is exactly 1. -/
def affineDiffeomorph (p : E2) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) E2 E2 ∞ where
  toEquiv := (Homeomorph.addRight (positiveUnit - p)).toEquiv
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

@[simp] theorem affineDiffeomorph_center (p : E2) : affineDiffeomorph p p = positiveUnit := by
  change p + (positiveUnit - p) = positiveUnit
  abel

def ambientInteriorChart (p : E2) : PartialDiffeomorph 𝓘(ℝ, E2) (𝓡∂ 2) E2 HalfSpace ∞ :=
  (affineDiffeomorph p).toPartialDiffeomorph.trans PuncturedTorusManifold.modelInteriorDiffeomorph.symm

theorem ambientInteriorChart_mem_source (p : E2) : p ∈ (ambientInteriorChart p).source := by
  change True ∧ 0 < affineDiffeomorph p p 0
  exact ⟨trivial, by rw [affineDiffeomorph_center]; norm_num [positiveUnit]⟩

def interiorOpen : TopologicalSpace.Opens E2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
def interiorInclusion (p : interiorOpen) : Disk := ⟨p, Metric.ball_subset_closedBall p.property⟩

theorem interiorInclusion_isOpenEmbedding : IsOpenEmbedding interiorInclusion := by
  have hc : Continuous interiorInclusion := continuous_subtype_val.subtype_mk _
  have he : IsEmbedding interiorInclusion := IsEmbedding.of_comp hc continuous_subtype_val
    (show IsEmbedding ((Subtype.val : Disk → E2) ∘ interiorInclusion) from IsEmbedding.subtypeVal)
  refine ⟨he, ?_⟩
  have hr : range interiorInclusion = {p : Disk | (p : E2) ∈ Metric.ball 0 1} := by
    ext p
    exact ⟨by rintro ⟨q, rfl⟩; exact q.property, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
  rw [hr]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

def interiorChartBase (p : interiorOpen) : OpenPartialHomeomorph interiorOpen HalfSpace :=
  (ambientInteriorChart (p : E2)).toOpenPartialHomeomorph.subtypeRestr ⟨p⟩

def interiorChart (p : interiorOpen) : OpenPartialHomeomorph Disk HalfSpace :=
  (interiorChartBase p).lift_openEmbedding interiorInclusion_isOpenEmbedding

theorem interiorChart_mem_source (p : interiorOpen) : interiorInclusion p ∈ (interiorChart p).source := by
  apply mem_image_of_mem
  rw [interiorChartBase, OpenPartialHomeomorph.subtypeRestr_source]
  exact ambientInteriorChart_mem_source p

theorem interiorChart_source_ambient (q : interiorOpen) (p : Disk)
    (hp : p ∈ (interiorChart q).source) : (p : E2) ∈ (ambientInteriorChart (q : E2)).source := by
  obtain ⟨v, hv, rfl⟩ := hp
  rwa [interiorChartBase, OpenPartialHomeomorph.subtypeRestr_source] at hv

theorem interiorChart_ambient_formula (q : interiorOpen) (p : Disk)
    (hp : p ∈ (interiorChart q).source) :
    interiorChart q p = ambientInteriorChart (q : E2) (p : E2) := by
  obtain ⟨v, hv, rfl⟩ := hp
  rw [interiorChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem interiorChart_target_subset (q : interiorOpen) :
    (interiorChart q).target ⊆ (ambientInteriorChart (q : E2)).target :=
  OpenPartialHomeomorph.subtypeRestr_target_subset _ _

theorem interiorChart_symm_ambient (q : interiorOpen) (x : HalfSpace)
    (hx : x ∈ (interiorChart q).target) :
    ((interiorChart q).symm x : E2) = (ambientInteriorChart (q : E2)).symm x :=
  OpenPartialHomeomorph.subtypeRestr_symm_apply _ ⟨q⟩ hx

theorem interiorChart_symm_ambient_contMDiffOn (q : interiorOpen) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun x : HalfSpace => ((interiorChart q).symm x : E2))
      (interiorChart q).target := by
  apply ((ambientInteriorChart (q : E2)).contMDiffOn_invFun.mono (interiorChart_target_subset q)).congr
  intro x hx
  exact interiorChart_symm_ambient q x hx


def collarDomainHomeomorphRange : CollarDomain ≃ₜ ↥(range collarDomainMap) :=
  collarDomainMap_isEmbedding.toHomeomorph

@[simp] theorem collarDomainHomeomorphRange_apply (q : CollarDomain) :
    (collarDomainHomeomorphRange q : Disk) = collarDomainMap q := rfl

theorem interior_of_not_collar (p : Disk) (hp : p ∉ range collarDomainMap) :
    (p : E2) ∈ Metric.ball 0 1 := by
  have hn : ¬ 1 - epsilon < ‖(p : E2)‖ := by
    intro h
    apply hp
    rw [collarDomainMap_range]
    exact h
  have hle := le_of_not_gt hn
  have hlt : ‖(p : E2)‖ < 1 := by linarith [epsilon_pos]
  simpa only [Metric.mem_ball, dist_zero_right] using hlt

abbrev AtlasIndex := CollarDomain ⊕ interiorOpen

def actualChart : AtlasIndex → OpenPartialHomeomorph Disk HalfSpace := Sum.elim boundaryChart interiorChart

def actualAmbientForward : AtlasIndex → E2 → HalfSpace :=
  Sum.elim boundaryChartAmbient (fun q => ambientInteriorChart (q : E2))

def actualAmbientForwardDomain : AtlasIndex → Set E2 :=
  Sum.elim (fun q => ambientCollarSet ∩ ambientClosedInverse ⁻¹'
    (chartAt productBoundaryH (q : ClosedSource)).source) (fun q => (ambientInteriorChart (q : E2)).source)

theorem actualAmbientForward_contMDiffOn (a : AtlasIndex) :
    ContMDiffOn 𝓘(ℝ, E2) (𝓡∂ 2) ∞ (actualAmbientForward a) (actualAmbientForwardDomain a) := by
  cases a with
  | inl q => exact boundaryChartAmbient_contMDiffOn q
  | inr q => exact (ambientInteriorChart (q : E2)).contMDiffOn_toFun

theorem actualChart_source_ambient (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) :
    (p : E2) ∈ actualAmbientForwardDomain a := by
  cases a with
  | inl q => exact boundaryChart_source_ambient q p hp
  | inr q => exact interiorChart_source_ambient q p hp

theorem actualChart_ambient_formula (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) :
    actualChart a p = actualAmbientForward a (p : E2) := by
  cases a with
  | inl q => exact boundaryChart_ambient_formula q p hp
  | inr q => exact interiorChart_ambient_formula q p hp

theorem actualChart_symm_ambient_contMDiffOn (a : AtlasIndex) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun x : HalfSpace => ((actualChart a).symm x : E2))
      (actualChart a).target := by
  cases a with
  | inl q => exact boundaryChart_symm_ambient_contMDiffOn q
  | inr q => exact interiorChart_symm_ambient_contMDiffOn q

/-- All literal smooth transitions, including both orders of the mixed interior/boundary case. -/
theorem actualChart_transition_contMDiffOn (a b : AtlasIndex) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ((actualChart a).symm.trans (actualChart b))
      ((actualChart a).symm.trans (actualChart b)).source := by
  apply ((actualAmbientForward_contMDiffOn b).comp
    ((actualChart_symm_ambient_contMDiffOn a).mono (fun _ hx => hx.1))
    (fun x hx => actualChart_source_ambient b _ hx.2)).congr
  intro x hx
  exact actualChart_ambient_formula b _ hx.2

theorem actualChart_compatible (a b : AtlasIndex) :
    (actualChart a).symm.trans (actualChart b) ∈ contDiffGroupoid ∞ (𝓡∂ 2) := by
  have hf := actualChart_transition_contMDiffOn a b
  have hg : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ((actualChart a).symm.trans (actualChart b)).symm
      ((actualChart a).symm.trans (actualChart b)).target := by
    rw [← OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    exact actualChart_transition_contMDiffOn b a
  have hm := (IsManifold.mem_maximalAtlas_iff_contMDiffOn (I := 𝓡∂ 2) (n := ∞) (M := HalfSpace)
    ((actualChart a).symm.trans (actualChart b))).mpr ⟨hf, hg⟩
  have hh := (hm (OpenPartialHomeomorph.refl HalfSpace) (by simp)).2
  simpa only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using hh

def selectedIndex (p : Disk) : AtlasIndex := by
  classical
  exact if hp : p ∈ range collarDomainMap then Sum.inl (collarDomainHomeomorphRange.symm ⟨p, hp⟩)
  else Sum.inr ⟨p, interior_of_not_collar p hp⟩

theorem selectedIndex_mem_source (p : Disk) : p ∈ (actualChart (selectedIndex p)).source := by
  unfold selectedIndex
  split
  · have he : collarDomainMap (collarDomainHomeomorphRange.symm ⟨p, ‹_›⟩) = p :=
      congrArg (fun q : ↥(range collarDomainMap) => (q : Disk))
        (collarDomainHomeomorphRange.apply_symm_apply ⟨p, ‹_›⟩)
    have hc := boundaryChart_mem_source (collarDomainHomeomorphRange.symm ⟨p, ‹_›⟩)
    rw [he] at hc
    exact hc
  · exact interiorChart_mem_source ⟨p, interior_of_not_collar p ‹_›⟩

/-- Named actual atlas on the exact shared carrier. No global ChartedSpace instance is registered. -/
@[instance_reducible] def diskChartedSpace : ChartedSpace HalfSpace Disk where
  atlas := range actualChart
  chartAt p := actualChart (selectedIndex p)
  mem_chart_source := selectedIndex_mem_source
  chart_mem_atlas p := ⟨selectedIndex p, rfl⟩
attribute [local instance] diskChartedSpace

/-- The exact standard disk is a genuine smooth two-manifold with boundary in the named atlas. -/
theorem disk_isManifold : IsManifold (𝓡∂ 2) ∞ Disk where
  compatible := by
    intro e e' he he'
    obtain ⟨a, rfl⟩ := he
    obtain ⟨b, rfl⟩ := he'
    exact actualChart_compatible a b
attribute [local instance] disk_isManifold

theorem tangent_dimension (p : Disk) : Module.finrank ℝ (TangentSpace (𝓡∂ 2) p) = 2 := by
  change Module.finrank ℝ E2 = 2
  simp [E2]

/-- Actual inward normal coordinate of the boundary collar chart. -/
theorem boundaryChart_radial (q v : CollarDomain) :
    (boundaryChart q (collarDomainMap v)).val 0 = (v.1.2 : ℝ) := by
  rw [boundaryChart_apply]
  change PuncturedTorusCharts.oneCoordinate ((chartAt (EuclideanHalfSpace 1) q.1.2 v.1.2).val) = (v.1.2 : ℝ)
  rw [Icc_chartedSpaceChartAt_of_le_top q.property]
  simp [IccLeftChart, PuncturedTorusCharts.oneCoordinate]

theorem interiorChart_center_radial (p : interiorOpen) :
    (interiorChart p (interiorInclusion p)).val 0 = 1 := by
  rw [interiorChart_ambient_formula p _ (interiorChart_mem_source p)]
  change ((𝓡∂ 2).symm (affineDiffeomorph (p : E2) (p : E2))).val 0 = 1
  rw [affineDiffeomorph_center, modelWithCornersEuclideanHalfSpace_symm_apply_of_le]
  · rfl
  · norm_num [positiveUnit]

/-- The standard intrinsic boundary is the literal norm-one circle of the shared disk. -/
theorem intrinsic_boundary_iff (p : Disk) : (𝓡∂ 2).IsBoundaryPoint p ↔ ‖(p : E2)‖ = 1 := by
  classical
  by_cases hp : p ∈ range collarDomainMap
  · let q := collarDomainHomeomorphRange.symm ⟨p, hp⟩
    have he : collarDomainMap q = p := congrArg (fun a : ↥(range collarDomainMap) => (a : Disk))
      (collarDomainHomeomorphRange.apply_symm_apply ⟨p, hp⟩)
    change (𝓡∂ 2) (actualChart (selectedIndex p) p) ∈ frontier (range (𝓡∂ 2)) ↔ _
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = (actualChart (selectedIndex p) p).val 0 ↔ _
    have hi : selectedIndex p = Sum.inl q := by simp [selectedIndex, hp, q]
    rw [hi, ← he]
    change 0 = (boundaryChart q (collarDomainMap q)).val 0 ↔ ‖closedCollarAmbient q.1‖ = 1
    rw [boundaryChart_radial, closedCollarAmbient_norm]
    constructor <;> intro h <;> linarith
  · have hi := interior_of_not_collar p hp
    have hn : ‖(p : E2)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hi
    have hindex : selectedIndex p = Sum.inr (⟨p, hi⟩ : interiorOpen) := by simp [selectedIndex, hp]
    change (𝓡∂ 2) (actualChart (selectedIndex p) p) ∈ frontier (range (𝓡∂ 2)) ↔ _
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = (actualChart (selectedIndex p) p).val 0 ↔ _
    rw [hindex]
    change 0 = (interiorChart ⟨p, hi⟩ (interiorInclusion ⟨p, hi⟩)).val 0 ↔ _
    rw [interiorChart_center_radial]
    simp [ne_of_lt hn]

/-- The actual circle boundary on the unchanged shared disk subtype. -/
def boundaryCircle (z : Circle) : Disk := ⟨circlePoint z, circlePoint_mem_closedD2 z⟩

theorem intrinsic_boundary_eq_norm : (𝓡∂ 2).boundary Disk = {p : Disk | ‖(p : E2)‖ = 1} := by
  ext p
  exact intrinsic_boundary_iff p

theorem intrinsic_boundary_eq_circle : (𝓡∂ 2).boundary Disk = range boundaryCircle := by
  rw [intrinsic_boundary_eq_norm]
  ext p
  constructor
  · intro hp
    obtain ⟨z, hz⟩ := exists_circlePoint_of_norm_eq_one (p : E2) hp
    exact ⟨z, Subtype.ext hz⟩
  · rintro ⟨z, rfl⟩
    exact circlePoint_norm z

end KnotHolonomy.Geometry.StandardDiskManifold
