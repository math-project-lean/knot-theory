import KnotHolonomy.Geometry.PuncturedTorusSmoothCoordinates
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The actual smooth boundary atlas on the punctured torus

Literal collar charts and actual ambient torus interior charts preserve the
existing subset topology. All chart transitions are proved from actual
ambient forward coordinates and actual smooth inverse coordinates.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Geometry.PuncturedTorusManifold
open PuncturedTorusDomain PuncturedTorusCollar PuncturedTorusCharts
open PuncturedTorusSmoothCoordinates

instance width_fact : Fact ((0 : ℝ) < width) := ⟨width_pos⟩
abbrev ClosedSource := Circle × Icc (0 : ℝ) width
abbrev TorusH := ModelProd E1 E1

def collarDomainOpen : TopologicalSpace.Opens ClosedSource :=
  ⟨{q | (q.2 : ℝ) < width},
    isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)⟩
abbrev CollarDomain := collarDomainOpen

def collarDomainHomeomorph : CollarDomain ≃ₜ Source where
  toFun q := (q.1.1, ⟨(q.1.2 : ℝ), q.1.2.2.1, q.2⟩)
  invFun q := ⟨(q.1, ⟨(q.2 : ℝ), q.2.2.1, q.2.2.2.le⟩), q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _

def collarDomainMap (q : CollarDomain) : Domain := collar (collarDomainHomeomorph q)

theorem collarDomainMap_isOpenEmbedding : IsOpenEmbedding collarDomainMap :=
  collar_isOpenEmbedding.comp collarDomainHomeomorph.isOpenEmbedding

theorem collarDomainMap_range : range collarDomainMap = range collar := by
  change range (collar ∘ collarDomainHomeomorph) = _
  rw [Set.range_comp, collarDomainHomeomorph.surjective.range_eq, Set.image_univ]

def collarDomainAmbient (q : CollarDomain) : Torus := (collarDomainMap q : Torus)

theorem collarDomainAmbient_contMDiff :
    ContMDiff productBoundaryModel torusModel ∞ collarDomainAmbient := by
  have hc : ContMDiff productBoundaryModel ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ClosedSource => (q.1, (q.2 : ℝ))) :=
    contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  exact radialExtension_contMDiff.comp (hc.comp contMDiff_subtype_val)

/-- Actual product collar chart, in the fixed radial-first half-space model. -/
def boundaryChart (q : CollarDomain) : OpenPartialHomeomorph Domain HalfSpace :=
  ((chartAt productBoundaryH q).lift_openEmbedding collarDomainMap_isOpenEmbedding).transHomeomorph
    productHalfSpaceHomeomorph

@[simp] theorem boundaryChart_source (q : CollarDomain) :
    (boundaryChart q).source = collarDomainMap '' (chartAt productBoundaryH q).source := rfl

@[simp] theorem boundaryChart_target (q : CollarDomain) :
    (boundaryChart q).target = productHalfSpaceHomeomorph.symm ⁻¹' (chartAt productBoundaryH q).target := rfl

@[simp] theorem boundaryChart_apply (q v : CollarDomain) :
    boundaryChart q (collarDomainMap v) = productHalfSpaceHomeomorph (chartAt productBoundaryH q v) := by
  exact congrArg productHalfSpaceHomeomorph (OpenPartialHomeomorph.lift_openEmbedding_apply (chartAt productBoundaryH q) collarDomainMap_isOpenEmbedding (x := v))

theorem boundaryChart_mem_source (q : CollarDomain) :
    collarDomainMap q ∈ (boundaryChart q).source :=
  mem_image_of_mem _ (mem_chart_source productBoundaryH q)

theorem boundaryChart_symm_ambient_contMDiffOn (q : CollarDomain) :
    ContMDiffOn (𝓡∂ 2) torusModel ∞
      (fun x : HalfSpace => ((boundaryChart q).symm x : Torus)) (boundaryChart q).target := by
  have hc : ContMDiffOn productBoundaryModel torusModel ∞
      (collarDomainAmbient ∘ (chartAt productBoundaryH q).symm) (chartAt productBoundaryH q).target :=
    collarDomainAmbient_contMDiff.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := productBoundaryModel) (n := ∞))
  exact hc.comp productHalfSpaceDiffeomorph.symm.contMDiff.contMDiffOn
    (fun x hx => hx)

def ambientCollarSet : Set Torus := puncturedTorus ∩ outerImage

theorem ambientCollarSet_polar (y : Torus) (hy : y ∈ ambientCollarSet) : y ∈ polarSet := by
  let p : Domain := ⟨y, hy.1⟩
  have hp : p ∈ range collar := by rw [range_collar]; exact hy.2
  obtain ⟨v, hv⟩ := hp
  have he : collarAmbient v = y := congrArg (fun p : Domain => (p : Torus)) hv
  rw [← he]
  exact collarAmbient_mem_polarSet v

theorem ambientInverse_time_mem (y : Torus) (hy : y ∈ ambientCollarSet) :
    (ambientInverse y).2 ∈ Ico (0 : ℝ) width := by
  let p : Domain := ⟨y, hy.1⟩
  have hp : p ∈ range collar := by rw [range_collar]; exact hy.2
  obtain ⟨v, hv⟩ := hp
  have he : collarAmbient v = y := congrArg (fun p : Domain => (p : Torus)) hv
  rw [← he, ambientInverse_collar]
  exact v.2.2

def ambientClosedInverse (y : Torus) : ClosedSource :=
  ((ambientInverse y).1, Set.projIcc 0 width width_pos.le (ambientInverse y).2)

theorem ambientClosedInverse_contMDiffOn :
    ContMDiffOn torusModel productBoundaryModel ∞ ambientClosedInverse ambientCollarSet := by
  have hc : ContMDiffOn torusModel ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ ambientInverse ambientCollarSet :=
    fun y hy => (ambientInverse_contMDiffAt y (ambientCollarSet_polar y hy)).contMDiffWithinAt
  have ht : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (Set.projIcc 0 width width_pos.le) (Icc 0 width) :=
    contMDiffOn_projIcc
  have hf : ContMDiffOn torusModel (𝓡 1) ∞ (fun y => (ambientInverse y).1) ambientCollarSet :=
    fun y hy => (hc y hy).fst
  exact hf.prodMk
    (ht.comp (fun y hy => (hc y hy).snd) (fun y hy =>
      ⟨(ambientInverse_time_mem y hy).1, (ambientInverse_time_mem y hy).2.le⟩))

@[simp] theorem ambientClosedInverse_collarDomain (q : CollarDomain) :
    ambientClosedInverse (collarDomainAmbient q) = (q : ClosedSource) := by
  have he : ambientInverse (collarDomainAmbient q) = (q.1.1, (q.1.2 : ℝ)) :=
    ambientInverse_collar (collarDomainHomeomorph q)
  rw [ambientClosedInverse, he, Set.projIcc_of_mem width_pos.le q.1.2.2]

def boundaryChartAmbient (q : CollarDomain) : Torus → HalfSpace :=
  productHalfSpaceHomeomorph ∘ (chartAt productBoundaryH (q : ClosedSource)) ∘ ambientClosedInverse

theorem boundaryChart_ambient_formula (q : CollarDomain) (p : Domain)
    (hp : p ∈ (boundaryChart q).source) :
    boundaryChart q p = boundaryChartAmbient q (p : Torus) := by
  obtain ⟨v, hv, rfl⟩ := hp
  rw [boundaryChart_apply]
  change productHalfSpaceHomeomorph (chartAt productBoundaryH q v) =
    productHalfSpaceHomeomorph (chartAt productBoundaryH (q : ClosedSource)
      (ambientClosedInverse (collarDomainAmbient v)))
  rw [ambientClosedInverse_collarDomain]
  rfl

theorem boundaryChart_source_ambient (q : CollarDomain) (p : Domain)
    (hp : p ∈ (boundaryChart q).source) :
    (p : Torus) ∈ ambientCollarSet ∩ ambientClosedInverse ⁻¹'
      (chartAt productBoundaryH (q : ClosedSource)).source := by
  obtain ⟨v, hv, rfl⟩ := hp
  have hn : collarDomainMap v ∈ range collar := by
    rw [← collarDomainMap_range]
    exact ⟨v, rfl⟩
  refine ⟨⟨(collarDomainMap v).property, ?_⟩, ?_⟩
  · rwa [range_collar] at hn
  · change ambientClosedInverse (collarDomainAmbient v) ∈
      (chartAt productBoundaryH (q : ClosedSource)).source
    rw [ambientClosedInverse_collarDomain]
    exact hv.2

theorem boundaryChartAmbient_contMDiffOn (q : CollarDomain) :
    ContMDiffOn torusModel (𝓡∂ 2) ∞ (boundaryChartAmbient q)
      (ambientCollarSet ∩ ambientClosedInverse ⁻¹'
        (chartAt productBoundaryH (q : ClosedSource)).source) :=
  productHalfSpaceDiffeomorph.contMDiff.comp_contMDiffOn
    ((contMDiffOn_chart (I := productBoundaryModel) (n := ∞)).comp
      (ambientClosedInverse_contMDiffOn.mono inter_subset_left) (fun _ hy => hy.2))

/-- Actual interior of the model half-space. -/
def positiveHalfSpace : Set HalfSpace := {x | 0 < x.val 0}
def positiveEuclidean : Set E2 := {x | 0 < x 0}

def modelInteriorDiffeomorph : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, E2) HalfSpace E2 ∞ where
  toPartialEquiv := {
    toFun := 𝓡∂ 2
    invFun := (𝓡∂ 2).symm
    source := positiveHalfSpace
    target := positiveEuclidean
    map_source' := fun _ hx => hx
    map_target' := by
      intro x hx
      change 0 < ((𝓡∂ 2).symm x).val 0
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hx.le]
      exact hx
    left_inv' := fun x _ => (𝓡∂ 2).left_inv x
    right_inv' := fun x hx => (𝓡∂ 2).right_inv ⟨⟨x, hx.le⟩, rfl⟩ }
  open_source := isOpen_Ioi.preimage ((@PiLp.continuous_apply 2 (Fin 2) (fun _ => ℝ) _ 0).comp
    continuous_subtype_val)
  open_target := isOpen_Ioi.preimage (@PiLp.continuous_apply 2 (Fin 2) (fun _ => ℝ) _ 0)
  contMDiffOn_toFun := (𝓡∂ 2).contMDiff.contMDiffOn
  contMDiffOn_invFun := (𝓡∂ 2).contMDiffOn_symm.mono (fun x hx => ⟨⟨x, hx.le⟩, rfl⟩)

def positiveUnit : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]
def chartTranslation (p : Torus) : E2 := positiveUnit - productCoordinates (extChartAt torusModel p p)

def normalizedAffineDiffeomorph (p : Torus) : Diffeomorph 𝓘(ℝ, productBoundaryE) 𝓘(ℝ, E2)
    productBoundaryE E2 ∞ where
  toEquiv := (productCoordinates.toHomeomorph.trans (Homeomorph.addRight (chartTranslation p))).toEquiv
  contMDiff_toFun := productCoordinates.toContinuousLinearMap.contMDiff.add contMDiff_const
  contMDiff_invFun := productCoordinates.symm.toContinuousLinearMap.contMDiff.comp
    (contMDiff_id.sub contMDiff_const)

@[simp] theorem normalizedAffine_center (p : Torus) :
    normalizedAffineDiffeomorph p (extChartAt torusModel p p) = positiveUnit := by
  change productCoordinates (extChartAt torusModel p p) +
    (positiveUnit - productCoordinates (extChartAt torusModel p p)) = positiveUnit
  abel

def torusChartDiffeomorph (p : Torus) :
    PartialDiffeomorph torusModel 𝓘(ℝ, productBoundaryE) Torus productBoundaryE ∞ where
  toPartialEquiv := extChartAt torusModel p
  open_source := by rw [extChartAt_source]; exact (chartAt TorusH p).open_source
  open_target := (chartAt TorusH p).isOpen_extend_target
  contMDiffOn_toFun := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm p
def ambientInteriorChart (p : Torus) : PartialDiffeomorph torusModel (𝓡∂ 2) Torus HalfSpace ∞ :=
  ((torusChartDiffeomorph p).trans (normalizedAffineDiffeomorph p).toPartialDiffeomorph).trans
    modelInteriorDiffeomorph.symm

theorem ambientInteriorChart_mem_source (p : Torus) : p ∈ (ambientInteriorChart p).source := by
  change (p ∈ (extChartAt torusModel p).source ∧ True) ∧
    0 < normalizedAffineDiffeomorph p (extChartAt torusModel p p) 0
  exact ⟨⟨mem_extChartAt_source p, trivial⟩, by rw [normalizedAffine_center]; norm_num [positiveUnit]⟩

def interiorOpen : TopologicalSpace.Opens Torus := ⟨interior puncturedTorus, isOpen_interior⟩
def interiorInclusion (p : interiorOpen) : Domain := ⟨p, interior_subset p.property⟩

theorem interiorInclusion_isOpenEmbedding : IsOpenEmbedding interiorInclusion := by
  have hc : Continuous interiorInclusion := continuous_subtype_val.subtype_mk _
  have he : IsEmbedding interiorInclusion := IsEmbedding.of_comp hc continuous_subtype_val
    (show IsEmbedding ((Subtype.val : Domain → Torus) ∘ interiorInclusion) from IsEmbedding.subtypeVal)
  refine ⟨he, ?_⟩
  have hr : range interiorInclusion = {p : Domain | (p : Torus) ∈ interior puncturedTorus} := by
    ext p
    exact ⟨by rintro ⟨q, rfl⟩; exact q.property, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
  rw [hr]
  exact isOpen_interior.preimage continuous_subtype_val

def interiorChartBase (p : interiorOpen) : OpenPartialHomeomorph interiorOpen HalfSpace :=
  (ambientInteriorChart (p : Torus)).toOpenPartialHomeomorph.subtypeRestr ⟨p⟩
def interiorChart (p : interiorOpen) : OpenPartialHomeomorph Domain HalfSpace :=
  (interiorChartBase p).lift_openEmbedding interiorInclusion_isOpenEmbedding

theorem interiorChart_mem_source (p : interiorOpen) :
    interiorInclusion p ∈ (interiorChart p).source := by
  apply mem_image_of_mem
  rw [interiorChartBase, OpenPartialHomeomorph.subtypeRestr_source]
  exact ambientInteriorChart_mem_source p

theorem interiorChart_source_ambient (q : interiorOpen) (p : Domain)
    (hp : p ∈ (interiorChart q).source) : (p : Torus) ∈ (ambientInteriorChart (q : Torus)).source := by
  obtain ⟨v, hv, rfl⟩ := hp
  rwa [interiorChartBase, OpenPartialHomeomorph.subtypeRestr_source] at hv

theorem interiorChart_ambient_formula (q : interiorOpen) (p : Domain)
    (hp : p ∈ (interiorChart q).source) :
    interiorChart q p = ambientInteriorChart (q : Torus) (p : Torus) := by
  obtain ⟨v, hv, rfl⟩ := hp
  rw [interiorChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem interiorChart_target_subset (q : interiorOpen) :
    (interiorChart q).target ⊆ (ambientInteriorChart (q : Torus)).target :=
  OpenPartialHomeomorph.subtypeRestr_target_subset _ _

theorem interiorChart_symm_ambient (q : interiorOpen) (x : HalfSpace)
    (hx : x ∈ (interiorChart q).target) :
    ((interiorChart q).symm x : Torus) = (ambientInteriorChart (q : Torus)).symm x :=
  OpenPartialHomeomorph.subtypeRestr_symm_apply _ ⟨q⟩ hx

theorem interiorChart_symm_ambient_contMDiffOn (q : interiorOpen) :
    ContMDiffOn (𝓡∂ 2) torusModel ∞ (fun x : HalfSpace => ((interiorChart q).symm x : Torus))
      (interiorChart q).target := by
  apply ((ambientInteriorChart (q : Torus)).contMDiffOn_invFun.mono (interiorChart_target_subset q)).congr
  intro x hx
  exact (interiorChart_symm_ambient q x hx)

def collarDomainHomeomorphRange : CollarDomain ≃ₜ ↥(range collar) :=
  collarDomainHomeomorph.trans collarHomeomorph

@[simp] theorem collarDomainHomeomorphRange_apply (q : CollarDomain) :
    (collarDomainHomeomorphRange q : Domain) = collarDomainMap q := rfl

theorem interior_of_not_collar (p : Domain) (hp : p ∉ range collar) :
    (p : Torus) ∈ interior puncturedTorus := by
  by_contra hi
  have hb : (p : Torus) ∈ frontier puncturedTorus := by
    rw [frontier, puncturedTorus_isClosed.closure_eq]
    exact ⟨p.property, hi⟩
  rw [frontier_puncturedTorus] at hb
  obtain ⟨z, hz⟩ := hb
  have he : p = boundary z := Subtype.ext hz.symm
  exact hp (he ▸ boundary_mem_range_collar z)

abbrev AtlasIndex := CollarDomain ⊕ interiorOpen

def actualChart : AtlasIndex → OpenPartialHomeomorph Domain HalfSpace := Sum.elim boundaryChart interiorChart

def actualAmbientForward : AtlasIndex → Torus → HalfSpace :=
  Sum.elim boundaryChartAmbient (fun q => ambientInteriorChart (q : Torus))

def actualAmbientForwardDomain : AtlasIndex → Set Torus :=
  Sum.elim (fun q => ambientCollarSet ∩ ambientClosedInverse ⁻¹'
    (chartAt productBoundaryH (q : ClosedSource)).source)
    (fun q => (ambientInteriorChart (q : Torus)).source)

theorem actualAmbientForward_contMDiffOn (a : AtlasIndex) :
    ContMDiffOn torusModel (𝓡∂ 2) ∞ (actualAmbientForward a) (actualAmbientForwardDomain a) := by
  cases a with
  | inl q => exact boundaryChartAmbient_contMDiffOn q
  | inr q => exact (ambientInteriorChart (q : Torus)).contMDiffOn_toFun

theorem actualChart_source_ambient (a : AtlasIndex) (p : Domain) (hp : p ∈ (actualChart a).source) :
    (p : Torus) ∈ actualAmbientForwardDomain a := by
  cases a with
  | inl q => exact boundaryChart_source_ambient q p hp
  | inr q => exact interiorChart_source_ambient q p hp

theorem actualChart_ambient_formula (a : AtlasIndex) (p : Domain) (hp : p ∈ (actualChart a).source) :
    actualChart a p = actualAmbientForward a (p : Torus) := by
  cases a with
  | inl q => exact boundaryChart_ambient_formula q p hp
  | inr q => exact interiorChart_ambient_formula q p hp

theorem actualChart_symm_ambient_contMDiffOn (a : AtlasIndex) :
    ContMDiffOn (𝓡∂ 2) torusModel ∞ (fun x : HalfSpace => ((actualChart a).symm x : Torus))
      (actualChart a).target := by
  cases a with
  | inl q => exact boundaryChart_symm_ambient_contMDiffOn q
  | inr q => exact interiorChart_symm_ambient_contMDiffOn q

/-- All actual smooth transitions, including both orders of the mixed case. -/
theorem actualChart_transition_contMDiffOn (a b : AtlasIndex) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ((actualChart a).symm.trans (actualChart b))
      ((actualChart a).symm.trans (actualChart b)).source := by
  apply ((actualAmbientForward_contMDiffOn b).comp
    ((actualChart_symm_ambient_contMDiffOn a).mono (fun _ hx => hx.1))
    (fun x hx => actualChart_source_ambient b _ hx.2)).congr
  intro x hx
  exact (actualChart_ambient_formula b _ hx.2)

/-- Actual forward and inverse transitions satisfy the standard smooth groupoid. -/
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

def selectedIndex (p : Domain) : AtlasIndex := by
  classical
  exact if hp : p ∈ range collar then Sum.inl (collarDomainHomeomorphRange.symm ⟨p, hp⟩)
  else Sum.inr ⟨p, interior_of_not_collar p hp⟩

theorem selectedIndex_mem_source (p : Domain) : p ∈ (actualChart (selectedIndex p)).source := by
  unfold selectedIndex
  split
  · have he : collarDomainMap (collarDomainHomeomorphRange.symm ⟨p, ‹_›⟩) = p :=
      congrArg (fun q : ↥(range collar) => (q : Domain))
        (collarDomainHomeomorphRange.apply_symm_apply ⟨p, ‹_›⟩)
    have hc := boundaryChart_mem_source (collarDomainHomeomorphRange.symm ⟨p, ‹_›⟩)
    rw [he] at hc
    exact hc
  · exact interiorChart_mem_source ⟨p, interior_of_not_collar p ‹_›⟩

/-- Genuine charts on the existing actual compact subset topology. -/
instance domainChartedSpace : ChartedSpace HalfSpace Domain where
  atlas := range actualChart
  chartAt p := actualChart (selectedIndex p)
  mem_chart_source := selectedIndex_mem_source
  chart_mem_atlas p := ⟨selectedIndex p, rfl⟩

/-- The actual punctured torus is a smooth two-dimensional manifold with boundary. -/
instance domain_isManifold : IsManifold (𝓡∂ 2) ∞ Domain where
  compatible := by
    intro e e' he he'
    obtain ⟨a, rfl⟩ := he
    obtain ⟨b, rfl⟩ := he'
    exact actualChart_compatible a b

theorem tangent_dimension (p : Domain) : Module.finrank ℝ (TangentSpace (𝓡∂ 2) p) = 2 := by
  change Module.finrank ℝ E2 = 2
  simp [E2]

/-- Literal normal coordinate in every actual collar chart; angular chart choices do not enter. -/
theorem boundaryChart_radial (q v : CollarDomain) :
    (boundaryChart q (collarDomainMap v)).val 0 = (v.1.2 : ℝ) := by
  rw [boundaryChart_apply]
  change oneCoordinate ((chartAt (EuclideanHalfSpace 1) q.1.2 v.1.2).val) = (v.1.2 : ℝ)
  rw [Icc_chartedSpaceChartAt_of_le_top q.property]
  simp [IccLeftChart, oneCoordinate]

/-- At every actual interior-chart center the genuine half-space normal coordinate is positive. -/
theorem interiorChart_center_radial (p : interiorOpen) :
    (interiorChart p (interiorInclusion p)).val 0 = 1 := by
  rw [interiorChart_ambient_formula p _ (interiorChart_mem_source p)]
  change ((𝓡∂ 2).symm (normalizedAffineDiffeomorph (p : Torus)
    (extChartAt torusModel (p : Torus) (p : Torus)))).val 0 = 1
  rw [normalizedAffine_center, modelWithCornersEuclideanHalfSpace_symm_apply_of_le]
  · rfl
  · norm_num [positiveUnit]

/-- The standard intrinsic boundary is exactly the previously proved actual torus frontier. -/
theorem intrinsic_boundary_iff (p : Domain) :
    (𝓡∂ 2).IsBoundaryPoint p ↔ (p : Torus) ∈ frontier puncturedTorus := by
  classical
  by_cases hp : p ∈ range collar
  · let q := collarDomainHomeomorphRange.symm ⟨p, hp⟩
    have he : collarDomainMap q = p := congrArg (fun a : ↥(range collar) => (a : Domain))
      (collarDomainHomeomorphRange.apply_symm_apply ⟨p, hp⟩)
    change (𝓡∂ 2) (actualChart (selectedIndex p) p) ∈ frontier (range (𝓡∂ 2)) ↔ _
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = (actualChart (selectedIndex p) p).val 0 ↔ _
    have hi : selectedIndex p = Sum.inl q := by simp [selectedIndex, hp, q]
    rw [hi]
    change 0 = (boundaryChart q p).val 0 ↔ _
    rw [← he, boundaryChart_radial]
    exact (eq_comm.trans (collar_frontier_iff_duration_zero (collarDomainHomeomorph q)).symm)
  · have hi := interior_of_not_collar p hp
    have hb : (p : Torus) ∉ frontier puncturedTorus := by
      intro hf
      exact Set.disjoint_left.mp disjoint_interior_frontier hi hf
    have hindex : selectedIndex p = Sum.inr (⟨p, hi⟩ : interiorOpen) := by
      simp [selectedIndex, hp]
    change (𝓡∂ 2) (actualChart (selectedIndex p) p) ∈ frontier (range (𝓡∂ 2)) ↔ _
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = (actualChart (selectedIndex p) p).val 0 ↔ _
    rw [hindex]
    change 0 = (interiorChart ⟨p, hi⟩ (interiorInclusion ⟨p, hi⟩)).val 0 ↔ _
    rw [interiorChart_center_radial]
    simp [hb]

/-- Equality of the standard intrinsic boundary set with the actual inherited frontier set. -/
theorem intrinsic_boundary_eq : (𝓡∂ 2).boundary Domain =
    (Subtype.val : Domain → Torus) ⁻¹' frontier puncturedTorus := by
  ext p
  exact intrinsic_boundary_iff p
end KnotHolonomy.Geometry.PuncturedTorusManifold





