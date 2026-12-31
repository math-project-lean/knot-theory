import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Actual local geometry of arbitrary smooth surfaces with boundary

The carrier and its topology are unchanged. Orientation consists of a covering
subatlas of actual smooth charts with positive overlap differential determinants.
No genus, homology finiteness or handle decomposition is an input.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Geometry.SurfaceLocalGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev HalfPlane := EuclideanHalfSpace 2
abbrev boundaryModel := 𝓡∂ 2
abbrev ordinaryModel := 𝓡 2

def normalVector : Plane := EuclideanSpace.single 0 1
def tangentVector : Plane := EuclideanSpace.single 1 1
abbrev normalCoordinate : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0

@[simp] theorem normalVector_apply_zero : normalVector 0 = 1 := by simp [normalVector]
@[simp] theorem normalVector_apply_one : normalVector 1 = 0 := by simp [normalVector]
@[simp] theorem tangentVector_apply_zero : tangentVector 0 = 0 := by simp [tangentVector]
@[simp] theorem tangentVector_apply_one : tangentVector 1 = 1 := by simp [tangentVector]
@[simp] theorem normalCoordinate_apply (v : Plane) : normalCoordinate v = v 0 := rfl

theorem vector_eq_coordinates (v : Plane) :
    v = v 0 • normalVector + v 1 • tangentVector := by
  ext i
  fin_cases i <;> simp [normalVector, tangentVector]

theorem linearMap_normal_coordinates (L : Plane →L[ℝ] Plane) (v : Plane) :
    L v 0 = v 0 * L normalVector 0 + v 1 * L tangentVector 0 := by
  conv_lhs => rw [vector_eq_coordinates v]
  simp

/-- A local half-plane source germ has every inward or tangential direction
in its genuine positive tangent cone. -/
theorem mem_posTangentConeAt_halfPlane {s : Set Plane} {x v : Plane}
    (hs : s ∈ 𝓝[range boundaryModel] x) (hx : x 0 = 0) (hv : 0 ≤ v 0) :
    v ∈ posTangentConeAt s x := by
  have hcont : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝[range boundaryModel] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [range_modelWithCornersEuclideanHalfSpace]
      change 0 ≤ (x + t • v) 0
      simpa [hx] using mul_nonneg (le_of_lt ht) hv
  exact mem_posTangentConeAt_of_frequently_mem (ht.eventually hs).frequently

/-- Actual derivative constraints for a smooth local half-plane map taking a
boundary point to a boundary point. Invertibility is used only for strictness. -/
theorem halfPlane_derivative_constraints {F : Plane → Plane} {s : Set Plane}
    {x : Plane} {L : Plane →L[ℝ] Plane}
    (hs : s ∈ 𝓝[range boundaryModel] x) (hx : x 0 = 0)
    (hFx : F x 0 = 0) (hmap : MapsTo F s (range boundaryModel))
    (hderiv : HasFDerivWithinAt F L s x) (hinv : L.IsInvertible) :
    0 < L normalVector 0 ∧ L tangentVector 0 = 0 ∧ L tangentVector 1 ≠ 0 := by
  have hmin : IsLocalMinOn (fun y => normalCoordinate (F y)) s x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hm := hmap hy
    rw [range_modelWithCornersEuclideanHalfSpace] at hm
    simpa [hFx] using hm
  have hd : HasFDerivWithinAt (fun y => normalCoordinate (F y))
      (normalCoordinate.comp L) s x :=
    normalCoordinate.hasFDerivAt.comp_hasFDerivWithinAt x hderiv
  have ht : L tangentVector 0 = 0 := by
    exact hmin.hasFDerivWithinAt_eq_zero hd
      (mem_posTangentConeAt_halfPlane hs hx (by simp))
      (mem_posTangentConeAt_halfPlane hs hx (by simp))
  have ha : 0 ≤ L normalVector 0 := by
    exact hmin.hasFDerivWithinAt_nonneg hd
      (mem_posTangentConeAt_halfPlane hs hx (by simp))
  have han : L normalVector 0 ≠ 0 := by
    intro hn
    obtain ⟨v, hv⟩ := hinv.surjective normalVector
    have he := linearMap_normal_coordinates L v
    rw [hv, hn, ht] at he
    simp at he
  have hdne : L tangentVector 1 ≠ 0 := by
    intro hn
    have hzero : L tangentVector = 0 := by
      ext i
      fin_cases i
      · simpa using ht
      · simpa using hn
    have he : tangentVector = 0 := hinv.injective (hzero.trans L.map_zero.symm)
    have := congrArg (fun v : Plane => v 1) he
    simp at this
  exact ⟨lt_of_le_of_ne ha (Ne.symm han), ht, hdne⟩

variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]

/-- The actual within-source differential of the actual extended transition. -/
abbrev transitionDerivative (e e' : OpenPartialHomeomorph S HalfPlane) (y : Plane) :
    Plane →L[ℝ] Plane :=
  fderivWithin ℝ (boundaryModel.extendCoordChange e e')
    (boundaryModel.extendCoordChange e e').source y

/-- A genuine global orientation, specified by positive differentials on a
covering family of actual maximal smooth charts. -/
structure OrientedAtlas (S : Type u) [TopologicalSpace S] [ChartedSpace HalfPlane S] where
  charts : Set (OpenPartialHomeomorph S HalfPlane)
  smooth : charts ⊆ IsManifold.maximalAtlas boundaryModel ∞ S
  covers : ∀ p : S, ∃ e ∈ charts, p ∈ e.source
  positive : ∀ e ∈ charts, ∀ e' ∈ charts,
    ∀ y ∈ (boundaryModel.extendCoordChange e e').source,
      0 < LinearMap.det (transitionDerivative e e' y).toLinearMap

/-- Every actual half-plane charted space is locally path connected. -/
theorem locallyPathConnected : LocallyPathConnectedSpace S :=
  ChartedSpace.locallyPathConnectedSpace HalfPlane S

/-- Connectedness suffices for genuine path connectedness of an actual surface. -/
theorem pathConnected [ConnectedSpace S] : PathConnectedSpace S := by
  let : LocallyPathConnectedSpace S := locallyPathConnected
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance






/-- An actual maximal chart, with its proved forward and inverse smoothness. -/
def chartPartialDiffeomorph (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    PartialDiffeomorph boundaryModel boundaryModel S HalfPlane ∞ where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he

@[simp] theorem halfPlane_isBoundaryPoint_iff (x : HalfPlane) :
    boundaryModel.IsBoundaryPoint x ↔ (boundaryModel x) 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt, chartAt_self_eq,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [eq_comm]

/-- Intrinsic boundary is preserved by every actual maximal smooth chart. -/
theorem maximalChart_boundary_iff (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S} (hp : p ∈ e.source) :
    boundaryModel.IsBoundaryPoint p ↔ (e.extend boundaryModel p) 0 = 0 := by
  have h := (chartPartialDiffeomorph e he).isLocalDiffeomorphAt boundaryModel boundaryModel ∞ hp
  simpa [chartPartialDiffeomorph, OpenPartialHomeomorph.extend_coe] using
    h.isBoundaryPoint_iff (by norm_num : (∞ : ℕ∞ω) ≠ 0)

/-- The actual extended transition sends a genuine boundary point to boundary. -/
theorem transition_boundary_zero (e e' : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he' : e' ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    {x : Plane} (hx : x ∈ (boundaryModel.extendCoordChange e e').source) (hx0 : x 0 = 0) :
    boundaryModel.extendCoordChange e e' x 0 = 0 := by
  have hx' : x ∈ (e.extend boundaryModel).target ∧
      (e.extend boundaryModel).symm x ∈ e'.source := by
    simpa only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, OpenPartialHomeomorph.extend_source, Set.mem_inter_iff, Set.mem_preimage] using hx
  have hsource : (e.extend boundaryModel).symm x ∈ e.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using
      (e.extend boundaryModel).map_target hx'.1
  have hbound : boundaryModel.IsBoundaryPoint ((e.extend boundaryModel).symm x) :=
    (maximalChart_boundary_iff e he hsource).mpr (by
      rw [(e.extend boundaryModel).right_inv hx'.1]
      exact hx0)
  simpa only [ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans, Function.comp_apply] using
    (maximalChart_boundary_iff e' he' hx'.2).mp hbound
/-- Actual maximal-chart transitions have positive inward normal derivative,
zero tangential-to-normal component, and nonzero tangential component. -/
theorem transition_derivative_constraints (e e' : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he' : e' ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    {x : Plane} (hx : x ∈ (boundaryModel.extendCoordChange e e').source) (hx0 : x 0 = 0) :
    0 < transitionDerivative e e' x normalVector 0 ∧
    transitionDerivative e e' x tangentVector 0 = 0 ∧
    transitionDerivative e e' x tangentVector 1 ≠ 0 := by
  apply halfPlane_derivative_constraints
    (boundaryModel.extendCoordChange_source_mem_nhdsWithin hx) hx0
    (transition_boundary_zero e e' he he' hx hx0)
  · intro y _
    exact ⟨e' ((e.extend boundaryModel).symm y), rfl⟩
  · exact ((boundaryModel.contDiffOn_extendCoordChange he he' x hx).differentiableWithinAt
      (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt
  · exact boundaryModel.isInvertible_fderivWithin_extendCoordChange
      (by norm_num : (∞ : ℕ∞ω) ≠ 0) he he' hx

omit [ChartedSpace HalfPlane S] in
/-- The genuine unique-differential property on the actual extended overlap. -/
theorem transition_uniqueDiffOn (e e' : OpenPartialHomeomorph S HalfPlane) :
    UniqueDiffOn ℝ (boundaryModel.extendCoordChange e e').source :=
  boundaryModel.uniqueDiffOn_extendCoordChange_source

/-- Invertibility follows from the actual inverse transition chain rules. -/
theorem transitionDerivative_isInvertible (e e' : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he' : e' ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    {x : Plane} (hx : x ∈ (boundaryModel.extendCoordChange e e').source) :
    (transitionDerivative e e' x).IsInvertible :=
  boundaryModel.isInvertible_fderivWithin_extendCoordChange
    (by norm_num : (∞ : ℕ∞ω) ≠ 0) he he' hx

/-- A genuine boundary-point caller discharges both extended-overlap membership
and the zero normal coordinate from the original intrinsic boundary. -/
theorem transition_at_boundary_point (e e' : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he' : e' ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    {p : S} (hp : p ∈ e.source) (hp' : p ∈ e'.source)
    (hb : boundaryModel.IsBoundaryPoint p) :
    0 < transitionDerivative e e' (e.extend boundaryModel p) normalVector 0 ∧
    transitionDerivative e e' (e.extend boundaryModel p) tangentVector 0 = 0 ∧
    transitionDerivative e e' (e.extend boundaryModel p) tangentVector 1 ≠ 0 := by
  have hx : e.extend boundaryModel p ∈ (boundaryModel.extendCoordChange e e').source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p, ⟨hp, hp'⟩, rfl⟩
  exact transition_derivative_constraints e e' he he' hx
    ((maximalChart_boundary_iff e he hp).mp hb)
/-- The determinant in the literal ordered normal/tangent basis. -/
theorem det_eq_coordinate_formula (L : Plane →L[ℝ] Plane) :
    LinearMap.det L.toLinearMap =
      L normalVector 0 * L tangentVector 1 - L tangentVector 0 * L normalVector 1 := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 2)), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply,
    normalVector, tangentVector]

/-- Positive overlap orientation forces positive boundary-tangent derivative. -/
theorem oriented_transition_tangent_pos (o : OrientedAtlas S)
    (e e' : OpenPartialHomeomorph S HalfPlane) (he : e ∈ o.charts) (he' : e' ∈ o.charts)
    {x : Plane} (hx : x ∈ (boundaryModel.extendCoordChange e e').source) (hx0 : x 0 = 0) :
    0 < transitionDerivative e e' x tangentVector 1 := by
  obtain ⟨ha, ht, _⟩ := transition_derivative_constraints e e' (o.smooth he) (o.smooth he') hx hx0
  have hp := o.positive e he e' he' x hx
  rw [det_eq_coordinate_formula, ht, zero_mul, sub_zero] at hp
  exact (mul_pos_iff_of_pos_left ha).mp hp

omit [ChartedSpace HalfPlane S] in
/-- The self-transition differential is genuinely identity within its unique-
differential source, even though the total ambient model inverse is clipped. -/
theorem self_transitionDerivative (e : OpenPartialHomeomorph S HalfPlane) {x : Plane}
    (hx : x ∈ (boundaryModel.extendCoordChange e e).source) :
    transitionDerivative e e x = ContinuousLinearMap.id ℝ Plane := by
  have hEq : EqOn (boundaryModel.extendCoordChange e e) id
      (boundaryModel.extendCoordChange e e).source := by
    intro y hy
    have hy' : y ∈ (e.extend boundaryModel).target := by
      exact (show y ∈ (e.extend boundaryModel).target ∧
        (e.extend boundaryModel).symm y ∈ e.source from by
        simpa only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
          PartialEquiv.symm_source, OpenPartialHomeomorph.extend_source,
          Set.mem_inter_iff, Set.mem_preimage] using hy).1
    simpa only [ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans, Function.comp_apply, id_eq] using
      (e.extend boundaryModel).right_inv hy'
  change fderivWithin ℝ _ _ x = _
  rw [fderivWithin_congr' hEq hx, fderivWithin_id
    (boundaryModel.uniqueDiffOn_extendCoordChange_source x hx)]

/-- A concrete genuine positive orientation on the literal half-plane model. -/
def halfPlaneOrientedAtlas : OrientedAtlas HalfPlane where
  charts := {OpenPartialHomeomorph.refl HalfPlane}
  smooth := by
    intro e he
    obtain rfl := Set.mem_singleton_iff.mp he
    simpa only [chartAt_self_eq] using
      IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) (0 : HalfPlane)
  covers p := ⟨OpenPartialHomeomorph.refl HalfPlane, rfl, mem_univ p⟩
  positive := by
    intro e he e' he' x hx
    obtain rfl := Set.mem_singleton_iff.mp he
    obtain rfl := Set.mem_singleton_iff.mp he'
    rw [self_transitionDerivative _ hx]
    simp
variable [IsManifold boundaryModel ∞ S]

/-- The same intrinsic interior subtype, with the original subtype topology. -/
abbrev SurfaceInterior (S : Type u) [TopologicalSpace S] [ChartedSpace HalfPlane S] :=
  ↥(boundaryModel.interior S)

private theorem interior_chart_image (p q : SurfaceInterior S)
    (hq : (q : S) ∈ (chartAt HalfPlane (p : S)).source) :
    extChartAt boundaryModel (p : S) (q : S) ∈ interior (extChartAt boundaryModel (p : S)).target :=
  (boundaryModel.isInteriorPoint_iff_of_mem_atlas
    (by norm_num : (∞ : ℕ∞ω) ≠ 0) (chart_mem_atlas HalfPlane (p : S)) hq).mp q.property

private theorem interior_chart_preimage (p : SurfaceInterior S) {y : Plane}
    (hy : y ∈ interior (extChartAt boundaryModel (p : S)).target) :
    boundaryModel.IsInteriorPoint ((extChartAt boundaryModel (p : S)).symm y) := by
  apply (boundaryModel.isInteriorPoint_iff_of_mem_atlas
    (by norm_num : (∞ : ℕ∞ω) ≠ 0) (chart_mem_atlas HalfPlane (p : S))
    ((by simpa only [extChartAt_source] using (extChartAt boundaryModel (p : S)).map_target (interior_subset hy)))).mpr
  change extChartAt boundaryModel (p : S) ((extChartAt boundaryModel (p : S)).symm y) ∈ interior (extChartAt boundaryModel (p : S)).target
  rwa [(extChartAt boundaryModel (p : S)).right_inv (interior_subset hy)]

private def interiorChartInverse (p : SurfaceInterior S) (y : Plane) : SurfaceInterior S := by
  classical
  exact
  if hy : y ∈ interior (extChartAt boundaryModel (p : S)).target then
    ⟨(extChartAt boundaryModel (p : S)).symm y, interior_chart_preimage p hy⟩
  else p

private theorem interiorChartInverse_val (p : SurfaceInterior S) {y : Plane}
    (hy : y ∈ interior (extChartAt boundaryModel (p : S)).target) :
    (interiorChartInverse p y : S) = (extChartAt boundaryModel (p : S)).symm y := by
  simp only [interiorChartInverse, dite_eq_left hy]

/-- Ordinary Euclidean chart on the actual intrinsic interior; no topology or
smooth structure on the original surface is replaced. -/
def interiorChart (p : SurfaceInterior S) : OpenPartialHomeomorph (SurfaceInterior S) Plane where
  toFun q := extChartAt boundaryModel (p : S) (q : S)
  invFun := interiorChartInverse p
  source := Subtype.val ⁻¹' (chartAt HalfPlane (p : S)).source
  target := interior (extChartAt boundaryModel (p : S)).target
  map_source' q hq := interior_chart_image p q hq
  map_target' y hy := by
    rw [mem_preimage, interiorChartInverse_val p hy]
    simpa only [extChartAt_source] using (extChartAt boundaryModel (p : S)).map_target (interior_subset hy)
  left_inv' q hq := by
    apply Subtype.ext
    rw [interiorChartInverse_val p (interior_chart_image p q hq)]
    exact (extChartAt boundaryModel (p : S)).left_inv (by simpa only [extChartAt_source, Set.mem_preimage] using hq)
  right_inv' y hy := by
    rw [interiorChartInverse_val p hy]
    exact (extChartAt boundaryModel (p : S)).right_inv (interior_subset hy)
  open_source := (chartAt HalfPlane (p : S)).open_source.preimage continuous_subtype_val
  open_target := isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt (p : S)).comp
    continuous_subtype_val.continuousOn (fun _ hq => by simpa only [extChartAt_source, Set.mem_preimage] using hq)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_induced_rng.mpr
    have hEq : (fun y : ↥(interior (extChartAt boundaryModel (p : S)).target) =>
        (interiorChartInverse p y : S)) =
        (fun y : ↥(interior (extChartAt boundaryModel (p : S)).target) => (extChartAt boundaryModel (p : S)).symm (y : Plane)) := by
      funext y
      exact interiorChartInverse_val p y.property
    change Continuous (fun y : ↥(interior (extChartAt boundaryModel (p : S)).target) => (interiorChartInverse p y : S))
    rw [hEq]
    exact ((continuousOn_extChartAt_symm (p : S)).mono interior_subset).domRestrict

@[simp] theorem interiorChart_apply (p q : SurfaceInterior S) :
    interiorChart p q = extChartAt boundaryModel (p : S) (q : S) := rfl

@[simp] theorem interiorChart_source (p : SurfaceInterior S) :
    (interiorChart p).source = Subtype.val ⁻¹' (chartAt HalfPlane (p : S)).source := rfl

@[simp] theorem interiorChart_target (p : SurfaceInterior S) :
    (interiorChart p).target = interior (extChartAt boundaryModel (p : S)).target := rfl

theorem interiorChart_symm_val (p : SurfaceInterior S) {y : Plane}
    (hy : y ∈ (interiorChart p).target) :
    ((interiorChart p).symm y : S) = (extChartAt boundaryModel (p : S)).symm y :=
  interiorChartInverse_val p hy

/-- A genuine ordinary-Euclidean atlas on the unchanged interior subtype. -/
instance interiorChartedSpace : ChartedSpace Plane (SurfaceInterior S) where
  atlas := range (interiorChart (S := S))
  chartAt := interiorChart
  mem_chart_source p := mem_chart_source HalfPlane (p : S)
  chart_mem_atlas p := ⟨p, rfl⟩





@[simp] theorem interior_chartAt (p : SurfaceInterior S) : chartAt Plane p = interiorChart p := rfl

/-- Actual Euclidean transitions are restrictions of the original genuine
extended smooth transitions. -/
theorem interiorChart_transition_contDiffOn (p q : SurfaceInterior S) :
    ContDiffOn ℝ ∞ ((interiorChart p).symm.trans (interiorChart q))
      ((interiorChart p).symm.trans (interiorChart q)).source := by
  have h := boundaryModel.contDiffOn_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) (p : S)) (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) (q : S))
  have hsub : ((interiorChart p).symm.trans (interiorChart q)).source ⊆
      (boundaryModel.extendCoordChange (chartAt HalfPlane (p : S))
        (chartAt HalfPlane (q : S))).source := by
    intro y hy
    have hy1 : y ∈ (extChartAt boundaryModel (p : S)).target := interior_subset hy.1
    have hy2 : (extChartAt boundaryModel (p : S)).symm y ∈
        (chartAt HalfPlane (q : S)).source := by
      rw [← interiorChart_symm_val p hy.1]
      exact hy.2
    simpa only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, extChartAt, OpenPartialHomeomorph.extend_source, Set.mem_inter_iff, Set.mem_preimage] using And.intro hy1 hy2
  apply (h.mono hsub).congr
  intro y hy
  simp only [OpenPartialHomeomorph.trans_apply, interiorChart_apply,
    interiorChart_symm_val p hy.1, ModelWithCorners.extendCoordChange,
    PartialEquiv.coe_trans, Function.comp_apply, extChartAt]

/-- Actual C∞ structure for the ordinary Euclidean rechart of intrinsic interior. -/
instance interiorIsManifold : IsManifold ordinaryModel ∞ (SurfaceInterior S) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨q, rfl⟩ := he'
  simpa only [mfld_simps] using interiorChart_transition_contDiffOn p q

/-- The new interior atlas genuinely uses the boundaryless ordinary model. -/
theorem interior_boundary_empty : ordinaryModel.boundary (SurfaceInterior S) = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The interior inclusion is open in the original topology. -/
theorem interior_inclusion_isOpenEmbedding :
    IsOpenEmbedding (Subtype.val : SurfaceInterior S → S) :=
  (boundaryModel.isOpen_interior (by norm_num : (∞ : ℕ∞ω) ≠ 0)).isOpenEmbedding_subtypeVal

/-- In the actual preferred charts the interior inclusion is literally identity
on an actual open Euclidean neighborhood. -/
theorem interior_inclusion_coordinates_eventuallyEq (p : SurfaceInterior S) :
    (fun y : Plane => extChartAt boundaryModel (p : S) ((interiorChart p).symm y : S)) =ᶠ[
      𝓝 (interiorChart p p)] id := by
  have hp : p ∈ (interiorChart p).source := mem_chart_source HalfPlane (p : S)
  filter_upwards [(interiorChart p).open_target.mem_nhds ((interiorChart p).map_source hp)] with y hy
  rw [interiorChart_symm_val p hy]
  exact (extChartAt boundaryModel (p : S)).right_inv (interior_subset hy)

/-- The actual ordinary-model interior inclusion is C∞ into the original
half-plane-model surface, using the proved identity coordinate germ. -/
theorem interior_inclusion_contMDiff :
    ContMDiff ordinaryModel boundaryModel ∞ (Subtype.val : SurfaceInterior S → S) := by
  intro p
  apply contMDiffAt_iff.mpr
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h : ContDiffAt ℝ ∞ (fun y : Plane => extChartAt boundaryModel (p : S) ((interiorChart p).symm y : S)) (interiorChart p p) := (contDiffAt_id : ContDiffAt ℝ ∞ (id : Plane → Plane) (interiorChart p p)).congr_of_eventuallyEq (interior_inclusion_coordinates_eventuallyEq p)
  simpa only [ordinaryModel, extChartAt, interior_chartAt, Function.comp_def, mfld_simps] using h.contDiffWithinAt

/-- Genuine smooth functions on the original surface restrict smoothly to the
ordinary-model intrinsic interior. -/
theorem contMDiff_restrict_interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : S → F} (hf : ContMDiff boundaryModel 𝓘(ℝ, F) ∞ f) :
    ContMDiff ordinaryModel 𝓘(ℝ, F) ∞ (fun p : SurfaceInterior S => f p) :=
  hf.comp interior_inclusion_contMDiff

end KnotHolonomy.Geometry.SurfaceLocalGeometry





