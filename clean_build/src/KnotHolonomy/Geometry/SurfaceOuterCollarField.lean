import KnotHolonomy.Geometry.SurfaceBoundaryAtlas
import KnotHolonomy.Geometry.HalfSpace2Localization
import KnotHolonomy.Geometry.HalfSpace2JetSeries
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Actual normalized inward field for the original relative function

The topology, native half-plane surface and scalar function are unchanged.
A finite actual bump covering of its closed intrinsic boundary constructs a
native smooth tangent section with df(V) = -1 on an actual open boundary
neighbourhood. Local ambient extensions use the actual half-space Seeley map.
Positive-time flows, uniform collars and whole top-strip coverage are later obligations.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
universe u
namespace KnotHolonomy.Geometry.SurfaceOuterCollarField
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction SurfaceRelativeMorse SurfaceBoundaryAtlas
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
variable [IsManifold boundaryModel ∞ S]

/-- Actual differential evaluation on a native tangent section is native smooth. -/
theorem differentialEvaluation_contMDiffOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (V : (p : S) → TangentSpace boundaryModel p) {U : Set S}
    (hV : ContMDiffOn boundaryModel boundaryModel.tangent ∞
      (fun p => (⟨p,V p⟩ : TangentBundle boundaryModel S)) U) :
    ContMDiffOn boundaryModel 𝓘(ℝ) ∞
      (fun p => mvfderiv boundaryModel f p (V p)) U := by
  have hT := f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  have hP := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)
  convert! (hP.comp hT).comp_contMDiffOn hV using 1

/-- The actual fixed normal frame in the original preferred chart centered at c. -/
def chartNormal (c p : S) : TangentSpace boundaryModel p :=
  fixedChartVector (chartAt HalfPlane c) p normalVector

/-- The positive normalizing scalar is the negative actual df on that frame. -/
def normalRate (f : S → ℝ) (c p : S) : ℝ :=
  -mvfderiv boundaryModel f p (chartNormal c p)

/-- Native smoothness of the actual rate on its genuine fixed-chart source. -/
theorem normalRate_contMDiffOn (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : S) :
    ContMDiffOn boundaryModel 𝓘(ℝ) ∞ (normalRate f c) (chartAt HalfPlane c).source := by
  exact (differentialEvaluation_contMDiffOn f (chartNormal c)
    (fixedChartVector_contMDiffOn _ (IsManifold.chart_mem_maximalAtlas c) normalVector)).neg

/-- A genuine open domain where the original fixed frame has positive rate. -/
def goodDomain (f : S → ℝ) (c : S) : Set S :=
  interior ((chartAt HalfPlane c).source ∩ {p | 0 < normalRate f c p})

omit [IsManifold boundaryModel ∞ S] in
theorem goodDomain_isOpen (f : S → ℝ) (c : S) : IsOpen (goodDomain f c) :=
  isOpen_interior

omit [IsManifold boundaryModel ∞ S] in
theorem goodDomain_subset (f : S → ℝ) (c : S) :
    goodDomain f c ⊆ (chartAt HalfPlane c).source ∩ {p | 0 < normalRate f c p} :=
  interior_subset

/-- At every actual boundary point, the original chart has an actual positive neighbourhood. -/
theorem boundary_mem_goodDomain (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) {p : S} (hb : boundaryModel.IsBoundaryPoint p) :
    p ∈ goodDomain f p := by
  have hp := mem_chart_source HalfPlane p
  have hRate : 0 < normalRate f p p := by
    exact neg_pos.mpr (relative_fixed_normal_negative f hBC _
      (IsManifold.chart_mem_maximalAtlas p) hp hb)
  have hCont : ContinuousAt (normalRate f p) p :=
    ((normalRate_contMDiffOn f p).continuousOn p hp).continuousAt
      ((chartAt HalfPlane p).open_source.mem_nhds hp)
  apply mem_interior_iff_mem_nhds.mpr
  exact inter_mem ((chartAt HalfPlane p).open_source.mem_nhds hp)
    (hCont.preimage_mem_nhds (Ioi_mem_nhds hRate))

/-- The genuine local normalized frame; its properties are guarded by goodDomain. -/
def localNormalizedField (f : S → ℝ) (c p : S) : TangentSpace boundaryModel p :=
  (normalRate f c p)⁻¹ • chartNormal c p

theorem localNormalizedField_contMDiffOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : S) :
    ContMDiffOn boundaryModel boundaryModel.tangent ∞
      (fun p => (⟨p,localNormalizedField f c p⟩ : TangentBundle boundaryModel S))
      (goodDomain f c) := by
  have hRate := (normalRate_contMDiffOn f c).mono
    (fun p hp => (goodDomain_subset f c hp).1)
  have hInv := hRate.inv₀ (fun p hp => ne_of_gt (goodDomain_subset f c hp).2)
  exact hInv.smul_section ((fixedChartVector_contMDiffOn _
    (IsManifold.chart_mem_maximalAtlas c) normalVector).mono
      (fun p hp => (goodDomain_subset f c hp).1))

omit [IsManifold boundaryModel ∞ S] in
theorem localNormalizedField_differential
    (f : S → ℝ) (c : S) {p : S} (hp : p ∈ goodDomain f c) :
    mvfderiv boundaryModel f p (localNormalizedField f c p) = -1 := by
  have hn : normalRate f c p ≠ 0 := ne_of_gt (goodDomain_subset f c hp).2
  have hdf : mvfderiv boundaryModel f p (chartNormal c p) = -normalRate f c p := by
    simp only [normalRate,neg_neg]
  simp only [localNormalizedField,map_smul,smul_eq_mul,hdf,mul_neg]
  rw [inv_mul_cancel₀ hn]

variable [T2Space S] [CompactSpace S]

/-- A finite actual inward PoU on the unchanged surface constructs the field.
The open cover is where some actual bump is identically one on a neighbourhood;
the induced partition sums to one there, not only at the boundary itself. -/
theorem exists_normalized_inward_field
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    ∃ (W : Set S) (V : (p : S) → TangentSpace boundaryModel p),
      IsOpen W ∧ boundaryModel.boundary S ⊆ W ∧
      ContMDiff boundaryModel boundaryModel.tangent ∞
        (fun p => (⟨p,V p⟩ : TangentBundle boundaryModel S)) ∧
      (∀ p ∈ W, mvfderiv boundaryModel f p (V p) = -1) := by
  classical
  have hU : ∀ p ∈ boundaryModel.boundary S, goodDomain f p ∈ 𝓝 p := by
    intro p hp
    exact (goodDomain_isOpen f p).mem_nhds (boundary_mem_goodDomain f hBC hp)
  obtain ⟨κ,b,hb⟩ := SmoothBumpCovering.exists_isSubordinate boundaryModel
    (boundaryModel.isClosed_boundary (by norm_num : (∞ : ℕ∞ω) ≠ 0)) hU
  let _ : Fintype κ := b.fintype
  let w := b.toSmoothPartitionOfUnity
  have hwU : ∀ i, tsupport (w i) ⊆ goodDomain f (b.c i) :=
    hb.toSmoothPartitionOfUnity
  let V : (p : S) → TangentSpace boundaryModel p :=
    fun p => ∑ i : κ, w i p • localNormalizedField f (b.c i) p
  have hWeighted : ∀ i, ContMDiff boundaryModel boundaryModel.tangent ∞
      (fun p => (⟨p,w i p • localNormalizedField f (b.c i) p⟩ : TangentBundle boundaryModel S)) := by
    intro i
    exact ContMDiffOn.smul_section_of_tsupport (w i).contMDiff.contMDiffOn
      (goodDomain_isOpen f _) (hwU i) (localNormalizedField_contMDiffOn f _)
  have hV : ContMDiff boundaryModel boundaryModel.tangent ∞
      (fun p => (⟨p,V p⟩ : TangentBundle boundaryModel S)) := by
    simpa only [V] using ContMDiff.sum_section (s := Finset.univ) (fun i _ => hWeighted i)
  let W : Set S := ⋃ i : κ, interior {p : S | b i p = 1}
  have hW : IsOpen W := isOpen_iUnion (fun _ => isOpen_interior)
  have hBW : boundaryModel.boundary S ⊆ W := by
    intro p hp
    exact mem_iUnion.mpr ⟨b.ind p hp, mem_interior_iff_mem_nhds.mpr (b.eventuallyEq_one p hp)⟩
  have hSum : ∀ p ∈ W, ∑ i : κ, w i p = 1 := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have hbi : b i p = 1 := interior_subset (s := {p : S | b i p = 1}) hi
    have hprod : ∏ᶠ j : κ, (1 - b j p) = 0 :=
      finprod_eq_zero (fun j : κ => 1 - b j p) i (by rw [hbi]; exact sub_self 1) (Set.toFinite _)
    have hsum := b.sum_toSmoothPartitionOfUnity_eq p
    rw [finsum_eq_sum_of_fintype,hprod,sub_zero] at hsum
    exact hsum
  refine ⟨W,V,hW,hBW,hV,?_⟩
  intro p hp
  change mvfderiv boundaryModel f p (∑ i : κ, w i p • localNormalizedField f (b.c i) p) = -1
  rw [map_sum]
  calc
    ∑ i : κ, mvfderiv boundaryModel f p (w i p • localNormalizedField f (b.c i) p) =
        ∑ i : κ, -w i p := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hw0 : w i p = 0
      · simp only [hw0,zero_smul,map_zero,neg_zero]
      · have hpt : p ∈ tsupport (w i) := subset_closure hw0
        rw [map_smul,localNormalizedField_differential f _ (hwU i hpt),smul_eq_mul,mul_neg_one]
    _ = -1 := by rw [Finset.sum_neg_distrib,hSum p hp]

/-- The actual open neighbourhood produced by the finite original-surface PoU. -/
def normalizationNeighborhood (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) : Set S :=
  (exists_normalized_inward_field f hBC).choose

/-- The actual global native smooth field produced with that same neighbourhood. -/
def normalizedInwardField (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) : (p : S) → TangentSpace boundaryModel p :=
  (exists_normalized_inward_field f hBC).choose_spec.choose

theorem normalizedInwardField_contMDiff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    ContMDiff boundaryModel boundaryModel.tangent ∞
      (fun p => (⟨p,normalizedInwardField f hBC p⟩ : TangentBundle boundaryModel S)) :=
  (exists_normalized_inward_field f hBC).choose_spec.choose_spec.2.2.1

theorem normalizationNeighborhood_spec
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    IsOpen (normalizationNeighborhood f hBC) ∧
    boundaryModel.boundary S ⊆ normalizationNeighborhood f hBC ∧
    ∀ p ∈ normalizationNeighborhood f hBC,
      mvfderiv boundaryModel f p (normalizedInwardField f hBC p) = -1 := by
  have h := (exists_normalized_inward_field f hBC).choose_spec.choose_spec
  exact ⟨h.1,h.2.1,h.2.2.2⟩

omit [T2Space S] [CompactSpace S] in
/-- Original df negativity forces genuine inward normal in every actual maximal chart. -/
theorem relative_chart_normal_pos_of_differential_neg
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S}
    (hp : p ∈ e.source) (hb : boundaryModel.IsBoundaryPoint p)
    (v : TangentSpace boundaryModel p) (hv : mvfderiv boundaryModel f p v < 0) :
    0 < mvfderiv boundaryModel (e.extend boundaryModel) p v 0 := by
  let w := tangentSpaceCastModel boundaryModel p v
  have hw : 0 < w 0 := by
    have hd : mvfderiv boundaryModel f p v =
        w 0 * mvfderiv boundaryModel f p (chartTangent p normalVector) := by
      conv_lhs => rw [tangent_eq_preferred_coordinates p v]
      simp only [map_add,map_smul,smul_eq_mul,relative_preferred_tangent_zero f hBC hb,mul_zero,add_zero]
      rfl
    have hn := hBC.2.2 p hb
    rw [hd] at hv
    nlinarith
  obtain ⟨ha,ht,_⟩ := transition_at_boundary_point (chartAt HalfPlane p) e
    (IsManifold.chart_mem_maximalAtlas p) he (mem_chart_source HalfPlane p) hp hb
  change 0 < transitionDerivative (chartAt HalfPlane p) e (extChartAt boundaryModel p p) normalVector 0 at ha
  change transitionDerivative (chartAt HalfPlane p) e (extChartAt boundaryModel p p) tangentVector 0 = 0 at ht
  rw [fixedChart_mvfderiv e he hp]
  change 0 < transitionDerivative (chartAt HalfPlane p) e (extChartAt boundaryModel p p) w 0
  rw [linearMap_normal_coordinates,ht,mul_zero,add_zero]
  exact mul_pos hw ha

theorem normalizedInwardField_chart_normal_pos
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S}
    (hp : p ∈ e.source) (hb : boundaryModel.IsBoundaryPoint p) :
    0 < mvfderiv boundaryModel (e.extend boundaryModel) p
      (normalizedInwardField f hBC p) 0 := by
  apply relative_chart_normal_pos_of_differential_neg f hBC e he hp hb
  rw [(normalizationNeighborhood_spec f hBC).2.2 p ((normalizationNeighborhood_spec f hBC).2.1 hb)]
  norm_num


/-- The actual fixed-chart vector coordinates, with inverse evaluation guarded by its target. -/
def chartCoordinateField (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (e : OpenPartialHomeomorph S HalfPlane) (x : Plane) : Plane :=
  let q := (e.extend boundaryModel).symm x
  mvfderiv boundaryModel (e.extend boundaryModel) q (normalizedInwardField f hBC q)

/-- Actual chart coordinates of the global section are smooth on the full real chart source. -/
theorem chartFieldOnSurface_contMDiffOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    ContMDiffOn boundaryModel ordinaryModel ∞
      (fun q => mvfderiv boundaryModel (e.extend boundaryModel) q
        (normalizedInwardField f hBC q)) e.source := by
  have hE := e.contMDiffOn_extend he
  have hT := hE.contMDiffOn_tangentMapWithin (m := ∞) (by simp) e.open_source.uniqueMDiffOn
  have hInput := (normalizedInwardField_contMDiff f hBC).contMDiffOn (s := e.source)
  have hMaps : MapsTo (fun q => (⟨q,normalizedInwardField f hBC q⟩ : TangentBundle boundaryModel S))
      e.source (Bundle.TotalSpace.proj ⁻¹' e.source) := fun q hq => hq
  have hD := hT.comp hInput hMaps
  have hP := (contMDiff_snd_tangentBundle_modelSpace Plane ordinaryModel (n := ∞)).comp_contMDiffOn hD
  apply hP.congr
  intro q hq
  have hd := (e.contMDiffAt_extend he hq).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hEq := mfderivWithin_eq_mfderiv (e.open_source.uniqueMDiffOn q hq) hd
  change (mfderiv boundaryModel ordinaryModel (e.extend boundaryModel) q)
    (normalizedInwardField f hBC q) =
      (mfderivWithin boundaryModel ordinaryModel (e.extend boundaryModel) e.source q)
        (normalizedInwardField f hBC q)
  rw [hEq]

/-- Native smoothness becomes actual ordinary C∞ within the full relative extended target. -/
theorem chartCoordinateField_contDiffOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    ContDiffOn ℝ ∞ (chartCoordinateField f hBC e) (e.extend boundaryModel).target := by
  have hMaps : MapsTo (e.extend boundaryModel).symm (e.extend boundaryModel).target e.source := by
    intro x hx
    simpa only [OpenPartialHomeomorph.extend_source] using (e.extend boundaryModel).map_target hx
  exact ((chartFieldOnSurface_contMDiffOn f hBC e he).comp
    (fixedChart_inverse_contMDiffOn e he) hMaps).contDiffOn

/-- Actual chart roundtrip gives literal coordinate equality on the whole source. -/
theorem chartCoordinateField_apply
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S HalfPlane) {q : S} (hq : q ∈ e.source) :
    chartCoordinateField f hBC e (e.extend boundaryModel q) =
      mvfderiv boundaryModel (e.extend boundaryModel) q (normalizedInwardField f hBC q) := by
  have hi : (e.extend boundaryModel).symm (e.extend boundaryModel q) = q :=
    (e.extend boundaryModel).left_inv
      (by simpa only [OpenPartialHomeomorph.extend_source] using hq)
  change mvfderiv boundaryModel (e.extend boundaryModel)
    ((e.extend boundaryModel).symm (e.extend boundaryModel q))
    (normalizedInwardField f hBC ((e.extend boundaryModel).symm (e.extend boundaryModel q))) = _
  rw [hi]

section EuclideanAdapter
omit [TopologicalSpace S] [ChartedSpace HalfPlane S] [IsManifold boundaryModel ∞ S]
  [T2Space S] [CompactSpace S]

/-- The actual Euclidean four-space used by the frozen half-space extension theorem. -/
abbrev AmbientFour := KnotHolonomy.Dots.SharedGeometry.E4

/-- Literal Euclidean L² lift, not a raw Pi-norm identification. -/
def planeLift : Plane →L[ℝ] AmbientFour :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (EuclideanSpace.single (0 : Fin 4) 1) +
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (EuclideanSpace.single (1 : Fin 4) 1)

/-- Literal Euclidean L² first-two-coordinate projection. -/
def planeProjection : AmbientFour →L[ℝ] Plane :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).smulRight normalVector +
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1).smulRight tangentVector

@[simp] theorem planeLift_apply_zero (x : Plane) : planeLift x 0 = x 0 := by
  simp [planeLift]
@[simp] theorem planeLift_apply_one (x : Plane) : planeLift x 1 = x 1 := by
  simp [planeLift]
@[simp] theorem planeLift_apply_two (x : Plane) : planeLift x 2 = 0 := by
  simp [planeLift]
@[simp] theorem planeLift_apply_three (x : Plane) : planeLift x 3 = 0 := by
  simp [planeLift]

@[simp] theorem planeProjection_apply_zero (x : AmbientFour) : planeProjection x 0 = x 0 := by
  simp [planeProjection]
@[simp] theorem planeProjection_apply_one (x : AmbientFour) : planeProjection x 1 = x 1 := by
  simp [planeProjection]

/-- Exact coordinate adapter identity, proved in the genuine Euclidean normed types. -/
theorem planeProjection_planeLift (x : Plane) : planeProjection (planeLift x) = x := by
  ext i
  fin_cases i <;> simp

/-- The frozen compact localization and actual global Seeley sum give an E2-valued extension.
Only the real open neighbourhood and within-halfspace smooth map are inputs. -/
theorem exists_local_plane_extension (g : Plane → Plane) (V : Set Plane) (hV : IsOpen V)
    (x : Plane) (hx : x ∈ V ∩ range boundaryModel)
    (hg : ContDiffOn ℝ ∞ g (V ∩ range boundaryModel)) :
    ∃ (U : Set Plane) (F : Plane → Plane), IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧
      ContDiff ℝ ∞ F ∧ EqOn F g (U ∩ range boundaryModel) := by
  have hLift : ContDiffOn ℝ ∞ (fun y => planeLift (g y)) (V ∩ HalfSpace2CompactJets.H) :=
    planeLift.contDiff.comp_contDiffOn hg
  obtain ⟨g₀,hg₀,_,hs,U,hU,hxU,hUV,hEq⟩ :=
    HalfSpace2Localization.exists_compact_halfspace_localization (fun y => planeLift (g y))
      V hV x hx hLift
  obtain ⟨F₄,hF₄,hExt⟩ := HalfSpace2JetSeries.exists_global_smooth_extension_on_halfSpace g₀ hg₀ hs
  refine ⟨U,fun y => planeProjection (F₄ y),hU,hxU,hUV,
    planeProjection.contDiff.comp hF₄,?_⟩
  intro y hy
  change planeProjection (F₄ y) = g y
  rw [hExt hy.2,hEq hy,planeProjection_planeLift]

end EuclideanAdapter

omit [ChartedSpace HalfPlane S] [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The actual relative extended target contains a genuine ambient-open halfspace patch. -/
theorem exists_chart_target_window (e : OpenPartialHomeomorph S HalfPlane)
    {p : S} (hp : p ∈ e.source) :
    ∃ U : Set Plane, IsOpen U ∧ e.extend boundaryModel p ∈ U ∧
      U ∩ range boundaryModel ⊆ (e.extend boundaryModel).target := by
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (e.extend_target_mem_nhdsWithin (I := boundaryModel) hp)
  obtain ⟨U,hUV,hU,hpU⟩ := mem_nhds_iff.mp hV
  exact ⟨U,hU,hpU,fun x hx => hsub ⟨hUV hx.1,hx.2⟩⟩

/-- A generated global C∞ ambient chart field agrees on a whole genuine relative patch.
All source points and all boundary parameters in the patch retain their actual field/sign. -/
theorem exists_chart_ambient_extension
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S} (hp : p ∈ e.source) :
    ∃ (U : Set Plane) (F : Plane → Plane),
      IsOpen U ∧ e.extend boundaryModel p ∈ U ∧
      U ∩ range boundaryModel ⊆ (e.extend boundaryModel).target ∧
      ContDiff ℝ ∞ F ∧ EqOn F (chartCoordinateField f hBC e) (U ∩ range boundaryModel) ∧
      (∀ q ∈ e.source, e.extend boundaryModel q ∈ U →
        F (e.extend boundaryModel q) =
          mvfderiv boundaryModel (e.extend boundaryModel) q (normalizedInwardField f hBC q)) ∧
      (∀ q ∈ e.source, boundaryModel.IsBoundaryPoint q → e.extend boundaryModel q ∈ U →
        0 < F (e.extend boundaryModel q) 0) := by
  obtain ⟨V,hV,hpV,hVT⟩ := exists_chart_target_window e hp
  have hpH : e.extend boundaryModel p ∈ range boundaryModel := by
    exact mem_range_self (e p)
  obtain ⟨U,F,hU,hpU,hUV,hF,hEq⟩ := exists_local_plane_extension (chartCoordinateField f hBC e)
    V hV (e.extend boundaryModel p) ⟨hpV,hpH⟩
    ((chartCoordinateField_contDiffOn f hBC e he).mono hVT)
  have hLiteral : ∀ q ∈ e.source, e.extend boundaryModel q ∈ U →
      F (e.extend boundaryModel q) =
        mvfderiv boundaryModel (e.extend boundaryModel) q (normalizedInwardField f hBC q) := by
    intro q hq hqU
    rw [hEq ⟨hqU,mem_range_self (e q)⟩,chartCoordinateField_apply f hBC e hq]
  refine ⟨U,F,hU,hpU,fun x hx => hVT ⟨hUV hx.1,hx.2⟩,hF,hEq,hLiteral,?_⟩
  intro q hq hb hqU
  rw [hLiteral q hq hqU]
  exact normalizedInwardField_chart_normal_pos f hBC e he hq hb


/-- At an actual boundary point, shrink the generated extension to an actual ambient-open
strict-inward patch. Every original surface point in it also lies in the generated df=-1
neighbourhood; both guards hold on the whole patch, not merely at its center. -/
theorem exists_boundary_chart_ambient_extension
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S}
    (hp : p ∈ e.source) (hb : boundaryModel.IsBoundaryPoint p) :
    ∃ (U : Set Plane) (F : Plane → Plane),
      IsOpen U ∧ e.extend boundaryModel p ∈ U ∧
      U ∩ range boundaryModel ⊆ (e.extend boundaryModel).target ∧
      ContDiff ℝ ∞ F ∧ EqOn F (chartCoordinateField f hBC e) (U ∩ range boundaryModel) ∧
      (∀ q ∈ e.source, e.extend boundaryModel q ∈ U →
        q ∈ normalizationNeighborhood f hBC ∧
        F (e.extend boundaryModel q) =
          mvfderiv boundaryModel (e.extend boundaryModel) q (normalizedInwardField f hBC q) ∧
        mvfderiv boundaryModel f q (normalizedInwardField f hBC q) = -1) ∧
      (∀ x ∈ U, 0 < F x 0) := by
  obtain ⟨V,F,hV,hpV,hVT,hF,hEq,hLiteral,hInward⟩ := exists_chart_ambient_extension f hBC e he hp
  have hxPos : 0 < F (e.extend boundaryModel p) 0 := hInward p hp hb hpV
  have hpW := (normalizationNeighborhood_spec f hBC).2.1 hb
  have hRound : (e.extend boundaryModel).symm (e.extend boundaryModel p) = p :=
    (e.extend boundaryModel).left_inv (by simpa only [OpenPartialHomeomorph.extend_source] using hp)
  have hWNhds : normalizationNeighborhood f hBC ∈
      𝓝 ((e.extend boundaryModel).symm (e.extend boundaryModel p)) := by
    rw [hRound]
    exact (normalizationNeighborhood_spec f hBC).1.mem_nhds hpW
  have hPre := (e.continuousAt_extend_symm (I := boundaryModel) hp).preimage_mem_nhds hWNhds
  obtain ⟨O,hOW,hO,hpO⟩ := mem_nhds_iff.mp hPre
  let P : Set Plane := {x | 0 < F x 0}
  have hP : IsOpen P := isOpen_lt continuous_const (normalCoordinate.continuous.comp hF.continuous)
  let U := V ∩ O ∩ P
  have hUV : U ⊆ V := fun x hx => hx.1.1
  refine ⟨U,F,(hV.inter hO).inter hP,⟨⟨hpV,hpO⟩,hxPos⟩,
    fun x hx => hVT ⟨hUV hx.1,hx.2⟩,hF,
    hEq.mono (inter_subset_inter_left _ hUV),?_,fun x hx => hx.2⟩
  intro q hq hqU
  have hqW : q ∈ normalizationNeighborhood f hBC := by
    have hqPre := hOW hqU.1.2
    change (e.extend boundaryModel).symm (e.extend boundaryModel q) ∈ normalizationNeighborhood f hBC at hqPre
    rwa [(e.extend boundaryModel).left_inv (by simpa only [OpenPartialHomeomorph.extend_source] using hq)] at hqPre
  exact ⟨hqW,hLiteral q hq (hUV hqU),(normalizationNeighborhood_spec f hBC).2.2 q hqW⟩

/-- The field is genuinely nonzero throughout its entire actual normalization neighbourhood. -/
theorem normalizedInwardField_ne_zero
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    {p : S} (hp : p ∈ normalizationNeighborhood f hBC) :
    normalizedInwardField f hBC p ≠ 0 := by
  intro hz
  have hd := (normalizationNeighborhood_spec f hBC).2.2 p hp
  rw [hz,map_zero] at hd
  norm_num at hd

/-- Empty actual carriers require no chosen base point or Nonempty assumption. -/
theorem normalizationNeighborhood_eq_empty_of_isEmpty [IsEmpty S]
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    normalizationNeighborhood f hBC = ∅ := by
  ext p
  exact isEmptyElim p


/-- Actual generated boundary parameters retain native smooth dependence of the entire section. -/
theorem normalizedInwardField_boundary_contMDiff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    letI := nativeBoundaryChartedSpace (S := S)
    ContMDiff 𝓘(ℝ) boundaryModel.tangent ∞
      (fun q : Boundary (S := S) =>
        (⟨q.1,normalizedInwardField f hBC q.1⟩ : TangentBundle boundaryModel S)) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  exact (normalizedInwardField_contMDiff f hBC).comp native_boundary_inclusion_contMDiff

/-- Actual fixed-chart vector coordinates are jointly native smooth for all boundary parameters
in the full preimage of the original chart source, with no fabricated boundary atlas. -/
theorem chartField_boundary_contMDiffOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    letI := nativeBoundaryChartedSpace (S := S)
    ContMDiffOn 𝓘(ℝ) ordinaryModel ∞
      (fun q : Boundary (S := S) => mvfderiv boundaryModel (e.extend boundaryModel) q.1
        (normalizedInwardField f hBC q.1))
      ((Subtype.val : Boundary (S := S) → S) ⁻¹' e.source) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  exact (chartFieldOnSurface_contMDiffOn f hBC e he).comp
    native_boundary_inclusion_contMDiff.contMDiffOn (fun _ hq => hq)

end KnotHolonomy.Geometry.SurfaceOuterCollarField
