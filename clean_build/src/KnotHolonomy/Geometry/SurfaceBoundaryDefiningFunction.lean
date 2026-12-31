import KnotHolonomy.Geometry.SurfaceLocalGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# A genuine smooth boundary defining function

On an arbitrary compact Hausdorff smooth half-plane manifold, a finite actual
smooth partition of unity glues chart normal coordinates. No orientation,
connectedness, collar, genus or homology hypothesis is used.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v
namespace KnotHolonomy.Geometry.SurfaceBoundaryDefiningFunction
open SurfaceLocalGeometry
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]

/-- The literal normal coordinate of an actual preferred extended chart. -/
def chartNormal (c : S) (p : S) : ℝ := normalCoordinate (extChartAt boundaryModel c p)

theorem chartNormal_nonneg (c p : S) : 0 ≤ chartNormal c p := by
  exact ((chartAt HalfPlane c) p).property

variable [IsManifold boundaryModel ∞ S]

theorem chartNormal_contMDiffAt (c : S) {p : S}
    (hp : p ∈ (chartAt HalfPlane c).source) :
    ContMDiffAt boundaryModel 𝓘(ℝ, ℝ) ∞ (chartNormal c) p := by
  exact normalCoordinate.contDiff.contMDiff.contMDiffAt.comp p
    (contMDiffAt_extChartAt' (I := boundaryModel) (n := ∞) hp)

theorem chartNormal_zero_iff (c : S) {p : S}
    (hp : p ∈ (chartAt HalfPlane c).source) :
    chartNormal c p = 0 ↔ boundaryModel.IsBoundaryPoint p := by
  exact (maximalChart_boundary_iff _ (IsManifold.chart_mem_maximalAtlas c) hp).symm

omit [IsManifold boundaryModel ∞ S] in
/-- The base of the inverse-chart differential is genuinely the original point. -/
theorem preferredChart_inverse_at_base (p : S) :
    (extChartAt boundaryModel p).symm (extChartAt boundaryModel p p) = p :=
  (extChartAt boundaryModel p).left_inv (mem_extChartAt_source p)

/-- The actual inverse preferred-chart differential transports a Euclidean vector
into the genuine tangent space. Its domain derivative is within the half-plane. -/
def chartTangent (p : S) (v : Plane) : TangentSpace boundaryModel p :=
  mfderivWithin ordinaryModel boundaryModel (extChartAt boundaryModel p).symm
    (range boundaryModel) (extChartAt boundaryModel p p)
    ((NormedSpace.fromTangentSpace (extChartAt boundaryModel p p)).symm v)

/-- The preferred chart is its own tangent coordinate frame, as proved by the
actual chart/inverse chain rule on the genuine unique-differential half-plane. -/
theorem chartTangent_coordinates (p : S) (v : Plane) :
    tangentSpaceCastModel boundaryModel p (chartTangent p v) = v := by
  rw [chartTangent, mfderivWithin_range_extChartAt_symm]
  rfl

/-- The mathematical coordinate identification is the actual preferred-chart
vector-valued differential, proved equal to the technical model cast. -/
theorem preferredChart_mvfderiv (p : S) :
    mvfderiv boundaryModel (extChartAt boundaryModel p) p =
      (tangentSpaceCastModel boundaryModel p).toContinuousLinearMap := by
  rw [mvfderiv, mfderiv_extChartAt_self]
  ext v
  rfl

/-- The genuine inverse-chart tangent has precisely the chosen Euclidean
coordinates under the actual forward-chart differential. -/
theorem chartTangent_chart_differential (p : S) (v : Plane) :
    mvfderiv boundaryModel (extChartAt boundaryModel p) p (chartTangent p v) = v := by
  rw [preferredChart_mvfderiv]
  exact chartTangent_coordinates p v

/-- The chart normal differential is the normal row of the actual extended
transition, with the real tangent-space identification made explicit. -/
theorem chartNormal_mvfderiv (c : S) {p : S}
    (hp : p ∈ (chartAt HalfPlane c).source) :
    mvfderiv boundaryModel (chartNormal c) p =
      normalCoordinate ∘L transitionDerivative (chartAt HalfPlane p) (chartAt HalfPlane c)
        (extChartAt boundaryModel p p) ∘L mvfderiv boundaryModel (extChartAt boundaryModel p) p := by
  rw [preferredChart_mvfderiv]
  have hx : extChartAt boundaryModel p p ∈
      (boundaryModel.extendCoordChange (chartAt HalfPlane p) (chartAt HalfPlane c)).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p, ⟨mem_chart_source HalfPlane p, hp⟩, rfl⟩
  have hF := ((boundaryModel.contDiffOn_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas c)
    (extChartAt boundaryModel p p) hx).differentiableWithinAt
      (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt
  have hN := normalCoordinate.hasFDerivAt.comp_hasFDerivWithinAt
    (extChartAt boundaryModel p p) hF
  have hR := hN.mono_of_mem_nhdsWithin
    (boundaryModel.extendCoordChange_source_mem_nhdsWithin hx)
  have hD := hR.fderivWithin (boundaryModel.uniqueDiffOn.uniqueDiffWithinAt
    (mem_range_self ((chartAt HalfPlane p) p)))
  rw [(chartNormal_contMDiffAt c hp).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0) |>.mvfderiv]
  have hw : writtenInExtChartAt boundaryModel 𝓘(ℝ, ℝ) p (chartNormal c) =
      normalCoordinate ∘ boundaryModel.extendCoordChange
        (chartAt HalfPlane p) (chartAt HalfPlane c) := by
    funext x
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      chartNormal, ModelWithCorners.extendCoordChange,
      PartialEquiv.coe_trans, Function.comp_apply]
    rfl
  ext v
  change fderivWithin ℝ (writtenInExtChartAt boundaryModel 𝓘(ℝ, ℝ) p (chartNormal c))
      (range boundaryModel) (extChartAt boundaryModel p p)
      (tangentSpaceCastModel boundaryModel p v) = _
  rw [hw, hD]
  rfl

/-- Every actual chart normal is strictly increasing on the genuine preferred
inward tangent, and its tangential-to-normal derivative vanishes at boundary. -/
theorem chartNormal_boundary_differential (c : S) {p : S}
    (hp : p ∈ (chartAt HalfPlane c).source) (hb : boundaryModel.IsBoundaryPoint p) :
    0 < mvfderiv boundaryModel (chartNormal c) p (chartTangent p normalVector) ∧
      mvfderiv boundaryModel (chartNormal c) p (chartTangent p tangentVector) = 0 := by
  rw [chartNormal_mvfderiv c hp]
  simp only [ContinuousLinearMap.comp_apply, chartTangent_chart_differential, normalCoordinate_apply]
  exact (transition_at_boundary_point _ _ (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.chart_mem_maximalAtlas c) (mem_chart_source HalfPlane p) hp hb).imp_right
      (fun h => h.1)

variable {ι : Type v}

/-- The actual chartwise product; outside the partition support it vanishes
locally, even though the total chart normal need not be smooth there. -/
def weightedChartNormal (w : SmoothPartitionOfUnity ι boundaryModel S)
    (c : ι → S) (i : ι) (p : S) : ℝ := w i p * chartNormal (c i) p

omit [IsManifold boundaryModel ∞ S] in
theorem weightedChartNormal_eventuallyEq_zero
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S) (i : ι) {p : S}
    (hp : p ∉ tsupport (w i)) : weightedChartNormal w c i =ᶠ[𝓝 p] 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.mp hp
  filter_upwards [h] with q hq
  simp [weightedChartNormal, hq]

omit [IsManifold boundaryModel ∞ S] in
theorem weightedChartNormal_outside_chart
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S)
    (hc : w.IsSubordinate (fun i => (chartAt HalfPlane (c i)).source))
    (i : ι) {p : S} (hp : p ∉ (chartAt HalfPlane (c i)).source) :
    weightedChartNormal w c i =ᶠ[𝓝 p] 0 :=
  weightedChartNormal_eventuallyEq_zero w c i (fun h => hp (hc i h))

theorem weightedChartNormal_contMDiff
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S)
    (hc : w.IsSubordinate (fun i => (chartAt HalfPlane (c i)).source)) (i : ι) :
    ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ (weightedChartNormal w c i) := by
  change ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ (fun p => w i p * chartNormal (c i) p)
  simpa only [smul_eq_mul] using
    w.contMDiff_smul (fun p hp => chartNormal_contMDiffAt (c i) (hc i hp))

omit [IsManifold boundaryModel ∞ S] in
theorem weightedChartNormal_nonneg
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S) (i : ι) (p : S) :
    0 ≤ weightedChartNormal w c i p :=
  mul_nonneg (w.nonneg i p) (chartNormal_nonneg (c i) p)

/-- The product-rule cross derivative really vanishes at boundary. Off the
actual topological support the whole product has a zero neighborhood germ. -/
theorem weightedChartNormal_boundary_mvfderiv
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S)
    (hc : w.IsSubordinate (fun i => (chartAt HalfPlane (c i)).source))
    (i : ι) {p : S} (hb : boundaryModel.IsBoundaryPoint p) :
    mvfderiv boundaryModel (weightedChartNormal w c i) p =
      w i p • mvfderiv boundaryModel (chartNormal (c i)) p := by
  by_cases hp : p ∈ tsupport (w i)
  · have hs := hc i hp
    have hn : chartNormal (c i) p = 0 := (chartNormal_zero_iff (c i) hs).mpr hb
    change mvfderiv boundaryModel (fun q => w i q * chartNormal (c i) q) p = _
    rw [mvfderiv_fun_mul
      ((w i).contMDiff.contMDiffAt.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      ((chartNormal_contMDiffAt (c i) hs).mdifferentiableAt
        (by norm_num : (∞ : ℕ∞ω) ≠ 0)), hn, zero_smul, add_zero]
  · have he := weightedChartNormal_eventuallyEq_zero w c i hp
    have hw : w i p = 0 := by
      exact notMem_tsupport_iff_eventuallyEq.mp hp |>.eq_of_nhds
    simp only [hw, zero_smul, mvfderiv]
    rw [he.mfderiv_eq]
    have hz : mfderiv boundaryModel 𝓘(ℝ, ℝ) (0 : S → ℝ) p = 0 := mfderiv_const
    rw [hz]
    simp only [ContinuousLinearMap.comp_zero]

/-- A nonnegative weighted inward covector, strictly positive when its
weight is positive; its tangential component is zero. -/
theorem weightedChartNormal_boundary_differential
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S)
    (hc : w.IsSubordinate (fun i => (chartAt HalfPlane (c i)).source))
    (i : ι) {p : S} (hb : boundaryModel.IsBoundaryPoint p) :
    0 ≤ mvfderiv boundaryModel (weightedChartNormal w c i) p (chartTangent p normalVector) ∧
    (0 < w i p → 0 < mvfderiv boundaryModel (weightedChartNormal w c i) p
      (chartTangent p normalVector)) ∧
    mvfderiv boundaryModel (weightedChartNormal w c i) p (chartTangent p tangentVector) = 0 := by
  rw [weightedChartNormal_boundary_mvfderiv w c hc i hb]
  simp only [smul_apply, smul_eq_mul]
  by_cases hp : p ∈ tsupport (w i)
  · obtain ⟨hn, ht⟩ := chartNormal_boundary_differential (c i) (hc i hp) hb
    exact ⟨mul_nonneg (w.nonneg i p) hn.le, fun hw => mul_pos hw hn, by rw [ht, mul_zero]⟩
  · have hw : w i p = 0 := notMem_tsupport_iff_eventuallyEq.mp hp |>.eq_of_nhds
    simp [hw]

variable [Fintype ι]

/-- The finite sum of the actual chartwise products. -/
def gluedNormal (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S) (p : S) : ℝ :=
  ∑ i, weightedChartNormal w c i p

theorem gluedNormal_contMDiff
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S)
    (hc : w.IsSubordinate (fun i => (chartAt HalfPlane (c i)).source)) :
    ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ (gluedNormal w c) :=
  ContMDiff.sum (fun i _ => weightedChartNormal_contMDiff w c hc i)

omit [IsManifold boundaryModel ∞ S] in
theorem gluedNormal_nonneg
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S) (p : S) :
    0 ≤ gluedNormal w c p :=
  Finset.sum_nonneg (fun i _ => weightedChartNormal_nonneg w c i p)

theorem gluedNormal_zero_iff
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S)
    (hc : w.IsSubordinate (fun i => (chartAt HalfPlane (c i)).source)) (p : S) :
    gluedNormal w c p = 0 ↔ boundaryModel.IsBoundaryPoint p := by
  classical
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := w.exists_pos_of_mem (mem_univ p)
    have hs : p ∈ (chartAt HalfPlane (c i)).source :=
      hc i (subset_closure (show p ∈ support (w i) from hi.ne'))
    have hterm : weightedChartNormal w c i p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => weightedChartNormal_nonneg w c j p)).mp hz i (Finset.mem_univ i)
    have hn : chartNormal (c i) p = 0 := (mul_eq_zero.mp hterm).resolve_left hi.ne'
    exact (chartNormal_zero_iff (c i) hs).mp hn
  · intro hb
    apply Finset.sum_eq_zero
    intro i _
    by_cases hw : w i p = 0
    · simp [weightedChartNormal, hw]
    · have hs := hc i (subset_closure (show p ∈ support (w i) from hw))
      simp [weightedChartNormal, (chartNormal_zero_iff (c i) hs).mpr hb]

omit [IsManifold boundaryModel ∞ S] [Fintype ι] in
/-- Finite differentiation in the genuine tangent space, using the canonical
identification only for the scalar target. -/
theorem mvfderiv_finsetSum {a : ι → S → ℝ} (t : Finset ι) {p : S}
    (ha : ∀ i ∈ t, MDifferentiableAt boundaryModel 𝓘(ℝ, ℝ) (a i) p) :
    mvfderiv boundaryModel (fun q => ∑ i ∈ t, a i q) p =
      ∑ i ∈ t, mvfderiv boundaryModel (a i) p := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : MDifferentiableAt boundaryModel 𝓘(ℝ, ℝ) (fun q => ∑ j ∈ t, a j q) p := by
      simpa only [Finset.sum_fn] using
        (MDifferentiableAt.sum (fun j hj => ha j (Finset.mem_insert_of_mem hj)))
    rw [mvfderiv_fun_add (ha i (Finset.mem_insert_self i t)) hs,
      ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))]

theorem gluedNormal_boundary_mvfderiv
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S)
    (hc : w.IsSubordinate (fun i => (chartAt HalfPlane (c i)).source))
    {p : S} (hb : boundaryModel.IsBoundaryPoint p) :
    mvfderiv boundaryModel (gluedNormal w c) p =
      ∑ i, w i p • mvfderiv boundaryModel (chartNormal (c i)) p := by
  change mvfderiv boundaryModel (fun q => ∑ i, weightedChartNormal w c i q) p = _
  rw [mvfderiv_finsetSum _
    (fun i _ => (weightedChartNormal_contMDiff w c hc i).contMDiffAt.mdifferentiableAt
      (by norm_num : (∞ : ℕ∞ω) ≠ 0))]
  exact Finset.sum_congr rfl (fun i _ => weightedChartNormal_boundary_mvfderiv w c hc i hb)

theorem gluedNormal_boundary_differential
    (w : SmoothPartitionOfUnity ι boundaryModel S) (c : ι → S)
    (hc : w.IsSubordinate (fun i => (chartAt HalfPlane (c i)).source))
    {p : S} (hb : boundaryModel.IsBoundaryPoint p) :
    0 < mvfderiv boundaryModel (gluedNormal w c) p (chartTangent p normalVector) ∧
      mvfderiv boundaryModel (gluedNormal w c) p (chartTangent p tangentVector) = 0 := by
  have he : mvfderiv boundaryModel (gluedNormal w c) p =
      ∑ i, mvfderiv boundaryModel (weightedChartNormal w c i) p := by
    exact mvfderiv_finsetSum _ (fun i _ =>
      (weightedChartNormal_contMDiff w c hc i).contMDiffAt.mdifferentiableAt
        (by norm_num : (∞ : ℕ∞ω) ≠ 0))
  rw [he]
  simp only [sum_apply]
  obtain ⟨i, hi⟩ := w.exists_pos_of_mem (mem_univ p)
  constructor
  · exact Finset.sum_pos' (fun j _ =>
      (weightedChartNormal_boundary_differential w c hc j hb).1)
        ⟨i, Finset.mem_univ i, (weightedChartNormal_boundary_differential w c hc i hb).2.1 hi⟩
  · exact Finset.sum_eq_zero (fun j _ =>
      (weightedChartNormal_boundary_differential w c hc j hb).2.2)

omit [Fintype ι] in
/-- The fixed-chart representative of the actual derivative equals the actual
vector-valued differential evaluated on the inverse-chart tangent. -/
theorem fixedDerivative_at_base_apply (f : S → ℝ) (p : S) (v : Plane) :
    inTangentCoordinates boundaryModel 𝓘(ℝ, ℝ) id f
      (mfderiv boundaryModel 𝓘(ℝ, ℝ) f) p p v =
        mvfderiv boundaryModel f p (chartTangent p v) := by
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, id_eq]
  rw [TangentBundle.symmL_trivializationAt (I := boundaryModel) (mem_chart_source HalfPlane p)]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt
    (I := 𝓘(ℝ, ℝ)) (mem_chart_source ℝ (f p)), mfderiv_extChartAt_self]
  rfl

omit [Fintype ι] in
/-- Continuity is asserted in one fixed actual tangent trivialization. A
positive inward derivative therefore gives a real neighborhood of noncritical
points, without claiming continuity of derivatives in changing preferred charts. -/
theorem noncritical_mem_nhds {f : S → ℝ}
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) {p : S}
    (hp : 0 < mvfderiv boundaryModel f p (chartTangent p normalVector)) :
    {q : S | mfderiv boundaryModel 𝓘(ℝ, ℝ) f q ≠ 0} ∈ 𝓝 p := by
  have hc := ((hf.contMDiffAt (x := p)).mfderiv_const
    (m := 0) (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousAt
  have hv : 0 < inTangentCoordinates boundaryModel 𝓘(ℝ, ℝ) id f
      (mfderiv boundaryModel 𝓘(ℝ, ℝ) f) p p normalVector := by
    rw [fixedDerivative_at_base_apply]
    exact hp
  have hcont : ContinuousAt (fun q => inTangentCoordinates boundaryModel 𝓘(ℝ, ℝ) id f
      (mfderiv boundaryModel 𝓘(ℝ, ℝ) f) p q normalVector) p :=
    hc.clm_apply continuousAt_const
  have he := hcont.eventually (isOpen_Ioi.mem_nhds hv)
  filter_upwards [he] with q hq
  intro hz
  have heq : inTangentCoordinates boundaryModel 𝓘(ℝ, ℝ) id f
      (mfderiv boundaryModel 𝓘(ℝ, ℝ) f) p q = 0 := by
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, hz]
  rw [heq, zero_apply] at hq
  exact (lt_irrefl 0) hq

variable [T2Space S] [CompactSpace S]

omit [Fintype ι] in
/-- Genuine finiteness comes from compactness and the locally finite nonempty
supports of an actual smooth bump covering. -/
theorem exists_finite_chart_partition :
    ∃ (κ : Type u) (_ : Fintype κ) (c : κ → S)
      (w : SmoothPartitionOfUnity κ boundaryModel S),
        w.IsSubordinate (fun i => (chartAt HalfPlane (c i)).source) := by
  obtain ⟨κ, b, hb⟩ := SmoothBumpCovering.exists_isSubordinate boundaryModel
    (s := (univ : Set S)) (U := fun p : S => (chartAt HalfPlane p).source)
      isClosed_univ (fun p _ => chart_source_mem_nhds HalfPlane p)
  exact ⟨κ, b.fintype, b.c, b.toSmoothPartitionOfUnity, hb.toSmoothPartitionOfUnity⟩

omit [Fintype ι] in
/-- A native globally C∞ boundary defining function on every actual compact
Hausdorff smooth surface. Boundary and noncritical neighborhood are conclusions. -/
theorem exists_boundary_defining_function :
    ∃ ρ : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯,
      (∀ p : S, 0 ≤ ρ p) ∧
      (∀ p : S, ρ p = 0 ↔ boundaryModel.IsBoundaryPoint p) ∧
      (∀ p : S, boundaryModel.IsBoundaryPoint p →
        0 < mvfderiv boundaryModel ρ p (chartTangent p normalVector) ∧
        mvfderiv boundaryModel ρ p (chartTangent p tangentVector) = 0) ∧
      ∃ U : Set S, IsOpen U ∧ boundaryModel.boundary S ⊆ U ∧
        ∀ p ∈ U, mfderiv boundaryModel 𝓘(ℝ, ℝ) ρ p ≠ 0 := by
  obtain ⟨κ, hk, c, w, hc⟩ := exists_finite_chart_partition (S := S)
  let : Fintype κ := hk
  let ρ : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯ :=
    ⟨gluedNormal w c, gluedNormal_contMDiff w c hc⟩
  refine ⟨ρ, gluedNormal_nonneg w c, gluedNormal_zero_iff w c hc,
    (fun p hb => gluedNormal_boundary_differential w c hc hb),
    interior {p : S | mfderiv boundaryModel 𝓘(ℝ, ℝ) ρ p ≠ 0}, isOpen_interior, ?_, ?_⟩
  · intro p hb
    exact mem_interior_iff_mem_nhds.mpr
      (noncritical_mem_nhds ρ.contMDiff (gluedNormal_boundary_differential w c hc hb).1)
  · intro p hp
    exact interior_subset hp

omit [Fintype ι] in
/-- A choice of the function constructed by the genuine finite PoU proof. -/
def boundaryDefiningFunction : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯ :=
  exists_boundary_defining_function.choose

omit [Fintype ι] in
theorem boundaryDefiningFunction_nonneg (p : S) :
    0 ≤ boundaryDefiningFunction p :=
  exists_boundary_defining_function.choose_spec.1 p

omit [Fintype ι] in
theorem boundaryDefiningFunction_zero_iff (p : S) :
    boundaryDefiningFunction p = 0 ↔ boundaryModel.IsBoundaryPoint p :=
  exists_boundary_defining_function.choose_spec.2.1 p

omit [Fintype ι] in
theorem boundaryDefiningFunction_boundary_differential {p : S}
    (hb : boundaryModel.IsBoundaryPoint p) :
    0 < mvfderiv boundaryModel boundaryDefiningFunction p (chartTangent p normalVector) ∧
      mvfderiv boundaryModel boundaryDefiningFunction p (chartTangent p tangentVector) = 0 :=
  exists_boundary_defining_function.choose_spec.2.2.1 p hb

omit [Fintype ι] in
/-- A genuine open set containing the whole intrinsic boundary. -/
def boundaryRegularNeighborhood : Set S :=
  exists_boundary_defining_function.choose_spec.2.2.2.choose

omit [Fintype ι] in
theorem boundaryRegularNeighborhood_isOpen :
    IsOpen (boundaryRegularNeighborhood : Set S) :=
  exists_boundary_defining_function.choose_spec.2.2.2.choose_spec.1

omit [Fintype ι] in
theorem boundary_subset_boundaryRegularNeighborhood :
    boundaryModel.boundary S ⊆ boundaryRegularNeighborhood :=
  exists_boundary_defining_function.choose_spec.2.2.2.choose_spec.2.1

omit [Fintype ι] in
theorem boundaryDefiningFunction_mfderiv_ne_zero {p : S}
    (hp : p ∈ boundaryRegularNeighborhood) :
    mfderiv boundaryModel 𝓘(ℝ, ℝ) boundaryDefiningFunction p ≠ 0 :=
  exists_boundary_defining_function.choose_spec.2.2.2.choose_spec.2.2 p hp

omit [Fintype ι] in
theorem boundaryDefiningFunction_boundary_mfderiv_ne_zero {p : S}
    (hb : boundaryModel.IsBoundaryPoint p) :
    mfderiv boundaryModel 𝓘(ℝ, ℝ) boundaryDefiningFunction p ≠ 0 :=
  boundaryDefiningFunction_mfderiv_ne_zero (boundary_subset_boundaryRegularNeighborhood hb)

end KnotHolonomy.Geometry.SurfaceBoundaryDefiningFunction







