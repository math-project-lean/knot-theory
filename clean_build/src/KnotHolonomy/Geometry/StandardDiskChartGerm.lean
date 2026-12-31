import KnotHolonomy.Geometry.StandardDiskImmersion

/-!
# Actual Euclidean germs of the fixed standard-disk charts

The literal globally C∞ unclamped inverse of each fixed chart has an actual
invertible derivative at every chart point. The actual C∞ inverse function
theorem gives open Euclidean coordinate/ambient neighborhoods and a genuine
smooth inverse there. Restriction to the actual halfspace and literal closed
disk agrees in both directions with the fixed chart.

Only the fixed explicit charts are treated. Neither arbitrary maximal-atlas
charts nor arbitrary intrinsic C∞ maps are asserted to extend. The model's
clamped inverse is used only to describe an open set topologically, never as
an ambient smooth extension. The separate Seeley theorem remains required.
-/
noncomputable section
open Set hiding inclusion
open Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Geometry.StandardDiskChartGerm
open KnotHolonomy.Dots.SharedGeometry StandardDiskManifold StandardDiskAmbientSmooth StandardDiskImmersion
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- The true Euclidean open lift of the fixed chart target. The clamp is used only topologically. -/
def chartCoordinateOpen (a : AtlasIndex) : Set E2 :=
  (𝓡∂ 2).symm ⁻¹' (actualChart a).target

theorem chartCoordinateOpen_isOpen (a : AtlasIndex) : IsOpen (chartCoordinateOpen a) :=
  (actualChart a).open_target.preimage (𝓡∂ 2).continuous_invFun

theorem chartCoordinateOpen_center (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    (𝓡∂ 2) (actualChart a p) ∈ chartCoordinateOpen a := by
  change (𝓡∂ 2).symm ((𝓡∂ 2) (actualChart a p)) ∈ (actualChart a).target
  rw [(𝓡∂ 2).left_inv]
  exact (actualChart a).map_source hp

/-- Exact norm of the actual boundary inverse extension, using radial-first coordinates. -/
theorem boundaryUnclampedInverse_norm (q : CollarDomain) (u : E2) :
    ‖boundaryUnclampedInverse q u‖ = |1 - u 0| := by
  have hzero : PuncturedTorusCharts.oneCoordinate
      (PuncturedTorusSmoothCoordinates.productCoordinates.symm u).2 = u 0 := by
    have h := congrArg (fun v : E2 => v 0)
      (PuncturedTorusSmoothCoordinates.productCoordinates.apply_symm_apply u)
    simpa only [PuncturedTorusSmoothCoordinates.productCoordinates_first] using h
  rw [boundaryUnclampedInverse, norm_smul, circlePoint_norm, mul_one, Real.norm_eq_abs, hzero]

/-- On the genuine open target lift, the actual raw inverse lands in the actual
closed disk exactly for the literal closed halfspace coordinates. -/
theorem unclampedInverse_mem_closedD2_iff_range (a : AtlasIndex) (u : E2)
    (hu : u ∈ chartCoordinateOpen a) :
    unclampedInverse a u ∈ closedD2 ↔ u ∈ range (𝓡∂ 2) := by
  constructor
  · intro hD
    cases a with
    | inl q =>
      change boundaryUnclampedInverse q u ∈ closedD2 at hD
      have hn : ‖boundaryUnclampedInverse q u‖ ≤ 1 := by
        simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hD
      rw [boundaryUnclampedInverse_norm] at hn
      have hle : 1 - u 0 ≤ 1 := (le_abs_self (1 - u 0)).trans hn
      rw [range_modelWithCornersEuclideanHalfSpace]
      change 0 ≤ u 0
      linarith
    | inr q =>
      have ht := interiorChart_target_subset q hu
      change (0 < ((𝓡∂ 2).symm u).val 0) ∧ True at ht
      have hpos : 0 < max (u 0) 0 := ht.1
      have hnonneg : 0 ≤ u 0 := by
        by_contra hn
        have hneg : u 0 < 0 := lt_of_not_ge hn
        rw [max_eq_right hneg.le] at hpos
        exact (lt_irrefl 0) hpos
      simpa only [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] using hnonneg
  · intro hH
    have hw : (𝓡∂ 2).symm u ∈ (actualChart a).target := hu
    have he := unclampedInverse_target a ((𝓡∂ 2).symm u) hw
    rw [(𝓡∂ 2).right_inv hH] at he
    rw [he]
    exact ((actualChart a).symm ((𝓡∂ 2).symm u)).property

/-- The continuous-linear equivalence is the actual derivative of the literal raw inverse. -/
def inverseDerivative (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) :
    E2 ≃L[ℝ] E2 :=
  (LinearEquiv.ofBijective
    (fderiv ℝ (unclampedInverse a) ((𝓡∂ 2) (actualChart a p))).toLinearMap
    (unclampedInverse_fderiv_bijective a p hp)).toContinuousLinearEquiv

@[simp] theorem inverseDerivative_toContinuousLinearMap
    (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) :
    (inverseDerivative a p hp).toContinuousLinearMap =
      fderiv ℝ (unclampedInverse a) ((𝓡∂ 2) (actualChart a p)) := by
  ext u
  rfl

/-- An actual IFT chart with source restricted to the genuine open lift of the
fixed halfspace target. All conclusions are constructed, not assumed fields. -/
theorem exists_inverseGerm (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    ∃ e : OpenPartialHomeomorph E2 E2,
      (∀ u, e u = unclampedInverse a u) ∧
      (𝓡∂ 2) (actualChart a p) ∈ e.source ∧
      e.source ⊆ chartCoordinateOpen a ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hL : HasFDerivAt (unclampedInverse a)
      (inverseDerivative a p hp : E2 →L[ℝ] E2) ((𝓡∂ 2) (actualChart a p)) := by
    rw [inverseDerivative_toContinuousLinearMap]
    exact ((unclampedInverse_contDiff a).differentiable (by simp) _).hasFDerivAt
  obtain ⟨e₀, he₀, hx₀, hsm₀, hinv₀⟩ :=
    KnotHolonomy.Unknotting.DiagramEquivalence.exists_smooth_inverse_chart
      (unclampedInverse_contDiff a) (inverseDerivative a p hp) hL
  let e := e₀.restrOpen (chartCoordinateOpen a) (chartCoordinateOpen_isOpen a)
  refine ⟨e, he₀, ⟨hx₀, chartCoordinateOpen_center a p hp⟩, ?_, ?_, ?_⟩
  · exact fun u hu => hu.2
  · exact hsm₀.mono (fun u hu => hu.1)
  · exact hinv₀.mono (fun y hy => hy.1)

/-- The chosen actual IFT inverse chart, tied to the literal fixed-chart raw inverse. -/
def inverseGerm (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) :
    OpenPartialHomeomorph E2 E2 := Classical.choose (exists_inverseGerm a p hp)

private theorem inverseGerm_spec (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    (∀ u, inverseGerm a p hp u = unclampedInverse a u) ∧
      (𝓡∂ 2) (actualChart a p) ∈ (inverseGerm a p hp).source ∧
      (inverseGerm a p hp).source ⊆ chartCoordinateOpen a ∧
      ContDiffOn ℝ ∞ (inverseGerm a p hp) (inverseGerm a p hp).source ∧
      ContDiffOn ℝ ∞ (inverseGerm a p hp).symm (inverseGerm a p hp).target :=
  Classical.choose_spec (exists_inverseGerm a p hp)

/-- Actual open Euclidean coordinate neighborhood, on both sides of the halfspace boundary. -/
def coordinateNeighborhood (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) : Set E2 :=
  (inverseGerm a p hp).source

/-- Actual open Euclidean ambient neighborhood of the literal disk point. -/
def ambientNeighborhood (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) : Set E2 :=
  (inverseGerm a p hp).target

/-- Actual Euclidean forward chart on the true ambient neighborhood. -/
def forwardGerm (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) :
    OpenPartialHomeomorph E2 E2 := (inverseGerm a p hp).symm

@[simp] theorem inverseGerm_eq_raw (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (u : E2) :
    inverseGerm a p hp u = unclampedInverse a u := (inverseGerm_spec a p hp).1 u

theorem coordinateNeighborhood_isOpen (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) : IsOpen (coordinateNeighborhood a p hp) :=
  (inverseGerm a p hp).open_source

theorem ambientNeighborhood_isOpen (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) : IsOpen (ambientNeighborhood a p hp) :=
  (inverseGerm a p hp).open_target

theorem coordinateNeighborhood_center (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    (𝓡∂ 2) (actualChart a p) ∈ coordinateNeighborhood a p hp :=
  (inverseGerm_spec a p hp).2.1

theorem coordinateNeighborhood_subset (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    coordinateNeighborhood a p hp ⊆ chartCoordinateOpen a := (inverseGerm_spec a p hp).2.2.1

theorem ambientNeighborhood_center (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) : (p : E2) ∈ ambientNeighborhood a p hp := by
  have h := (inverseGerm a p hp).map_source (coordinateNeighborhood_center a p hp)
  rwa [inverseGerm_eq_raw, unclampedInverse_center, inclusion_apply] at h

theorem forwardGerm_contDiffOn (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    ContDiffOn ℝ ∞ (forwardGerm a p hp) (ambientNeighborhood a p hp) :=
  (inverseGerm_spec a p hp).2.2.2.2

theorem inverseGerm_contDiff (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) : ContDiff ℝ ∞ (inverseGerm a p hp) := by
  have he : (inverseGerm a p hp : E2 → E2) = unclampedInverse a := funext (inverseGerm_eq_raw a p hp)
  rw [he]
  exact unclampedInverse_contDiff a

theorem forwardGerm_mapsTo (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    MapsTo (forwardGerm a p hp) (ambientNeighborhood a p hp) (coordinateNeighborhood a p hp) := by
  intro x hx
  exact (inverseGerm a p hp).map_target hx

theorem rawInverse_mapsTo (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    MapsTo (unclampedInverse a) (coordinateNeighborhood a p hp) (ambientNeighborhood a p hp) := by
  intro u hu
  change unclampedInverse a u ∈ (inverseGerm a p hp).target
  simpa only [inverseGerm_eq_raw] using (inverseGerm a p hp).map_source hu

/-- True ambient-to-coordinate and coordinate-to-ambient inverse identities on their actual open domains. -/
theorem forwardGerm_rawInverse (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (u : E2) (hu : u ∈ coordinateNeighborhood a p hp) :
    forwardGerm a p hp (unclampedInverse a u) = u := by
  rw [← inverseGerm_eq_raw a p hp u]
  exact (inverseGerm a p hp).left_inv hu

theorem rawInverse_forwardGerm (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (x : E2) (hx : x ∈ ambientNeighborhood a p hp) :
    unclampedInverse a (forwardGerm a p hp x) = x := by
  rw [← inverseGerm_eq_raw a p hp]
  exact (inverseGerm a p hp).right_inv hx

/-- Exact matching of the literal halfspace patch with the literal ambient disk patch. -/
theorem halfspace_image_eq_disk_inter (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    unclampedInverse a '' (coordinateNeighborhood a p hp ∩ range (𝓡∂ 2)) =
      ambientNeighborhood a p hp ∩ closedD2 := by
  ext x
  constructor
  · rintro ⟨u, ⟨hu, hH⟩, rfl⟩
    exact ⟨rawInverse_mapsTo a p hp hu,
      (unclampedInverse_mem_closedD2_iff_range a u (coordinateNeighborhood_subset a p hp hu)).2 hH⟩
  · intro hx
    have hu := forwardGerm_mapsTo a p hp hx.1
    have hraw := rawInverse_forwardGerm a p hp x hx.1
    have hH : forwardGerm a p hp x ∈ range (𝓡∂ 2) :=
      (unclampedInverse_mem_closedD2_iff_range a _ (coordinateNeighborhood_subset a p hp hu)).1
        (hraw.symm ▸ hx.2)
    exact ⟨forwardGerm a p hp x, ⟨hu, hH⟩, hraw⟩

/-- The actual disk points in the ambient neighborhood lie in the selected fixed chart. -/
theorem disk_inter_subset_chart_source (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (q : Disk)
    (hq : (q : E2) ∈ ambientNeighborhood a p hp) : q ∈ (actualChart a).source := by
  let u := forwardGerm a p hp (q : E2)
  have hu : u ∈ coordinateNeighborhood a p hp := forwardGerm_mapsTo a p hp hq
  have hraw : unclampedInverse a u = (q : E2) := rawInverse_forwardGerm a p hp q hq
  have hH : u ∈ range (𝓡∂ 2) :=
    (unclampedInverse_mem_closedD2_iff_range a u (coordinateNeighborhood_subset a p hp hu)).1
      (hraw.symm ▸ q.property)
  have hw : (𝓡∂ 2).symm u ∈ (actualChart a).target := coordinateNeighborhood_subset a p hp hu
  have he := unclampedInverse_target a ((𝓡∂ 2).symm u) hw
  rw [(𝓡∂ 2).right_inv hH, hraw] at he
  have hqeq : q = (actualChart a).symm ((𝓡∂ 2).symm u) := Subtype.ext he
  rw [hqeq]
  exact (actualChart a).map_target hw

/-- Literal forward Euclidean germ equals the fixed extended chart on every actual disk point of its ambient domain. -/
theorem forwardGerm_disk_eq (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (q : Disk)
    (hq : (q : E2) ∈ ambientNeighborhood a p hp) :
    forwardGerm a p hp (q : E2) = (𝓡∂ 2) (actualChart a q) := by
  have hqC := disk_inter_subset_chart_source a p hp q hq
  have hu := forwardGerm_mapsTo a p hp hq
  have hraw := rawInverse_forwardGerm a p hp (q : E2) hq
  have hH : forwardGerm a p hp (q : E2) ∈ range (𝓡∂ 2) :=
    (unclampedInverse_mem_closedD2_iff_range a _ (coordinateNeighborhood_subset a p hp hu)).1
      (hraw.symm ▸ q.property)
  have hw : (𝓡∂ 2).symm (forwardGerm a p hp (q : E2)) ∈ (actualChart a).target :=
    coordinateNeighborhood_subset a p hp hu
  have he := unclampedInverse_target a ((𝓡∂ 2).symm (forwardGerm a p hp (q : E2))) hw
  rw [(𝓡∂ 2).right_inv hH, hraw] at he
  have hqeq : q = (actualChart a).symm ((𝓡∂ 2).symm (forwardGerm a p hp (q : E2))) :=
    Subtype.ext he
  have hc : actualChart a q = (𝓡∂ 2).symm (forwardGerm a p hp (q : E2)) :=
    (congrArg (actualChart a) hqeq).trans ((actualChart a).right_inv hw)
  have hcoord := congrArg (𝓡∂ 2) hc
  rw [(𝓡∂ 2).right_inv hH] at hcoord
  exact hcoord.symm

/-- True relative-open disk and halfspace neighborhoods of the fixed chart point. -/
def diskNeighborhood (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) : Set Disk :=
  inclusion ⁻¹' ambientNeighborhood a p hp

def halfspaceNeighborhood (a : AtlasIndex) (p : Disk) (hp : p ∈ (actualChart a).source) :
    Set (EuclideanHalfSpace 2) := (𝓡∂ 2) ⁻¹' coordinateNeighborhood a p hp

theorem diskNeighborhood_isOpen (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) : IsOpen (diskNeighborhood a p hp) :=
  (ambientNeighborhood_isOpen a p hp).preimage inclusion_continuous

theorem halfspaceNeighborhood_isOpen (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) : IsOpen (halfspaceNeighborhood a p hp) :=
  (coordinateNeighborhood_isOpen a p hp).preimage (𝓡∂ 2).continuous

theorem halfspaceNeighborhood_subset_target (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    halfspaceNeighborhood a p hp ⊆ (actualChart a).target := by
  intro w hw
  have h := coordinateNeighborhood_subset a p hp hw
  change (𝓡∂ 2).symm ((𝓡∂ 2) w) ∈ (actualChart a).target at h
  rwa [(𝓡∂ 2).left_inv] at h

theorem fixedChart_mapsTo (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    MapsTo (actualChart a) (diskNeighborhood a p hp) (halfspaceNeighborhood a p hp) := by
  intro q hq
  have h := forwardGerm_mapsTo a p hp hq
  change forwardGerm a p hp (q : E2) ∈ coordinateNeighborhood a p hp at h
  change (𝓡∂ 2) (actualChart a q) ∈ coordinateNeighborhood a p hp
  rwa [forwardGerm_disk_eq a p hp q hq] at h

theorem fixedChart_inverse_mapsTo (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) :
    MapsTo (actualChart a).symm (halfspaceNeighborhood a p hp) (diskNeighborhood a p hp) := by
  intro w hw
  have ht := halfspaceNeighborhood_subset_target a p hp hw
  have h := rawInverse_mapsTo a p hp hw
  rwa [unclampedInverse_target a w ht, inclusion_apply] at h

/-- Exact raw inverse agreement on the actual relative-open halfspace patch. -/
theorem rawInverse_halfspace_eq (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (w : EuclideanHalfSpace 2)
    (hw : w ∈ halfspaceNeighborhood a p hp) :
    unclampedInverse a ((𝓡∂ 2) w) = inclusion ((actualChart a).symm w) :=
  unclampedInverse_target a w (halfspaceNeighborhood_subset_target a p hp hw)

/-- An actual C∞ Euclidean coordinate extension pulls back to a genuine C∞ ambient germ. -/
theorem pullback_contDiffOn (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (G : E2 → E4)
    (hG : ContDiffOn ℝ ∞ G (coordinateNeighborhood a p hp)) :
    ContDiffOn ℝ ∞ (G ∘ forwardGerm a p hp) (ambientNeighborhood a p hp) :=
  hG.comp (forwardGerm_contDiffOn a p hp) (forwardGerm_mapsTo a p hp)

/-- Literal disk equality of the pulled-back coordinate extension. The coordinate
extension itself is explicit input, not inferred from native smoothness. -/
theorem pullback_disk_eq (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (h : Disk → E4) (G : E2 → E4)
    (hEq : ∀ w ∈ halfspaceNeighborhood a p hp,
      G ((𝓡∂ 2) w) = h ((actualChart a).symm w))
    (q : Disk) (hq : q ∈ diskNeighborhood a p hp) :
    (G ∘ forwardGerm a p hp) (q : E2) = h q := by
  have hqC := disk_inter_subset_chart_source a p hp q hq
  change G (forwardGerm a p hp (q : E2)) = h q
  rw [forwardGerm_disk_eq a p hp q hq, hEq _ (fixedChart_mapsTo a p hp hq),
    (actualChart a).left_inv hqC]

/-- A supplied genuine coordinate extension on any smaller open patch pulls back
to an actual ambient local C∞ germ. Its halfspace equality is required only
on the actual intersection of that patch with the fixed chart neighborhood. -/
theorem pullback_on_open_patch (a : AtlasIndex) (p : Disk)
    (hp : p ∈ (actualChart a).source) (h : Disk → E4)
    (V : Set E2) (hV : IsOpen V) (hxV : (𝓡∂ 2) (actualChart a p) ∈ V)
    (G : E2 → E4) (hG : ContDiffOn ℝ ∞ G V)
    (hEq : ∀ w ∈ halfspaceNeighborhood a p hp, (𝓡∂ 2) w ∈ V →
      G ((𝓡∂ 2) w) = h ((actualChart a).symm w)) :
    ∃ U : Set E2, IsOpen U ∧ (p : E2) ∈ U ∧ U ⊆ ambientNeighborhood a p hp ∧
      ContDiffOn ℝ ∞ (G ∘ forwardGerm a p hp) U ∧
      ∀ q : Disk, (q : E2) ∈ U → (G ∘ forwardGerm a p hp) (q : E2) = h q := by
  let U := (inverseGerm a p hp) '' (coordinateNeighborhood a p hp ∩ V)
  have hU : IsOpen U := (inverseGerm a p hp).isOpen_image_source_inter hV
  have hpU : (p : E2) ∈ U := by
    have hmem : inverseGerm a p hp ((𝓡∂ 2) (actualChart a p)) ∈ U :=
      mem_image_of_mem _ ⟨coordinateNeighborhood_center a p hp, hxV⟩
    rwa [inverseGerm_eq_raw, unclampedInverse_center, inclusion_apply] at hmem
  have hsub : U ⊆ ambientNeighborhood a p hp := by
    rintro x ⟨u, ⟨hu, _⟩, rfl⟩
    exact (inverseGerm a p hp).map_source hu
  have hmap : MapsTo (forwardGerm a p hp) U V := by
    rintro x ⟨u, ⟨hu, huV⟩, rfl⟩
    change (inverseGerm a p hp).symm (inverseGerm a p hp u) ∈ V
    rwa [(inverseGerm a p hp).left_inv hu]
  refine ⟨U, hU, hpU, hsub, hG.comp ((forwardGerm_contDiffOn a p hp).mono hsub) hmap, ?_⟩
  intro q hq
  have hqA := hsub hq
  have hqC := disk_inter_subset_chart_source a p hp q hqA
  have hqH := fixedChart_mapsTo a p hp hqA
  have hqV : (𝓡∂ 2) (actualChart a q) ∈ V := by
    have hmem := hmap hq
    change forwardGerm a p hp (q : E2) ∈ V at hmem
    rwa [forwardGerm_disk_eq a p hp q hqA] at hmem
  change G (forwardGerm a p hp (q : E2)) = h q
  rw [forwardGerm_disk_eq a p hp q hqA, hEq _ hqH hqV, (actualChart a).left_inv hqC]

end KnotHolonomy.Geometry.StandardDiskChartGerm



