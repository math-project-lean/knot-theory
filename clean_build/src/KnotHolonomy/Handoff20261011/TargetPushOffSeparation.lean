import KnotHolonomy.Handoff20261011.TargetSeifertPairing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Actual normal variation: local defining-function separation
The actual ambient normal-form chart is smooth on an open subset of the full
Euclidean ambient space, including at native boundary points of the carrier.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Handoff20261011.TargetPushOffSeparation
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface TargetSeifertPairing
variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
local instance : CompactSpace (PositiveCarrier m hm) := positiveCarrier_compactSpace m hm

private def sliceLinear : E2 →L[ℝ] Space :=
  surfaceComplementEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E2 ℝ)

private theorem sliceLinear_apply (v : E2) : sliceLinear v = ambientSurfaceSlice v := rfl

/-- Every raw inverse-chart tangent direction is orthogonal to the actual unit normal. -/
theorem rawInverse_normal_orthogonal (a : PositiveAtlasIndex m hm)
    (p : PositiveCarrier m hm) (hp : (p : Space) ∈ positiveWorldOpen m hm a) (v : E2) :
    dotProduct (positiveUnitNormal m hm p)
      (fderiv ℝ (positiveRawInverse m hm a) (positiveRawForward m hm a p) v) = 0 := by
  let e := positiveNativeChart m hm a
  let u : E2 := (e.extend (𝓡∂ 2)) p
  have hsource : p ∈ (e.extend (𝓡∂ 2)).source := by
    rw [OpenPartialHomeomorph.extend_source]
    exact hp
  have hu : u ∈ (e.extend (𝓡∂ 2)).target := (e.extend (𝓡∂ 2)).map_source hsource
  have hleft : (e.extend (𝓡∂ 2)).symm u = p := (e.extend (𝓡∂ 2)).left_inv hsource
  have huRaw : u = positiveRawForward m hm a p := positiveNativeChart_model m hm a p hp
  have hjet := positiveNativeChart_rawInverse_mvfderiv m hm a u hu
  rw [hleft] at hjet
  let t : TangentSpace 𝓘(ℝ, E2) u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm v
  have hv := congrArg (fun L => L t) hjet
  change mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm → Space) p
      (mfderivWithin 𝓘(ℝ, E2) (𝓡∂ 2) (e.extend (𝓡∂ 2)).symm
        (range (𝓡∂ 2)) u t) =
    fderiv ℝ (positiveRawInverse m hm a) u ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u) t) at hv
  simp only [t, ContinuousLinearEquiv.apply_symm_apply, huRaw] at hv
  rw [← hv]
  exact positiveUnitNormal_native_dotProduct_orthogonal m hm p _

private theorem ambient_inverse_fderiv_apply
    (Φ : PartialDiffeomorph 𝓘(ℝ, Space) 𝓘(ℝ, Space) Space Space ∞)
    (p : Space) (hp : p ∈ Φ.source) (v : Space) :
    fderiv ℝ Φ.symm (Φ p) (fderiv ℝ Φ p v) = v := by
  have hf : DifferentiableAt ℝ Φ p :=
    (Φ.contMDiffOn.contDiffOn.contDiffAt (Φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ Φ.symm (Φ p) :=
    (Φ.symm.contMDiffOn.contDiffOn.contDiffAt
      (Φ.open_target.mem_nhds (Φ.map_source hp))).differentiableAt (by simp)
  have he : Φ.symm ∘ Φ =ᶠ[𝓝 p] (id : Space → Space) :=
    Φ.toOpenPartialHomeomorph.eventually_left_inverse hp
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p hg hf, fderiv_id] at hd
  exact congrArg (fun L : Space →L[ℝ] Space => L v) hd

private theorem rawInverse_fderiv_slice (a : PositiveAtlasIndex m hm)
    (u : E2) (hu : u ∈ positiveCoordinateOpen m hm a) (v : E2) :
    fderiv ℝ (positiveRawInverse m hm a) u v =
      fderiv ℝ (positiveAmbientChart m hm a).symm (ambientSurfaceSlice u)
        (ambientSurfaceSlice v) := by
  have hΦ : DifferentiableAt ℝ (positiveAmbientChart m hm a).symm (ambientSurfaceSlice u) :=
    ((positiveAmbientChart m hm a).symm.contMDiffOn.contDiffOn.contDiffAt
      ((positiveAmbientChart m hm a).open_target.mem_nhds hu)).differentiableAt (by simp)
  have hs : ambientSurfaceSlice = (sliceLinear : E2 → Space) := rfl
  have hd : fderiv ℝ (positiveRawInverse m hm a) u =
      (fderiv ℝ (positiveAmbientChart m hm a).symm (ambientSurfaceSlice u)).comp sliceLinear := by
    unfold positiveRawInverse
    rw [show (fun x => (positiveAmbientChart m hm a).symm (ambientSurfaceSlice x)) =
      (positiveAmbientChart m hm a).symm ∘ ambientSurfaceSlice from rfl]
    rw [fderiv_comp u hΦ (ambientSurfaceSlice_contDiff.differentiable (by simp) u)]
    rw [hs, ContinuousLinearMap.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, sliceLinear_apply] using congrArg (fun L => L v) hd

/-- The defining-coordinate derivative along the actual generated normal is
nonzero in every active actual ambient chart, including native boundary. -/
theorem ambientChart_normal_derivative_ne_zero (a : PositiveAtlasIndex m hm)
    (p : PositiveCarrier m hm) (hp : (p : Space) ∈ positiveWorldOpen m hm a) :
    (fderiv ℝ (positiveAmbientChart m hm a) (p : Space)
      (positiveUnitNormal m hm p)) 0 ≠ 0 := by
  intro hzero
  let Φ := positiveAmbientChart m hm a
  let w : Space := fderiv ℝ Φ (p : Space) (positiveUnitNormal m hm p)
  let v : E2 := ambientSurfaceCoordinates w
  have hw : ambientSurfaceSlice v = w := by
    ext i
    fin_cases i
    · exact hzero.symm
    · rfl
    · rfl
  have hu : positiveRawForward m hm a p ∈ positiveCoordinateOpen m hm a :=
    positiveRawForward_mem_coordinateOpen m hm a p hp
  have hΦp : ambientSurfaceSlice (positiveRawForward m hm a p) = Φ p :=
    positiveRawForward_slice_of_world m hm a p hp
  have heq : fderiv ℝ (positiveRawInverse m hm a) (positiveRawForward m hm a p) v =
      positiveUnitNormal m hm p := by
    rw [rawInverse_fderiv_slice m hm a _ hu v, hΦp, hw]
    exact ambient_inverse_fderiv_apply Φ p hp _
  have horth := rawInverse_normal_orthogonal m hm a p hp v
  rw [heq, positiveUnitNormal_dotProduct_unit] at horth
  exact one_ne_zero horth

/-- Actual local defining-coordinate readout of the generated normal variation. -/
def chartNormalReadout (a : PositiveAtlasIndex m hm) (ε : ℝ) (p : PositiveCarrier m hm) : ℝ :=
  positiveAmbientChart m hm a (rawNormalOffset m hm ε p) 0

/-- Actual directional derivative of the ambient chart along this normal fiber. -/
def chartNormalSlope (a : PositiveAtlasIndex m hm) (ε : ℝ) (p : PositiveCarrier m hm) : ℝ :=
  fderiv ℝ (positiveAmbientChart m hm a) (rawNormalOffset m hm ε p)
    (positiveUnitNormal m hm p) 0

theorem chartNormalReadout_hasDerivAt (a : PositiveAtlasIndex m hm)
    (ε : ℝ) (p : PositiveCarrier m hm)
    (hε : rawNormalOffset m hm ε p ∈ positiveWorldOpen m hm a) :
    HasDerivAt (fun t : ℝ => chartNormalReadout m hm a t p)
      (chartNormalSlope m hm a ε p) ε := by
  have hΦ : DifferentiableAt ℝ (positiveAmbientChart m hm a) (rawNormalOffset m hm ε p) :=
    ((positiveAmbientChart m hm a).contMDiffOn.contDiffOn.contDiffAt
      ((positiveWorldOpen_isOpen m hm a).mem_nhds hε)).differentiableAt (by simp)
  have hv := hΦ.hasFDerivAt.comp_hasDerivAt ε (rawNormalOffset_hasDerivAt m hm p ε)
  have hread := (ContinuousLinearMap.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt ε hv
  simpa [Function.comp_def, chartNormalReadout, chartNormalSlope] using hread

theorem chartNormalSlope_continuousAt_zero (a : PositiveAtlasIndex m hm)
    (p : PositiveCarrier m hm) (hp : (p : Space) ∈ positiveWorldOpen m hm a) :
    ContinuousAt (fun z : ℝ × PositiveCarrier m hm => chartNormalSlope m hm a z.1 z.2)
      (0, p) := by
  have hΦ : ContDiffAt ℝ ∞ (positiveAmbientChart m hm a) (p : Space) :=
    (positiveAmbientChart m hm a).contMDiffOn.contDiffOn.contDiffAt
      ((positiveWorldOpen_isOpen m hm a).mem_nhds hp)
  have hraw : ContinuousAt (fun z : ℝ × PositiveCarrier m hm => rawNormalOffset m hm z.1 z.2)
      (0, p) := (rawNormalOffset_joint_contMDiff m hm).continuous.continuousAt
  have hder : ContinuousAt
      (fun z : ℝ × PositiveCarrier m hm =>
        fderiv ℝ (positiveAmbientChart m hm a) (rawNormalOffset m hm z.1 z.2)) (0, p) := by
    have hder0 : ContinuousAt (fderiv ℝ (positiveAmbientChart m hm a)) (rawNormalOffset m hm 0 p) := by
      rw [rawNormalOffset_zero]
      exact hΦ.continuousAt_fderiv (by simp)
    exact hder0.comp (f := fun z : ℝ × PositiveCarrier m hm => rawNormalOffset m hm z.1 z.2) hraw
  have hN : ContinuousAt (fun z : ℝ × PositiveCarrier m hm => positiveUnitNormal m hm z.2)
      (0, p) := (positiveUnitNormal_continuous m hm).continuousAt.comp continuousAt_snd
  exact (continuous_apply 0).continuousAt.comp (hder.clm_apply hN)

/-- Actual local separation from the whole carrier. The chart's normal-form
membership equivalence rules out every surface point, including remote fibers. -/
theorem rawNormalOffset_local_separation (p : PositiveCarrier m hm) :
    ∃ U ∈ 𝓝 p, ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ U, ∀ ε : ℝ, |ε| < δ → ε ≠ 0 →
        rawNormalOffset m hm ε q ∉ positiveCarrierSet m hm := by
  let a := positiveSelectedIndex m hm p
  have hp : (p : Space) ∈ positiveWorldOpen m hm a := positiveSelectedIndex_mem_worldOpen m hm p
  let c : ℝ := chartNormalSlope m hm a 0 p
  have hc : c ≠ 0 := by
    simpa only [c, chartNormalSlope, rawNormalOffset_zero] using
      ambientChart_normal_derivative_ne_zero m hm a p hp
  have hraw : ContinuousAt (fun z : ℝ × PositiveCarrier m hm => rawNormalOffset m hm z.1 z.2)
      (0, p) := (rawNormalOffset_joint_contMDiff m hm).continuous.continuousAt
  have hsource : ∀ᶠ z : ℝ × PositiveCarrier m hm in 𝓝 (0, p),
      rawNormalOffset m hm z.1 z.2 ∈ positiveWorldOpen m hm a := by
    apply hraw.eventually
    change positiveWorldOpen m hm a ∈ 𝓝 (rawNormalOffset m hm 0 p)
    rw [rawNormalOffset_zero]
    exact (positiveWorldOpen_isOpen m hm a).mem_nhds hp
  have hpos : ∀ᶠ z : ℝ × PositiveCarrier m hm in 𝓝 (0, p),
      0 < c * chartNormalSlope m hm a z.1 z.2 := by
    have hC : ContinuousAt (fun z : ℝ × PositiveCarrier m hm => c * chartNormalSlope m hm a z.1 z.2) (0, p) :=
      continuousAt_const.mul (chartNormalSlope_continuousAt_zero m hm a p hp)
    apply hC.eventually (eventually_gt_nhds _)
    exact mul_self_pos.mpr hc
  obtain ⟨A, hA, U, hU, hAU⟩ := mem_nhds_prod_iff.mp (hsource.and hpos)
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp hA
  refine ⟨U, hU, δ, hδ, ?_⟩
  intro q hq ε hεδ hε0
  let D : Set ℝ := Ioo (-δ) δ
  have htime : ∀ t ∈ D, t ∈ A := by
    intro t ht
    apply hδA
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using (abs_lt.mpr ht : |t| < δ)
  have hwindow : ∀ t ∈ D,
      rawNormalOffset m hm t q ∈ positiveWorldOpen m hm a ∧
        0 < c * chartNormalSlope m hm a t q :=
    fun t ht => hAU (show (t, q) ∈ A ×ˢ U from ⟨htime t ht, hq⟩)
  let g : ℝ → ℝ := fun t => c * chartNormalReadout m hm a t q
  have hg : ∀ t ∈ D, HasDerivAt g (c * chartNormalSlope m hm a t q) t :=
    fun t ht => (chartNormalReadout_hasDerivAt m hm a t q (hwindow t ht).1).const_mul c
  have hmono : StrictMonoOn g D := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    intro t ht
    have htD : t ∈ D := interior_subset ht
    rw [(hg t htD).deriv]
    exact (hwindow t htD).2
  have hzero : (0 : ℝ) ∈ D := ⟨neg_neg_of_pos hδ, hδ⟩
  have hεD : ε ∈ D := abs_lt.mp hεδ
  intro hmem
  have hfirstε : chartNormalReadout m hm a ε q = 0 :=
    (((positiveAmbientChart_spec m hm a).2.2 _ (hwindow ε hεD).1).mp hmem).1
  have hfirst0 : chartNormalReadout m hm a 0 q = 0 :=
    (((positiveAmbientChart_spec m hm a).2.2 _ (hwindow 0 hzero).1).mp
      (by simpa only [rawNormalOffset_zero] using q.property)).1
  apply hε0
  apply hmono.injOn hεD hzero
  simp only [g, hfirstε, hfirst0, mul_zero]
private theorem finite_positive_common_bound {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
  classical
  revert hr
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
      intro hr
      obtain ⟨δ, hδ, hδs⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
      refine ⟨min (r i) δ, lt_min (hr i (Finset.mem_insert_self _ _)) hδ, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjs
      · subst j
        exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hδs j hjs)

/-- A neighborhood-local punctured time interval can be made uniform on a compact space.
This lemma does not prove any geometric instance of `P`; that local proof is an explicit input. -/
private theorem exists_uniform_radius_of_local {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P : ℝ → X → Prop)
    (hlocal : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ U, ∀ t : ℝ, |t| < δ → t ≠ 0 → P t y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : X, ∀ t : ℝ, |t| < δ → t ≠ 0 → P t y := by
  classical
  choose U hU r hr hP using hlocal
  obtain ⟨s, _, hcover⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
  obtain ⟨δ, hδ, hδr⟩ := finite_positive_common_bound s r (fun x _ => hr x)
  refine ⟨δ, hδ, ?_⟩
  intro y t ht ht0
  obtain ⟨x, hxs, hy⟩ := mem_iUnion₂.mp (hcover (mem_univ y))
  exact hP x y hy t (lt_of_lt_of_le ht (hδr x hxs)) ht0

/-- A strictly positive common radius for the actual whole compact carrier.
There is no local/global separation hypothesis: the local geometry was proved above. -/
theorem rawNormalOffset_uniform_separation :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : PositiveCarrier m hm, ∀ ε : ℝ,
      |ε| < δ → ε ≠ 0 → rawNormalOffset m hm ε p ∉ positiveCarrierSet m hm :=
  exists_uniform_radius_of_local
    (fun ε p => rawNormalOffset m hm ε p ∉ positiveCarrierSet m hm)
    (rawNormalOffset_local_separation m hm)

/-- The positive radius furnished by the actual finite subcover proof. -/
def separationWidth : ℝ := (rawNormalOffset_uniform_separation m hm).choose

theorem separationWidth_pos : 0 < separationWidth m hm :=
  (rawNormalOffset_uniform_separation m hm).choose_spec.1

theorem rawNormalOffset_small_not_mem (ε : ℝ) (hε : |ε| < separationWidth m hm)
    (hε0 : ε ≠ 0) (p : PositiveCarrier m hm) :
    rawNormalOffset m hm ε p ∉ positiveCarrierSet m hm :=
  (rawNormalOffset_uniform_separation m hm).choose_spec.2 p ε hε hε0

/-- The actual reflection and sphere chart keep the complete whole-surface exclusion. -/
theorem targetNormalOffset_separated_from_surface (ε : ℝ)
    (hε : |ε| < separationWidth m hm) (hε0 : ε ≠ 0)
    (p q : PositiveCarrier m hm) :
    targetNormalOffset m hm ε p ≠ (targetSeifertSurface m hm).embedding q := by
  intro heq
  have hraw := (targetNormalOffset_eq_surface_iff_raw m hm ε p q).mp heq
  have hn := rawNormalOffset_small_not_mem m hm (-ε)
    (by simpa only [abs_neg] using hε) (neg_ne_zero.mpr hε0) p
  apply hn
  rw [hraw]
  exact q.property

/-- The actual ambient offset of each physical basis loop is disjoint from the
entire actual target Seifert surface, with a common radius for both time signs. -/
theorem targetOffsetLoop_disjoint_surface (ε : ℝ)
    (hε : |ε| < separationWidth m hm) (hε0 : ε ≠ 0) (i : Fin 2) :
    Disjoint (range (fun s : unitInterval => targetOffsetLoop m hm ε i s))
      (range (fun q : PositiveCarrier m hm => (targetSeifertSurface m hm).embedding q)) := by
  apply Set.disjoint_left.mpr
  intro x hx hs
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨q, hq⟩ := hs
  exact targetNormalOffset_separated_from_surface m hm ε hε hε0
    (carrierLoop m hm i s) q hq.symm

/-- The boundary representative lies on this very same reflected surface. -/
theorem targetKnotImage_subset_surface :
    range (KnotHolonomy.Geometry.OrthogonalKnotTransport.transportRepresentative
      ActualMirrorSignedDisk12.reflection (OrientedDoubleTwistEmbedding.actualRepresentative m)) ⊆
      range (fun q : PositiveCarrier m hm => (targetSeifertSurface m hm).embedding q) := by
  rintro x ⟨z, rfl⟩
  exact ⟨(DoubleTwistSeifertGenusUpper.actualSurface m hm).boundary.map z,
    (targetSeifertSurface m hm).boundary_eq z⟩

/-- Consequently the genuine offset loop is also disjoint from the actual knot image. -/
theorem targetOffsetLoop_disjoint_knot (ε : ℝ)
    (hε : |ε| < separationWidth m hm) (hε0 : ε ≠ 0) (i : Fin 2) :
    Disjoint (range (fun s : unitInterval => targetOffsetLoop m hm ε i s))
      (range (KnotHolonomy.Geometry.OrthogonalKnotTransport.transportRepresentative
        ActualMirrorSignedDisk12.reflection (OrientedDoubleTwistEmbedding.actualRepresentative m))) :=
  (targetOffsetLoop_disjoint_surface m hm ε hε hε0 i).mono_right
    (targetKnotImage_subset_surface m hm)

/-- Actual uniform two-sided disjointness for the two physical basis loops.
Positive coorientation, curve embedding and integer linking are separate issues. -/
theorem targetOffsetLoop_two_sided_disjoint_surface :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ, ∀ i : Fin 2,
      Disjoint (range (fun s : unitInterval => targetOffsetLoop m hm ε i s))
        (range (fun q : PositiveCarrier m hm => (targetSeifertSurface m hm).embedding q)) ∧
      Disjoint (range (fun s : unitInterval => targetOffsetLoop m hm (-ε) i s))
        (range (fun q : PositiveCarrier m hm => (targetSeifertSurface m hm).embedding q)) := by
  refine ⟨separationWidth m hm, separationWidth_pos m hm, ?_⟩
  intro ε hε i
  have habs : |ε| < separationWidth m hm := by simpa only [abs_of_pos hε.1] using hε.2
  exact ⟨targetOffsetLoop_disjoint_surface m hm ε habs (ne_of_gt hε.1) i,
    targetOffsetLoop_disjoint_surface m hm (-ε) (by simpa only [abs_neg] using habs)
      (neg_ne_zero.mpr (ne_of_gt hε.1)) i⟩
end KnotHolonomy.Handoff20261011.TargetPushOffSeparation