import KnotHolonomy.Geometry.SurfaceGenus
import KnotHolonomy.Geometry.SurfaceOuterCollar
import KnotHolonomy.Geometry.SurfaceMorseCharts
import KnotHolonomy.Geometry.StandardDiskImmersion
import KnotHolonomy.Geometry.SurfaceRegularSublevelAtlas
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.ProjIcc

/-!
# Native disk recognition: original-atlas collar and local-to-global regularity

The core and literal standard disk retain their existing native atlases.
The collar below is constructed from the existing actual boundary defining
function. No collar, local inverse or disk recognition is an input field.

The inverse/gluing results are conditional on genuine original-atlas
immersion normal forms for a specified homeomorphism. They do not assert
that an arbitrary topological homeomorphism is smooth, or supply the
missing smooth-disk uniqueness theorem.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v w z
namespace KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
open SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar

local instance : ChartedSpace HalfPlane StandardDiskManifold.Disk :=
  StandardDiskManifold.diskChartedSpace
local instance : IsManifold boundaryModel ∞ StandardDiskManifold.Disk :=
  StandardDiskManifold.disk_isManifold
local instance : CompactSpace StandardDiskManifold.Disk :=
  StandardDiskManifold.diskCompactSpace

/-- The actual literal disk inclusion followed by the fixed linear plane
lift has genuine native immersion normal forms. The existing ambient
restriction theorem constructs them from the actual linear differential. -/
theorem literalDiskLift_isImmersionOfComplement :
    IsImmersionOfComplement Plane boundaryModel
      𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4) ∞
      (StandardDiskAmbientSmooth.restriction SurfaceOuterCollarField.planeLift) := by
  apply StandardDiskImmersion.global_restriction_isImmersionOfComplement
    SurfaceOuterCollarField.planeLift SurfaceOuterCollarField.planeLift.contDiff
  intro p
  rw [SurfaceOuterCollarField.planeLift.fderiv]
  exact (show LeftInverse SurfaceOuterCollarField.planeProjection
    SurfaceOuterCollarField.planeLift from
      SurfaceOuterCollarField.planeProjection_planeLift).injective

section NativeDiskTarget
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {M : Type z} [TopologicalSpace M] [ChartedSpace H M]

/-- Smoothness into the SAME literal native disk is equivalent to actual
ambient coordinate smoothness. Continuity into its unchanged subtype is
derived; native inverse regularity is not an input certificate. -/
theorem contMDiff_disk_target_iff_ambient (k : M → StandardDiskManifold.Disk) :
    ContMDiff J boundaryModel ∞ k ↔
      ContMDiff J ordinaryModel ∞ (fun m => (k m : Plane)) := by
  constructor
  · intro hk
    exact StandardDiskAmbientSmooth.inclusion_contMDiff.comp hk
  · intro hk
    apply (ContMDiff.iff_comp_isImmersionOfComplement
      literalDiskLift_isImmersionOfComplement).2
    refine ⟨?_, ?_⟩
    · exact IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr hk.continuous
    · exact SurfaceOuterCollarField.planeLift.contDiff.contMDiff.comp hk

end NativeDiskTarget

/-- The actual original-atlas boundary defining function supplies all collar
conditions without a smooth collar certificate or a disk recognition input. -/
theorem core_boundary_conditions (S : CompactSurfaceCore.{u}) :
    RelativeBoundaryConditions (initialRelativeFunction (S := S.carrier)) :=
  initialRelativeFunction_boundary_conditions (S := S.carrier)

/-- Genuine native outer collar of the original surface. The scalar function
is actually constructed, and the strip atlas is the existing proved
original-compatible atlas. No atlas on the whole core is changed. -/
def coreNativeCollar (S : CompactSurfaceCore.{u}) :
    let f := initialRelativeFunction (S := S.carrier)
    let bc := core_boundary_conditions S
    letI := nativeBoundaryChartedSpace (S := S.carrier)
    letI : Fact (0 < collarWidth f bc) := ⟨(collarWidth_spec f bc).1⟩
    letI := nativeTopstripChartedSpace f bc
    Diffeomorph SurfaceNativeBandProduct.bandModel boundaryModel
      (Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc)))
      (OriginalTopstrip f bc) ∞ :=
  nativeCollarDiffeomorph (initialRelativeFunction (S := S.carrier))
    (core_boundary_conditions S)

/-- The original scalar, not a new source clock, reads exactly one minus
the actual collar parameter. -/
theorem coreNativeCollar_value (S : CompactSurfaceCore.{u})
    (z : Boundary (S := S.carrier) ×
      ↥(Icc 0 (collarWidth (initialRelativeFunction (S := S.carrier))
        (core_boundary_conditions S)))) :
    letI := nativeBoundaryChartedSpace (S := S.carrier)
    letI : Fact (0 < collarWidth (initialRelativeFunction (S := S.carrier))
        (core_boundary_conditions S)) :=
      ⟨(collarWidth_spec _ (core_boundary_conditions S)).1⟩
    letI := nativeTopstripChartedSpace
      (initialRelativeFunction (S := S.carrier)) (core_boundary_conditions S)
    initialRelativeFunction (S := S.carrier) (coreNativeCollar S z).val = 1-z.2.val :=
  nativeCollarDiffeomorph_value _ (core_boundary_conditions S) z

/-- The zero-time face is the literal original boundary inclusion. -/
theorem coreNativeCollar_boundary_zero (S : CompactSurfaceCore.{u})
    (q : Boundary (S := S.carrier)) :
    letI := nativeBoundaryChartedSpace (S := S.carrier)
    letI : Fact (0 < collarWidth (initialRelativeFunction (S := S.carrier))
        (core_boundary_conditions S)) :=
      ⟨(collarWidth_spec _ (core_boundary_conditions S)).1⟩
    letI := nativeTopstripChartedSpace
      (initialRelativeFunction (S := S.carrier)) (core_boundary_conditions S)
    (coreNativeCollar S
      (q, ⟨0, le_rfl, (collarWidth_spec _ (core_boundary_conditions S)).1.le⟩)).val = q.val :=
  nativeCollarDiffeomorph_boundary_zero _ (core_boundary_conditions S) q

/-- Actual source boundary membership agrees with the actual zero-time face. -/
theorem coreNativeCollar_boundary_iff (S : CompactSurfaceCore.{u})
    (z : Boundary (S := S.carrier) ×
      ↥(Icc 0 (collarWidth (initialRelativeFunction (S := S.carrier))
        (core_boundary_conditions S)))) :
    letI := nativeBoundaryChartedSpace (S := S.carrier)
    letI : Fact (0 < collarWidth (initialRelativeFunction (S := S.carrier))
        (core_boundary_conditions S)) :=
      ⟨(collarWidth_spec _ (core_boundary_conditions S)).1⟩
    letI := nativeTopstripChartedSpace
      (initialRelativeFunction (S := S.carrier)) (core_boundary_conditions S)
    boundaryModel.IsBoundaryPoint (coreNativeCollar S z).val ↔ z.2.val = 0 :=
  nativeCollarDiffeomorph_originalBoundary_iff _ (core_boundary_conditions S) z

/-- Actual global minimality at an intrinsic interior point implies genuine
original manifold criticality, through the preferred interior coordinates
and the ordinary Fermat theorem. -/
theorem isCritical_of_global_min_interior
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (c : SurfaceInterior S.carrier) (hmin : ∀ q : S.carrier, f c ≤ f q) :
    IsCritical f (c : S.carrier) := by
  have hvalue : coordinateFunction f c (interiorChart c c) = f c := by
    change f ((interiorChart c).symm (interiorChart c c) : S.carrier) = f c
    rw [(interiorChart c).left_inv (mem_chart_source Plane c)]
  have hl : IsLocalMin (coordinateFunction f c) (interiorChart c c) := by
    apply Filter.Eventually.of_forall
    intro y
    rw [hvalue]
    exact hmin ((interiorChart c).symm y : S.carrier)
  exact (preferred_coordinateCritical_iff f.contMDiff c).mp hl.fderiv_eq_zero

/-- Compactness and the genuine relative boundary inequalities force the
unique interior critical point to be an actual global minimum. -/
theorem unique_critical_is_global_min
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (c : SurfaceInterior S.carrier)
    (hcrit : ∀ x : S.carrier, IsCritical f x ↔ x = (c : S.carrier)) :
    ∀ q : S.carrier, f c ≤ f q := by
  obtain ⟨p, _, hpmin⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set S.carrier).Nonempty from ⟨c, mem_univ _⟩)
    f.contMDiff.continuous.continuousOn
  have hpcle : f p ≤ f c := hpmin (mem_univ (c : S.carrier))
  have hpinterior : boundaryModel.IsInteriorPoint p := by
    apply (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).2
    intro hpboundary
    have hfone : f p = 1 := bc.1 p hpboundary
    have hfclt : f c < 1 := bc.2.1 c
    linarith
  let cp : SurfaceInterior S.carrier := ⟨p, hpinterior⟩
  have hpcrit : IsCritical f p :=
    isCritical_of_global_min_interior S f cp
      (fun q => hpmin (mem_univ q))
  have hpc : p = (c : S.carrier) := (hcrit p).1 hpcrit
  intro q
  have hq : f p ≤ f q := hpmin (mem_univ q)
  simpa only [hpc] using hq

/-- A genuine signed native Morse chart at an actual minimum has only
positive squares. The proof tests the actual inverse chart on small coordinate
axis points; no disk diffeomorphism or index certificate is an input. -/
theorem exists_positive_morse_chart_at_minimum
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (c : SurfaceInterior S.carrier)
    (hc : IsNondegenerateInteriorCriticalPoint f c)
    (hmin : ∀ q : S.carrier, f c ≤ f q)
    (U : Set S.carrier) (hU : U ∈ 𝓝 (c : S.carrier)) :
    ∃ ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane,
      c ∈ ψ.source ∧ ψ c = 0 ∧
      IsOpen ((Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source) ∧
      ((Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source) ⊆ U ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
      ContMDiffOn ordinaryModel boundaryModel ∞
        (fun y : Plane => (ψ.symm y : S.carrier)) ψ.target ∧
      (∀ q ∈ ψ.source, f (q : S.carrier) = f (c : S.carrier) +
        ∑ i : Fin 2, (ψ q i)^2) := by
  classical
  obtain ⟨s, ψ, hs, hcψ, hψc, ho, hsub, hf, hinv, horig, heq⟩ :=
    SurfaceMorseCharts.exists_surface_morse_chart_within f c hc U hU
  have hzero : (0 : Plane) ∈ ψ.target := hψc ▸ ψ.map_source hcψ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hzero)
  have hspos : ∀ i, s i = 1 := by
    intro i
    rcases hs i with hneg | hpos
    · let y : Plane := PiLp.single 2 i (ε/2)
      have hy : y ∈ ψ.target := hball (by
        simp only [Metric.mem_ball, dist_zero_right, y, PiLp.norm_single,
          Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith)
      have hsum : ∑ j : Fin 2, s j * (y j)^2 = s i * (ε/2)^2 := by
        simp [y, PiLp.single_apply]
      have hq := heq (ψ.symm y) (ψ.map_target hy)
      rw [ψ.right_inv hy, hsum, hneg] at hq
      have hle := hmin (ψ.symm y : S.carrier)
      have ht : 0 < ε/2 := half_pos hε
      nlinarith [sq_pos_of_pos ht]
    · exact hpos
  refine ⟨ψ, hcψ, hψc, ho, hsub, hf, hinv, horig, ?_⟩
  intro q hq
  simpa only [hspos, one_mul] using heq q hq

/-- A genuine small chart target contains the scaled literal closed disk. -/
theorem scaled_disk_mem_chart_target (S : CompactSurfaceCore.{u})
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (r : ℝ) (hr : 0 ≤ r) (hball : Metric.closedBall 0 r ⊆ ψ.target)
    (p : StandardDiskManifold.Disk) : r • (p : Plane) ∈ ψ.target := by
  apply hball
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hr]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (StandardDiskManifold.disk_norm_le_one p) hr

/-- The chart inverse on a genuinely contained closed ball gives an actual
map from the literal native standard disk to the original carrier. -/
def chartDiskMap (S : CompactSurfaceCore.{u})
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane) (r : ℝ) :
    StandardDiskManifold.Disk → S.carrier :=
  fun p => (ψ.symm (r • (p : Plane)) : S.carrier)

/-- The boundary of the small literal disk is included: smoothness is
composition of its existing native ambient inclusion and the real inverse
chart on its actual target, not a pullback replacement of the whole atlas. -/
theorem chartDiskMap_contMDiff (S : CompactSurfaceCore.{u})
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (r : ℝ) (hr : 0 ≤ r) (hball : Metric.closedBall 0 r ⊆ ψ.target)
    (hinv : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun y : Plane => (ψ.symm y : S.carrier)) ψ.target) :
    ContMDiff boundaryModel boundaryModel ∞ (chartDiskMap S ψ r) := by
  have hscale : ContMDiff boundaryModel ordinaryModel ∞
      (fun p : StandardDiskManifold.Disk => r • (p : Plane)) :=
    (contDiff_const_smul r).contMDiff.comp StandardDiskAmbientSmooth.inclusion_contMDiff
  exact hinv.comp_contMDiff hscale (scaled_disk_mem_chart_target S ψ r hr hball)

theorem chartDiskMap_injective (S : CompactSurfaceCore.{u})
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall 0 r ⊆ ψ.target) :
    Injective (chartDiskMap S ψ r) := by
  intro p q hpq
  have hpoint : ψ.symm (r • (p : Plane)) = ψ.symm (r • (q : Plane)) :=
    Subtype.val_injective hpq
  have hcoord := congrArg ψ hpoint
  rw [ψ.right_inv (scaled_disk_mem_chart_target S ψ r hr.le hball p),
    ψ.right_inv (scaled_disk_mem_chart_target S ψ r hr.le hball q)] at hcoord
  apply Subtype.ext
  have hcancel := congrArg (fun y : Plane => r⁻¹ • y) hcoord
  simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hcancel

/-- The local disk core is an actual compact closed embedded subset of the
unchanged original surface, including its artificial inner level boundary. -/
theorem chartDiskMap_isClosedEmbedding (S : CompactSurfaceCore.{u})
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall 0 r ⊆ ψ.target)
    (hinv : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun y : Plane => (ψ.symm y : S.carrier)) ψ.target) :
    IsClosedEmbedding (chartDiskMap S ψ r) :=
  (chartDiskMap_contMDiff S ψ r hr.le hball hinv).continuous.isClosedEmbedding
    (chartDiskMap_injective S ψ r hr hball)

/-- Exact original scalar value on every point of the actual local disk core.
The native boundary circle of this small disk is the level f(c)+r². -/
theorem chartDiskMap_value (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (c : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (r : ℝ) (hr : 0 ≤ r) (hball : Metric.closedBall 0 r ⊆ ψ.target)
    (heq : ∀ q ∈ ψ.source, f (q : S.carrier) = f c + ∑ i : Fin 2, (ψ q i)^2)
    (p : StandardDiskManifold.Disk) :
    f (chartDiskMap S ψ r p) = f c + r^2 * ‖(p : Plane)‖^2 := by
  have hy := scaled_disk_mem_chart_target S ψ r hr hball p
  have hval := heq (ψ.symm (r • (p : Plane))) (ψ.map_target hy)
  rw [ψ.right_inv hy] at hval
  change f (chartDiskMap S ψ r p) = _ at hval
  rw [← EuclideanSpace.real_norm_sq_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr, mul_pow] at hval
  exact hval

/-- Intrinsic boundary of the literal small disk maps to the exact inner
scalar level, including every native boundary point. -/
theorem chartDiskMap_boundary_level (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (c : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (r : ℝ) (hr : 0 ≤ r) (hball : Metric.closedBall 0 r ⊆ ψ.target)
    (heq : ∀ q ∈ ψ.source, f (q : S.carrier) = f c + ∑ i : Fin 2, (ψ q i)^2)
    (p : StandardDiskManifold.Disk) (hp : boundaryModel.IsBoundaryPoint p) :
    f (chartDiskMap S ψ r p) = f c + r^2 := by
  rw [chartDiskMap_value S f c ψ r hr hball heq p,
    (StandardDiskManifold.intrinsic_boundary_iff p).1 hp]
  simp only [one_pow, mul_one]

/-- A nondegenerate actual minimum produces a genuinely embedded small
native disk core with an exact original scalar clock. Every neighbourhood
and radius guard is constructed here from the actual Morse chart target. -/
theorem exists_local_quadratic_disk_core
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (c : SurfaceInterior S.carrier)
    (hc : IsNondegenerateInteriorCriticalPoint f c)
    (hmin : ∀ q : S.carrier, f c ≤ f q)
    (U : Set S.carrier) (hU : U ∈ 𝓝 (c : S.carrier)) :
    ∃ (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane) (r : ℝ),
      0 < r ∧ c ∈ ψ.source ∧ ψ c = 0 ∧
      Metric.closedBall 0 r ⊆ ψ.target ∧
      range (chartDiskMap S ψ r) ⊆ U ∧
      ContMDiff boundaryModel boundaryModel ∞ (chartDiskMap S ψ r) ∧
      IsClosedEmbedding (chartDiskMap S ψ r) ∧
      (∀ p : StandardDiskManifold.Disk,
        f (chartDiskMap S ψ r p) = f c + r^2 * ‖(p : Plane)‖^2) := by
  obtain ⟨ψ, hcψ, hψc, _, hsub, _, _, hinv, heq⟩ :=
    exists_positive_morse_chart_at_minimum S f c hc hmin U hU
  have hzero : (0 : Plane) ∈ ψ.target := hψc ▸ ψ.map_source hcψ
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hzero)
  have hr : 0 < ε/2 := half_pos hε
  have hb : Metric.closedBall (0 : Plane) (ε/2) ⊆ ψ.target := by
    intro y hy
    apply hεball
    have hn : ‖y‖ ≤ ε/2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  refine ⟨ψ, ε/2, hr, hcψ, hψc, hb, ?_,
    chartDiskMap_contMDiff S ψ (ε/2) hr.le hb hinv,
    chartDiskMap_isClosedEmbedding S ψ (ε/2) hr hb hinv,
    chartDiskMap_value S f c ψ (ε/2) hr.le hb heq⟩
  rintro q ⟨p, rfl⟩
  apply hsub
  exact ⟨ψ.symm ((ε/2) • (p : Plane)),
    ψ.map_target (scaled_disk_mem_chart_target S ψ (ε/2) hr.le hb p), rfl⟩

/-- Equality with the minimum scalar value occurs only at the unique
critical point. Boundary and interior are the actual intrinsic strata. -/
theorem minimum_value_eq_iff (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (c : SurfaceInterior S.carrier)
    (hcrit : ∀ x : S.carrier, IsCritical f x ↔ x = (c : S.carrier))
    (q : S.carrier) : f q = f c ↔ q = (c : S.carrier) := by
  constructor
  · intro heq
    have hqi : boundaryModel.IsInteriorPoint q := by
      apply (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint q).2
      intro hqb
      have hqone : f q = 1 := bc.1 q hqb
      have hclt : f c < 1 := bc.2.1 c
      linarith
    let qi : SurfaceInterior S.carrier := ⟨q, hqi⟩
    have hmin := unique_critical_is_global_min S f bc c hcrit
    have hqcrit : IsCritical f q :=
      isCritical_of_global_min_interior S f qi (fun p => by
        change f q ≤ f p
        rw [heq]
        exact hmin p)
    exact (hcrit q).1 hqcrit
  · rintro rfl
    rfl

theorem unique_critical_strict_min (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (c : SurfaceInterior S.carrier)
    (hcrit : ∀ x : S.carrier, IsCritical f x ↔ x = (c : S.carrier))
    (q : S.carrier) (hq : q ≠ (c : S.carrier)) : f c < f q := by
  have hle := unique_critical_is_global_min S f bc c hcrit q
  have hne : f c ≠ f q := fun he =>
    hq ((minimum_value_eq_iff S f bc c hcrit q).1 he.symm)
  exact lt_of_le_of_ne hle hne

/-- Actual compactness excludes every sufficiently low scalar value from
the complement of any original open neighbourhood of the unique minimum.
This constructs the gap instead of assuming low-sublevel coverage. -/
theorem exists_low_sublevel_inside_neighbourhood (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (c : SurfaceInterior S.carrier)
    (hcrit : ∀ x : S.carrier, IsCritical f x ↔ x = (c : S.carrier))
    (W : Set S.carrier) (hW : IsOpen W) (hcW : (c : S.carrier) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : S.carrier, f q ≤ f c + δ → q ∈ W := by
  by_cases hne : Wᶜ.Nonempty
  · obtain ⟨p, hp, hpmin⟩ := hW.isClosed_compl.isCompact.exists_isMinOn hne
      f.contMDiff.continuous.continuousOn
    have hpc : p ≠ (c : S.carrier) := by
      intro he
      apply hp
      simpa only [he] using hcW
    have hlt := unique_critical_strict_min S f bc c hcrit p hpc
    refine ⟨(f p - f c)/2, by linarith, ?_⟩
    intro q hq
    by_contra hqW
    have hmin : f p ≤ f q := hpmin hqW
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro q _
    by_contra hq
    exact hne ⟨q, hq⟩

/-- The actual quadratic chart identifies the entire low sublevel when the
constructed scalar gap puts that sublevel inside its original chart source. -/
theorem range_chartDiskMap_eq_low_sublevel (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (c : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall 0 r ⊆ ψ.target)
    (heq : ∀ q ∈ ψ.source, f (q : S.carrier) = f c + ∑ i : Fin 2, (ψ q i)^2)
    (hsmall : ∀ q : S.carrier, f q ≤ f c + r^2 →
      q ∈ (Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source) :
    range (chartDiskMap S ψ r) = {q : S.carrier | f q ≤ f c + r^2} := by
  apply Set.ext
  intro q
  constructor
  · rintro ⟨p, rfl⟩
    change f (chartDiskMap S ψ r p) ≤ f c + r^2
    rw [chartDiskMap_value S f c ψ r hr.le hball heq p]
    have hn := StandardDiskManifold.disk_norm_le_one p
    have hn0 := norm_nonneg (p : Plane)
    have hn2 : ‖(p : Plane)‖^2 ≤ 1 := by nlinarith
    simpa only [mul_one] using
      add_le_add_right (mul_le_mul_of_nonneg_left hn2 (sq_nonneg r)) (f c)
  · intro hq
    obtain ⟨qi, hqi, hval⟩ := hsmall q hq
    have hqval : f (qi : S.carrier) = f c + ‖ψ qi‖^2 := by
      simpa only [← EuclideanSpace.real_norm_sq_eq] using heq qi hqi
    have hqle : f (qi : S.carrier) ≤ f c + r^2 := hval.symm ▸ hq
    have hn0 := norm_nonneg (ψ qi)
    have hn : ‖ψ qi‖ ≤ r := by nlinarith
    let p : StandardDiskManifold.Disk := ⟨r⁻¹ • ψ qi, by
      change r⁻¹ • ψ qi ∈ Metric.closedBall (0 : Plane) 1
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      simpa only [div_eq_mul_inv, mul_comm] using (div_le_one hr).2 hn⟩
    refine ⟨p, ?_⟩
    change (ψ.symm (r • (p : Plane)) : S.carrier) = q
    have hscale : r • (p : Plane) = ψ qi := by
      change r • (r⁻¹ • ψ qi) = ψ qi
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hscale, ψ.left_inv hqi]
    exact hval

/-- A genuine one-minimum relative Morse scalar gives an actual whole small
low sublevel which is filled by the literal native quadratic disk core.
The global original surface and its atlas have not been replaced. -/
theorem exists_whole_low_sublevel_disk_core_with_smooth_chart (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hm : IsInteriorMorse f)
    (c : SurfaceInterior S.carrier)
    (hcrit : ∀ x : S.carrier, IsCritical f x ↔ x = (c : S.carrier)) :
    ∃ (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane) (r : ℝ),
      0 < r ∧ f c + r^2 < 1 ∧ Metric.closedBall 0 r ⊆ ψ.target ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      range (chartDiskMap S ψ r) = {q : S.carrier | f q ≤ f c + r^2} ∧
      ContMDiff boundaryModel boundaryModel ∞ (chartDiskMap S ψ r) ∧
      IsClosedEmbedding (chartDiskMap S ψ r) ∧
      (∀ p : StandardDiskManifold.Disk,
        f (chartDiskMap S ψ r p) = f c + r^2 * ‖(p : Plane)‖^2) := by
  have hc := hm c ((hcrit c).2 rfl)
  have hmin := unique_critical_is_global_min S f bc c hcrit
  obtain ⟨ψ, hcψ, hψc, hW, _, hforward, _, hinv, heq⟩ :=
    exists_positive_morse_chart_at_minimum S f c hc hmin univ Filter.univ_mem
  let W : Set S.carrier := (Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source
  have hcW : (c : S.carrier) ∈ W := ⟨c, hcψ, rfl⟩
  obtain ⟨δ, hδ, hgap⟩ := exists_low_sublevel_inside_neighbourhood S f bc c hcrit W hW hcW
  have hzero : (0 : Plane) ∈ ψ.target := hψc ▸ ψ.map_source hcψ
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hzero)
  have hmargin : 0 < 1 - f c := by linarith [bc.2.1 c]
  let r := min (ε/2) (min (δ/2) (min ((1-f c)/2) (1/2)))
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (half_pos hε) (lt_min (half_pos hδ)
      (lt_min (half_pos hmargin) (by norm_num)))
  have hrε : r ≤ ε/2 := min_le_left _ _
  have hrδ : r ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrmargin : r ≤ (1-f c)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrhalf : r ≤ 1/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr2 : r^2 ≤ r := by nlinarith
  have hr2δ : r^2 ≤ δ := by linarith
  have hrbelow : f c + r^2 < 1 := by linarith
  have hb : Metric.closedBall (0 : Plane) r ⊆ ψ.target := by
    intro y hy
    apply hεball
    have hn : ‖y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hsmall : ∀ q : S.carrier, f q ≤ f c + r^2 → q ∈ W := by
    intro q hq
    exact hgap q (hq.trans (add_le_add_right hr2δ (f c)))
  exact ⟨ψ, r, hr, hrbelow, hb, hforward,
    range_chartDiskMap_eq_low_sublevel S f c ψ r hr hb heq hsmall,
    chartDiskMap_contMDiff S ψ r hr.le hb hinv,
    chartDiskMap_isClosedEmbedding S ψ r hr hb hinv,
    chartDiskMap_value S f c ψ r hr.le hb heq⟩

/-- Retains the previously proved public whole-low-core contract. The stronger
chart version additionally supplies the actual forward chart smoothness. -/
theorem exists_whole_low_sublevel_disk_core (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hm : IsInteriorMorse f)
    (c : SurfaceInterior S.carrier)
    (hcrit : ∀ x : S.carrier, IsCritical f x ↔ x = (c : S.carrier)) :
    ∃ (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane) (r : ℝ),
      0 < r ∧ f c + r^2 < 1 ∧ Metric.closedBall 0 r ⊆ ψ.target ∧
      range (chartDiskMap S ψ r) = {q : S.carrier | f q ≤ f c + r^2} ∧
      ContMDiff boundaryModel boundaryModel ∞ (chartDiskMap S ψ r) ∧
      IsClosedEmbedding (chartDiskMap S ψ r) ∧
      (∀ p : StandardDiskManifold.Disk,
        f (chartDiskMap S ψ r p) = f c + r^2 * ‖(p : Plane)‖^2) := by
  obtain ⟨ψ, r, hr, ha, hb, _, hRange, hd, he, hval⟩ :=
    exists_whole_low_sublevel_disk_core_with_smooth_chart S f bc hm c hcrit
  exact ⟨ψ, r, hr, ha, hb, hRange, hd, he, hval⟩

/-- Actual regularity of every level strictly above the unique minimum,
using the genuine native criticality hypothesis. -/
theorem regular_above_unique_critical (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (c : SurfaceInterior S.carrier)
    (hcrit : ∀ x : S.carrier, IsCritical f x ↔ x = (c : S.carrier))
    (a : ℝ) (ha : f c < a) :
    ∀ q : S.carrier, f q = a → ¬IsCritical f q := by
  intro q hq hcq
  have he := (hcrit q).1 hcq
  have hca : f c = a := he ▸ hq
  linarith

/-- The actual smooth quadratic chart and proved whole scalar image give
both native smooth directions on the existing regular sublevel atlas. The
topological bijection and its ambient inverse formula are constructed here. -/
theorem native_low_sublevel_diffeomorph_of_chart
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (c : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (r : ℝ) (hr : 0 < r) (ha : f c + r^2 < 1)
    (hregular : ∀ q : S.carrier, f q = f c + r^2 → ¬IsCritical f q)
    (hball : Metric.closedBall 0 r ⊆ ψ.target)
    (hforward : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (hRange : range (chartDiskMap S ψ r) = {q : S.carrier | f q ≤ f c + r^2})
    (hd : ContMDiff boundaryModel boundaryModel ∞ (chartDiskMap S ψ r)) :
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace
      f bc.1 (f c + r^2) ha hregular
    Nonempty (StandardDiskManifold.Disk ≃ₘ⟮boundaryModel, boundaryModel⟯
      SurfaceRegularSublevelAtlas.Sublevel f (f c + r^2)) := by
  let a := f c + r^2
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 a ha hregular
  let L := SurfaceRegularSublevelAtlas.Sublevel f a
  let d : StandardDiskManifold.Disk → L := fun p =>
    ⟨chartDiskMap S ψ r p, by
      have hp : chartDiskMap S ψ r p ∈ range (chartDiskMap S ψ r) := mem_range_self p
      rw [hRange] at hp
      exact hp⟩
  have hinj : Injective d := by
    intro p q he
    apply chartDiskMap_injective S ψ r hr hball
    exact congrArg (fun x : L => x.val) he
  have hsurj : Surjective d := by
    intro q
    have hq : q.val ∈ range (chartDiskMap S ψ r) := by
      rw [hRange]
      exact q.property
    obtain ⟨p, hp⟩ := hq
    exact ⟨p, Subtype.ext hp⟩
  have hcont : Continuous d := hd.continuous.subtype_mk _
  let h : StandardDiskManifold.Disk ≃ₜ L :=
    (Equiv.ofBijective d ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont hcont.isClosedMap
  have hSmoothForward : ContMDiff boundaryModel boundaryModel ∞ (h : StandardDiskManifold.Disk → L) :=
    (SurfaceRegularSublevelAtlas.native_sublevel_lift_contMDiff_iff_original
      f bc.1 a ha hregular boundaryModel d).2 hd
  let inc : L → SurfaceInterior S.carrier :=
    SurfaceRegularSublevelAtlas.sublevelToInterior f bc.1 a ha
  have hinc : ContMDiff boundaryModel ordinaryModel ∞ inc :=
    SurfaceRegularSublevelAtlas.native_sublevel_inclusion_contMDiff f bc.1 a ha hregular
  have hInvPoint (q : L) : ψ.symm (r • (h.symm q : Plane)) = inc q := by
    apply Subtype.ext
    have he := congrArg Subtype.val (h.apply_symm_apply q)
    exact he
  have hsrc : ∀ q : L, inc q ∈ ψ.source := by
    intro q
    rw [← hInvPoint q]
    exact ψ.map_target (scaled_disk_mem_chart_target S ψ r hr.le hball (h.symm q))
  have hFormula (q : L) : (h.symm q : Plane) = r⁻¹ • ψ (inc q) := by
    rw [← hInvPoint q,
      ψ.right_inv (scaled_disk_mem_chart_target S ψ r hr.le hball (h.symm q)),
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hCoordinates : ContMDiff boundaryModel ordinaryModel ∞ (ψ ∘ inc) :=
    hforward.comp_contMDiff hinc hsrc
  have hInverseAmbient : ContMDiff boundaryModel ordinaryModel ∞
      (fun q : L => (h.symm q : Plane)) := by
    have hs : ContMDiff boundaryModel ordinaryModel ∞
        (fun q : L => r⁻¹ • ψ (inc q)) :=
      (contDiff_const_smul r⁻¹).contMDiff.comp hCoordinates
    exact hs.congr hFormula
  have hSmoothInverse : ContMDiff boundaryModel boundaryModel ∞ (h.symm : L → StandardDiskManifold.Disk) :=
    (contMDiff_disk_target_iff_ambient boundaryModel h.symm).2 hInverseAmbient
  exact ⟨{h.toEquiv with contMDiff_toFun := hSmoothForward, contMDiff_invFun := hSmoothInverse}⟩

/-- A genuine one-minimum relative Morse scalar produces an actual native
disk diffeomorphism on a whole regular low sublevel. The remaining annulus,
outer collar and smooth-cancellation steps are not asserted here. -/
theorem exists_one_minimum_native_low_disk (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hm : IsInteriorMorse f)
    (c : SurfaceInterior S.carrier)
    (hcrit : ∀ x : S.carrier, IsCritical f x ↔ x = (c : S.carrier)) :
    ∃ (a : ℝ) (ha : a < 1)
      (hregular : ∀ q : S.carrier, f q = a → ¬IsCritical f q),
      f c < a ∧
      letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 a ha hregular
      Nonempty (StandardDiskManifold.Disk ≃ₘ⟮boundaryModel, boundaryModel⟯
        SurfaceRegularSublevelAtlas.Sublevel f a) := by
  obtain ⟨ψ, r, hr, ha, hb, hforward, hRange, hd, _, _⟩ :=
    exists_whole_low_sublevel_disk_core_with_smooth_chart S f bc hm c hcrit
  have habove : f c < f c + r^2 := by nlinarith [sq_pos_of_pos hr]
  let hregular := regular_above_unique_critical S f c hcrit (f c + r^2) habove
  exact ⟨f c+r^2, ha, hregular, habove,
    native_low_sublevel_diffeomorph_of_chart S f bc c ψ r hr ha hregular hb hforward hRange hd⟩

/-- For a genuine homeomorphism, actual immersion normal forms of its forward
map imply smoothness of its inverse in the unchanged original native atlases.
This does not manufacture those normal forms from a topological map. -/
theorem homeomorph_inverse_contMDiff_of_pointwise_immersion
    (S : CompactSurfaceCore.{u}) (h : S.carrier ≃ₜ StandardDiskManifold.Disk)
    (hi : ∀ x, IsImmersionAt boundaryModel boundaryModel ∞ (h : S.carrier → _) x) :
    ContMDiff boundaryModel boundaryModel ∞ (h.symm : StandardDiskManifold.Disk → S.carrier) := by
  intro y
  have hi' : IsImmersionAt boundaryModel boundaryModel ∞ (h : S.carrier → _)
      (h.symm y) := hi (h.symm y)
  apply (ContMDiffAt.iff_comp_isImmersionAt hi').2
  refine ⟨h.symm.continuous.continuousAt, ?_⟩
  have hcomp : (h : S.carrier → _) ∘ h.symm = id := by
    funext z
    exact h.apply_symm_apply z
  rw [hcomp]
  exact contMDiffAt_id

/-- Both native smooth directions follow from actual pointwise immersion
normal forms and the genuine homeomorphism, with exactly the same underlying
bijection. It is an honest conditional intermediate construction. -/
def nativeDiskDiffeomorphOfImmersion
    (S : CompactSurfaceCore.{u}) (h : S.carrier ≃ₜ StandardDiskManifold.Disk)
    (hi : ∀ x, IsImmersionAt boundaryModel boundaryModel ∞ (h : S.carrier → _) x) :
    S.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯ StandardDiskManifold.Disk where
  toEquiv := h.toEquiv
  contMDiff_toFun := fun x => (hi x).contMDiffAt
  contMDiff_invFun := homeomorph_inverse_contMDiff_of_pointwise_immersion S h hi

@[simp] theorem nativeDiskDiffeomorphOfImmersion_toHomeomorph
    (S : CompactSurfaceCore.{u}) (h : S.carrier ≃ₜ StandardDiskManifold.Disk)
    (hi : ∀ x, IsImmersionAt boundaryModel boundaryModel ∞ (h : S.carrier → _) x) :
    (nativeDiskDiffeomorphOfImmersion S h hi).toHomeomorph = h := by
  rfl

/-- Actual local forward branches transfer their native immersion normal forms
to the specified homeomorphism on the genuine open cover. Equality includes
the boundary/seam points because the sets are open in the actual core. -/
theorem pointwise_immersion_of_local_branches
    (S : CompactSurfaceCore.{u}) (h : S.carrier ≃ₜ StandardDiskManifold.Disk)
    {ι : Type v} (U : ι → Set S.carrier) (g : ι → S.carrier → StandardDiskManifold.Disk)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (heq : ∀ i, EqOn (g i) h (U i))
    (hi : ∀ i, ∀ x ∈ U i, IsImmersionAt boundaryModel boundaryModel ∞ (g i) x) :
    ∀ x, IsImmersionAt boundaryModel boundaryModel ∞ (h : S.carrier → _) x := by
  intro x
  obtain ⟨i, hxi⟩ := hc x
  apply (hi i x hxi).congr_of_eventuallyEq
  filter_upwards [(ho i).mem_nhds hxi] with y hy
  exact heq i hy

/-- Local branches plus the actual global topological bijection give one
whole native diffeomorphism. Producing the compatible regular branches and
the new smooth topological bijection remains a separate obligation. -/
def nativeDiskDiffeomorphOfLocalBranches
    (S : CompactSurfaceCore.{u}) (h : S.carrier ≃ₜ StandardDiskManifold.Disk)
    {ι : Type v} (U : ι → Set S.carrier) (g : ι → S.carrier → StandardDiskManifold.Disk)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (heq : ∀ i, EqOn (g i) h (U i))
    (hi : ∀ i, ∀ x ∈ U i, IsImmersionAt boundaryModel boundaryModel ∞ (g i) x) :
    S.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯ StandardDiskManifold.Disk :=
  nativeDiskDiffeomorphOfImmersion S h
    (pointwise_immersion_of_local_branches S h U g ho hc heq hi)


/-- A global scalar inverse is constructed from actual positive derivative and
surjectivity. Neither an inverse map nor a diffeomorphism is an input. -/
def realDiffeomorphOfPositiveDerivative (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ t, 0 < deriv f t)
    (hsurj : Surjective f) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := by
  have hmono : StrictMono f := strictMono_of_deriv_pos hpos
  let e : ℝ ≃ ℝ := Equiv.ofBijective f ⟨hmono.injective, hsurj⟩
  have hopen : IsOpenMap f := isOpenMap_of_hasStrictDerivAt
    (fun t => hf.hasStrictDerivAt (by simp)) (fun t => ne_of_gt (hpos t))
  let h : ℝ ≃ₜ ℝ := e.toHomeomorphOfContinuousOpen hf.continuous hopen
  have hinv : ContDiff ℝ ∞ (h.symm : ℝ → ℝ) := h.contDiff_symm_deriv
    (fun t => ne_of_gt (hpos t))
    (fun t => (hf.differentiable (by simp) t).hasDerivAt) hf
  exact { toEquiv := h.toEquiv
          contMDiff_toFun := hf.contMDiff
          contMDiff_invFun := hinv.contMDiff }

@[simp] theorem realDiffeomorphOfPositiveDerivative_apply (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ t, 0 < deriv f t)
    (hsurj : Surjective f) (t : ℝ) :
    realDiffeomorphOfPositiveDerivative f hf hpos hsurj t = f t := rfl

/-- A genuine smooth bump gives a positive increasing collar time change.
It moves the outer endpoint inward and is exactly the identity throughout an
open neighbourhood of the inner collar endpoint. Both inverse directions are
proved on the full real line before any native interval restriction. -/
theorem exists_smooth_inward_collar_clock (w : ℝ) (hw : 0 < w) :
    ∃ (ε : ℝ) (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ),
      0 < ε ∧ ε < w/4 ∧ StrictMono D ∧ D 0 = ε ∧ D w = w ∧
      (∀ t : ℝ, w/2 ≤ t → D t = t) ∧
      (∀ t : ℝ, t ≤ -(w/2) → D t = t) := by
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨w/4, w/2, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hχdiff : Differentiable ℝ (χ : ℝ → ℝ) := hχ.differentiable (by simp)
  have hχderiv : Continuous (deriv (χ : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp hχ).2.continuous
  obtain ⟨B, hB⟩ := hχderiv.bounded_above_of_compact_support χ.hasCompactSupport.deriv
  let M : ℝ := max B 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right B 0]
  have hBM : B ≤ M := by dsimp [M]; linarith [le_max_left B 0]
  let ε : ℝ := min (w/8) (1/(2*M))
  have hε : 0 < ε := lt_min (by linarith) (div_pos zero_lt_one (by positivity))
  have hεw : ε < w/4 := (min_le_left _ _).trans_lt (by linarith)
  have hεM : ε*M ≤ 1/2 := by
    have hb : ε ≤ 1/(2*M) := min_le_right _ _
    have hc := (le_div_iff₀ (show 0 < 2*M by positivity)).1 hb
    nlinarith
  let u : ℝ → ℝ := fun t => t + ε * χ t
  have hu : ContDiff ℝ ∞ u := contDiff_id.add (contDiff_const.mul hχ)
  have hdu (t : ℝ) : HasDerivAt u (1 + ε * deriv (χ : ℝ → ℝ) t) t :=
    (hasDerivAt_id t).add ((hχdiff t).hasDerivAt.const_mul ε)
  have hpos (t : ℝ) : 0 < deriv u t := by
    rw [(hdu t).deriv]
    have hbB : |deriv (χ : ℝ → ℝ) t| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB t
    have hb : |deriv (χ : ℝ → ℝ) t| ≤ M := hbB.trans hBM
    have hlower := (abs_le.mp hb).1
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hlower)]
  have hright (t : ℝ) (ht : w/2 ≤ t) : u t = t := by
    have hz : χ t = 0 := χ.zero_of_le_dist (by
      simpa only [χ, Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ t by linarith)] using ht)
    simp [u, hz]
  have hleft (t : ℝ) (ht : t ≤ -(w/2)) : u t = t := by
    have hz : χ t = 0 := χ.zero_of_le_dist (by
      dsimp [χ]
      rw [Real.dist_eq, sub_zero, abs_of_nonpos (show t ≤ 0 by linarith)]
      linarith)
    simp [u, hz]
  have hsurj : Surjective u := by
    intro y
    let L := min (-w) (y-1)
    let R := max w (y+1)
    have hL : L ≤ -(w/2) := by dsimp [L]; linarith [min_le_left (-w) (y-1)]
    have hR : w/2 ≤ R := by dsimp [R]; linarith [le_max_left w (y+1)]
    have hLy : L ≤ y := by dsimp [L]; linarith [min_le_right (-w) (y-1)]
    have hyR : y ≤ R := by dsimp [R]; linarith [le_max_right w (y+1)]
    have hab : L ≤ R := hLy.trans hyR
    have hy : y ∈ Set.Icc (u L) (u R) := by
      rw [hleft L hL, hright R hR]
      exact ⟨hLy, hyR⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hu.continuous.continuousOn hy
    exact ⟨t, ht⟩
  let D := realDiffeomorphOfPositiveDerivative u hu hpos hsurj
  have hD (t : ℝ) : D t = u t := rfl
  have hzero : χ 0 = 1 := χ.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_self]
    dsimp [χ]
    linarith)
  refine ⟨ε, D, hε, hεw, strictMono_of_deriv_pos hpos, ?_, ?_, ?_, ?_⟩
  · rw [hD]; simp [u, hzero]
  · exact hright w (by linarith)
  · exact hright
  · exact hleft


/-- Restrict the actually constructed real clock to its true native compact
intervals. The original named Icc atlases are kept at both endpoints. -/
def inwardClockIccDiffeomorph (w ε : ℝ) [Fact (0 < w)] [Fact (ε < w)]
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D w = w) :
    ↥(Icc 0 w) ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ ↥(Icc ε w) := by
  let e : ↥(Icc 0 w) ≃ ↥(Icc ε w) :=
    { toFun := fun p => ⟨D p, by
        constructor
        · rw [← hzero]; exact hmono.monotone p.2.1
        · simpa only [hupper] using hmono.monotone p.2.2⟩
      invFun := fun q => ⟨D.symm q, by
        constructor
        · apply hmono.le_iff_le.mp
          rw [D.apply_symm_apply, hzero]; exact q.2.1
        · apply hmono.le_iff_le.mp
          rw [D.apply_symm_apply, hupper]; exact q.2.2⟩
      left_inv := by intro p; apply Subtype.ext; exact D.symm_apply_apply p
      right_inv := by intro q; apply Subtype.ext; exact D.apply_symm_apply q }
  have he : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ e := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    exact ⟨(D.contMDiff.continuous.comp continuous_subtype_val).subtype_mk (fun p => (e p).property),
      D.contMDiff.comp contMDiff_subtypeVal_Icc⟩
  have hei : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ e.symm := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    exact ⟨(D.symm.contMDiff.continuous.comp continuous_subtype_val).subtype_mk (fun q => (e.symm q).property),
      D.symm.contMDiff.comp contMDiff_subtypeVal_Icc⟩
  exact { toEquiv := e, contMDiff_toFun := he, contMDiff_invFun := hei }

@[simp] theorem inwardClockIccDiffeomorph_value (w ε : ℝ)
    [Fact (0 < w)] [Fact (ε < w)]
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D w = w) (p : ↥(Icc 0 w)) :
    (inwardClockIccDiffeomorph w ε D hmono hzero hupper p).val = D p := rfl

/-- Existence of the actual native interval time change, with no assumed
clock or inverse and with an exact identity on the inner half collar. -/
theorem exists_native_inward_collar_clock (w : ℝ) (hw : 0 < w) :
    ∃ (ε : ℝ) (hε : ε < w), 0 < ε ∧ ε < w/4 ∧
      letI : Fact (0 < w) := ⟨hw⟩
      letI : Fact (ε < w) := ⟨hε⟩
      ∃ d : ↥(Icc 0 w) ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ ↥(Icc ε w),
        (d ⟨0, le_rfl, hw.le⟩).val = ε ∧
        ∀ t : ↥(Icc 0 w), w/2 ≤ t.val → (d t).val = t.val := by
  obtain ⟨ε, D, hεpos, hεsmall, hmono, hzero, hupper, hfix, _⟩ :=
    exists_smooth_inward_collar_clock w hw
  have hε : ε < w := hεsmall.trans (by linarith)
  let _ : Fact (0 < w) := ⟨hw⟩
  let _ : Fact (ε < w) := ⟨hε⟩
  refine ⟨ε, hε, hεpos, hεsmall,
    inwardClockIccDiffeomorph w ε D hmono hzero hupper, ?_, ?_⟩
  · exact hzero
  · intro t ht; exact hfix t ht


section CompressedOuterCollar
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeBandProduct
variable (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f)
local instance : ChartedSpace ℝ (Boundary (S := S.carrier)) :=
  nativeBoundaryChartedSpace (S := S.carrier)
local instance : Fact (0 < collarWidth f bc) := ⟨(collarWidth_spec f bc).1⟩
local instance : ChartedSpace HalfPlane (OriginalTopstrip f bc) :=
  nativeTopstripChartedSpace f bc

/-- Actual collar compression on the unchanged original surface. Its real
clock will be produced by the bump construction in the existence theorem. -/
def compressedCollarForward (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (z : Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc))) : S.carrier :=
  (nativeCollarDiffeomorph f bc (z.1, ⟨D z.2, by
    constructor
    · exact hε.trans (by simpa only [hzero] using hmono.monotone z.2.2.1)
    · simpa only [hupper] using hmono.monotone z.2.2.2⟩)).val

/-- Whole compressed strip, genuine native smoothness/injectivity and exact
identity at the inner seam are outputs of Core/f/bc. No collar or clock is
assumed. This is the geometric collar component of the still-open global glue. -/
theorem exists_native_compressed_outer_collar :
    ∃ (ε : ℝ), 0 < ε ∧ ε < collarWidth f bc / 4 ∧
      ∃ j : Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc)) → S.carrier,
        ContMDiff bandModel boundaryModel ∞ j ∧ Injective j ∧
        range j = {q : S.carrier | f q ∈ Icc (1-collarWidth f bc) (1-ε)} ∧
        (∀ z, collarWidth f bc/2 ≤ z.2.val →
          j z = (nativeCollarDiffeomorph f bc z).val) ∧
        (∀ q : Boundary (S := S.carrier),
          f (j (q,⟨0,le_rfl,(collarWidth_spec f bc).1.le⟩)) = 1-ε ∧
          ¬boundaryModel.IsBoundaryPoint
            (j (q,⟨0,le_rfl,(collarWidth_spec f bc).1.le⟩))) := by
  let w := collarWidth f bc
  have hw : 0 < w := (collarWidth_spec f bc).1
  obtain ⟨ε, D, hε, hεsmall, hmono, hzero, hupper, hfix, _⟩ :=
    exists_smooth_inward_collar_clock w hw
  let τ : ↥(Icc 0 w) → ↥(Icc 0 w) := fun t => ⟨D t, by
    constructor
    · exact hε.le.trans (by simpa only [hzero] using hmono.monotone t.2.1)
    · simpa only [hupper] using hmono.monotone t.2.2⟩
  let e := nativeCollarDiffeomorph f bc
  let j := compressedCollarForward S f bc ε hε.le D hmono hzero hupper
  have hj (z : Boundary (S := S.carrier) × ↥(Icc 0 w)) :
      j z = (e (z.1, τ z.2)).val := rfl
  have hτ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ τ := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    exact ⟨(D.contMDiff.continuous.comp continuous_subtype_val).subtype_mk
      (fun t => (τ t).property), D.contMDiff.comp contMDiff_subtypeVal_Icc⟩
  have hjSmooth : ContMDiff bandModel boundaryModel ∞ j :=
    (nativeTopstrip_inclusion_contMDiff f bc).comp
      (e.contMDiff.comp (contMDiff_fst.prodMk (hτ.comp contMDiff_snd)))
  have hjInj : Injective j := by
    intro z z' hz
    have hpair : (z.1, τ z.2) = (z'.1, τ z'.2) := e.injective (Subtype.ext hz)
    apply Prod.ext
    · have hp1 := congrArg (fun x : Boundary (S := S.carrier) × ↥(Icc 0 w) => x.1) hpair
      exact hp1
    · apply Subtype.ext
      apply D.injective
      exact congrArg (fun x : Boundary (S := S.carrier) × ↥(Icc 0 w) => x.2.val) hpair
  have hjValue (z : Boundary (S := S.carrier) × ↥(Icc 0 w)) :
      f (j z) = 1-D z.2 := nativeCollarDiffeomorph_value f bc (z.1,τ z.2)
  have hRange : range j = {q : S.carrier | f q ∈ Icc (1-w) (1-ε)} := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      change f (j z) ∈ Icc (1-w) (1-ε)
      rw [hjValue z]
      have hl : ε ≤ D z.2 := by simpa only [hzero] using hmono.monotone z.2.2.1
      have hu : D z.2 ≤ w :=
        (show D z.2 ≤ D w from hmono.monotone z.2.2.2).trans_eq hupper
      constructor <;> linarith
    · intro hq
      have hqStrip : f q ∈ Icc (1-w) 1 := ⟨hq.1, by linarith [hq.2]⟩
      let r : OriginalTopstrip f bc := ⟨q,hqStrip⟩
      let z := e.symm r
      have hzTime : z.2.val = 1-f q := nativeCollarDiffeomorph_inverse_time f bc r
      have hLow : ε ≤ 1-f q := by linarith [hq.2]
      have hHigh : 1-f q ≤ w := by linarith [hq.1]
      let t : ↥(Icc 0 w) := ⟨D.symm (1-f q), by
        constructor
        · apply hmono.le_iff_le.mp
          rw [D.apply_symm_apply, hzero]; exact hLow
        · apply hmono.le_iff_le.mp
          rw [D.apply_symm_apply, hupper]; exact hHigh⟩
      have ht : τ t = z.2 := by
        apply Subtype.ext
        change D (D.symm (1-f q)) = z.2.val
        rw [D.apply_symm_apply, hzTime]
      refine ⟨(z.1,t), ?_⟩
      rw [hj, ht]
      exact congrArg (fun x : OriginalTopstrip f bc => x.val) (e.apply_symm_apply r)
  refine ⟨ε, hε, hεsmall, j, hjSmooth, hjInj, hRange, ?_, ?_⟩
  · intro z hz
    have ht : τ z.2 = z.2 := by
      apply Subtype.ext
      exact hfix z.2 hz
    rw [hj, ht]
  · intro q
    let z : Boundary (S := S.carrier) × ↥(Icc 0 w) := (q,⟨0,le_rfl,hw.le⟩)
    have ht : (τ z.2).val = ε := hzero
    constructor
    · rw [hjValue]; simp only [hzero]
    · rw [hj]
      intro hb
      have hn := (nativeCollarDiffeomorph_originalBoundary_iff f bc (z.1,τ z.2)).mp hb
      rw [ht] at hn
      exact hε.ne' hn


/-- The actual scalar supplied by the boundary contract never exceeds one. -/
theorem relativeFunction_le_one (bc : RelativeBoundaryConditions f) (q : S.carrier) : f q ≤ 1 := by
  rcases boundaryModel.isInteriorPoint_or_isBoundaryPoint q with hi | hb
  · exact (bc.2.1 ⟨q,hi⟩).le
  · exact (bc.1 q hb).le

/-- Smoothness of the explicit clock-compressed collar, for the actual clock
produced earlier. This is independent of the still-open global inverse. -/
theorem compressedCollarForward_contMDiff (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc) :
    ContMDiff bandModel boundaryModel ∞
      (compressedCollarForward S f bc ε hε D hmono hzero hupper) := by
  let τ : ↥(Icc 0 (collarWidth f bc)) → ↥(Icc 0 (collarWidth f bc)) := fun t =>
    ⟨D t, by
      constructor
      · exact hε.trans (by simpa only [hzero] using hmono.monotone t.2.1)
      · simpa only [hupper] using hmono.monotone t.2.2⟩
  have hτ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ τ := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    exact ⟨(D.contMDiff.continuous.comp continuous_subtype_val).subtype_mk
      (fun t => (τ t).property), D.contMDiff.comp contMDiff_subtypeVal_Icc⟩
  exact (nativeTopstrip_inclusion_contMDiff f bc).comp
    ((nativeCollarDiffeomorph f bc).contMDiff.comp
      (contMDiff_fst.prodMk (hτ.comp contMDiff_snd)))

theorem compressedCollarForward_value (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (z : Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc))) :
    f (compressedCollarForward S f bc ε hε D hmono hzero hupper z) = 1-D z.2 := by
  unfold compressedCollarForward
  exact nativeCollarDiffeomorph_value f bc _

theorem compressedCollarForward_eq_collar (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (hfix : ∀ t : ℝ, collarWidth f bc/2 ≤ t → D t = t)
    (z : Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc)))
    (hz : collarWidth f bc/2 ≤ z.2.val) :
    compressedCollarForward S f bc ε hε D hmono hzero hupper z =
      (nativeCollarDiffeomorph f bc z).val := by
  unfold compressedCollarForward
  apply congrArg (fun x : Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc)) =>
    (nativeCollarDiffeomorph f bc x).val)
  apply Prod.ext
  · rfl
  · apply Subtype.ext; exact hfix z.2 hz

/-- The globally defined map uses the SAME actual native collar on its strip,
and the identity elsewhere on the original surface. -/
def clockCollarCompression (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (q : S.carrier) : S.carrier := by
  classical
  exact if hq : 1-collarWidth f bc ≤ f q then
    compressedCollarForward S f bc ε hε D hmono hzero hupper
      ((nativeCollarDiffeomorph f bc).symm
        ⟨q,⟨hq,relativeFunction_le_one S f bc q⟩⟩)
    else q

/-- The branches agree on a genuine open neighbourhood of the artificial seam. -/
theorem clockCollarCompression_eq_self_below_half (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (hfix : ∀ t : ℝ, collarWidth f bc/2 ≤ t → D t = t)
    (q : S.carrier) (hq : f q ≤ 1-collarWidth f bc/2) :
    clockCollarCompression S f bc ε hε D hmono hzero hupper q = q := by
  classical
  unfold clockCollarCompression
  split_ifs with hstrip
  · let r : OriginalTopstrip f bc := ⟨q,⟨hstrip,relativeFunction_le_one S f bc q⟩⟩
    have ht : collarWidth f bc/2 ≤ ((nativeCollarDiffeomorph f bc).symm r).2.val := by
      rw [nativeCollarDiffeomorph_inverse_time f bc r]
      linarith
    rw [compressedCollarForward_eq_collar S f bc ε hε D hmono hzero hupper hfix _ ht]
    exact congrArg (fun x : OriginalTopstrip f bc => x.val)
      ((nativeCollarDiffeomorph f bc).apply_symm_apply r)
  · rfl

/-- Actual local-to-global smooth gluing, with both branches supplied from
primitive clock/collar geometry and equality proved on the open overlap. -/
theorem clockCollarCompression_contMDiff (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (hfix : ∀ t : ℝ, collarWidth f bc/2 ≤ t → D t = t) :
    ContMDiff boundaryModel boundaryModel ∞
      (clockCollarCompression S f bc ε hε D hmono hzero hupper) := by
  classical
  let F := clockCollarCompression S f bc ε hε D hmono hzero hupper
  let U : TopologicalSpace.Opens S.carrier :=
    ⟨{q | 1-collarWidth f bc < f q}, isOpen_lt continuous_const f.contMDiff.continuous⟩
  let g : U → OriginalTopstrip f bc := fun q =>
    ⟨q.val,⟨(show 1-collarWidth f bc < f q.val from q.property).le,
      relativeFunction_le_one S f bc q⟩⟩
  have hg : ContMDiff boundaryModel boundaryModel ∞ g := by
    apply (nativeTopstrip_lift_contMDiff_iff_original f bc g).mpr
    exact contMDiff_subtype_val
  have hFU : ContMDiff boundaryModel boundaryModel ∞ (fun q : U => F q.val) := by
    have hc := (compressedCollarForward_contMDiff S f bc ε hε D hmono hzero hupper).comp
      ((nativeCollarDiffeomorph f bc).symm.contMDiff.comp hg)
    convert hc using 1
    funext q
    have hqU : 1-collarWidth f bc < f q.val := q.property
    simp only [F, clockCollarCompression, dite_eq_left hqU.le, g, Function.comp_apply]
  intro q
  by_cases hq : f q < 1-collarWidth f bc/2
  · have hV : IsOpen {x : S.carrier | f x < 1-collarWidth f bc/2} :=
      isOpen_lt f.contMDiff.continuous continuous_const
    have heq : F =ᶠ[𝓝 q] id := Filter.mem_of_superset (hV.mem_nhds hq) (fun x hx =>
      clockCollarCompression_eq_self_below_half S f bc ε hε D hmono hzero hupper hfix x hx.le)
    exact contMDiffAt_id.congr_of_eventuallyEq heq
  · have hU : q ∈ U := by
      change 1-collarWidth f bc < f q
      have hw := (collarWidth_spec f bc).1
      linarith
    exact (contMDiffAt_subtype_iff (U := U) (f := F) (x := ⟨q,hU⟩)).mp (hFU ⟨q,hU⟩)


theorem compressedCollarForward_injective (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc) :
    Injective (compressedCollarForward S f bc ε hε D hmono hzero hupper) := by
  intro z z' hz
  unfold compressedCollarForward at hz
  have hp := (nativeCollarDiffeomorph f bc).injective (Subtype.ext hz)
  apply Prod.ext
  · have hp1 := congrArg
      (fun x : Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc)) => x.1) hp
    exact hp1
  · apply Subtype.ext
    apply D.injective
    exact congrArg
      (fun x : Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc)) => x.2.val) hp

theorem compressedCollarForward_range (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc) :
    range (compressedCollarForward S f bc ε hε D hmono hzero hupper) =
      {q : S.carrier | f q ∈ Icc (1-collarWidth f bc) (1-ε)} := by
  let w := collarWidth f bc
  let e := nativeCollarDiffeomorph f bc
  let j := compressedCollarForward S f bc ε hε D hmono hzero hupper
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    change f (j z) ∈ Icc (1-w) (1-ε)
    rw [compressedCollarForward_value S f bc ε hε D hmono hzero hupper z]
    have hl : ε ≤ D z.2 := by simpa only [hzero] using hmono.monotone z.2.2.1
    have hu : D z.2 ≤ w := (show D z.2 ≤ D w from hmono.monotone z.2.2.2).trans_eq hupper
    constructor <;> linarith
  · intro hq
    have hqStrip : f q ∈ Icc (1-w) 1 := ⟨hq.1, by linarith [hq.2]⟩
    let r : OriginalTopstrip f bc := ⟨q,hqStrip⟩
    let z := e.symm r
    have hzTime : z.2.val = 1-f q := nativeCollarDiffeomorph_inverse_time f bc r
    have hLow : ε ≤ 1-f q := by linarith [hq.2]
    have hHigh : 1-f q ≤ w := by linarith [hq.1]
    let t : ↥(Icc 0 w) := ⟨D.symm (1-f q), by
      constructor
      · apply hmono.le_iff_le.mp
        rw [D.apply_symm_apply, hzero]; exact hLow
      · apply hmono.le_iff_le.mp
        rw [D.apply_symm_apply, hupper]; exact hHigh⟩
    refine ⟨(z.1,t), ?_⟩
    have hpair : (z.1, (⟨D t, by
        constructor
        · exact hε.trans (by simpa only [hzero] using hmono.monotone t.2.1)
        · exact (show D t ≤ D w from hmono.monotone t.2.2).trans_eq hupper⟩ : ↥(Icc 0 w))) = z := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change D (D.symm (1-f q)) = z.2.val
        rw [D.apply_symm_apply, hzTime]
    change (e (z.1, _)).val = q
    rw [hpair]
    exact congrArg (fun x : OriginalTopstrip f bc => x.val) (e.apply_symm_apply r)

theorem clockCollarCompression_on_collar (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (z : Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc))) :
    clockCollarCompression S f bc ε hε D hmono hzero hupper
      (nativeCollarDiffeomorph f bc z).val =
      compressedCollarForward S f bc ε hε D hmono hzero hupper z := by
  classical
  have hq : 1-collarWidth f bc ≤ f (nativeCollarDiffeomorph f bc z).val := by
    rw [nativeCollarDiffeomorph_value f bc z]
    linarith [z.2.2.2]
  unfold clockCollarCompression
  rw [dite_eq_left hq]
  change compressedCollarForward S f bc ε hε D hmono hzero hupper
      ((nativeCollarDiffeomorph f bc).symm (nativeCollarDiffeomorph f bc z)) = _
  rw [Diffeomorph.symm_apply_apply]

/-- The actual global compression fills exactly the whole closed sublevel,
including its new boundary. It is not a proper subset or a local collar image. -/
theorem clockCollarCompression_range (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc) :
    range (clockCollarCompression S f bc ε hε D hmono hzero hupper) =
      {q : S.carrier | f q ≤ 1-ε} := by
  classical
  let F := clockCollarCompression S f bc ε hε D hmono hzero hupper
  let j := compressedCollarForward S f bc ε hε D hmono hzero hupper
  have hεw : ε < collarWidth f bc := by
    have ht := hmono (collarWidth_spec f bc).1
    simpa only [hzero, hupper] using ht
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : 1-collarWidth f bc ≤ f x
    · have hF : F x ∈ range j := by
        refine ⟨(nativeCollarDiffeomorph f bc).symm
          ⟨x,⟨hx,relativeFunction_le_one S f bc x⟩⟩, ?_⟩
        simp only [F, clockCollarCompression, dite_eq_left hx, j]
      rw [compressedCollarForward_range S f bc ε hε D hmono hzero hupper] at hF
      exact hF.2
    · have hFx : F x = x := by simp only [F,clockCollarCompression,dite_eq_right hx]
      change f (F x) ≤ 1-ε
      rw [hFx]
      linarith [lt_of_not_ge hx]
  · intro hq
    change f q ≤ 1-ε at hq
    by_cases hx : 1-collarWidth f bc ≤ f q
    · have hj : q ∈ range j := by
        rw [compressedCollarForward_range S f bc ε hε D hmono hzero hupper]
        exact ⟨hx,hq⟩
      obtain ⟨z,hz⟩ := hj
      refine ⟨(nativeCollarDiffeomorph f bc z).val, ?_⟩
      rw [clockCollarCompression_on_collar S f bc ε hε D hmono hzero hupper]
      exact hz
    · exact ⟨q, by simp only [clockCollarCompression,dite_eq_right hx]⟩

/-- The same actual clock and whole collar geometry prove global injectivity. -/
theorem clockCollarCompression_injective (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc) :
    Injective (clockCollarCompression S f bc ε hε D hmono hzero hupper) := by
  classical
  let F := clockCollarCompression S f bc ε hε D hmono hzero hupper
  let j := compressedCollarForward S f bc ε hε D hmono hzero hupper
  let e := nativeCollarDiffeomorph f bc
  have hjinj : Injective j := compressedCollarForward_injective S f bc ε hε D hmono hzero hupper
  have hInside (q : S.carrier) (hq : 1-collarWidth f bc ≤ f q) :
      1-collarWidth f bc ≤ f (F q) := by
    have hF : F q ∈ range j := by
      refine ⟨e.symm ⟨q,⟨hq,relativeFunction_le_one S f bc q⟩⟩, ?_⟩
      simp only [F,clockCollarCompression,dite_eq_left hq,j,e]
    rw [compressedCollarForward_range S f bc ε hε D hmono hzero hupper] at hF
    exact hF.1
  intro q q' heq
  by_cases hq : 1-collarWidth f bc ≤ f q
  · by_cases hq' : 1-collarWidth f bc ≤ f q'
    · have hjEq : j (e.symm ⟨q,⟨hq,relativeFunction_le_one S f bc q⟩⟩) =
          j (e.symm ⟨q',⟨hq',relativeFunction_le_one S f bc q'⟩⟩) := by
        simpa only [F,clockCollarCompression,dite_eq_left hq,dite_eq_left hq',j,e] using heq
      have hp := congrArg (fun z => (e z).val) (hjinj hjEq)
      simpa only [e.apply_symm_apply] using hp
    · have hlow := hInside q hq
      have hq'lt := lt_of_not_ge hq'
      have hFq' : F q' = q' := by simp only [F,clockCollarCompression,dite_eq_right hq']
      change F q = F q' at heq
      rw [heq,hFq'] at hlow
      linarith
  · by_cases hq' : 1-collarWidth f bc ≤ f q'
    · have hlow := hInside q' hq'
      have hqlt := lt_of_not_ge hq
      have hFq : F q = q := by simp only [F,clockCollarCompression,dite_eq_right hq]
      change F q = F q' at heq
      rw [← heq,hFq] at hlow
      linarith
    · simpa only [F,clockCollarCompression,dite_eq_right hq,dite_eq_right hq'] using heq


/-- The genuine global homeomorphism onto the entire literal closed sublevel
is generated by the actual clock/compression. No homeomorphism is assumed. -/
def clockCollarCompressionHomeomorph (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (hfix : ∀ t : ℝ, collarWidth f bc/2 ≤ t → D t = t) :
    S.carrier ≃ₜ SurfaceRegularSublevelAtlas.Sublevel f (1-ε) := by
  let F := clockCollarCompression S f bc ε hε D hmono hzero hupper
  have hRange : range F = {q : S.carrier | f q ≤ 1-ε} :=
    clockCollarCompression_range S f bc ε hε D hmono hzero hupper
  let k : S.carrier → SurfaceRegularSublevelAtlas.Sublevel f (1-ε) := fun q =>
    ⟨F q, by
      have hr : F q ∈ range F := mem_range_self q
      rw [hRange] at hr
      exact hr⟩
  have hk : Continuous k :=
    (clockCollarCompression_contMDiff S f bc ε hε D hmono hzero hupper hfix).continuous.subtype_mk
      (fun q => (k q).property)
  have hinj : Injective k := by
    intro q q' hq
    exact clockCollarCompression_injective S f bc ε hε D hmono hzero hupper
      (congrArg (fun x : SurfaceRegularSublevelAtlas.Sublevel f (1-ε) => x.val) hq)
  have hsurj : Surjective k := by
    intro r
    have hr : r.val ∈ range F := by rw [hRange]; exact r.property
    obtain ⟨q,hq⟩ := hr
    exact ⟨q,Subtype.ext hq⟩
  exact (Equiv.ofBijective k ⟨hinj,hsurj⟩).toHomeomorphOfContinuousClosed hk hk.isClosedMap

/-- The forward direction is smooth in the actual native regular-sublevel
atlas, not merely into the original ambient surface or a replaced atlas. -/
theorem clockCollarCompressionHomeomorph_contMDiff (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (hfix : ∀ t : ℝ, collarWidth f bc/2 ≤ t → D t = t)
    (hb : 1-ε < 1) (hregular : ∀ q : S.carrier, f q = 1-ε → ¬IsCritical f q) :
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (1-ε) hb hregular
    ContMDiff boundaryModel boundaryModel ∞
      (clockCollarCompressionHomeomorph S f bc ε hε D hmono hzero hupper hfix) := by
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (1-ε) hb hregular
  apply (SurfaceRegularSublevelAtlas.native_sublevel_lift_contMDiff_iff_original
    f bc.1 (1-ε) hb hregular boundaryModel
    (clockCollarCompressionHomeomorph S f bc ε hε D hmono hzero hupper hfix)).mpr
  exact clockCollarCompression_contMDiff S f bc ε hε D hmono hzero hupper hfix


/-- The actual inverse clock lies in the original native collar interval.
The new sublevel upper bound supplies its lower endpoint inequality. -/
def clockCollarReturnTime (ε : ℝ)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (r : SurfaceRegularSublevelAtlas.Sublevel f (1-ε))
    (hr : 1-collarWidth f bc ≤ f r.val) : ↥(Icc 0 (collarWidth f bc)) := by
  let q : OriginalTopstrip f bc := ⟨r.val,⟨hr,relativeFunction_le_one S f bc r.val⟩⟩
  let z := (nativeCollarDiffeomorph f bc).symm q
  exact ⟨D.symm z.2.val, by
    constructor
    · apply hmono.le_iff_le.mp
      rw [D.apply_symm_apply,hzero]
      change ε ≤ ((nativeCollarDiffeomorph f bc).symm q).2.val
      rw [nativeCollarDiffeomorph_inverse_time f bc q]
      linarith [r.property]
    · apply hmono.le_iff_le.mp
      rw [D.apply_symm_apply,hupper]
      exact z.2.property.2⟩

/-- Explicit whole inverse map in the SAME original geometry; no inverse
smoothness or disk recognition certificate is supplied as an input. -/
def clockCollarCompressionInverse (ε : ℝ)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (r : SurfaceRegularSublevelAtlas.Sublevel f (1-ε)) : S.carrier := by
  classical
  exact if hr : 1-collarWidth f bc ≤ f r.val then
    (nativeCollarDiffeomorph f bc
      (((nativeCollarDiffeomorph f bc).symm
          ⟨r.val,⟨hr,relativeFunction_le_one S f bc r.val⟩⟩).1,
        clockCollarReturnTime S f bc ε D hmono hzero hupper r hr)).val
    else r.val

theorem clockCollarCompressionInverse_eq_self_below_half (ε : ℝ)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (hfix : ∀ t : ℝ, collarWidth f bc/2 ≤ t → D t = t)
    (r : SurfaceRegularSublevelAtlas.Sublevel f (1-ε))
    (hr : f r.val ≤ 1-collarWidth f bc/2) :
    clockCollarCompressionInverse S f bc ε D hmono hzero hupper r = r.val := by
  classical
  unfold clockCollarCompressionInverse
  split_ifs with hstrip
  · let q : OriginalTopstrip f bc := ⟨r.val,⟨hstrip,relativeFunction_le_one S f bc r.val⟩⟩
    let e := nativeCollarDiffeomorph f bc
    let z := e.symm q
    have hz : collarWidth f bc/2 ≤ z.2.val := by
      change collarWidth f bc/2 ≤ ((nativeCollarDiffeomorph f bc).symm q).2.val
      rw [nativeCollarDiffeomorph_inverse_time f bc q]
      linarith
    have hf := congrArg (fun t : ℝ => D.symm t) (hfix z.2 hz)
    have hτ : clockCollarReturnTime S f bc ε D hmono hzero hupper r hstrip = z.2 := by
      apply Subtype.ext
      change D.symm z.2.val = z.2.val
      simpa only [D.symm_apply_apply] using hf.symm
    change (e (z.1,clockCollarReturnTime S f bc ε D hmono hzero hupper r hstrip)).val = r.val
    rw [hτ]
    exact congrArg (fun x : OriginalTopstrip f bc => x.val) (e.apply_symm_apply q)
  · rfl

theorem clockCollarCompression_rightInverse (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (r : SurfaceRegularSublevelAtlas.Sublevel f (1-ε)) :
    clockCollarCompression S f bc ε hε D hmono hzero hupper
      (clockCollarCompressionInverse S f bc ε D hmono hzero hupper r) = r.val := by
  classical
  unfold clockCollarCompressionInverse
  split_ifs with hstrip
  · let q : OriginalTopstrip f bc := ⟨r.val,⟨hstrip,relativeFunction_le_one S f bc r.val⟩⟩
    let e := nativeCollarDiffeomorph f bc
    let z := e.symm q
    let t := clockCollarReturnTime S f bc ε D hmono hzero hupper r hstrip
    change clockCollarCompression S f bc ε hε D hmono hzero hupper (e (z.1,t)).val = r.val
    rw [clockCollarCompression_on_collar S f bc ε hε D hmono hzero hupper]
    calc
      compressedCollarForward S f bc ε hε D hmono hzero hupper (z.1,t) = (e z).val := by
        unfold compressedCollarForward
        apply congrArg (fun x : Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc)) => (e x).val)
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change D (D.symm z.2.val) = z.2.val
          exact D.apply_symm_apply z.2.val
      _ = r.val := congrArg (fun x : OriginalTopstrip f bc => x.val) (e.apply_symm_apply q)
  · simp only [clockCollarCompression,dite_eq_right hstrip]

theorem clockCollarCompressionHomeomorph_symm_eq (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (hfix : ∀ t : ℝ, collarWidth f bc/2 ≤ t → D t = t)
    (r : SurfaceRegularSublevelAtlas.Sublevel f (1-ε)) :
    (clockCollarCompressionHomeomorph S f bc ε hε D hmono hzero hupper hfix).symm r =
      clockCollarCompressionInverse S f bc ε D hmono hzero hupper r := by
  let h := clockCollarCompressionHomeomorph S f bc ε hε D hmono hzero hupper hfix
  have hr : h (clockCollarCompressionInverse S f bc ε D hmono hzero hupper r) = r := by
    apply Subtype.ext
    exact clockCollarCompression_rightInverse S f bc ε hε D hmono hzero hupper r
  exact h.injective ((h.apply_symm_apply r).trans hr.symm)

/-- The explicit inverse is smooth at every new native sublevel boundary
point and at the genuine open seam, in the unchanged original source atlas. -/
theorem clockCollarCompressionInverse_contMDiff (ε : ℝ)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (hfix : ∀ t : ℝ, collarWidth f bc/2 ≤ t → D t = t)
    (hb : 1-ε < 1) (hregular : ∀ q : S.carrier, f q = 1-ε → ¬IsCritical f q) :
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (1-ε) hb hregular
    ContMDiff boundaryModel boundaryModel ∞
      (clockCollarCompressionInverse S f bc ε D hmono hzero hupper) := by
  classical
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (1-ε) hb hregular
  let L := SurfaceRegularSublevelAtlas.Sublevel f (1-ε)
  let G := clockCollarCompressionInverse S f bc ε D hmono hzero hupper
  have hi : ContMDiff boundaryModel boundaryModel ∞ (Subtype.val : L → S.carrier) :=
    SurfaceRegularSublevelAtlas.native_sublevel_original_inclusion_contMDiff f bc.1 (1-ε) hb hregular
  let U : TopologicalSpace.Opens L :=
    ⟨{r | 1-collarWidth f bc < f r.val},
      isOpen_lt continuous_const (f.contMDiff.continuous.comp continuous_subtype_val)⟩
  let g : U → OriginalTopstrip f bc := fun r =>
    ⟨r.val.val,⟨(show 1-collarWidth f bc < f r.val.val from r.property).le,
      relativeFunction_le_one S f bc r.val.val⟩⟩
  have hg : ContMDiff boundaryModel boundaryModel ∞ g := by
    apply (nativeTopstrip_lift_contMDiff_iff_original f bc g).mpr
    exact hi.comp contMDiff_subtype_val
  let e := nativeCollarDiffeomorph f bc
  let z : U → Boundary (S := S.carrier) × ↥(Icc 0 (collarWidth f bc)) := fun r => e.symm (g r)
  have hz : ContMDiff boundaryModel bandModel ∞ z := e.symm.contMDiff.comp hg
  let τ : U → ↥(Icc 0 (collarWidth f bc)) := fun r =>
    clockCollarReturnTime S f bc ε D hmono hzero hupper r.val
      (show 1-collarWidth f bc ≤ f r.val.val from r.property.le)
  have hraw : ContMDiff boundaryModel 𝓘(ℝ) ∞ (fun r : U => (τ r).val) :=
    D.symm.contMDiff.comp (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp hz))
  have hτ : ContMDiff boundaryModel (𝓡∂ 1) ∞ τ := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    exact ⟨hraw.continuous.subtype_mk (fun r => (τ r).property), hraw⟩
  have hGU : ContMDiff boundaryModel boundaryModel ∞ (fun r : U => G r.val) := by
    have hc := (nativeTopstrip_inclusion_contMDiff f bc).comp
      (e.contMDiff.comp ((contMDiff_fst.comp hz).prodMk hτ))
    convert hc using 1
    funext r
    have hr : 1-collarWidth f bc < f r.val.val := r.property
    simp only [G,clockCollarCompressionInverse,dite_eq_left hr.le,g,z,τ,Function.comp_apply]
    rfl
  intro r
  by_cases hr : f r.val < 1-collarWidth f bc/2
  · have hV : IsOpen {q : L | f q.val < 1-collarWidth f bc/2} :=
      isOpen_lt (f.contMDiff.continuous.comp continuous_subtype_val) continuous_const
    have heq : G =ᶠ[𝓝 r] (Subtype.val : L → S.carrier) :=
      Filter.mem_of_superset (hV.mem_nhds hr) (fun q hq =>
        clockCollarCompressionInverse_eq_self_below_half S f bc ε D hmono hzero hupper hfix q hq.le)
    exact (hi r).congr_of_eventuallyEq heq
  · have hU : r ∈ U := by
      change 1-collarWidth f bc < f r.val
      have hw := (collarWidth_spec f bc).1
      linarith
    exact (contMDiffAt_subtype_iff (U := U) (f := G) (x := ⟨r,hU⟩)).mp (hGU ⟨r,hU⟩)

/-- BOTH native smooth directions of the actual whole-surface compression,
with no desired smoothing/diffeomorphism input. Raw endpoint regularity is
kept explicit for its later discharge from the actual unique-critical scalar. -/
def clockCollarCompressionDiffeomorph (ε : ℝ) (hε : 0 ≤ ε)
    (D : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hzero : D 0 = ε) (hupper : D (collarWidth f bc) = collarWidth f bc)
    (hfix : ∀ t : ℝ, collarWidth f bc/2 ≤ t → D t = t)
    (hb : 1-ε < 1) (hregular : ∀ q : S.carrier, f q = 1-ε → ¬IsCritical f q) :
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (1-ε) hb hregular
    S.carrier ≃ₘ⟮boundaryModel,boundaryModel⟯ SurfaceRegularSublevelAtlas.Sublevel f (1-ε) := by
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (1-ε) hb hregular
  let h := clockCollarCompressionHomeomorph S f bc ε hε D hmono hzero hupper hfix
  refine
    { toEquiv := h.toEquiv
      contMDiff_toFun := clockCollarCompressionHomeomorph_contMDiff S f bc ε hε D hmono hzero hupper hfix hb hregular
      contMDiff_invFun := ?_ }
  exact (clockCollarCompressionInverse_contMDiff S f bc ε D hmono hzero hupper hfix hb hregular).congr
    (fun r => clockCollarCompressionHomeomorph_symm_eq S f bc ε hε D hmono hzero hupper hfix r)


/-- The real clock, both native smooth directions and endpoint regularity are
all generated from the actual original scalar and its unique critical point.
This provides a genuine whole-surface-to-high-sublevel diffeomorphism, not yet
the remaining regular transport to the low quadratic disk. -/
theorem exists_native_surface_sublevel_compression
    (c : SurfaceInterior S.carrier)
    (hcrit : ∀ q : S.carrier, IsCritical f q ↔ q = (c : S.carrier)) :
    ∃ (b : ℝ) (hb : b < 1)
      (hregular : ∀ q : S.carrier, f q = b → ¬IsCritical f q),
      f c < b ∧
      letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 b hb hregular
      Nonempty (S.carrier ≃ₘ⟮boundaryModel,boundaryModel⟯
        SurfaceRegularSublevelAtlas.Sublevel f b) := by
  let w₀ := min (collarWidth f bc) (1-f c)
  have hc : f c < 1 := bc.2.1 c
  have hw₀ : 0 < w₀ := lt_min (collarWidth_spec f bc).1 (sub_pos.mpr hc)
  obtain ⟨ε, D, hε, hεsmall, hmono, hzero, _, hfix₀, _⟩ :=
    exists_smooth_inward_collar_clock w₀ hw₀
  have hfix (t : ℝ) (ht : collarWidth f bc/2 ≤ t) : D t = t := by
    apply hfix₀ t
    have hwidth : w₀ ≤ collarWidth f bc := min_le_left _ _
    linarith
  have hupper : D (collarWidth f bc) = collarWidth f bc :=
    hfix _ (by linarith [(collarWidth_spec f bc).1])
  have hb : 1-ε < 1 := by linarith
  have habove : f c < 1-ε := by
    have hgap : w₀ ≤ 1-f c := min_le_right _ _
    linarith
  let hregular := regular_above_unique_critical S f c hcrit (1-ε) habove
  exact ⟨1-ε, hb, hregular, habove,
    ⟨clockCollarCompressionDiffeomorph S f bc ε hε.le D hmono hzero hupper hfix hb hregular⟩⟩

end CompressedOuterCollar

/-- An actual ordinary-native∞ scalar clock for an arbitrary regular slab.
It sends the high value b to a and is exactly identity on an inner open overlap;
its inverse is obtained from the actual positive derivative, not supplied. -/
theorem exists_smooth_regular_transport_clock (d a b : ℝ)
    (hda : d < a) (hab : a < b) :
    ∃ D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ,
      StrictMono D ∧ D b = a ∧ (∀ t : ℝ, t ≤ d → D t = t) := by
  let φ : ℝ → ℝ := fun t => Real.smoothTransition ((t-d)/(a-d))
  let U : ℝ → ℝ := fun t => t + (b-a)*φ t
  have hgap : 0 < a-d := sub_pos.mpr hda
  have hδ : 0 < b-a := sub_pos.mpr hab
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (a-d))
  have hφmono : Monotone φ := by
    intro x y hxy
    exact Real.smoothTransition.monotone
      ((div_le_div_iff_of_pos_right hgap).mpr (sub_le_sub_right hxy d))
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hU : ContDiff ℝ ∞ U := contDiff_id.add (contDiff_const.mul hφ)
  have hpos : ∀ t : ℝ, 0 < deriv U t := by
    intro t
    have hd : HasDerivAt U (1 + (b-a)*deriv φ t) t :=
      (hasDerivAt_id t).add ((hφdiff t).hasDerivAt.const_mul (b-a))
    rw [hd.deriv]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hδ.le hφmono.deriv_nonneg)
  have hsurj : Surjective U := by
    intro y
    let L := y-(b-a)-1
    let R := y+1
    have hLR : L ≤ R := by dsimp [L,R]; linarith
    have hL : U L ≤ y := by
      have hbound : (b-a)*φ L ≤ b-a := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.smoothTransition.le_one ((L-d)/(a-d))) hδ.le
      dsimp [U,L] at *
      linarith
    have hR : y ≤ U R := by
      have hbound : 0 ≤ (b-a)*φ R :=
        mul_nonneg hδ.le (Real.smoothTransition.nonneg ((R-d)/(a-d)))
      dsimp [U,R] at *
      linarith
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hLR hU.continuous.continuousOn ⟨hL,hR⟩
    exact ⟨t,ht⟩
  let e := realDiffeomorphOfPositiveDerivative U hU hpos hsurj
  have hmono : StrictMono e := by
    intro x y hxy
    change U x < U y
    exact (strictMono_of_deriv_pos hpos) hxy
  have hsymm : StrictMono e.symm := by
    intro x y hxy
    apply hmono.lt_iff_lt.mp
    simpa only [Diffeomorph.apply_symm_apply] using hxy
  have hea : e a = b := by
    change a+(b-a)*Real.smoothTransition ((a-d)/(a-d)) = b
    rw [div_self hgap.ne',Real.smoothTransition.one]
    ring
  refine ⟨e.symm,hsymm,?_,?_⟩
  · simpa only [Diffeomorph.symm_apply_apply] using congrArg e.symm hea.symm
  · intro t ht
    have hefix : e t = t := by
      change t+(b-a)*Real.smoothTransition ((t-d)/(a-d)) = t
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hgap.le)]
      ring
    simpa only [Diffeomorph.symm_apply_apply] using congrArg e.symm hefix.symm
/-- A high native compression level can be placed above any already selected
actual low level. The extra gap is included in the genuine clock construction. -/
theorem exists_native_surface_sublevel_compression_above
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (c : SurfaceInterior S.carrier)
    (hcrit : ∀ q : S.carrier, IsCritical f q ↔ q = (c : S.carrier))
    (a : ℝ) (ha : a < 1) (hca : f c < a) :
    ∃ (b : ℝ) (hb : b < 1)
      (hregular : ∀ q : S.carrier, f q = b → ¬IsCritical f q),
      a < b ∧
      letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 b hb hregular
      Nonempty (S.carrier ≃ₘ⟮boundaryModel,boundaryModel⟯
        SurfaceRegularSublevelAtlas.Sublevel f b) := by
  let w₀ := min (SurfaceOuterCollar.collarWidth f bc) (1-a)
  have hw₀ : 0 < w₀ := lt_min (SurfaceOuterCollar.collarWidth_spec f bc).1 (sub_pos.mpr ha)
  obtain ⟨ε, D, hε, hεsmall, hmono, hzero, _, hfix₀, _⟩ :=
    exists_smooth_inward_collar_clock w₀ hw₀
  have hfix (t : ℝ) (ht : SurfaceOuterCollar.collarWidth f bc/2 ≤ t) : D t = t := by
    apply hfix₀ t
    have hwidth : w₀ ≤ SurfaceOuterCollar.collarWidth f bc := min_le_left _ _
    linarith
  have hupper : D (SurfaceOuterCollar.collarWidth f bc) = SurfaceOuterCollar.collarWidth f bc :=
    hfix _ (by linarith [(SurfaceOuterCollar.collarWidth_spec f bc).1])
  have hb : 1-ε < 1 := by linarith
  have habove : a < 1-ε := by
    have hgap : w₀ ≤ 1-a := min_le_right _ _
    linarith
  let hregular := regular_above_unique_critical S f c hcrit (1-ε) (hca.trans habove)
  exact ⟨1-ε,hb,hregular,habove,
    ⟨clockCollarCompressionDiffeomorph S f bc ε hε.le D hmono hzero hupper hfix hb hregular⟩⟩

open SurfaceRegularLevelFlow SurfaceRegularLevelAtlas SurfaceNativeBandProduct

/-- The fixed original-band/interior-band homeomorphism is genuinely native∞
in both directions. It is derived from the actual published level and band
product outputs, without accessing private producer proofs or replacing atlases. -/
theorem native_original_band_interior_homeomorph_contMDiff
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ q : S.carrier, boundaryModel.IsBoundaryPoint q → f q = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ q : S.carrier, f q ∈ Icc a b → ¬IsCritical f q) :
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    letI := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
    ContMDiff boundaryModel boundaryModel ∞
      (originalBandInteriorHomeomorph f hBoundary (a := a) hb) ∧
    ContMDiff boundaryModel boundaryModel ∞
      (originalBandInteriorHomeomorph f hBoundary (a := a) hb).symm := by
  let hRa := left_level_regular f hab hRegular
  let _ : Fact (a < b) := ⟨hab⟩
  let _ := nativeLevelChartedSpace f a (fun q hq => hRa (q : S.carrier) hq)
  let _ := nativeOriginalLevelChartedSpace f hBoundary a (hab.trans hb) hRa
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let _ := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
  obtain ⟨δ,N,K,V,eI,dI,dO,hδ,hbδ,hN,hCover,hK,hSupport,hV,hUnit,
    hMax,hIntegral,hFlow,hZero,hAdd,hClock,hdI,hdO,hIV,hIS,hIT,hOV,hOS,hOT⟩ :=
    exists_actual_native_band_product f hBoundary hab hb hRegular
  obtain ⟨_,_,_,dL,hdL⟩ := original_regular_level_geometry f hBoundary a (hab.trans hb) hRa
  let P := dL.prodCongr (Diffeomorph.refl (𝓡∂ 1) ↥(Icc a b) ∞)
  let e := (dO.symm.trans P).trans dI
  let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
  let eL := originalLevelInteriorHomeomorph f hBoundary (hab.trans hb)
  have hdIval (z : Level f a × ↥(Icc a b)) : dI z = eI z :=
    congrArg (fun h : (Level f a × ↥(Icc a b)) ≃ₜ ClosedBand f a b => h z) hdI
  have hdLval (p : OriginalLevel f a) : dL p = eL p :=
    congrArg (fun h : OriginalLevel f a ≃ₜ Level f a => h p) hdL
  have heq (q : OriginalBand f a b) : e q = eB q := by
    let z := dO.symm q
    have hO := congrArg
      (fun h : (OriginalLevel f a × ↥(Icc a b)) ≃ₜ OriginalBand f a b => h z) hdO
    change dO z = eB.symm (eI (eL z.1,z.2)) at hO
    have heval : e q = eI (eL z.1,z.2) := by
      change dI (dL z.1,z.2) = eI (eL z.1,z.2)
      exact (hdIval _).trans (congrArg eI (Prod.ext (hdLval z.1) rfl))
    apply eB.symm.injective
    calc
      eB.symm (e q) = eB.symm (eI (eL z.1,z.2)) := congrArg eB.symm heval
      _ = dO z := hO.symm
      _ = q := dO.apply_symm_apply q
  have hinveq (q : ClosedBand f a b) : eB.symm q = e.symm q := by
    apply e.injective
    calc
      e (eB.symm q) = eB (eB.symm q) := heq _
      _ = q := eB.apply_symm_apply q
      _ = e (e.symm q) := (e.apply_symm_apply q).symm
  exact ⟨e.contMDiff.congr (fun q => (heq q).symm),e.symm.contMDiff.congr hinveq⟩

/-- Smooth lifting to the unchanged original band is supplied by its actual
interior complementary immersion and the proved SAME homeomorphism compatibility. -/
theorem native_original_band_lift_contMDiff_interior
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {M : Type z} [TopologicalSpace M] [ChartedSpace H M]
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ q : S.carrier, boundaryModel.IsBoundaryPoint q → f q = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ q : S.carrier, f q ∈ Icc a b → ¬IsCritical f q)
    (g : M → OriginalBand f a b) (hg : Continuous g)
    (hgi : ContMDiff J ordinaryModel ∞ (fun x : M =>
      (originalBandInteriorHomeomorph f hBoundary (a := a) hb (g x)).val)) :
    letI := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
    ContMDiff J boundaryModel ∞ g := by
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let _ := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
  let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
  have hBg : ContMDiff J boundaryModel ∞ (eB ∘ g) :=
    (native_band_lift_contMDiff_iff J f hBoundary hab hb hRegular (eB ∘ g)).mpr
      ⟨eB.continuous.comp hg,hgi⟩
  have hBI := (native_original_band_interior_homeomorph_contMDiff S f hBoundary hab hb hRegular).2
  exact (hBI.comp hBg).congr (fun x => (eB.symm_apply_apply (g x)).symm)
section NativeRegularSublevelTransport
variable (S : CompactSurfaceCore.{u})
  (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
  (hBoundary : ∀ q : S.carrier, boundaryModel.IsBoundaryPoint q → f q = 1)
  {d b : ℝ} (hdb : d < b) (hb : b < 1)
  (hRegular : ∀ q : S.carrier, f q ∈ Icc d b → ¬IsCritical f q)
include hBoundary hdb hb hRegular

/-- This is a projection of the existing actual producer. No desired product
or scalar-time equation is an input to the subsequent selected output. -/
private theorem exists_native_regular_band_with_scalar :
    letI : Fact (d < b) := ⟨hdb⟩
    letI := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
      (left_level_regular f hdb hRegular)
    letI := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
    ∃ e : Diffeomorph bandModel boundaryModel
        (OriginalLevel f d × ↥(Icc d b)) (OriginalBand f d b) ∞,
      ∀ q : OriginalBand f d b, (e.symm q).2.val = f q.val := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  let _ := nativeLevelChartedSpace f d
    (fun q hq => left_level_regular f hdb hRegular (q : S.carrier) hq)
  let _ := nativeClosedBandChartedSpace f hBoundary hdb hb hRegular
  obtain ⟨δ,N,K,V,eI,dI,dO,hδ,hbδ,hN,hCover,hK,hSupport,hV,hUnit,
    hMax,hIntegral,hFlow,hZero,hAdd,hClock,hdI,hdO,hIV,hIS,hIT,hOV,hOS,hOT⟩ :=
    exists_actual_native_band_product f hBoundary hdb hb hRegular
  exact ⟨dO,hOT⟩

private def selectedNativeRegularBand :
    letI : Fact (d < b) := ⟨hdb⟩
    letI := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
      (left_level_regular f hdb hRegular)
    letI := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
    Diffeomorph bandModel boundaryModel
      (OriginalLevel f d × ↥(Icc d b)) (OriginalBand f d b) ∞ := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  exact Classical.choose (exists_native_regular_band_with_scalar S f hBoundary hdb hb hRegular)

private theorem selectedNativeRegularBand_symm_time (q : OriginalBand f d b) :
    letI : Fact (d < b) := ⟨hdb⟩
    letI := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
      (left_level_regular f hdb hRegular)
    letI := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
    ((selectedNativeRegularBand S f hBoundary hdb hb hRegular).symm q).2.val = f q.val := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  exact Classical.choose_spec (exists_native_regular_band_with_scalar S f hBoundary hdb hb hRegular) q

private theorem selectedNativeRegularBand_value (z : OriginalLevel f d × ↥(Icc d b)) :
    letI : Fact (d < b) := ⟨hdb⟩
    letI := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
      (left_level_regular f hdb hRegular)
    letI := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
    f ((selectedNativeRegularBand S f hBoundary hdb hb hRegular) z).val = z.2.val := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  simpa only [Diffeomorph.symm_apply_apply] using
    (selectedNativeRegularBand_symm_time S f hBoundary hdb hb hRegular
      ((selectedNativeRegularBand S f hBoundary hdb hb hRegular) z)).symm

/-- A real clock is co-restricted to the SAME closed native interval. -/
private def regularClockIccTime {s : ℝ}
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hd : D d = d) (hupper : D s ≤ b)
    (t : ↥(Icc d b)) (hts : t.val ≤ s) : ↥(Icc d b) :=
  ⟨D t.val,⟨hd.symm.le.trans (hmono.monotone t.property.1),
    (hmono.monotone hts).trans hupper⟩⟩

/-- Whole sublevel map in original S, with the actual regular band product
only where needed, and literal inclusion on the lower piece. -/
private def regularClockOriginalMap {s : ℝ} (hsb : s ≤ b)
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hd : D d = d) (hupper : D s ≤ b)
    (q : SurfaceRegularSublevelAtlas.Sublevel f s) : S.carrier := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  classical
  exact if hq : d ≤ f q.val then
    let r : OriginalBand f d b := ⟨q.val,⟨hq,q.property.trans hsb⟩⟩
    let z := (selectedNativeRegularBand S f hBoundary hdb hb hRegular).symm r
    let t := regularClockIccTime D hmono hd hupper z.2 (by
      rw [selectedNativeRegularBand_symm_time S f hBoundary hdb hb hRegular r]
      exact q.property)
    ((selectedNativeRegularBand S f hBoundary hdb hb hRegular) (z.1,t)).val
  else q.val

private theorem regularClockOriginalMap_value {s : ℝ} (hsb : s ≤ b)
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hd : D d = d) (hupper : D s ≤ b)
    (q : SurfaceRegularSublevelAtlas.Sublevel f s) :
    f (regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary) (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper q) =
      if d ≤ f q.val then D (f q.val) else f q.val := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  classical
  unfold regularClockOriginalMap
  split_ifs with hq
  · rw [selectedNativeRegularBand_value S f hBoundary hdb hb hRegular]
    exact congrArg D (selectedNativeRegularBand_symm_time S f hBoundary hdb hb hRegular
      ⟨q.val,⟨hq,q.property.trans hsb⟩⟩)
  · rfl

private theorem regularClockOriginalMap_eq_self_below {s r : ℝ} (hsb : s ≤ b)
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hd : D d = d) (hupper : D s ≤ b)
    (hfix : ∀ t : ℝ, t ≤ r → D t = t)
    (q : SurfaceRegularSublevelAtlas.Sublevel f s) (hqr : f q.val ≤ r) :
    regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary) (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper q = q.val := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  classical
  by_cases hq : d ≤ f q.val
  · simp only [regularClockOriginalMap,dite_eq_left hq]
    let qB : OriginalBand f d b := ⟨q.val,⟨hq,q.property.trans hsb⟩⟩
    let e := selectedNativeRegularBand S f hBoundary hdb hb hRegular
    let z := e.symm qB
    have hts : z.2.val ≤ s := by
      rw [selectedNativeRegularBand_symm_time S f hBoundary hdb hb hRegular qB]
      exact q.property
    let τ := regularClockIccTime D hmono hd hupper z.2 hts
    change (e (z.1,τ)).val = q.val
    have hτ : τ = z.2 := by
      apply Subtype.ext
      exact hfix z.2.val (by
        rw [selectedNativeRegularBand_symm_time S f hBoundary hdb hb hRegular qB]
        exact hqr)
    have hp : (z.1,τ) = z := Prod.ext rfl hτ
    exact (congrArg (fun v => (e v).val) hp).trans
      (congrArg Subtype.val (e.apply_symm_apply qB))
  · simp only [regularClockOriginalMap,dite_eq_right hq]

private theorem regularClockOriginalMap_le_endpoint {s : ℝ} (hds : d ≤ s) (hsb : s ≤ b)
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hd : D d = d) (hupper : D s ≤ b)
    (q : SurfaceRegularSublevelAtlas.Sublevel f s) :
    f (regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary) (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper q) ≤ D s := by
  rw [regularClockOriginalMap_value S f hBoundary hdb hb hRegular hsb D hmono hd hupper]
  split_ifs with hq
  · exact hmono.monotone q.property
  · exact (not_le.mp hq).le.trans (hd.symm.le.trans (hmono.monotone hds))

/-- The actual whole original-evaluation map is native∞ on the original
regular sublevel atlas. The collar-time piece and lower inclusion agree on
an actual open overlap, so no gluing/smoothing certificate is assumed. -/
private theorem regularClockOriginalMap_contMDiff {s r : ℝ} (hsb : s ≤ b)
    (hRs : ∀ q : S.carrier, f q = s → ¬IsCritical f q)
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hd : D d = d) (hupper : D s ≤ b) (hdr : d < r)
    (hfix : ∀ t : ℝ, t ≤ r → D t = t) :
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary s (hsb.trans_lt hb) hRs
    ContMDiff boundaryModel boundaryModel ∞
      (regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary)
        (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper) := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary s (hsb.trans_lt hb) hRs
  let F := regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary)
    (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper
  let e := selectedNativeRegularBand S f hBoundary hdb hb hRegular
  have hi : ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val : SurfaceRegularSublevelAtlas.Sublevel f s → S.carrier) :=
    SurfaceRegularSublevelAtlas.native_sublevel_original_inclusion_contMDiff
      f hBoundary s (hsb.trans_lt hb) hRs
  have hiI : ContMDiff boundaryModel ordinaryModel ∞
      (SurfaceRegularSublevelAtlas.sublevelToInterior f hBoundary s (hsb.trans_lt hb)) :=
    SurfaceRegularSublevelAtlas.native_sublevel_inclusion_contMDiff
      f hBoundary s (hsb.trans_lt hb) hRs
  have hfs : Continuous (fun q : SurfaceRegularSublevelAtlas.Sublevel f s => f q.val) :=
    f.2.continuous.comp continuous_subtype_val
  have hInc : ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val : OriginalBand f d b → S.carrier) :=
    (native_band_geometry f hBoundary hdb hb hRegular).2.2.2.1
  intro q
  by_cases hq : d < f q.val
  · let U : TopologicalSpace.Opens (SurfaceRegularSublevelAtlas.Sublevel f s) :=
      ⟨{p | d < f p.val},isOpen_lt continuous_const hfs⟩
    let g : U → OriginalBand f d b := fun x =>
      ⟨x.val.val,⟨x.property.le,x.val.property.trans hsb⟩⟩
    have hgC : Continuous g :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hgI : ContMDiff boundaryModel ordinaryModel ∞ (fun x : U =>
        (originalBandInteriorHomeomorph f hBoundary (a := d) hb (g x)).val) := by
      apply (hiI.comp contMDiff_subtype_val).congr
      intro x
      apply Subtype.ext
      rfl
    have hg : ContMDiff boundaryModel boundaryModel ∞ g :=
      native_original_band_lift_contMDiff_interior boundaryModel S f hBoundary hdb hb hRegular g hgC hgI
    let z : U → OriginalLevel f d × ↥(Icc d b) := e.symm ∘ g
    have hz : ContMDiff boundaryModel bandModel ∞ z := e.symm.contMDiff.comp hg
    have hts (x : U) : (z x).2.val ≤ s := by
      change ((selectedNativeRegularBand S f hBoundary hdb hb hRegular).symm (g x)).2.val ≤ s
      rw [selectedNativeRegularBand_symm_time S f hBoundary hdb hb hRegular (g x)]
      exact x.val.property
    let τ : U → ↥(Icc d b) := fun x => regularClockIccTime D hmono hd hupper (z x).2 (hts x)
    have hτC : Continuous τ :=
      (D.continuous.comp (continuous_subtype_val.comp hz.continuous.snd)).subtype_mk _
    have hτ : ContMDiff boundaryModel (𝓡∂ 1) ∞ τ := by
      apply contMDiff_iff_comp_subtypeVal_Icc.mpr
      refine ⟨hτC,?_⟩
      exact D.contMDiff.comp (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp hz))
    have hF : ContMDiff boundaryModel boundaryModel ∞ (fun x : U => F x.val) := by
      apply (hInc.comp (e.contMDiff.comp ((contMDiff_fst.comp hz).prodMk hτ))).congr
      intro x
      have hx : d < f x.val.val := x.property
      simp only [F,regularClockOriginalMap,dite_eq_left hx.le]
      rfl
    let qU : U := ⟨q,hq⟩
    exact (contMDiffAt_subtype_iff (x := qU)).mp (hF qU)
  · have hqr : f q.val < r := (not_lt.mp hq).trans_lt hdr
    have hV : IsOpen {p : SurfaceRegularSublevelAtlas.Sublevel f s | f p.val < r} :=
      isOpen_lt hfs continuous_const
    have hevent : F =ᶠ[𝓝 q] (Subtype.val : SurfaceRegularSublevelAtlas.Sublevel f s → S.carrier) := by
      filter_upwards [hV.mem_nhds hqr] with p hp
      exact regularClockOriginalMap_eq_self_below S f hBoundary hdb hb hRegular
        hsb D hmono hd hupper hfix p hp.le
    exact (hi q).congr_of_eventuallyEq hevent

private def regularClockSublevelMapTo {s : ℝ}
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (a : ℝ) (hend : D s = a) (hds : d ≤ s) (hsb : s ≤ b)
    (hd : D d = d) (hupper : D s ≤ b) :
    SurfaceRegularSublevelAtlas.Sublevel f s → SurfaceRegularSublevelAtlas.Sublevel f a :=
  fun q => ⟨regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary)
      (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper q,
    (regularClockOriginalMap_le_endpoint S f hBoundary hdb hb hRegular hds hsb D hmono hd hupper q).trans_eq hend⟩

/-- Co-restriction uses the already fixed native target sublevel atlas. -/
private theorem regularClockSublevelMapTo_contMDiff {s r : ℝ}
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (a : ℝ) (hend : D s = a) (hds : d ≤ s) (hsb : s ≤ b)
    (hd : D d = d) (hupper : D s ≤ b) (hdr : d < r)
    (hfix : ∀ t : ℝ, t ≤ r → D t = t)
    (ha : a < 1) (hRs : ∀ q : S.carrier, f q = s → ¬IsCritical f q)
    (hRa : ∀ q : S.carrier, f q = a → ¬IsCritical f q) :
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary s (hsb.trans_lt hb) hRs
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary a ha hRa
    ContMDiff boundaryModel boundaryModel ∞
      (regularClockSublevelMapTo (S := S) (f := f) (hBoundary := hBoundary)
        (hdb := hdb) (hb := hb) (hRegular := hRegular) D hmono a hend hds hsb hd hupper) := by
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary s (hsb.trans_lt hb) hRs
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary a ha hRa
  apply (SurfaceRegularSublevelAtlas.native_sublevel_lift_contMDiff_iff_original
    f hBoundary a ha hRa boundaryModel _).mpr
  exact regularClockOriginalMap_contMDiff S f hBoundary hdb hb hRegular
    hsb hRs D hmono hd hupper hdr hfix
/-- Injectivity is proved from the actual product coordinates and the honest
scalar partition; no inverse certificate is used. -/
private theorem regularClockOriginalMap_injective {s : ℝ} (hsb : s ≤ b)
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hd : D d = d) (hupper : D s ≤ b) :
    Injective (regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary)
      (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper) := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  let e := selectedNativeRegularBand S f hBoundary hdb hb hRegular
  intro q p he
  by_cases hq : d ≤ f q.val
  · by_cases hp : d ≤ f p.val
    · let qB : OriginalBand f d b := ⟨q.val,⟨hq,q.property.trans hsb⟩⟩
      let pB : OriginalBand f d b := ⟨p.val,⟨hp,p.property.trans hsb⟩⟩
      let zq := e.symm qB
      let zp := e.symm pB
      have hqs : zq.2.val ≤ s :=
        (selectedNativeRegularBand_symm_time S f hBoundary hdb hb hRegular qB).trans_le q.property
      have hps : zp.2.val ≤ s :=
        (selectedNativeRegularBand_symm_time S f hBoundary hdb hb hRegular pB).trans_le p.property
      let tq := regularClockIccTime D hmono hd hupper zq.2 hqs
      let tp := regularClockIccTime D hmono hd hupper zp.2 hps
      have hProd : (zq.1,tq) = (zp.1,tp) := by
        apply e.injective
        apply Subtype.ext
        simpa only [regularClockOriginalMap,dite_eq_left hq,dite_eq_left hp,e,zq,zp,tq,tp,qB,pB,
          Diffeomorph.coe_toEquiv] using he
      have hfst := congrArg (fun z : OriginalLevel f d × ↥(Icc d b) => z.1) hProd
      have htime : D zq.2.val = D zp.2.val :=
        congrArg (fun z : OriginalLevel f d × ↥(Icc d b) => z.2.val) hProd
      have hz : zq = zp := Prod.ext hfst (Subtype.ext (hmono.injective htime))
      have hB : qB = pB := by
        simpa only [zq,zp,Diffeomorph.apply_symm_apply] using congrArg e hz
      have hval : qB.val = pB.val := congrArg (fun v : OriginalBand f d b => v.val) hB
      exact Subtype.ext hval
    · have hFq : d ≤ f (regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary)
          (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper q) := by
        rw [regularClockOriginalMap_value S f hBoundary hdb hb hRegular hsb D hmono hd hupper,ite_eq_left hq]
        exact hd.symm.le.trans (hmono.monotone hq)
      have hFp : f (regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary)
          (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper p) < d := by
        rw [regularClockOriginalMap_value S f hBoundary hdb hb hRegular hsb D hmono hd hupper,ite_eq_right hp]
        exact not_le.mp hp
      exact False.elim ((not_lt_of_ge hFq) (he.symm ▸ hFp))
  · by_cases hp : d ≤ f p.val
    · have hFp : d ≤ f (regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary)
          (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper p) := by
        rw [regularClockOriginalMap_value S f hBoundary hdb hb hRegular hsb D hmono hd hupper,ite_eq_left hp]
        exact hd.symm.le.trans (hmono.monotone hp)
      have hFq : f (regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary)
          (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper q) < d := by
        rw [regularClockOriginalMap_value S f hBoundary hdb hb hRegular hsb D hmono hd hupper,ite_eq_right hq]
        exact not_le.mp hq
      exact False.elim ((not_lt_of_ge hFp) (he ▸ hFq))
    · apply Subtype.ext
      simpa only [regularClockOriginalMap,dite_eq_right hq,dite_eq_right hp] using he

/-- Evaluation on the actual selected whole band product. This identity will
supply surjectivity and the explicit inverse clock on the SAME native carrier. -/
private theorem regularClockOriginalMap_on_selected {s : ℝ} (hsb : s ≤ b)
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hd : D d = d) (hupper : D s ≤ b)
    (z : OriginalLevel f d × ↥(Icc d b)) (hzs : z.2.val ≤ s) :
    letI : Fact (d < b) := ⟨hdb⟩
    letI := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
      (left_level_regular f hdb hRegular)
    letI := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
    regularClockOriginalMap (S := S) (f := f) (hBoundary := hBoundary)
      (hdb := hdb) (hb := hb) (hRegular := hRegular) hsb D hmono hd hupper
      ⟨((selectedNativeRegularBand S f hBoundary hdb hb hRegular) z).val,
        (selectedNativeRegularBand_value S f hBoundary hdb hb hRegular z).le.trans hzs⟩ =
    ((selectedNativeRegularBand S f hBoundary hdb hb hRegular)
      (z.1,regularClockIccTime D hmono hd hupper z.2 hzs)).val := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  let e := selectedNativeRegularBand S f hBoundary hdb hb hRegular
  have hq : d ≤ f (e z).val :=
    z.2.property.1.trans_eq (selectedNativeRegularBand_value S f hBoundary hdb hb hRegular z).symm
  have hB : (⟨(e z).val,⟨hq,
      ((selectedNativeRegularBand_value S f hBoundary hdb hb hRegular z).le.trans hzs).trans hsb⟩⟩ : OriginalBand f d b) = e z :=
    Subtype.ext rfl
  dsimp only [e] at hq hB
  simp only [regularClockOriginalMap,dite_eq_left hq,hB,Diffeomorph.symm_apply_apply]

/-- The inverse is the actual inverse scalar clock in the same selected native
band coordinates. The identities are proved here, rather than assumed. -/
private theorem regularClockSublevelMapTo_rightInverse {s : ℝ}
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (hmonoInv : StrictMono D.symm) (a : ℝ) (hend : D s = a)
    (hendInv : D.symm a = s) (hds : d ≤ s) (hda : d ≤ a)
    (hsb : s ≤ b) (hasb : a ≤ b) (hd : D d = d)
    (hdInv : D.symm d = d) (hupper : D s ≤ b) (hupperInv : D.symm a ≤ b) :
    Function.RightInverse
      (regularClockSublevelMapTo (S := S) (f := f) (hBoundary := hBoundary)
        (hdb := hdb) (hb := hb) (hRegular := hRegular)
        D.symm hmonoInv s hendInv hda hasb hdInv hupperInv)
      (regularClockSublevelMapTo (S := S) (f := f) (hBoundary := hBoundary)
        (hdb := hdb) (hb := hb) (hRegular := hRegular)
        D hmono a hend hds hsb hd hupper) := by
  let _ : Fact (d < b) := ⟨hdb⟩
  let _ := nativeOriginalLevelChartedSpace f hBoundary d (hdb.trans hb)
    (left_level_regular f hdb hRegular)
  let _ := nativeOriginalBandChartedSpace f hBoundary hdb hb hRegular
  let e := selectedNativeRegularBand S f hBoundary hdb hb hRegular
  let F := regularClockSublevelMapTo (S := S) (f := f) (hBoundary := hBoundary)
    (hdb := hdb) (hb := hb) (hRegular := hRegular)
    D hmono a hend hds hsb hd hupper
  let G := regularClockSublevelMapTo (S := S) (f := f) (hBoundary := hBoundary)
    (hdb := hdb) (hb := hb) (hRegular := hRegular)
    D.symm hmonoInv s hendInv hda hasb hdInv hupperInv
  intro q
  change F (G q) = q
  apply Subtype.ext
  by_cases hq : d ≤ f q.val
  · let qB : OriginalBand f d b := ⟨q.val,⟨hq,q.property.trans hasb⟩⟩
    let z := e.symm qB
    have hza : z.2.val ≤ a :=
      (selectedNativeRegularBand_symm_time S f hBoundary hdb hb hRegular qB).trans_le q.property
    let t := regularClockIccTime D.symm hmonoInv hdInv hupperInv z.2 hza
    let w : OriginalLevel f d × ↥(Icc d b) := (z.1,t)
    have hws : w.2.val ≤ s := (hmonoInv.monotone hza).trans_eq hendInv
    let p : SurfaceRegularSublevelAtlas.Sublevel f s :=
      ⟨(e w).val,(selectedNativeRegularBand_value S f hBoundary hdb hb hRegular w).le.trans hws⟩
    have hGval : (G q).val = (e w).val := by
      simp only [G,regularClockSublevelMapTo,regularClockOriginalMap,dite_eq_left hq]
      rfl
    have hG : G q = p := Subtype.ext hGval
    have hFval : (F p).val =
        (e (w.1,regularClockIccTime D hmono hd hupper w.2 hws)).val := by
      exact regularClockOriginalMap_on_selected S f hBoundary hdb hb hRegular
        hsb D hmono hd hupper w hws
    have hPair : (w.1,regularClockIccTime D hmono hd hupper w.2 hws) = z := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact D.apply_symm_apply z.2.val
    calc
      (F (G q)).val = (F p).val := congrArg (fun v => (F v).val) hG
      _ = (e (w.1,regularClockIccTime D hmono hd hupper w.2 hws)).val := hFval
      _ = (e z).val := congrArg (fun v => (e v).val) hPair
      _ = q.val := congrArg (fun v : OriginalBand f d b => v.val) (e.apply_symm_apply qB)
  · have hGval : (G q).val = q.val := by
      simp only [G,regularClockSublevelMapTo,regularClockOriginalMap,dite_eq_right hq]
    simp only [F,regularClockSublevelMapTo,regularClockOriginalMap,hGval,dite_eq_right hq]

private theorem regularClockSublevelMapTo_injective {s : ℝ}
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (a : ℝ) (hend : D s = a) (hds : d ≤ s) (hsb : s ≤ b)
    (hd : D d = d) (hupper : D s ≤ b) :
    Injective (regularClockSublevelMapTo (S := S) (f := f) (hBoundary := hBoundary)
      (hdb := hdb) (hb := hb) (hRegular := hRegular)
      D hmono a hend hds hsb hd hupper) := by
  intro q p he
  apply regularClockOriginalMap_injective S f hBoundary hdb hb hRegular hsb D hmono hd hupper
  exact congrArg (fun v : SurfaceRegularSublevelAtlas.Sublevel f a => v.val) he


/-- Actual smooth forward and inverse maps produce a diffeomorphism of the fixed
native sublevel atlases. Every inverse-clock property is derived from D. -/
private noncomputable def nativeRegularClockDiffeomorph {s r : ℝ}
    (D : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ) (hmono : StrictMono D)
    (a : ℝ) (hend : D s = a) (hds : d ≤ s) (hda : d ≤ a)
    (hsb : s ≤ b) (hasb : a ≤ b) (hd : D d = d) (hupper : D s ≤ b)
    (hdr : d < r) (hfix : ∀ t : ℝ, t ≤ r → D t = t)
    (ha : a < 1) (hRs : ∀ q : S.carrier, f q = s → ¬IsCritical f q)
    (hRa : ∀ q : S.carrier, f q = a → ¬IsCritical f q) :
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary s (hsb.trans_lt hb) hRs
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary a ha hRa
    SurfaceRegularSublevelAtlas.Sublevel f s ≃ₘ⟮boundaryModel,boundaryModel⟯
      SurfaceRegularSublevelAtlas.Sublevel f a := by
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary s (hsb.trans_lt hb) hRs
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f hBoundary a ha hRa
  have hmonoInv : StrictMono D.symm := by
    intro x y hxy
    apply hmono.lt_iff_lt.mp
    simpa only [Diffeomorph.apply_symm_apply] using hxy
  have hendInv : D.symm a = s := by
    simpa only [Diffeomorph.symm_apply_apply] using congrArg D.symm hend.symm
  have hdInv : D.symm d = d := by
    simpa only [Diffeomorph.symm_apply_apply] using congrArg D.symm hd.symm
  have hfixInv : ∀ t : ℝ, t ≤ r → D.symm t = t := by
    intro t ht
    simpa only [Diffeomorph.symm_apply_apply] using congrArg D.symm (hfix t ht).symm
  have hupperInv : D.symm a ≤ b := hendInv.le.trans hsb
  let F := regularClockSublevelMapTo (S := S) (f := f) (hBoundary := hBoundary)
    (hdb := hdb) (hb := hb) (hRegular := hRegular)
    D hmono a hend hds hsb hd hupper
  let G := regularClockSublevelMapTo (S := S) (f := f) (hBoundary := hBoundary)
    (hdb := hdb) (hb := hb) (hRegular := hRegular)
    D.symm hmonoInv s hendInv hda hasb hdInv hupperInv
  have hRight : Function.RightInverse G F :=
    regularClockSublevelMapTo_rightInverse S f hBoundary hdb hb hRegular
      D hmono hmonoInv a hend hendInv hds hda hsb hasb hd hdInv hupper hupperInv
  have hInj : Injective F := regularClockSublevelMapTo_injective S f hBoundary hdb hb hRegular
    D hmono a hend hds hsb hd hupper
  let E := Equiv.ofBijective F ⟨hInj,hRight.surjective⟩
  have hInvEq (q : SurfaceRegularSublevelAtlas.Sublevel f a) : E.symm q = G q := by
    apply hInj
    exact (E.apply_symm_apply q).trans (hRight q).symm
  have hF : ContMDiff boundaryModel boundaryModel ∞ F :=
    regularClockSublevelMapTo_contMDiff S f hBoundary hdb hb hRegular
      D hmono a hend hds hsb hd hupper hdr hfix ha hRs hRa
  have hG : ContMDiff boundaryModel boundaryModel ∞ G :=
    regularClockSublevelMapTo_contMDiff S f hBoundary hdb hb hRegular
      D.symm hmonoInv s hendInv hda hasb hdInv hupperInv hdr hfixInv
      (hsb.trans_lt hb) hRa hRs
  exact ⟨E,hF,hG.congr hInvEq⟩
end NativeRegularSublevelTransport

/-- A genuine singleton-critical scalar supplies both directions of regular
sublevel transport. The product, clock, inverse and seam smoothness are outputs. -/
theorem exists_native_regular_sublevel_diffeomorph
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (c : SurfaceInterior S.carrier)
    (hcrit : ∀ q : S.carrier, IsCritical f q ↔ q = (c : S.carrier))
    (a b : ℝ) (hca : f c < a) (hab : a < b) (hb : b < 1) :
    let hRa := regular_above_unique_critical S f c hcrit a hca
    let hRb := regular_above_unique_critical S f c hcrit b (hca.trans hab)
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 a (hab.trans hb) hRa
    letI := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 b hb hRb
    Nonempty (SurfaceRegularSublevelAtlas.Sublevel f b ≃ₘ⟮boundaryModel,boundaryModel⟯
      SurfaceRegularSublevelAtlas.Sublevel f a) := by
  let d := (f c+a)/2
  let r := (d+a)/2
  have hcd : f c < d := by dsimp [d]; linarith
  have hda : d < a := by dsimp [d]; linarith
  have hdr : d < r := by dsimp [r]; linarith
  have hra : r < a := by dsimp [r]; linarith
  have hdb : d < b := hda.trans hab
  have hRegular : ∀ q : S.carrier, f q ∈ Icc d b → ¬IsCritical f q := by
    intro q hq hqCrit
    have hqc := (hcrit q).mp hqCrit
    have hdc : d ≤ f c := hqc ▸ hq.1
    exact (not_le_of_gt hcd) hdc
  let hRa := regular_above_unique_critical S f c hcrit a hca
  let hRb := regular_above_unique_critical S f c hcrit b (hca.trans hab)
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 a (hab.trans hb) hRa
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 b hb hRb
  obtain ⟨D,hmono,hend,hfix⟩ := exists_smooth_regular_transport_clock r a b hra hab
  exact ⟨nativeRegularClockDiffeomorph S f bc.1 hdb hb hRegular D hmono a hend
    hdb.le hda.le le_rfl hab.le (hfix d hdr.le) (hend.le.trans hab.le)
    hdr hfix (hab.trans hb) hRb hRa⟩


/-- Connected one-minimum recognition in the SAME original native atlas.
The whole surface is compressed to a high regular sublevel, transported through
an actually regular slab, and identified with the genuine low quadratic disk.
Producing this one-minimum Morse scalar from an underlying topological disk is a
separate, still open, smoothing/cancellation obligation. -/
theorem exists_one_minimum_native_disk
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hm : IsInteriorMorse f)
    (c : SurfaceInterior S.carrier)
    (hcrit : ∀ q : S.carrier, IsCritical f q ↔ q = (c : S.carrier)) :
    Nonempty (S.carrier ≃ₘ⟮boundaryModel,boundaryModel⟯ StandardDiskManifold.Disk) := by
  obtain ⟨a,ha,hRa,hca,⟨dA⟩⟩ := exists_one_minimum_native_low_disk S f bc hm c hcrit
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 a ha hRa
  obtain ⟨b,hb,hRb,hab,⟨dB⟩⟩ :=
    exists_native_surface_sublevel_compression_above S f bc c hcrit a ha hca
  let _ := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 b hb hRb
  obtain ⟨dBA⟩ := exists_native_regular_sublevel_diffeomorph S f bc c hcrit a b hca hab hb
  exact ⟨(dB.trans dBA).trans dA.symm⟩


/-! Actual scalar birth-death calculus for the still open original-native
pair-cancellation construction. These polynomials do not manufacture a chart
containing a cancellable pair, a supported global surgery, or its seam bounds. -/

/-- The real coordinate scalar on the existing genuine Euclidean plane. -/
def cancellationScalar (η : ℝ) (x : Plane) : ℝ :=
  (1/3 : ℝ) * (x 0)^3 - η * x 0 + (x 1)^2

/-- The actual continuous linear differential, with no criticality field. -/
def cancellationScalarDifferential (η : ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  ((x 0)^2 - η) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)) +
    (2 * x 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2))

theorem cancellationScalar_contDiff (η : ℝ) : ContDiff ℝ ∞ (cancellationScalar η) := by
  let P0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let P1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)
  have h0 : ContDiff ℝ ∞ (fun x : Plane => x 0) := P0.contDiff
  have h1 : ContDiff ℝ ∞ (fun x : Plane => x 1) := P1.contDiff
  exact ((contDiff_const.mul (h0.pow 3)).sub (contDiff_const.mul h0)).add (h1.pow 2)

theorem cancellationScalar_hasFDerivAt (η : ℝ) (x : Plane) :
    HasFDerivAt (cancellationScalar η) (cancellationScalarDifferential η x) x := by
  let P0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let P1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : Plane => y 0) P0 x := P0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : Plane => y 1) P1 x := P1.hasFDerivAt
  have h := (((h0.pow 3).const_mul (1/3 : ℝ)).sub (h0.const_mul η)).add (h1.pow 2)
  have hL : (1/3 : ℝ) • ((3 • (x 0)^(3-1)) • P0) - η • P0 +
      (2 • (x 1)^(2-1)) • P1 = cancellationScalarDifferential η x := by
    ext v
    simp only [cancellationScalarDifferential,add_apply,
      sub_apply,smul_apply,smul_eq_mul,
      nsmul_eq_mul,P0,P1]
    norm_num
    ring
  rw [hL] at h
  convert! h using 1

theorem cancellationScalar_fderiv (η : ℝ) (x : Plane) :
    fderiv ℝ (cancellationScalar η) x = cancellationScalarDifferential η x :=
  (cancellationScalar_hasFDerivAt η x).fderiv

/-- Criticality is computed from the honest full differential by evaluating its
actual two Euclidean basis vectors, rather than a synthetic critical-set marker. -/
theorem cancellationScalar_critical_iff (η : ℝ) (x : Plane) :
    fderiv ℝ (cancellationScalar η) x = 0 ↔ (x 0)^2 = η ∧ x 1 = 0 := by
  rw [cancellationScalar_fderiv]
  constructor
  · intro h
    have hx := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single (0 : Fin 2) 1)) h
    have hy := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single (1 : Fin 2) 1)) h
    norm_num [cancellationScalarDifferential,PiLp.proj_apply,PiLp.single_apply] at hx hy
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hx,hy⟩
    simp only [cancellationScalarDifferential,hx,hy,sub_self,mul_zero,zero_smul,add_zero]

theorem cancellationScalar_negative_noncritical (η : ℝ) (hη : η < 0) (x : Plane) :
    fderiv ℝ (cancellationScalar η) x ≠ 0 := by
  intro h
  have hx := ((cancellationScalar_critical_iff η x).mp h).1
  exact (not_le_of_gt hη) (hx ▸ sq_nonneg (x 0))


/-- An actual standard real bump and uniform derivative bounds for the supported
pair-cancellation transition. The bounds are obtained from a genuine compact
maximum; no future noncriticality or cancellation certificate is an input. -/
theorem exists_cancellation_bump_derivative_bound :
    ∃ (β : ContDiffBump (0 : ℝ)) (C : ℝ),
      β.rIn = 1 ∧ β.rOut = 2 ∧ 0 ≤ C ∧
      (∀ t : ℝ, |deriv (β : ℝ → ℝ) t| ≤ C) ∧
      (∀ t : ℝ, |t * deriv (β : ℝ → ℝ) t| ≤ 2*C) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hβ : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  have hβplus : ContDiff ℝ ((∞ : ℕ∞ω)+1) (β : ℝ → ℝ) := by simpa using hβ
  have hContinuous : Continuous (fun t : ℝ => |deriv (β : ℝ → ℝ) t|) :=
    hβplus.deriv'.continuous.abs
  obtain ⟨t₀,ht₀,hMax⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_isMaxOn
    (by exact ⟨0,by norm_num⟩) hContinuous.continuousOn
  let C := |deriv (β : ℝ → ℝ) t₀|
  have hC : 0 ≤ C := abs_nonneg _
  have hSupport : tsupport (β : ℝ → ℝ) = Metric.closedBall 0 2 := β.tsupport_eq
  have hZero (t : ℝ) (ht : t ∉ Metric.closedBall 0 2) : deriv (β : ℝ → ℝ) t = 0 :=
    deriv_of_notMem_tsupport (by rwa [hSupport])
  have hBound (t : ℝ) : |deriv (β : ℝ → ℝ) t| ≤ C := by
    by_cases ht : t ∈ Metric.closedBall 0 2
    · exact hMax ht
    · rw [hZero t ht,abs_zero]
      exact hC
  refine ⟨β,C,rfl,rfl,hC,hBound,?_⟩
  intro t
  by_cases ht : t ∈ Metric.closedBall 0 2
  · have htAbs : |t| ≤ 2 := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using ht
    rw [abs_mul]
    exact mul_le_mul htAbs (hBound t) (abs_nonneg _) (by norm_num)
  · rw [hZero t ht,mul_zero,abs_zero]
    exact mul_nonneg (by norm_num) hC


/-- The actual supported polynomial modification used for local pair surgery. -/
def supportedCancellationScalar (η R Y : ℝ) (β : ContDiffBump (0 : ℝ)) (x : Plane) : ℝ :=
  cancellationScalar η x + 2*η*(x 0-2*R)*β (x 0/R)*β (x 1/Y)

def supportedCancellationScalarDifferential (η R Y : ℝ) (β : ContDiffBump (0 : ℝ))
    (x : Plane) : Plane →L[ℝ] ℝ :=
  ((x 0)^2-η+2*η*(β (x 0/R)+((x 0-2*R)/R)*deriv (β : ℝ → ℝ) (x 0/R))*β (x 1/Y)) •
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)) +
  (2*x 1+2*η*(x 0-2*R)*β (x 0/R)*deriv (β : ℝ → ℝ) (x 1/Y)/Y) •
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2))

theorem supportedCancellationScalar_contDiff (η R Y : ℝ) (β : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ ∞ (supportedCancellationScalar η R Y β) := by
  let P0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let P1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)
  have h0 : ContDiff ℝ ∞ (fun x : Plane => x 0) := P0.contDiff
  have h1 : ContDiff ℝ ∞ (fun x : Plane => x 1) := P1.contDiff
  have hβ : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  exact (cancellationScalar_contDiff η).add
    (((contDiff_const.mul (h0.sub contDiff_const)).mul (hβ.comp (h0.div_const R))).mul (hβ.comp (h1.div_const Y)))

theorem supportedCancellationScalar_hasFDerivAt (η R Y : ℝ) (β : ContDiffBump (0 : ℝ))
    (x : Plane) : HasFDerivAt (supportedCancellationScalar η R Y β)
      (supportedCancellationScalarDifferential η R Y β x) x := by
  let P0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let P1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : Plane => y 0) P0 x := P0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : Plane => y 1) P1 x := P1.hasFDerivAt
  have hU : HasFDerivAt (fun y : Plane => y 0/R) ((1/R : ℝ) • P0) x := by
    convert! h0.const_mul (1/R : ℝ) using 1
    ext y
    simp only [div_eq_mul_inv,mul_one,mul_comm]
  have hV : HasFDerivAt (fun y : Plane => y 1/Y) ((1/Y : ℝ) • P1) x := by
    convert! h1.const_mul (1/Y : ℝ) using 1
    ext y
    simp only [div_eq_mul_inv,mul_one,mul_comm]
  have hβ : Differentiable ℝ (β : ℝ → ℝ) :=
    (β.contDiff : ContDiff ℝ ∞ (β : ℝ → ℝ)).differentiable (by simp)
  have hBU := (hβ (x 0/R)).hasDerivAt.comp_hasFDerivAt x hU
  have hBV := (hβ (x 1/Y)).hasDerivAt.comp_hasFDerivAt x hV
  have hShift : HasFDerivAt (fun y : Plane => y 0-2*R) P0 x := by
    convert! h0.sub (hasFDerivAt_const (2*R) x) using 1
    simp only [sub_zero]
  have h := (cancellationScalar_hasFDerivAt η x).add
    (((hShift.const_mul (2*η)).mul hBU).mul hBV)
  convert! h using 1
  ext v
  simp only [supportedCancellationScalarDifferential,cancellationScalarDifferential,
    add_apply,smul_apply,smul_eq_mul,P0,P1,PiLp.proj_apply,div_eq_mul_inv,
    Function.comp_apply,Pi.mul_apply,mul_one,mul_comm]
  ring

theorem supportedCancellationScalar_fderiv (η R Y : ℝ) (β : ContDiffBump (0 : ℝ)) (x : Plane) :
    fderiv ℝ (supportedCancellationScalar η R Y β) x =
      supportedCancellationScalarDifferential η R Y β x :=
  (supportedCancellationScalar_hasFDerivAt η R Y β x).fderiv

/-- Honest full differential zero is equivalent to its two actual coefficients. -/
theorem supportedCancellationScalar_critical_iff
    (η R Y : ℝ) (β : ContDiffBump (0 : ℝ)) (x : Plane) :
    fderiv ℝ (supportedCancellationScalar η R Y β) x = 0 ↔
      ((x 0)^2-η+2*η*(β (x 0/R)+((x 0-2*R)/R)*deriv (β : ℝ → ℝ) (x 0/R))*β (x 1/Y) = 0) ∧
      (2*x 1+2*η*(x 0-2*R)*β (x 0/R)*deriv (β : ℝ → ℝ) (x 1/Y)/Y = 0) := by
  rw [supportedCancellationScalar_fderiv]
  constructor
  · intro h
    have hx := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single (0 : Fin 2) 1)) h
    have hy := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single (1 : Fin 2) 1)) h
    norm_num [supportedCancellationScalarDifferential,PiLp.proj_apply,PiLp.single_apply] at hx hy
    exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩
    simp only [supportedCancellationScalarDifferential,hx,hy,zero_smul,add_zero]

/-- Actual gradient estimates exclude all critical points of the supported
modification. Scalar bounds here will be produced by the genuine bump maximum
and explicit positive radius choices in the final scalar factory. -/
theorem supportedCancellationScalar_noncritical
    (η R Y C : ℝ) (β : ContDiffBump (0 : ℝ))
    (hη : 0 < η) (hR : 0 < R) (hY : 0 < Y) (hC : 0 ≤ C)
    (hIn : β.rIn = 1)
    (hBound : ∀ t : ℝ, |deriv (β : ℝ → ℝ) t| ≤ C)
    (hWeighted : ∀ t : ℝ, |t*deriv (β : ℝ → ℝ) t| ≤ 2*C)
    (hRGap : η*(1+8*C) < R^2) (hYGap : 3*η*R*C < Y^2) (x : Plane) :
    fderiv ℝ (supportedCancellationScalar η R Y β) x ≠ 0 := by
  intro hCritical
  obtain ⟨hx,hy⟩ := (supportedCancellationScalar_critical_iff η R Y β x).mp hCritical
  have hRatio : (x 0-2*R)/R = x 0/R-2 := by field_simp [hR.ne']
  rw [hRatio] at hx
  by_cases hu : 1 ≤ |x 0/R|
  · have hX : R ≤ |x 0| := by
      rw [abs_div,abs_of_pos hR,le_div_iff₀ hR,one_mul] at hu
      exact hu
    have hSquare : R^2 ≤ (x 0)^2 := by
      simpa only [←pow_two,sq_abs] using mul_self_le_mul_self hR.le hX
    have hWeightedLow := (abs_le.mp (hWeighted (x 0/R))).1
    have hDerivativeUpper := (le_abs_self (deriv (β : ℝ → ℝ) (x 0/R))).trans (hBound (x 0/R))
    have hTerm : -(4*C) ≤ (x 0/R-2)*deriv (β : ℝ → ℝ) (x 0/R) := by
      nlinarith
    have hNonnegU : 0 ≤ β (x 0/R) := β.nonneg
    have hNonnegV : 0 ≤ β (x 1/Y) := β.nonneg
    have hVUpper : β (x 1/Y) ≤ 1 := β.le_one
    have hA : -(4*C) ≤ β (x 0/R)+(x 0/R-2)*deriv (β : ℝ → ℝ) (x 0/R) := by
      linarith
    have hAB : -(4*C) ≤
        (β (x 0/R)+(x 0/R-2)*deriv (β : ℝ → ℝ) (x 0/R))*β (x 1/Y) := by
      calc
        -(4*C) ≤ (-(4*C))*β (x 1/Y) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hA hNonnegV
    have hCorrection := mul_le_mul_of_nonneg_left hAB (show 0 ≤ 2*η by positivity)
    nlinarith
  · have huLt : |x 0/R| < 1 := not_le.mp hu
    have hX : |x 0| < R := by
      rw [abs_div,abs_of_pos hR,div_lt_iff₀ hR,one_mul] at huLt
      exact huLt
    have huBall : x 0/R ∈ Metric.ball 0 β.rIn := by
      rw [hIn]
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using huLt
    have hEvent := β.eventuallyEq_one_of_mem_ball huBall
    have hBU : β (x 0/R) = 1 := hEvent.eq_of_nhds
    have hDU : deriv (β : ℝ → ℝ) (x 0/R) = 0 := by
      simpa using hEvent.deriv_eq
    by_cases hv : 1 ≤ |x 1/Y|
    · have hYabs : Y ≤ |x 1| := by
        rw [abs_div,abs_of_pos hY,le_div_iff₀ hY,one_mul] at hv
        exact hv
      have hShiftAbs : |x 0-2*R| ≤ 3*R := by
        have h := abs_sub_le (x 0) (0 : ℝ) (2*R)
        simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hR] at h
        norm_num at h
        linarith
      have hProduct : |x 0-2*R| * |deriv (β : ℝ → ℝ) (x 1/Y)| ≤ 3*R*C :=
        mul_le_mul hShiftAbs (hBound (x 1/Y)) (abs_nonneg _) (by positivity)
      have hScaled := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ 2*η by positivity)
      have hBase : 2*Y^2 ≤ 2*|x 1| *Y := by nlinarith
      rw [hBU,mul_one] at hy
      have hEquation : 2*x 1*Y = -(2*η*(x 0-2*R)*deriv (β : ℝ → ℝ) (x 1/Y)) := by
        apply (eq_neg_iff_add_eq_zero).mpr
        have hz := (eq_neg_of_add_eq_zero_left hy)
        have hzY := congrArg (fun t : ℝ => t*Y) hz
        field_simp [hY.ne'] at hzY
        nlinarith
      have hAbs : 2*|x 1| *Y = 2*η*|x 0-2*R| * |deriv (β : ℝ → ℝ) (x 1/Y)| := by
        simpa only [abs_mul,abs_neg,abs_of_pos hY,abs_of_pos hη,abs_of_pos (by norm_num : (0 : ℝ)<2)]
          using congrArg abs hEquation
      nlinarith
    · have hvLt : |x 1/Y| < 1 := not_le.mp hv
      have hvClosed : x 1/Y ∈ Metric.closedBall 0 β.rIn := by
        rw [hIn]
        simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hvLt.le
      have hBV : β (x 1/Y) = 1 := β.one_of_mem_closedBall hvClosed
      rw [hBU,hDU,hBV,mul_zero,add_zero,mul_one] at hx
      nlinarith [sq_nonneg (x 0)]


/-- The supported cancellation lowers the actual scalar. This supplies the
strict original relative interior value bound after any genuine chart transfer. -/
theorem supportedCancellationScalar_le (η R Y : ℝ) (β : ContDiffBump (0 : ℝ))
    (hη : 0 < η) (hR : 0 < R) (hOut : β.rOut = 2) (x : Plane) :
    supportedCancellationScalar η R Y β x ≤ cancellationScalar η x := by
  have hNonnegU : 0 ≤ β (x 0/R) := β.nonneg
  have hNonnegV : 0 ≤ β (x 1/Y) := β.nonneg
  by_cases hu : β (x 0/R) = 0
  · simp only [supportedCancellationScalar,hu,mul_zero,zero_mul,add_zero,le_refl]
  · have hBall : x 0/R ∈ Metric.ball 0 β.rOut := by
      rw [←β.support_eq,Function.mem_support]
      exact hu
    have hAbs : |x 0| < 2*R := by
      rw [hOut,Metric.mem_ball,Real.dist_eq,sub_zero,abs_div,abs_of_pos hR,
        div_lt_iff₀ hR] at hBall
      exact hBall
    have hShift : x 0-2*R ≤ 0 := by linarith [le_abs_self (x 0)]
    have hTerm : 2*η*(x 0-2*R)*β (x 0/R)*β (x 1/Y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hShift) hNonnegU) hNonnegV
    exact add_le_of_nonpos_right hTerm


/-- The actual coordinate rectangle bounds the support in the genuine Euclidean
plane. Compactness is proved from its actual norm, not supplied as a field. -/
theorem supportedCancellationScalar_hasCompactSupport
    (η R Y : ℝ) (β : ContDiffBump (0 : ℝ))
    (hR : 0 < R) (hY : 0 < Y) (hOut : β.rOut = 2) :
    HasCompactSupport (fun x : Plane => supportedCancellationScalar η R Y β x-cancellationScalar η x) := by
  let δ : Plane → ℝ := fun x => supportedCancellationScalar η R Y β x-cancellationScalar η x
  have hSupport : Function.support δ ⊆ Metric.closedBall (0 : Plane) (2*R+2*Y) := by
    intro x hx
    change supportedCancellationScalar η R Y β x-cancellationScalar η x ≠ 0 at hx
    have hU : β (x 0/R) ≠ 0 := by
      intro hU
      apply hx
      simp only [supportedCancellationScalar,hU,mul_zero,zero_mul,add_zero,sub_self]
    have hV : β (x 1/Y) ≠ 0 := by
      intro hV
      apply hx
      simp only [supportedCancellationScalar,hV,mul_zero,add_zero,sub_self]
    have hUBall : x 0/R ∈ Metric.ball 0 β.rOut := by
      rw [←β.support_eq,Function.mem_support]
      exact hU
    have hVBall : x 1/Y ∈ Metric.ball 0 β.rOut := by
      rw [←β.support_eq,Function.mem_support]
      exact hV
    have hAbsU : |x 0| < 2*R := by
      rw [hOut,Metric.mem_ball,Real.dist_eq,sub_zero,abs_div,abs_of_pos hR,div_lt_iff₀ hR] at hUBall
      exact hUBall
    have hAbsV : |x 1| < 2*Y := by
      rw [hOut,Metric.mem_ball,Real.dist_eq,sub_zero,abs_div,abs_of_pos hY,div_lt_iff₀ hY] at hVBall
      exact hVBall
    have hSquareU : (x 0)^2 ≤ (2*R)^2 := by
      simpa only [←pow_two,sq_abs] using mul_self_le_mul_self (abs_nonneg _) hAbsU.le
    have hSquareV : (x 1)^2 ≤ (2*Y)^2 := by
      simpa only [←pow_two,sq_abs] using mul_self_le_mul_self (abs_nonneg _) hAbsV.le
    have hNorm : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
      simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x
    have hNormBound : ‖x‖ ≤ 2*R+2*Y := by
      nlinarith [norm_nonneg x,mul_nonneg hR.le hY.le]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hNormBound
  change IsCompact (tsupport δ)
  exact (isCompact_closedBall (0 : Plane) (2*R+2*Y)).of_isClosed_subset
    (isClosed_tsupport δ) (closure_minimal hSupport Metric.isClosed_closedBall)

/-- A genuine supported, lowering cancellation scalar is constructed for every
positive birth-death parameter. The bump, derivative bounds, positive radii and
absence of critical points are all outputs of the proof. This is a Plane scalar
factory, not yet the missing original-native cancellable-pair chart producer. -/
theorem exists_supported_lowering_cancellation_scalar (η : ℝ) (hη : 0 < η) :
    ∃ g : Plane → ℝ,
      ContDiff ℝ ∞ g ∧
      HasCompactSupport (fun x : Plane => g x-cancellationScalar η x) ∧
      (∀ x : Plane, g x ≤ cancellationScalar η x) ∧
      (∀ x : Plane, fderiv ℝ g x ≠ 0) := by
  obtain ⟨β,C,hIn,hOut,hC,hBound,hWeighted⟩ := exists_cancellation_bump_derivative_bound
  let R := Real.sqrt (η*(1+8*C))+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hRGap : η*(1+8*C) < R^2 := by
    have hNonneg : 0 ≤ η*(1+8*C) := by positivity
    have hSquare := Real.sq_sqrt hNonneg
    have hRoot := Real.sqrt_nonneg (η*(1+8*C))
    dsimp [R]
    nlinarith
  let Y := Real.sqrt (3*η*R*C)+1
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hYGap : 3*η*R*C < Y^2 := by
    have hNonneg : 0 ≤ 3*η*R*C := by positivity
    have hSquare := Real.sq_sqrt hNonneg
    have hRoot := Real.sqrt_nonneg (3*η*R*C)
    dsimp [Y]
    nlinarith
  exact ⟨supportedCancellationScalar η R Y β,supportedCancellationScalar_contDiff η R Y β,
    supportedCancellationScalar_hasCompactSupport η R Y β hR hY hOut,
    supportedCancellationScalar_le η R Y β hη hR hOut,
    supportedCancellationScalar_noncritical η R Y C β hη hR hY hC hIn hBound hWeighted hRGap hYGap⟩


/-- Actual compact support is transported through the genuine source-target
homeomorphism of an original-native open coordinate map. -/
theorem nativeChartCorrection_pullback_hasCompactSupport
    (S : CompactSurfaceCore.{u}) (e : OpenPartialHomeomorph S.carrier Plane)
    (δ : Plane → ℝ) (hδ : HasCompactSupport δ) (hTarget : tsupport δ ⊆ e.target) :
    let U : TopologicalSpace.Opens S.carrier := ⟨e.source,e.open_source⟩
    HasCompactSupport (fun q : U => δ (e (q : S.carrier))) := by
  let U : TopologicalSpace.Opens S.carrier := ⟨e.source,e.open_source⟩
  let E : U ≃ₜ e.target := e.toHomeomorphSourceTarget
  have hK : IsCompact ((Subtype.val : e.target → Plane) ⁻¹' tsupport δ) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hδ
      (by simpa only [Subtype.range_coe] using hTarget)
  have hPre : IsCompact (E ⁻¹' ((Subtype.val : e.target → Plane) ⁻¹' tsupport δ)) :=
    E.isClosedEmbedding.isCompact_preimage hK
  have hE : Continuous (fun q : U => e (q : S.carrier)) := by
    convert! continuous_subtype_val.comp E.continuous_toFun using 1
  apply hPre.of_isClosed_subset (isClosed_tsupport _) 
  intro q hq
  have hq' := tsupport_comp_subset_preimage δ hE hq
  change e (q : S.carrier) ∈ tsupport δ
  exact hq'

/-- The actual source correction is extended by zero in the unchanged surface
carrier. No replacement atlas or principal smoothness certificate is used. -/
def nativeChartCorrection (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ) : S.carrier → ℝ :=
  let U : TopologicalSpace.Opens S.carrier := ⟨e.source,e.open_source⟩
  Subtype.val.extend (fun q : U => δ (e (q : S.carrier))) 0

theorem nativeChartCorrection_eq_source (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ)
    (p : S.carrier) (hp : p ∈ e.source) :
    nativeChartCorrection S e δ p = δ (e p) := by
  unfold nativeChartCorrection
  exact Subtype.val_injective.extend_apply _ _ ⟨p,hp⟩

theorem nativeChartCorrection_eq_zero_of_notMem_source (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ)
    (p : S.carrier) (hp : p ∉ e.source) :
    nativeChartCorrection S e δ p = 0 := by
  unfold nativeChartCorrection
  rw [Function.extend_apply']
  · rfl
  · rintro ⟨q,hq⟩
    exact hp (hq ▸ q.property)

/-- Zero extension uses the real compact support theorem on the actual open
subtype and the original source model. -/
theorem nativeChartCorrection_contMDiff (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ)
    (hδSmooth : ContDiff ℝ ∞ δ) (hδ : HasCompactSupport δ)
    (hTarget : tsupport δ ⊆ e.target)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source) :
    ContMDiff boundaryModel 𝓘(ℝ) ∞ (nativeChartCorrection S e δ) := by
  let U : TopologicalSpace.Opens S.carrier := ⟨e.source,e.open_source⟩
  have hE : ContMDiff boundaryModel ordinaryModel ∞ (fun q : U => e (q : S.carrier)) := by
    intro q
    apply contMDiffAt_subtype_iff.mpr
    exact (hSmooth q q.property).contMDiffAt (e.open_source.mem_nhds q.property)
  exact ContMDiff.extend_zero
    (nativeChartCorrection_pullback_hasCompactSupport S e δ hδ hTarget)
    (hδSmooth.contMDiff.comp hE)

/-- The support of the genuine zero extension stays inside the source chart;
compactness and continuity of the inclusion produce this fact. -/
theorem nativeChartCorrection_tsupport_subset_source (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ)
    (hδ : HasCompactSupport δ) (hTarget : tsupport δ ⊆ e.target) :
    tsupport (nativeChartCorrection S e δ) ⊆ e.source := by
  have hPull := nativeChartCorrection_pullback_hasCompactSupport S e δ hδ hTarget
  exact (hPull.tsupport_extend_zero_subset continuous_subtype_val).trans
    (Subtype.coe_image_subset _ _)

theorem nativeChartCorrection_zero_germ_of_notMem_source (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ)
    (hδ : HasCompactSupport δ) (hTarget : tsupport δ ⊆ e.target)
    (p : S.carrier) (hp : p ∉ e.source) :
    nativeChartCorrection S e δ =ᶠ[𝓝 p] 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro h
  exact hp (nativeChartCorrection_tsupport_subset_source S e δ hδ hTarget h)

theorem nativeChartCorrection_nonpos (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ)
    (hLower : ∀ x ∈ e.target, δ x ≤ 0) (p : S.carrier) :
    nativeChartCorrection S e δ p ≤ 0 := by
  by_cases hp : p ∈ e.source
  · rw [nativeChartCorrection_eq_source S e δ p hp]
    exact hLower (e p) (e.map_source hp)
  · rw [nativeChartCorrection_eq_zero_of_notMem_source S e δ p hp]

/-- A genuine lowering correction in an intrinsic interior chart preserves the
actual relative value and inverse-chart inward derivative conditions. -/
theorem nativeChartCorrection_relativeBoundaryConditions (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ)
    (hδ : HasCompactSupport δ) (hTarget : tsupport δ ⊆ e.target)
    (hInterior : ∀ p ∈ e.source, boundaryModel.IsInteriorPoint p)
    (hLower : ∀ x ∈ e.target, δ x ≤ 0)
    (f : S.carrier → ℝ) (bc : RelativeBoundaryConditions f) :
    RelativeBoundaryConditions (fun p => f p + nativeChartCorrection S e δ p) := by
  have hGerm : ∀ p : S.carrier, boundaryModel.IsBoundaryPoint p →
      (fun q => f q+nativeChartCorrection S e δ q) =ᶠ[𝓝 p] f := by
    intro p hp
    have hpSource : p ∉ e.source := by
      intro hpSource
      exact (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint p).mp hp
        (hInterior p hpSource)
    filter_upwards [nativeChartCorrection_zero_germ_of_notMem_source S e δ hδ hTarget p hpSource]
      with q hq
    simp only [hq,Pi.zero_apply,add_zero]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact ((hGerm p hp).eq_of_nhds).trans (bc.1 p hp)
  · intro p
    exact lt_of_le_of_lt (add_le_of_nonpos_right
      (nativeChartCorrection_nonpos S e δ hLower (p : S.carrier))) (bc.2.1 p)
  · intro p hp
    rw [mvfderiv_congr_germ (hGerm p hp)]
    exact bc.2.2 p hp

/-- Connected original-native gluing endpoint for an actual supplied coordinate
correction. Its geometric chart/support inputs remain explicit. -/
theorem nativeChartCorrection_glued_scalar (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ)
    (hδSmooth : ContDiff ℝ ∞ δ) (hδ : HasCompactSupport δ)
    (hTarget : tsupport δ ⊆ e.target)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInterior : ∀ p ∈ e.source, boundaryModel.IsInteriorPoint p)
    (hLower : ∀ x ∈ e.target, δ x ≤ 0)
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ) ∞ f)
    (bc : RelativeBoundaryConditions f) :
    ContMDiff boundaryModel 𝓘(ℝ) ∞ (fun p => f p+nativeChartCorrection S e δ p) ∧
    RelativeBoundaryConditions (fun p => f p+nativeChartCorrection S e δ p) ∧
    (∀ p : S.carrier, f p+nativeChartCorrection S e δ p ≤ f p) := by
  exact ⟨hf.add (nativeChartCorrection_contMDiff S e δ hδSmooth hδ hTarget hSmooth),
    nativeChartCorrection_relativeBoundaryConditions S e δ hδ hTarget hInterior hLower f bc,
    fun p => add_le_of_nonpos_right (nativeChartCorrection_nonpos S e δ hLower p)⟩


/-- The actual two smooth coordinate maps construct a local diffeomorphism;
the original manifold differential equivalence is a proved output. -/
theorem nativeChart_mfderiv_isInvertible (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (p : S.carrier) (hp : p ∈ e.source) :
    (mfderiv boundaryModel ordinaryModel e p).IsInvertible := by
  let Φ : PartialDiffeomorph boundaryModel ordinaryModel S.carrier Plane ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hSmooth
      contMDiffOn_invFun := hInvSmooth }
  have hLocal : IsLocalDiffeomorphAt boundaryModel ordinaryModel ∞ e p :=
    ⟨Φ,hp,fun _ _ => rfl⟩
  exact hLocal.isInvertible_mfderiv (by norm_num : (∞ : ℕ∞ω) ≠ 0)

/-- Genuine ordinary scalar noncriticality is transported through the actual
native coordinate differential; no native noncritical field is accepted. -/
theorem nativeChart_scalar_noncritical (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (p : S.carrier) (hp : p ∈ e.source) (hdf : fderiv ℝ g (e p) ≠ 0) :
    ¬IsCritical (fun q => g (e q)) p := by
  have hE : MDifferentiableAt boundaryModel ordinaryModel e p :=
    ((hSmooth p hp).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by norm_num)
  have hG : MDifferentiableAt ordinaryModel 𝓘(ℝ) g (e p) :=
    hg.contMDiff.mdifferentiableAt (by norm_num)
  obtain ⟨E,hEq⟩ := nativeChart_mfderiv_isInvertible S e hSmooth hInvSmooth p hp
  intro hCrit
  have hZero : mvfderiv boundaryModel (fun q => g (e q)) p = 0 :=
    (mvfderiv_eq_zero_iff _ p).mpr hCrit
  have hChain : mvfderiv boundaryModel (fun q => g (e q)) p =
      (mvfderiv ordinaryModel g (e p)).comp (mfderiv boundaryModel ordinaryModel e p) := by
    convert! mvfderiv_comp p hG hE using 1
  rw [hChain,mvfderiv_eq_fderiv,←hEq] at hZero
  apply hdf
  ext v
  let T := NormedSpace.fromTangentSpace (𝕜 := ℝ) (e p)
  obtain ⟨w,hw⟩ := E.surjective (T.symm v)
  have hz := congrArg (fun L => L w) hZero
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    hw,T,ContinuousLinearEquiv.apply_symm_apply,zero_apply] using hz

theorem nativeChartCorrection_added_germ_outside (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ : Plane → ℝ)
    (hδ : HasCompactSupport δ) (hTarget : tsupport δ ⊆ e.target)
    (f : S.carrier → ℝ) (p : S.carrier) (hp : p ∉ e.source) :
    (fun q => f q+nativeChartCorrection S e δ q) =ᶠ[𝓝 p] f := by
  filter_upwards [nativeChartCorrection_zero_germ_of_notMem_source S e δ hδ hTarget p hp]
    with q hq
  simp only [hq,Pi.zero_apply,add_zero]

/-- The genuine critical locus after scalar transfer deletes the whole supplied
coordinate source and is unchanged elsewhere, including its frontier. -/
theorem nativeChartCorrection_criticalLocus_eq (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ g : Plane → ℝ)
    (hδ : HasCompactSupport δ) (hTarget : tsupport δ ⊆ e.target)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (hg : ContDiff ℝ ∞ g) (hNoncritical : ∀ x ∈ e.target, fderiv ℝ g x ≠ 0)
    (f : S.carrier → ℝ)
    (hMatch : ∀ p ∈ e.source, f p+δ (e p) = g (e p)) :
    criticalLocus (fun p => f p+nativeChartCorrection S e δ p) =
      criticalLocus f \ e.source := by
  ext p
  by_cases hp : p ∈ e.source
  · have hGerm : (fun q => f q+nativeChartCorrection S e δ q) =ᶠ[𝓝 p]
        (fun q => g (e q)) := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      rw [nativeChartCorrection_eq_source S e δ q hq]
      exact hMatch q hq
    have hN := nativeChart_scalar_noncritical S e hSmooth hInvSmooth g hg p hp
      (hNoncritical (e p) (e.map_source hp))
    have hN' : ¬IsCritical (fun q => f q+nativeChartCorrection S e δ q) p := by
      intro hc
      exact hN ((isCritical_congr_germ hGerm).mp hc)
    change IsCritical (fun q => f q+nativeChartCorrection S e δ q) p ↔
      IsCritical f p ∧ p ∉ e.source
    exact ⟨fun hc => (hN' hc).elim,fun hc => (hc.2 hp).elim⟩
  · have he := isCritical_congr_germ
      (nativeChartCorrection_added_germ_outside S e δ hδ hTarget f p hp)
    change IsCritical (fun q => f q+nativeChartCorrection S e δ q) p ↔
      IsCritical f p ∧ p ∉ e.source
    exact ⟨fun hc => ⟨he.mp hc,hp⟩,fun hc => he.mpr hc.1⟩

/-- Remaining actual Morse points preserve their genuine coordinate Hessians
because the correction has a zero neighborhood germ outside its source. -/
theorem nativeChartCorrection_isInteriorMorse (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ g : Plane → ℝ)
    (hδ : HasCompactSupport δ) (hTarget : tsupport δ ⊆ e.target)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (hg : ContDiff ℝ ∞ g) (hNoncritical : ∀ x ∈ e.target, fderiv ℝ g x ≠ 0)
    (f : S.carrier → ℝ) (hM : IsInteriorMorse f)
    (hMatch : ∀ p ∈ e.source, f p+δ (e p) = g (e p)) :
    IsInteriorMorse (fun p => f p+nativeChartCorrection S e δ p) := by
  have hCrit := nativeChartCorrection_criticalLocus_eq S e δ g hδ hTarget
    hSmooth hInvSmooth hg hNoncritical f hMatch
  intro p hp
  have hp' : (p : S.carrier) ∈ criticalLocus f \ e.source := by
    rw [←hCrit]
    exact hp
  have hGerm := nativeChartCorrection_added_germ_outside S e δ hδ hTarget f p hp'.2
  exact (hM p hp'.1).congr_of_eventuallyEq (coordinateFunction_congr_germ p hGerm.symm)

/-- The finite critical count strictly decreases when an actual old critical
point lies in the genuine cancellation chart. This is bookkeeping, not a
producer of the missing cancellable pair geometry. -/
theorem nativeChartCorrection_critical_ncard_lt (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ g : Plane → ℝ)
    (hδ : HasCompactSupport δ) (hTarget : tsupport δ ⊆ e.target)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (hg : ContDiff ℝ ∞ g) (hNoncritical : ∀ x ∈ e.target, fderiv ℝ g x ≠ 0)
    (f : S.carrier → ℝ) (hFinite : (criticalLocus f).Finite)
    (hMatch : ∀ p ∈ e.source, f p+δ (e p) = g (e p))
    (p : S.carrier) (hpCrit : IsCritical f p) (hpSource : p ∈ e.source) :
    (criticalLocus (fun q => f q+nativeChartCorrection S e δ q)).ncard <
      (criticalLocus f).ncard := by
  rw [nativeChartCorrection_criticalLocus_eq S e δ g hδ hTarget hSmooth hInvSmooth
    hg hNoncritical f hMatch]
  apply Set.ncard_lt_ncard _ hFinite
  apply ssubset_iff_subset_ne.mpr
  refine ⟨sdiff_subset,?_⟩
  intro hEq
  have hpNew : p ∈ criticalLocus f \ e.source := by rw [hEq];exact hpCrit
  exact hpNew.2 hpSource


/-- The supported birth-death scalar is genuinely transferred to the original
native surface. Compact support, lowering, native noncriticality and remaining
Morse regularity are discharged by the proof. Actual pair coordinates and their
support room are geometric inputs; producing them from a topological disk is
still the separate open cancellation obligation. -/
theorem native_supported_lowering_cancellation_surgery (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite)
    (e : OpenPartialHomeomorph S.carrier Plane)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (hInterior : ∀ q ∈ e.source, boundaryModel.IsInteriorPoint q)
    (a scale η R Y C : ℝ) (β : ContDiffBump (0 : ℝ))
    (hScale : 0 < scale) (hη : 0 < η) (hR : 0 < R) (hY : 0 < Y) (hC : 0 ≤ C)
    (hIn : β.rIn = 1) (hOut : β.rOut = 2)
    (hBound : ∀ t : ℝ, |deriv β t| ≤ C)
    (hWeighted : ∀ t : ℝ, |t*deriv β t| ≤ 2*C)
    (hRGap : η*(1+8*C) < R^2) (hYGap : 3*η*R*C < Y^2)
    (hTarget : tsupport (fun x : Plane =>
      supportedCancellationScalar η R Y β x-cancellationScalar η x) ⊆ e.target)
    (hModel : ∀ q ∈ e.source, f q = a+scale*cancellationScalar η (e q))
    (p : S.carrier) (hpCrit : IsCritical f p) (hpSource : p ∈ e.source) :
    let δ : Plane → ℝ := fun x =>
      scale*(supportedCancellationScalar η R Y β x-cancellationScalar η x)
    let F : S.carrier → ℝ := fun q => f q+nativeChartCorrection S e δ q
    ContMDiff boundaryModel 𝓘(ℝ) ∞ F ∧ RelativeBoundaryConditions F ∧ IsInteriorMorse F ∧
      (criticalLocus F).Finite ∧ (criticalLocus F).ncard < (criticalLocus f).ncard ∧
      (∀ q : S.carrier, F q ≤ f q) ∧ criticalLocus F = criticalLocus f \ e.source ∧
      (∀ q : S.carrier, boundaryModel.IsBoundaryPoint q → F =ᶠ[𝓝 q] f) := by
  let G : Plane → ℝ := supportedCancellationScalar η R Y β
  let δ : Plane → ℝ := fun x => scale*(G x-cancellationScalar η x)
  let H : Plane → ℝ := fun x => a+scale*G x
  have hG : ContDiff ℝ ∞ G := supportedCancellationScalar_contDiff η R Y β
  have hδSmooth : ContDiff ℝ ∞ δ :=
    contDiff_const.mul (hG.sub (cancellationScalar_contDiff η))
  have hδCompact : HasCompactSupport δ := by
    simpa only [δ,G,Function.comp_def] using
      (supportedCancellationScalar_hasCompactSupport η R Y β hR hY hOut).comp_left
        (g := fun t : ℝ => scale*t) (by simp)
  have hδTarget : tsupport δ ⊆ e.target := by
    have hs : tsupport δ ⊆ tsupport (fun x : Plane => G x-cancellationScalar η x) := by
      simpa only [δ,Function.comp_def] using
        tsupport_comp_subset (g := fun t : ℝ => scale*t) (by simp)
          (fun x : Plane => G x-cancellationScalar η x)
    exact hs.trans hTarget
  have hLower : ∀ x ∈ e.target, δ x ≤ 0 := by
    intro x _
    have h := supportedCancellationScalar_le η R Y β hη hR hOut x
    exact mul_nonpos_of_nonneg_of_nonpos hScale.le (sub_nonpos.mpr h)
  have hH : ContDiff ℝ ∞ H := contDiff_const.add (contDiff_const.mul hG)
  have hHNoncritical : ∀ x ∈ e.target, fderiv ℝ H x ≠ 0 := by
    intro x _
    have hD : HasFDerivAt H (scale • fderiv ℝ G x) x := by
      convert! (hasFDerivAt_const a x).add
        ((hG.differentiable (by norm_num) x).hasFDerivAt.const_mul scale) using 1
      simp only [zero_add]
    rw [hD.fderiv]
    exact smul_ne_zero hScale.ne'
      (supportedCancellationScalar_noncritical η R Y C β hη hR hY hC
        hIn hBound hWeighted hRGap hYGap x)
  have hMatch : ∀ q ∈ e.source, f q+δ (e q) = H (e q) := by
    intro q hq
    rw [hModel q hq]
    dsimp only [δ,H]
    ring
  have hGlued := nativeChartCorrection_glued_scalar S e δ hδSmooth hδCompact hδTarget
    hSmooth hInterior hLower f f.contMDiff bc
  have hCrit := nativeChartCorrection_criticalLocus_eq S e δ H hδCompact hδTarget
    hSmooth hInvSmooth hH hHNoncritical f hMatch
  have hMorse := nativeChartCorrection_isInteriorMorse S e δ H hδCompact hδTarget
    hSmooth hInvSmooth hH hHNoncritical f hM hMatch
  have hCount := nativeChartCorrection_critical_ncard_lt S e δ H hδCompact hδTarget
    hSmooth hInvSmooth hH hHNoncritical f hFinite hMatch p hpCrit hpSource
  have hNewFinite : (criticalLocus (fun q => f q+nativeChartCorrection S e δ q)).Finite := by
    rw [hCrit]
    exact hFinite.subset Set.sdiff_subset
  refine ⟨hGlued.1,hGlued.2.1,hMorse,hNewFinite,hCount,hGlued.2.2,hCrit,?_⟩
  intro q hq
  apply nativeChartCorrection_added_germ_outside S e δ hδCompact hδTarget f q
  intro hSource
  exact (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint q).mp hq (hInterior q hSource)


/-- The genuine quadratic coefficient records either the minimum-saddle or
saddle-maximum scalar geometry. It is unrelated to orientation markers. -/
def cancellationScalarWithQuadratic (η quad : ℝ) (x : Plane) : ℝ :=
  cancellationScalar η x+(quad-1)*(x 1)^2

def supportedCancellationScalarWithQuadratic (η R Y quad : ℝ)
    (β : ContDiffBump (0 : ℝ)) (x : Plane) : ℝ :=
  supportedCancellationScalar η R Y β x+(quad-1)*(x 1)^2

def supportedCancellationScalarWithQuadraticDifferential (η R Y quad : ℝ)
    (β : ContDiffBump (0 : ℝ)) (x : Plane) : Plane →L[ℝ] ℝ :=
  ((x 0)^2-η+2*η*(β (x 0/R)+((x 0-2*R)/R)*deriv β (x 0/R))*β (x 1/Y)) •
    PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 +
  (2*quad*x 1+2*η*(x 0-2*R)*β (x 0/R)*deriv β (x 1/Y)/Y) •
    PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

theorem cancellationScalarWithQuadratic_contDiff (η quad : ℝ) :
    ContDiff ℝ ∞ (cancellationScalarWithQuadratic η quad) :=
  by
    have h1 : ContDiff ℝ ∞ (fun x : Plane => x 1) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).contDiff
    exact (cancellationScalar_contDiff η).add (contDiff_const.mul (h1.pow 2))

theorem supportedCancellationScalarWithQuadratic_contDiff (η R Y quad : ℝ)
    (β : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ ∞ (supportedCancellationScalarWithQuadratic η R Y quad β) :=
  by
    have h1 : ContDiff ℝ ∞ (fun x : Plane => x 1) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).contDiff
    exact (supportedCancellationScalar_contDiff η R Y β).add (contDiff_const.mul (h1.pow 2))

theorem supportedCancellationScalarWithQuadratic_hasFDerivAt (η R Y quad : ℝ)
    (β : ContDiffBump (0 : ℝ)) (x : Plane) :
    HasFDerivAt (supportedCancellationScalarWithQuadratic η R Y quad β)
      (supportedCancellationScalarWithQuadraticDifferential η R Y quad β x) x := by
  let P1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have h1 : HasFDerivAt (fun y : Plane => y 1) P1 x := P1.hasFDerivAt
  have hQuad : HasFDerivAt (fun y : Plane => (quad-1)*(y 1)^2)
      ((2*(quad-1)*x 1) • P1) x := by
    convert! (h1.pow 2).const_mul (quad-1) using 1
    ext v
    simp only [smul_apply,smul_eq_mul]
    ring
  convert! (supportedCancellationScalar_hasFDerivAt η R Y β x).add hQuad using 1
  ext v
  simp only [supportedCancellationScalarWithQuadraticDifferential,
    supportedCancellationScalarDifferential,add_apply,smul_apply,smul_eq_mul,P1,PiLp.proj_apply]
  ring

theorem supportedCancellationScalarWithQuadratic_fderiv (η R Y quad : ℝ)
    (β : ContDiffBump (0 : ℝ)) (x : Plane) :
    fderiv ℝ (supportedCancellationScalarWithQuadratic η R Y quad β) x =
      supportedCancellationScalarWithQuadraticDifferential η R Y quad β x :=
  (supportedCancellationScalarWithQuadratic_hasFDerivAt η R Y quad β x).fderiv

theorem supportedCancellationScalarWithQuadratic_critical_iff (η R Y quad : ℝ)
    (β : ContDiffBump (0 : ℝ)) (x : Plane) :
    fderiv ℝ (supportedCancellationScalarWithQuadratic η R Y quad β) x = 0 ↔
      ((x 0)^2-η+2*η*(β (x 0/R)+((x 0-2*R)/R)*deriv β (x 0/R))*β (x 1/Y) = 0) ∧
      (2*quad*x 1+2*η*(x 0-2*R)*β (x 0/R)*deriv β (x 1/Y)/Y = 0) := by
  rw [supportedCancellationScalarWithQuadratic_fderiv]
  constructor
  · intro h
    have hx := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single (0 : Fin 2) 1)) h
    have hy := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single (1 : Fin 2) 1)) h
    norm_num [supportedCancellationScalarWithQuadraticDifferential,PiLp.proj_apply,PiLp.single_apply] at hx hy
    exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩
    simp only [supportedCancellationScalarWithQuadraticDifferential,hx,hy,zero_smul,add_zero]

theorem supportedCancellationScalarWithQuadratic_noncritical
    (η R Y C quad : ℝ) (β : ContDiffBump (0 : ℝ))
    (hη : 0 < η) (hR : 0 < R) (hY : 0 < Y) (hC : 0 ≤ C)
    (hQuad : |quad| = 1) (hIn : β.rIn = 1)
    (hBound : ∀ t : ℝ, |deriv (β : ℝ → ℝ) t| ≤ C)
    (hWeighted : ∀ t : ℝ, |t*deriv (β : ℝ → ℝ) t| ≤ 2*C)
    (hRGap : η*(1+8*C) < R^2) (hYGap : 3*η*R*C < Y^2) (x : Plane) :
    fderiv ℝ (supportedCancellationScalarWithQuadratic η R Y quad β) x ≠ 0 := by
  intro hCritical
  obtain ⟨hx,hy⟩ := (supportedCancellationScalarWithQuadratic_critical_iff η R Y quad β x).mp hCritical
  have hRatio : (x 0-2*R)/R = x 0/R-2 := by field_simp [hR.ne']
  rw [hRatio] at hx
  by_cases hu : 1 ≤ |x 0/R|
  · have hX : R ≤ |x 0| := by
      rw [abs_div,abs_of_pos hR,le_div_iff₀ hR,one_mul] at hu
      exact hu
    have hSquare : R^2 ≤ (x 0)^2 := by
      simpa only [←pow_two,sq_abs] using mul_self_le_mul_self hR.le hX
    have hWeightedLow := (abs_le.mp (hWeighted (x 0/R))).1
    have hDerivativeUpper := (le_abs_self (deriv (β : ℝ → ℝ) (x 0/R))).trans (hBound (x 0/R))
    have hTerm : -(4*C) ≤ (x 0/R-2)*deriv (β : ℝ → ℝ) (x 0/R) := by
      nlinarith
    have hNonnegU : 0 ≤ β (x 0/R) := β.nonneg
    have hNonnegV : 0 ≤ β (x 1/Y) := β.nonneg
    have hVUpper : β (x 1/Y) ≤ 1 := β.le_one
    have hA : -(4*C) ≤ β (x 0/R)+(x 0/R-2)*deriv (β : ℝ → ℝ) (x 0/R) := by
      linarith
    have hAB : -(4*C) ≤
        (β (x 0/R)+(x 0/R-2)*deriv (β : ℝ → ℝ) (x 0/R))*β (x 1/Y) := by
      calc
        -(4*C) ≤ (-(4*C))*β (x 1/Y) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hA hNonnegV
    have hCorrection := mul_le_mul_of_nonneg_left hAB (show 0 ≤ 2*η by positivity)
    nlinarith
  · have huLt : |x 0/R| < 1 := not_le.mp hu
    have hX : |x 0| < R := by
      rw [abs_div,abs_of_pos hR,div_lt_iff₀ hR,one_mul] at huLt
      exact huLt
    have huBall : x 0/R ∈ Metric.ball 0 β.rIn := by
      rw [hIn]
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using huLt
    have hEvent := β.eventuallyEq_one_of_mem_ball huBall
    have hBU : β (x 0/R) = 1 := hEvent.eq_of_nhds
    have hDU : deriv (β : ℝ → ℝ) (x 0/R) = 0 := by
      simpa using hEvent.deriv_eq
    by_cases hv : 1 ≤ |x 1/Y|
    · have hYabs : Y ≤ |x 1| := by
        rw [abs_div,abs_of_pos hY,le_div_iff₀ hY,one_mul] at hv
        exact hv
      have hShiftAbs : |x 0-2*R| ≤ 3*R := by
        have h := abs_sub_le (x 0) (0 : ℝ) (2*R)
        simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hR] at h
        norm_num at h
        linarith
      have hProduct : |x 0-2*R| * |deriv (β : ℝ → ℝ) (x 1/Y)| ≤ 3*R*C :=
        mul_le_mul hShiftAbs (hBound (x 1/Y)) (abs_nonneg _) (by positivity)
      have hScaled := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ 2*η by positivity)
      have hBase : 2*Y^2 ≤ 2*|x 1| *Y := by nlinarith
      rw [hBU,mul_one] at hy
      have hEquation : 2*quad*x 1*Y = -(2*η*(x 0-2*R)*deriv (β : ℝ → ℝ) (x 1/Y)) := by
        apply (eq_neg_iff_add_eq_zero).mpr
        have hz := (eq_neg_of_add_eq_zero_left hy)
        have hzY := congrArg (fun t : ℝ => t*Y) hz
        field_simp [hY.ne'] at hzY
        nlinarith
      have hAbs : 2*|x 1| *Y = 2*η*|x 0-2*R| * |deriv (β : ℝ → ℝ) (x 1/Y)| := by
        simpa only [abs_mul,abs_neg,hQuad,mul_one,abs_of_pos hY,abs_of_pos hη,abs_of_pos (by norm_num : (0 : ℝ)<2)]
          using congrArg abs hEquation
      nlinarith
    · have hvLt : |x 1/Y| < 1 := not_le.mp hv
      have hvClosed : x 1/Y ∈ Metric.closedBall 0 β.rIn := by
        rw [hIn]
        simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hvLt.le
      have hBV : β (x 1/Y) = 1 := β.one_of_mem_closedBall hvClosed
      rw [hBU,hDU,hBV,mul_zero,add_zero,mul_one] at hx
      nlinarith [sq_nonneg (x 0)]



theorem supportedCancellationScalarWithQuadratic_le (η R Y quad : ℝ)
    (β : ContDiffBump (0 : ℝ)) (hη : 0 < η) (hR : 0 < R) (hOut : β.rOut = 2)
    (x : Plane) :
    supportedCancellationScalarWithQuadratic η R Y quad β x ≤ cancellationScalarWithQuadratic η quad x :=
  by
    dsimp only [supportedCancellationScalarWithQuadratic,cancellationScalarWithQuadratic]
    linarith [supportedCancellationScalar_le η R Y β hη hR hOut x]

theorem supportedCancellationScalarWithQuadratic_hasCompactSupport (η R Y quad : ℝ)
    (β : ContDiffBump (0 : ℝ)) (hR : 0 < R) (hY : 0 < Y) (hOut : β.rOut = 2) :
    HasCompactSupport (fun x : Plane =>
      supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x) := by
  have hEq : (fun x : Plane =>
      supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x) =
      (fun x : Plane => supportedCancellationScalar η R Y β x-cancellationScalar η x) := by
    funext x
    dsimp only [supportedCancellationScalarWithQuadratic,cancellationScalarWithQuadratic]
    ring
  rw [hEq]
  exact supportedCancellationScalar_hasCompactSupport η R Y β hR hY hOut

theorem native_supported_lowering_cancellation_surgery_withQuadratic (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite)
    (e : OpenPartialHomeomorph S.carrier Plane)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (hInterior : ∀ q ∈ e.source, boundaryModel.IsInteriorPoint q)
    (a scale η R Y C quad : ℝ) (β : ContDiffBump (0 : ℝ))
    (hScale : 0 < scale) (hη : 0 < η) (hR : 0 < R) (hY : 0 < Y) (hC : 0 ≤ C)
    (hQuad : |quad| = 1) (hIn : β.rIn = 1) (hOut : β.rOut = 2)
    (hBound : ∀ t : ℝ, |deriv β t| ≤ C)
    (hWeighted : ∀ t : ℝ, |t*deriv β t| ≤ 2*C)
    (hRGap : η*(1+8*C) < R^2) (hYGap : 3*η*R*C < Y^2)
    (hTarget : tsupport (fun x : Plane =>
      supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x) ⊆ e.target)
    (hModel : ∀ q ∈ e.source, f q = a+scale*cancellationScalarWithQuadratic η quad (e q))
    (p : S.carrier) (hpCrit : IsCritical f p) (hpSource : p ∈ e.source) :
    let δ : Plane → ℝ := fun x =>
      scale*(supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x)
    let F : S.carrier → ℝ := fun q => f q+nativeChartCorrection S e δ q
    ContMDiff boundaryModel 𝓘(ℝ) ∞ F ∧ RelativeBoundaryConditions F ∧ IsInteriorMorse F ∧
      (criticalLocus F).Finite ∧ (criticalLocus F).ncard < (criticalLocus f).ncard ∧
      (∀ q : S.carrier, F q ≤ f q) ∧ criticalLocus F = criticalLocus f \ e.source ∧
      (∀ q : S.carrier, boundaryModel.IsBoundaryPoint q → F =ᶠ[𝓝 q] f) := by
  let G : Plane → ℝ := supportedCancellationScalarWithQuadratic η R Y quad β
  let δ : Plane → ℝ := fun x => scale*(G x-cancellationScalarWithQuadratic η quad x)
  let H : Plane → ℝ := fun x => a+scale*G x
  have hG : ContDiff ℝ ∞ G := supportedCancellationScalarWithQuadratic_contDiff η R Y quad β
  have hδSmooth : ContDiff ℝ ∞ δ :=
    contDiff_const.mul (hG.sub (cancellationScalarWithQuadratic_contDiff η quad))
  have hδCompact : HasCompactSupport δ := by
    simpa only [δ,G,Function.comp_def] using
      (supportedCancellationScalarWithQuadratic_hasCompactSupport η R Y quad β hR hY hOut).comp_left
        (g := fun t : ℝ => scale*t) (by simp)
  have hδTarget : tsupport δ ⊆ e.target := by
    have hs : tsupport δ ⊆ tsupport (fun x : Plane => G x-cancellationScalarWithQuadratic η quad x) := by
      simpa only [δ,Function.comp_def] using
        tsupport_comp_subset (g := fun t : ℝ => scale*t) (by simp)
          (fun x : Plane => G x-cancellationScalarWithQuadratic η quad x)
    exact hs.trans hTarget
  have hLower : ∀ x ∈ e.target, δ x ≤ 0 := by
    intro x _
    have h := supportedCancellationScalarWithQuadratic_le η R Y quad β hη hR hOut x
    exact mul_nonpos_of_nonneg_of_nonpos hScale.le (sub_nonpos.mpr h)
  have hH : ContDiff ℝ ∞ H := contDiff_const.add (contDiff_const.mul hG)
  have hHNoncritical : ∀ x ∈ e.target, fderiv ℝ H x ≠ 0 := by
    intro x _
    have hD : HasFDerivAt H (scale • fderiv ℝ G x) x := by
      convert! (hasFDerivAt_const a x).add
        ((hG.differentiable (by norm_num) x).hasFDerivAt.const_mul scale) using 1
      simp only [zero_add]
    rw [hD.fderiv]
    exact smul_ne_zero hScale.ne'
      (supportedCancellationScalarWithQuadratic_noncritical η R Y C quad β hη hR hY hC
        hQuad hIn hBound hWeighted hRGap hYGap x)
  have hMatch : ∀ q ∈ e.source, f q+δ (e q) = H (e q) := by
    intro q hq
    rw [hModel q hq]
    dsimp only [δ,H]
    ring
  have hGlued := nativeChartCorrection_glued_scalar S e δ hδSmooth hδCompact hδTarget
    hSmooth hInterior hLower f f.contMDiff bc
  have hCrit := nativeChartCorrection_criticalLocus_eq S e δ H hδCompact hδTarget
    hSmooth hInvSmooth hH hHNoncritical f hMatch
  have hMorse := nativeChartCorrection_isInteriorMorse S e δ H hδCompact hδTarget
    hSmooth hInvSmooth hH hHNoncritical f hM hMatch
  have hCount := nativeChartCorrection_critical_ncard_lt S e δ H hδCompact hδTarget
    hSmooth hInvSmooth hH hHNoncritical f hFinite hMatch p hpCrit hpSource
  have hNewFinite : (criticalLocus (fun q => f q+nativeChartCorrection S e δ q)).Finite := by
    rw [hCrit]
    exact hFinite.subset Set.sdiff_subset
  refine ⟨hGlued.1,hGlued.2.1,hMorse,hNewFinite,hCount,hGlued.2.2,hCrit,?_⟩
  intro q hq
  apply nativeChartCorrection_added_germ_outside S e δ hδCompact hδTarget f q
  intro hSource
  exact (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint q).mp hq (hInterior q hSource)


/-- Actual scalar criticality also transports into the original atlas, via the
honest manifold chain rule and canonical tangent identification. -/
theorem nativeChart_scalar_critical_of_fderiv_eq_zero (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g)
    (p : S.carrier) (hp : p ∈ e.source) (hdf : fderiv ℝ g (e p) = 0) :
    IsCritical (fun q => g (e q)) p := by
  have hE : MDifferentiableAt boundaryModel ordinaryModel e p :=
    ((hSmooth p hp).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by norm_num)
  have hG : MDifferentiableAt ordinaryModel 𝓘(ℝ) g (e p) :=
    hg.contMDiff.mdifferentiableAt (by norm_num)
  apply (mvfderiv_eq_zero_iff _ p).mp
  have hChain : mvfderiv boundaryModel (fun q => g (e q)) p =
      (mvfderiv ordinaryModel g (e p)).comp (mfderiv boundaryModel ordinaryModel e p) := by
    convert! mvfderiv_comp p hG hE using 1
  rw [hChain,mvfderiv_eq_fderiv,hdf]
  simp only [ContinuousLinearMap.zero_comp]

/-- A real critical point of the original function is generated from the actual
cubic normal form and support room, rather than an oldcriticalpoint certificate. -/
theorem exists_native_critical_point_in_cancellation_chart (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (e : OpenPartialHomeomorph S.carrier Plane)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (a scale η R Y C quad : ℝ) (β : ContDiffBump (0 : ℝ))
    (hη : 0 < η) (hR : 0 < R) (hC : 0 ≤ C) (hIn : β.rIn = 1)
    (hRGap : η*(1+8*C) < R^2)
    (hTarget : tsupport (fun x : Plane =>
      supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x) ⊆ e.target)
    (hModel : ∀ q ∈ e.source, f q = a+scale*cancellationScalarWithQuadratic η quad (e q)) :
    ∃ p : S.carrier, IsCritical f p ∧ p ∈ e.source := by
  let x : Plane := EuclideanSpace.single (0 : Fin 2) (Real.sqrt η)
  have hx0 : x 0 = Real.sqrt η := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have hRootSquare := Real.sq_sqrt hη.le
  have hRootNonneg := Real.sqrt_nonneg η
  have hRootLt : Real.sqrt η < R := by
    have hProduct := mul_nonneg hη.le hC
    nlinarith
  have hu : |x 0/R| < 1 := by
    rw [hx0,abs_div,abs_of_nonneg hRootNonneg,abs_of_pos hR,div_lt_iff₀ hR,one_mul]
    exact hRootLt
  have hBU : β (x 0/R) = 1 := by
    apply β.one_of_mem_closedBall
    rw [hIn]
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hu.le
  have hBV : β (x 1/Y) = 1 := by
    apply β.one_of_mem_closedBall
    rw [hx1,zero_div,hIn]
    norm_num [Metric.mem_closedBall]
  let δ : Plane → ℝ := fun y => supportedCancellationScalarWithQuadratic η R Y quad β y-
    cancellationScalarWithQuadratic η quad y
  have hValue : δ x = 2*η*(Real.sqrt η-2*R) := by
    dsimp only [δ,supportedCancellationScalarWithQuadratic,cancellationScalarWithQuadratic,
      supportedCancellationScalar]
    rw [hBU,hBV,hx0]
    ring
  have hxSupport : x ∈ Function.support δ := by
    change δ x ≠ 0
    rw [hValue]
    exact ne_of_lt (mul_neg_of_pos_of_neg (by positivity) (by linarith))
  have hxTarget : x ∈ e.target := hTarget (subset_tsupport δ hxSupport)
  let p : S.carrier := e.symm x
  have hpSource : p ∈ e.source := e.map_target hxTarget
  have hep : e p = x := e.right_inv hxTarget
  have hBaseZero : fderiv ℝ (cancellationScalar η) x = 0 :=
    (cancellationScalar_critical_iff η x).mpr
      ⟨by rw [hx0];exact hRootSquare,hx1⟩
  have hBase : HasFDerivAt (cancellationScalar η) (0 : Plane →L[ℝ] ℝ) x := by
    have h := ((cancellationScalar_contDiff η).differentiable (by norm_num) x).hasFDerivAt
    rwa [hBaseZero] at h
  let P1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have h1 : HasFDerivAt (fun y : Plane => y 1) P1 x := P1.hasFDerivAt
  have hQuad : HasFDerivAt (fun y : Plane => (quad-1)*(y 1)^2) (0 : Plane →L[ℝ] ℝ) x := by
    convert! (h1.pow 2).const_mul (quad-1) using 1
    ext v
    simp [hx1]
  have hScalar : HasFDerivAt (cancellationScalarWithQuadratic η quad) (0 : Plane →L[ℝ] ℝ) x := by
    convert! hBase.add hQuad using 1
    simp only [add_zero]
  let H : Plane → ℝ := fun y => a+scale*cancellationScalarWithQuadratic η quad y
  have hH : ContDiff ℝ ∞ H := contDiff_const.add
    (contDiff_const.mul (cancellationScalarWithQuadratic_contDiff η quad))
  have hHD : HasFDerivAt H (0 : Plane →L[ℝ] ℝ) x := by
    convert! (hasFDerivAt_const a x).add (hScalar.const_mul scale) using 1
    simp only [smul_zero,add_zero]
  have hpModel : IsCritical (fun q => H (e q)) p :=
    nativeChart_scalar_critical_of_fderiv_eq_zero S e hSmooth H hH p hpSource
      (by rw [hep];exact hHD.fderiv)
  have hGerm : f =ᶠ[𝓝 p] (fun q => H (e q)) := by
    filter_upwards [e.open_source.mem_nhds hpSource] with q hq
    exact hModel q hq
  exact ⟨p,(isCritical_congr_germ hGerm).mpr hpModel,hpSource⟩

/-- Actual critical values of every remaining Morse point are unchanged, so
existing distinctness is preserved for the next finite cancellation stage. -/
theorem nativeChartCorrection_distinct_critical_values (S : CompactSurfaceCore.{u})
    (e : OpenPartialHomeomorph S.carrier Plane) (δ g : Plane → ℝ)
    (hδ : HasCompactSupport δ) (hTarget : tsupport δ ⊆ e.target)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (hg : ContDiff ℝ ∞ g) (hNoncritical : ∀ x ∈ e.target, fderiv ℝ g x ≠ 0)
    (f : S.carrier → ℝ) (hDistinct : Set.InjOn f (criticalLocus f))
    (hMatch : ∀ p ∈ e.source, f p+δ (e p) = g (e p)) :
    Set.InjOn (fun p => f p+nativeChartCorrection S e δ p)
      (criticalLocus (fun p => f p+nativeChartCorrection S e δ p)) := by
  have hCrit := nativeChartCorrection_criticalLocus_eq S e δ g hδ hTarget
    hSmooth hInvSmooth hg hNoncritical f hMatch
  intro p hp q hq hEq
  have hp' : p ∈ criticalLocus f \ e.source := by rw [←hCrit];exact hp
  have hq' : q ∈ criticalLocus f \ e.source := by rw [←hCrit];exact hq
  apply hDistinct hp'.1 hq'.1
  simpa only [nativeChartCorrection_eq_zero_of_notMem_source S e δ p hp'.2,
    nativeChartCorrection_eq_zero_of_notMem_source S e δ q hq'.2,add_zero] using hEq


/-- The actual raw pair model and support room produce the critical point used
for count decrease. No old critical-point certificate is an input. Distinct
critical values are also preserved for the next stage. -/
theorem native_supported_lowering_cancellation_noCriticalCertificate (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f))
    (e : OpenPartialHomeomorph S.carrier Plane)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (hInterior : ∀ q ∈ e.source, boundaryModel.IsInteriorPoint q)
    (a scale η R Y C quad : ℝ) (β : ContDiffBump (0 : ℝ))
    (hScale : 0 < scale) (hη : 0 < η) (hR : 0 < R) (hY : 0 < Y) (hC : 0 ≤ C)
    (hQuad : |quad| = 1) (hIn : β.rIn = 1) (hOut : β.rOut = 2)
    (hBound : ∀ t : ℝ, |deriv β t| ≤ C)
    (hWeighted : ∀ t : ℝ, |t*deriv β t| ≤ 2*C)
    (hRGap : η*(1+8*C) < R^2) (hYGap : 3*η*R*C < Y^2)
    (hTarget : tsupport (fun x : Plane =>
      supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x) ⊆ e.target)
    (hModel : ∀ q ∈ e.source, f q = a+scale*cancellationScalarWithQuadratic η quad (e q)) :
    let δ : Plane → ℝ := fun x =>
      scale*(supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x)
    let F : S.carrier → ℝ := fun q => f q+nativeChartCorrection S e δ q
    ContMDiff boundaryModel 𝓘(ℝ) ∞ F ∧ RelativeBoundaryConditions F ∧ IsInteriorMorse F ∧
      (criticalLocus F).Finite ∧ (criticalLocus F).ncard < (criticalLocus f).ncard ∧
      (∀ q : S.carrier, F q ≤ f q) ∧ criticalLocus F = criticalLocus f \ e.source ∧
      (∀ q : S.carrier, boundaryModel.IsBoundaryPoint q → F =ᶠ[𝓝 q] f) ∧
      Set.InjOn F (criticalLocus F) := by
  obtain ⟨p,hpCrit,hpSource⟩ := exists_native_critical_point_in_cancellation_chart S f e hSmooth
    a scale η R Y C quad β hη hR hC hIn hRGap hTarget hModel
  have hResult := native_supported_lowering_cancellation_surgery_withQuadratic S f bc hM hFinite
    e hSmooth hInvSmooth hInterior a scale η R Y C quad β hScale hη hR hY hC hQuad hIn hOut
    hBound hWeighted hRGap hYGap hTarget hModel p hpCrit hpSource
  let G : Plane → ℝ := supportedCancellationScalarWithQuadratic η R Y quad β
  let δ : Plane → ℝ := fun x => scale*(G x-cancellationScalarWithQuadratic η quad x)
  let H : Plane → ℝ := fun x => a+scale*G x
  have hG : ContDiff ℝ ∞ G := supportedCancellationScalarWithQuadratic_contDiff η R Y quad β
  have hδCompact : HasCompactSupport δ := by
    simpa only [δ,G,Function.comp_def] using
      (supportedCancellationScalarWithQuadratic_hasCompactSupport η R Y quad β hR hY hOut).comp_left
        (g := fun t : ℝ => scale*t) (by simp)
  have hδTarget : tsupport δ ⊆ e.target := by
    have hs : tsupport δ ⊆ tsupport (fun x : Plane => G x-cancellationScalarWithQuadratic η quad x) := by
      simpa only [δ,Function.comp_def] using
        tsupport_comp_subset (g := fun t : ℝ => scale*t) (by simp)
          (fun x : Plane => G x-cancellationScalarWithQuadratic η quad x)
    exact hs.trans hTarget
  have hH : ContDiff ℝ ∞ H := contDiff_const.add (contDiff_const.mul hG)
  have hHNoncritical : ∀ x ∈ e.target, fderiv ℝ H x ≠ 0 := by
    intro x _
    have hD : HasFDerivAt H (scale • fderiv ℝ G x) x := by
      convert! (hasFDerivAt_const a x).add
        ((hG.differentiable (by norm_num) x).hasFDerivAt.const_mul scale) using 1
      simp only [zero_add]
    rw [hD.fderiv]
    exact smul_ne_zero hScale.ne'
      (supportedCancellationScalarWithQuadratic_noncritical η R Y C quad β hη hR hY hC
        hQuad hIn hBound hWeighted hRGap hYGap x)
  have hMatch : ∀ q ∈ e.source, f q+δ (e q) = H (e q) := by
    intro q hq
    rw [hModel q hq]
    dsimp only [δ,H]
    ring
  have hNewDistinct := nativeChartCorrection_distinct_critical_values S e δ H hδCompact hδTarget
    hSmooth hInvSmooth hH hHNoncritical f hDistinct hMatch
  exact ⟨hResult.1,hResult.2.1,hResult.2.2.1,hResult.2.2.2.1,hResult.2.2.2.2.1,
    hResult.2.2.2.2.2.1,hResult.2.2.2.2.2.2.1,hResult.2.2.2.2.2.2.2,hNewDistinct⟩

/-- A genuine interior point and the actual boundary value bound force a
critical point at the compact global minimum. This prevents termination at
zero critical points after a supported lowering surgery. -/
theorem criticalLocus_nonempty_of_interior (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (c : SurfaceInterior S.carrier) :
    (criticalLocus f).Nonempty := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set S.carrier).Nonempty)
    f.contMDiff.continuous.continuousOn
  have hMin : ∀ q : S.carrier, f p ≤ f q := fun q => hp (Set.mem_univ q)
  have hInterior : boundaryModel.IsInteriorPoint p := by
    by_contra hNotInterior
    have hBoundary := (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hNotInterior
    have hValue := bc.1 p hBoundary
    have hLess := bc.2.1 c
    have hCompare := hMin c
    linarith
  exact ⟨p,isCritical_of_global_min_interior S f ⟨p,hInterior⟩ hMin⟩

/-- Cardinal termination at at most one critical point becomes the existing
original-atlas native-disk theorem. Finite cardinal arithmetic alone is not a
disk recognition input: the actual smooth function and boundary conditions
remain explicit. -/
theorem exists_native_disk_of_critical_ncard_le_one (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (c : SurfaceInterior S.carrier)
    (hCount : (criticalLocus f).ncard ≤ 1) :
    Nonempty (S.carrier ≃ₘ⟮boundaryModel,boundaryModel⟯ StandardDiskManifold.Disk) := by
  obtain ⟨p,hp⟩ := criticalLocus_nonempty_of_interior S f bc c
  have hInterior : boundaryModel.IsInteriorPoint p := by
    by_contra hNotInterior
    exact bc.noncritical ((boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hNotInterior) hp
  have hSub : (criticalLocus f).Subsingleton := (Set.ncard_le_one hFinite).mp hCount
  have hUnique : ∀ q : S.carrier, IsCritical f q ↔ q = p := by
    intro q
    constructor
    · intro hq
      exact hSub hq hp
    · rintro rfl
      exact hp
  exact exists_one_minimum_native_disk S f bc hM ⟨p,hInterior⟩ hUnique


/-- A genuine original native chart contains an interior point. The witness is
obtained from density of the model interior and the actual open chart target;
no pointwise interior marker is supplied. -/
theorem exists_native_interior_point (S : CompactSurfaceCore.{u}) :
    Nonempty (SurfaceInterior S.carrier) := by
  let p : S.carrier := Classical.arbitrary S.carrier
  let e : OpenPartialHomeomorph S.carrier HalfPlane := chartAt HalfPlane p
  let U : Set Plane := boundaryModel.symm ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage boundaryModel.continuous_symm
  have hpU : boundaryModel (e p) ∈ U := by
    change boundaryModel.symm (boundaryModel (e p)) ∈ e.target
    rw [boundaryModel.left_inv]
    exact mem_chart_target HalfPlane p
  have hpClosure : boundaryModel (e p) ∈ closure (interior (Set.range boundaryModel)) :=
    boundaryModel.range_subset_closure_interior ⟨e p,rfl⟩
  obtain ⟨x,hxU,hxInterior⟩ := (mem_closure_iff.mp hpClosure) U hU hpU
  let q : S.carrier := e.symm (boundaryModel.symm x)
  have hyTarget : boundaryModel.symm x ∈ e.target := hxU
  have hqSource : q ∈ e.source := e.map_target hyTarget
  have heq : e q = boundaryModel.symm x := e.right_inv hyTarget
  have hModelq : boundaryModel (e q) = x := by
    rw [heq]
    exact boundaryModel.right_inv (interior_subset hxInterior)
  have hExtend : e.extend boundaryModel q ∈ interior (e.extend boundaryModel).target := by
    have h := e.mem_interior_extend_target (e.map_source hqSource)
      (show boundaryModel (e q) ∈ interior (Set.range boundaryModel) by rwa [hModelq])
    exact h
  refine ⟨⟨q,?_⟩⟩
  change boundaryModel.IsInteriorPoint q
  exact (boundaryModel.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas HalfPlane p) hqSource).mpr hExtend

/-- The actual compact surface and original half-space atlas discharge the
interior witness in the critical-point nonemptiness theorem. -/
theorem criticalLocus_nonempty (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) : (criticalLocus f).Nonempty := by
  obtain ⟨c⟩ := exists_native_interior_point S
  exact criticalLocus_nonempty_of_interior S f bc c

/-- The terminal cardinal bound needs no chosen interior input; the existing
native atlas produces that point. The returned diffeomorphism uses the SAME
source atlas and literal standard Disk atlas. -/
theorem exists_native_disk_of_critical_ncard_le_one_without_interior_input
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hCount : (criticalLocus f).ncard ≤ 1) :
    Nonempty (S.carrier ≃ₘ⟮boundaryModel,boundaryModel⟯ StandardDiskManifold.Disk) := by
  obtain ⟨c⟩ := exists_native_interior_point S
  exact exists_native_disk_of_critical_ncard_le_one S f bc hM hFinite c hCount


/-- Actual generated smooth functions are iterated by a strictly decreasing
finite critical count. The only step supplier is raw native pair geometry,
not a desired new function/count-decrease/disk certificate. The general
underlying-disk-to-raw-chart supplier is still an unproved geometric duty. -/
theorem exists_one_critical_relative_function_of_raw_pair_charts (S : CompactSurfaceCore.{u})
    (hCharts : ∀ (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯),
      RelativeBoundaryConditions f → IsInteriorMorse f → (criticalLocus f).Finite →
      Set.InjOn f (criticalLocus f) → 1 < (criticalLocus f).ncard →
      ∃ (e : OpenPartialHomeomorph S.carrier Plane) (a scale η R Y C quad : ℝ)
        (β : ContDiffBump (0 : ℝ)),
        ContMDiffOn boundaryModel ordinaryModel ∞ e e.source ∧
        ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target ∧
        (∀ q ∈ e.source,boundaryModel.IsInteriorPoint q) ∧
        0<scale ∧0<η ∧0<R ∧0<Y ∧0≤C ∧ |quad| = 1 ∧ β.rIn=1 ∧ β.rOut=2 ∧
        (∀ t:ℝ,|deriv β t|≤C) ∧(∀ t:ℝ,|t*deriv β t|≤2*C) ∧
        η*(1+8*C)<R^2 ∧ 3*η*R*C<Y^2 ∧
        tsupport (fun x : Plane => supportedCancellationScalarWithQuadratic η R Y quad β x -
          cancellationScalarWithQuadratic η quad x) ⊆ e.target ∧
        (∀ q∈e.source,f q=a+scale*cancellationScalarWithQuadratic η quad (e q)))
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f)) :
    ∃ g : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯,
      RelativeBoundaryConditions g ∧ IsInteriorMorse g ∧ (criticalLocus g).Finite ∧
      Set.InjOn g (criticalLocus g) ∧ (criticalLocus g).ncard = 1 ∧
      (∀ q:S.carrier,g q≤f q) ∧
      (∀ q:S.carrier,boundaryModel.IsBoundaryPoint q → g =ᶠ[𝓝 q] f) := by
  have hReduce : ∀ n : ℕ, ∀ F : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯,
      RelativeBoundaryConditions F → IsInteriorMorse F → (criticalLocus F).Finite →
      Set.InjOn F (criticalLocus F) → (criticalLocus F).ncard = n →
      ∃ g : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯,
        RelativeBoundaryConditions g ∧ IsInteriorMorse g ∧ (criticalLocus g).Finite ∧
        Set.InjOn g (criticalLocus g) ∧ (criticalLocus g).ncard = 1 ∧
        (∀ q:S.carrier,g q≤F q) ∧
        (∀ q:S.carrier,boundaryModel.IsBoundaryPoint q → g =ᶠ[𝓝 q] F) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hBC hMorse hFin hInj hN
      by_cases hTerminal : n ≤ 1
      · have hPositive := (Set.ncard_pos hFin).mpr (criticalLocus_nonempty S F hBC)
        refine ⟨F,hBC,hMorse,hFin,hInj,?_,fun _ => le_rfl,fun _ _ => Filter.EventuallyEq.rfl⟩
        omega
      · have hBig : 1 < (criticalLocus F).ncard := by omega
        obtain ⟨e,a,scale,η,R,Y,C,quad,β,hSmooth,hInvSmooth,hInterior,hScale,hη,hR,hY,hC,
          hQuad,hIn,hOut,hBound,hWeighted,hRGap,hYGap,hTarget,hModel⟩ :=
          hCharts F hBC hMorse hFin hInj hBig
        have hSurgery := native_supported_lowering_cancellation_noCriticalCertificate S F hBC hMorse hFin hInj
          e hSmooth hInvSmooth hInterior a scale η R Y C quad β hScale hη hR hY hC hQuad hIn hOut
          hBound hWeighted hRGap hYGap hTarget hModel
        let δ : Plane → ℝ := fun x => scale*(supportedCancellationScalarWithQuadratic η R Y quad β x -
          cancellationScalarWithQuadratic η quad x)
        let H : S.carrier → ℝ := fun q => F q+nativeChartCorrection S e δ q
        let Hmap : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯ := ⟨H,hSurgery.1⟩
        have hSmaller : (criticalLocus Hmap).ncard < n := by
          simpa only [Hmap,H,δ,hN,ContMDiffMap.coeFn_mk] using hSurgery.2.2.2.2.1
        obtain ⟨g,hgBC,hgM,hgFin,hgInj,hgCount,hgLower,hgGerm⟩ :=
          ih (criticalLocus Hmap).ncard hSmaller Hmap hSurgery.2.1 hSurgery.2.2.1
            hSurgery.2.2.2.1 hSurgery.2.2.2.2.2.2.2.2 rfl
        refine ⟨g,hgBC,hgM,hgFin,hgInj,hgCount,?_,?_⟩
        · intro q
          exact (hgLower q).trans (hSurgery.2.2.2.2.2.1 q)
        · intro q hq
          exact (hgGerm q hq).trans (hSurgery.2.2.2.2.2.2.2.1 q hq)
  exact hReduce (criticalLocus f).ncard f bc hM hFinite hDistinct rfl

/-- Once the raw pair-chart supplier is actually proved, existing genuine
relative Morse existence and the supported scalar construction lead to a
whole original-atlas native Disk. This is explicitly conditional on raw pair
geometry, and does not prove smoothing of an underlying topological disk. -/
theorem exists_native_disk_of_raw_pair_chart_supplier (S : CompactSurfaceCore.{u})
    (hCharts : ∀ (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯),
      RelativeBoundaryConditions f → IsInteriorMorse f → (criticalLocus f).Finite →
      Set.InjOn f (criticalLocus f) → 1 < (criticalLocus f).ncard →
      ∃ (e : OpenPartialHomeomorph S.carrier Plane) (a scale η R Y C quad : ℝ)
        (β : ContDiffBump (0 : ℝ)),
        ContMDiffOn boundaryModel ordinaryModel ∞ e e.source ∧
        ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target ∧
        (∀ q ∈ e.source,boundaryModel.IsInteriorPoint q) ∧
        0<scale ∧0<η ∧0<R ∧0<Y ∧0≤C ∧ |quad| = 1 ∧ β.rIn=1 ∧ β.rOut=2 ∧
        (∀ t:ℝ,|deriv β t|≤C) ∧(∀ t:ℝ,|t*deriv β t|≤2*C) ∧
        η*(1+8*C)<R^2 ∧ 3*η*R*C<Y^2 ∧
        tsupport (fun x : Plane => supportedCancellationScalarWithQuadratic η R Y quad β x -
          cancellationScalarWithQuadratic η quad x) ⊆ e.target ∧
        (∀ q∈e.source,f q=a+scale*cancellationScalarWithQuadratic η quad (e q))) :
    Nonempty (S.carrier ≃ₘ⟮boundaryModel,boundaryModel⟯ StandardDiskManifold.Disk) := by
  obtain ⟨f,hBC,hM,hFinite,hDistinct⟩ := exists_relative_morse_distinct (S := S.carrier)
  obtain ⟨g,hgBC,hgM,hgFinite,_,hgCount,_,_⟩ :=
    exists_one_critical_relative_function_of_raw_pair_charts S hCharts f hBC hM hFinite hDistinct
  exact exists_native_disk_of_critical_ncard_le_one_without_interior_input S g hgBC hgM hgFinite
    (by omega)


/-- The actual support target already forces real room below boundary value
one in the positive quadratic model. Thus arbitrary pair data do not supply
support room automatically; this is a geometric obligation of the producer. -/
theorem positive_quadratic_cancellation_chart_room_bound (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (bc : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S.carrier Plane)
    (hInterior : ∀ q ∈ e.source, boundaryModel.IsInteriorPoint q)
    (a scale η R Y : ℝ) (β : ContDiffBump (0 : ℝ))
    (hη : 0 < η) (hR : 0 < R) (hY : 0 < Y) (hIn : β.rIn = 1)
    (hTarget : tsupport (fun x : Plane =>
      supportedCancellationScalarWithQuadratic η R Y 1 β x-cancellationScalarWithQuadratic η 1 x) ⊆ e.target)
    (hModel : ∀ q ∈ e.source, f q = a+scale*cancellationScalarWithQuadratic η 1 (e q)) :
    a+scale*Y^2 < 1 := by
  let x : Plane := EuclideanSpace.single (1 : Fin 2) Y
  have hx0 : x 0 = 0 := by simp [x]
  have hx1 : x 1 = Y := by simp [x]
  have hBU : β (x 0/R) = 1 := by
    apply β.one_of_mem_closedBall
    rw [hx0,zero_div,hIn]
    norm_num [Metric.mem_closedBall]
  have hBV : β (x 1/Y) = 1 := by
    apply β.one_of_mem_closedBall
    rw [hx1,div_self hY.ne',hIn]
    norm_num [Metric.mem_closedBall]
  let δ : Plane → ℝ := fun y => supportedCancellationScalarWithQuadratic η R Y 1 β y-
    cancellationScalarWithQuadratic η 1 y
  have hValue : δ x = -(4*η*R) := by
    dsimp only [δ,supportedCancellationScalarWithQuadratic,cancellationScalarWithQuadratic,
      supportedCancellationScalar]
    rw [hBU,hBV,hx0]
    ring
  have hxSupport : x ∈ Function.support δ := by
    change δ x ≠ 0
    rw [hValue]
    exact neg_ne_zero.mpr (by positivity)
  have hxTarget : x ∈ e.target := hTarget (subset_tsupport δ hxSupport)
  let p : S.carrier := e.symm x
  have hpSource : p ∈ e.source := e.map_target hxTarget
  have hep : e p = x := e.right_inv hxTarget
  have hpValue : f p = a+scale*Y^2 := by
    rw [hModel p hpSource,hep]
    dsimp only [cancellationScalarWithQuadratic,cancellationScalar]
    rw [hx0,hx1]
    ring
  have hpLess := bc.2.1 ⟨p,hInterior p hpSource⟩
  rwa [hpValue] at hpLess


/-- An explicit smooth boundary-preserving lowering clock. Below the genuine
cutoff it is literal translation; the original native atlas is unchanged. -/
def loweringBoundaryClock (cut shift : ℝ) (t : ℝ) : ℝ :=
  t-shift*(1-Real.smoothTransition ((t-cut)/(1-cut)))

theorem loweringBoundaryClock_contDiff (cut shift : ℝ) :
    ContDiff ℝ ∞ (loweringBoundaryClock cut shift) := by
  exact contDiff_id.sub (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (1-cut)))))

theorem loweringBoundaryClock_hasDerivAt (cut shift t : ℝ) :
    HasDerivAt (loweringBoundaryClock cut shift)
      (1+shift/(1-cut)*deriv Real.smoothTransition ((t-cut)/(1-cut))) t := by
  have hAff : HasDerivAt (fun y : ℝ => (y-cut)/(1-cut)) (1/(1-cut)) t :=
    ((hasDerivAt_id t).sub_const cut).div_const (1-cut)
  have hOnce : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hSmooth : Differentiable ℝ Real.smoothTransition := hOnce.differentiable (by norm_num)
  have hTransition := (hSmooth ((t-cut)/(1-cut))).hasDerivAt.comp t hAff
  convert! (hasDerivAt_id t).sub (((hasDerivAt_const t 1).sub hTransition).const_mul shift) using 1
  ring

theorem loweringBoundaryClock_deriv_ge_one (cut shift : ℝ)
    (hCut : cut < 1) (hShift : 0 ≤ shift) (t : ℝ) :
    1 ≤ deriv (loweringBoundaryClock cut shift) t := by
  rw [(loweringBoundaryClock_hasDerivAt cut shift t).deriv]
  have hDerivative : 0 ≤ deriv Real.smoothTransition ((t-cut)/(1-cut)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hRatio : 0 ≤ shift/(1-cut) := div_nonneg hShift (by linarith)
  have hProduct := mul_nonneg hRatio hDerivative
  linarith

theorem loweringBoundaryClock_strictMono (cut shift : ℝ)
    (hCut : cut < 1) (hShift : 0 ≤ shift) :
    StrictMono (loweringBoundaryClock cut shift) := by
  apply strictMono_of_deriv_pos
  intro t
  have h := loweringBoundaryClock_deriv_ge_one cut shift hCut hShift t
  linarith

theorem loweringBoundaryClock_at_boundary (cut shift : ℝ) (hCut : cut < 1) :
    loweringBoundaryClock cut shift 1 = 1 := by
  have hDenom : 1-cut ≠ 0 := ne_of_gt (by linarith)
  dsimp only [loweringBoundaryClock]
  rw [div_self hDenom,Real.smoothTransition.one_of_one_le (le_refl 1)]
  ring

theorem loweringBoundaryClock_le (cut shift t : ℝ) (hShift : 0 ≤ shift) :
    loweringBoundaryClock cut shift t ≤ t := by
  have hTransition := Real.smoothTransition.le_one ((t-cut)/(1-cut))
  have hProduct := mul_nonneg hShift (sub_nonneg.mpr hTransition)
  dsimp only [loweringBoundaryClock]
  linarith

theorem loweringBoundaryClock_eq_translation_below (cut shift t : ℝ)
    (hCut : cut < 1) (ht : t ≤ cut) :
    loweringBoundaryClock cut shift t = t-shift := by
  have hRatio : (t-cut)/(1-cut) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (by linarith)
  dsimp only [loweringBoundaryClock]
  rw [Real.smoothTransition.zero_of_nonpos hRatio]
  ring

/-- A finite actual critical set admits a genuine value cutoff below the
literal boundary value one. No cutoff or margin certificate is an input. -/
theorem exists_critical_value_cutoff_below_boundary (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hFinite : (criticalLocus f).Finite) :
    ∃ cut : ℝ, cut < 1 ∧ ∀ q ∈ criticalLocus f, f q < cut := by
  obtain ⟨p,hp,hMax⟩ := hFinite.isCompact.exists_isMaxOn (criticalLocus_nonempty S f bc)
    f.contMDiff.continuous.continuousOn
  have hpInterior : boundaryModel.IsInteriorPoint p := by
    by_contra hNotInterior
    exact bc.noncritical ((boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hNotInterior) hp
  have hpLess := bc.2.1 ⟨p,hpInterior⟩
  refine ⟨(f p+1)/2,by linarith,?_⟩
  intro q hq
  have hCompare : f q ≤ f p := hMax hq
  linarith


/-- The actual scalar derivative is transferred through the original native
manifold derivative, without replacing the source atlas. -/
theorem native_scalar_postcomposition_mvfderiv (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (p : S.carrier) :
    mvfderiv boundaryModel (fun q => φ (f q)) p =
      deriv φ (f p) • mvfderiv boundaryModel f p := by
  have hF : MDifferentiableAt boundaryModel 𝓘(ℝ) f p :=
    f.contMDiff.mdifferentiableAt (by norm_num)
  have hΦ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) φ (f p) :=
    hφ.contMDiff.mdifferentiableAt (by norm_num)
  have hChain : mvfderiv boundaryModel (fun q => φ (f q)) p =
      (mvfderiv 𝓘(ℝ) φ (f p)).comp (mfderiv boundaryModel 𝓘(ℝ) f p) := by
    convert! mvfderiv_comp p hΦ hF using 1
  rw [hChain,mvfderiv_eq_fderiv,
    ((hφ.differentiable (by norm_num) (f p)).hasDerivAt.hasFDerivAt).fderiv]
  ext v
  simp only [mvfderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply,smul_eq_mul,mul_comm]

theorem native_scalar_postcomposition_critical_iff (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (p : S.carrier)
    (hDerivative : deriv φ (f p) ≠ 0) :
    IsCritical (fun q => φ (f q)) p ↔ IsCritical f p := by
  constructor
  · intro hCritical
    apply (mvfderiv_eq_zero_iff _ p).mp
    have hZero := (mvfderiv_eq_zero_iff _ p).mpr hCritical
    rw [native_scalar_postcomposition_mvfderiv S f φ hφ p] at hZero
    exact (smul_eq_zero.mp hZero).resolve_left hDerivative
  · intro hCritical
    apply (mvfderiv_eq_zero_iff _ p).mp
    rw [native_scalar_postcomposition_mvfderiv S f φ hφ p,
      (mvfderiv_eq_zero_iff _ p).mpr hCritical,smul_zero]

/-- The explicitly constructed scalar clock is genuinely global native∞,
keeps the literal boundary value and inward derivative sign, preserves the
entire actual critical locus, and lowers the actual function pointwise. -/
theorem loweringBoundaryClock_native_relative (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (cut shift : ℝ)
    (hCut : cut < 1) (hShift : 0 ≤ shift) :
    let F : S.carrier → ℝ := fun q => loweringBoundaryClock cut shift (f q)
    ContMDiff boundaryModel 𝓘(ℝ) ∞ F ∧ RelativeBoundaryConditions F ∧
      criticalLocus F = criticalLocus f ∧ (∀ q:S.carrier,F q≤f q) := by
  let φ : ℝ → ℝ := loweringBoundaryClock cut shift
  have hφ : ContDiff ℝ ∞ φ := loweringBoundaryClock_contDiff cut shift
  have hPositive : ∀ t : ℝ, 0 < deriv φ t := by
    intro t
    have h := loweringBoundaryClock_deriv_ge_one cut shift hCut hShift t
    linarith
  have hMono : StrictMono φ := loweringBoundaryClock_strictMono cut shift hCut hShift
  have hBoundary : φ 1 = 1 := loweringBoundaryClock_at_boundary cut shift hCut
  refine ⟨hφ.contMDiff.comp f.contMDiff,⟨?_,?_,?_⟩,?_,?_⟩
  · intro p hp
    change φ (f p) = 1
    rw [bc.1 p hp]
    exact hBoundary
  · intro p
    have h := hMono (bc.2.1 p)
    rwa [hBoundary] at h
  · intro p hp
    rw [native_scalar_postcomposition_mvfderiv S f φ hφ p]
    change deriv φ (f p)*mvfderiv boundaryModel f p (SurfaceBoundaryDefiningFunction.chartTangent p normalVector) < 0
    exact mul_neg_of_pos_of_neg (hPositive (f p)) (bc.2.2 p hp)
  · ext p
    exact native_scalar_postcomposition_critical_iff S f φ hφ p (hPositive (f p)).ne'
  · intro q
    exact loweringBoundaryClock_le cut shift (f q) hShift


theorem loweringBoundaryClock_eq_identity_above (cut shift t : ℝ)
    (hCut : cut < 1) (ht : 1 ≤ t) : loweringBoundaryClock cut shift t = t := by
  have hRatio : 1 ≤ (t-cut)/(1-cut) := (le_div_iff₀ (by linarith : 0 < 1-cut)).mpr (by linarith)
  dsimp only [loweringBoundaryClock]
  rw [Real.smoothTransition.one_of_one_le hRatio]
  ring

/-- The upper transition endpoint is strictly below boundary value one, so
this actual clock is literal identity in a whole boundary neighborhood. -/
def loweringInteriorClock (cut last shift : ℝ) (t : ℝ) : ℝ :=
  loweringBoundaryClock (cut-last+1) shift (t-last+1)+last-1

theorem loweringInteriorClock_contDiff (cut last shift : ℝ) :
    ContDiff ℝ ∞ (loweringInteriorClock cut last shift) := by
  exact (((loweringBoundaryClock_contDiff (cut-last+1) shift).comp
    ((contDiff_id.sub contDiff_const).add contDiff_const)).add contDiff_const).sub contDiff_const

theorem loweringInteriorClock_hasDerivAt (cut last shift t : ℝ) :
    HasDerivAt (loweringInteriorClock cut last shift)
      (deriv (loweringBoundaryClock (cut-last+1) shift) (t-last+1)) t := by
  have hAff : HasDerivAt (fun y : ℝ => y-last+1) 1 t :=
    ((hasDerivAt_id t).sub_const last).add_const 1
  have hBase := ((loweringBoundaryClock_contDiff (cut-last+1) shift).differentiable (by norm_num)
    (t-last+1)).hasDerivAt
  convert! ((hBase.comp t hAff).add_const last).sub_const 1 using 1
  ring

theorem loweringInteriorClock_deriv_ge_one (cut last shift : ℝ)
    (hCut : cut < last) (hShift : 0 ≤ shift) (t : ℝ) :
    1 ≤ deriv (loweringInteriorClock cut last shift) t := by
  rw [(loweringInteriorClock_hasDerivAt cut last shift t).deriv]
  exact loweringBoundaryClock_deriv_ge_one (cut-last+1) shift (by linarith) hShift (t-last+1)

theorem loweringInteriorClock_strictMono (cut last shift : ℝ)
    (hCut : cut < last) (hShift : 0 ≤ shift) : StrictMono (loweringInteriorClock cut last shift) := by
  apply strictMono_of_deriv_pos
  intro t
  have h := loweringInteriorClock_deriv_ge_one cut last shift hCut hShift t
  linarith

theorem loweringInteriorClock_le (cut last shift t : ℝ) (hShift : 0 ≤ shift) :
    loweringInteriorClock cut last shift t ≤ t := by
  have h := loweringBoundaryClock_le (cut-last+1) shift (t-last+1) hShift
  dsimp only [loweringInteriorClock]
  linarith

theorem loweringInteriorClock_eq_translation_below (cut last shift t : ℝ)
    (hCut : cut < last) (ht : t ≤ cut) : loweringInteriorClock cut last shift t = t-shift := by
  dsimp only [loweringInteriorClock]
  rw [loweringBoundaryClock_eq_translation_below (cut-last+1) shift (t-last+1)
    (by linarith) (by linarith)]
  ring

theorem loweringInteriorClock_eq_identity_above (cut last shift t : ℝ)
    (hCut : cut < last) (ht : last ≤ t) : loweringInteriorClock cut last shift t = t := by
  dsimp only [loweringInteriorClock]
  rw [loweringBoundaryClock_eq_identity_above (cut-last+1) shift (t-last+1)
    (by linarith) (by linarith)]
  ring

/-- Genuine global native smoothness, literal relative-boundary values and
inward signs, exact critical locus and pointwise lowering all come from the
explicit scalar construction. The two scalar endpoints are actual numbers. -/
theorem loweringInteriorClock_native_relative (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (cut last shift : ℝ)
    (hCut : cut < last) (hLast : last < 1) (hShift : 0 ≤ shift) :
    let F : S.carrier → ℝ := fun q => loweringInteriorClock cut last shift (f q)
    ContMDiff boundaryModel 𝓘(ℝ) ∞ F ∧ RelativeBoundaryConditions F ∧
      criticalLocus F = criticalLocus f ∧ (∀ q:S.carrier,F q≤f q) ∧
      (∀ p:S.carrier,boundaryModel.IsBoundaryPoint p → F =ᶠ[𝓝 p] f) := by
  let φ : ℝ → ℝ := loweringInteriorClock cut last shift
  have hφ : ContDiff ℝ ∞ φ := loweringInteriorClock_contDiff cut last shift
  have hPositive : ∀ t : ℝ, 0 < deriv φ t := by
    intro t
    have h := loweringInteriorClock_deriv_ge_one cut last shift hCut hShift t
    linarith
  have hMono : StrictMono φ := loweringInteriorClock_strictMono cut last shift hCut hShift
  have hBoundary : φ 1 = 1 := loweringInteriorClock_eq_identity_above cut last shift 1 hCut hLast.le
  refine ⟨hφ.contMDiff.comp f.contMDiff,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro p hp
    change φ (f p) = 1
    rw [bc.1 p hp]
    exact hBoundary
  · intro p
    have h := hMono (bc.2.1 p)
    rwa [hBoundary] at h
  · intro p hp
    rw [native_scalar_postcomposition_mvfderiv S f φ hφ p]
    change deriv φ (f p)*mvfderiv boundaryModel f p
      (SurfaceBoundaryDefiningFunction.chartTangent p normalVector) < 0
    exact mul_neg_of_pos_of_neg (hPositive (f p)) (bc.2.2 p hp)
  · ext p
    exact native_scalar_postcomposition_critical_iff S f φ hφ p (hPositive (f p)).ne'
  · intro q
    exact loweringInteriorClock_le cut last shift (f q) hShift
  · intro p hp
    have hValue : last < f p := by rw [bc.1 p hp];exact hLast
    have hOpen : IsOpen {q : S.carrier | last < f q} := isOpen_lt continuous_const f.contMDiff.continuous
    filter_upwards [hOpen.mem_nhds hValue] with q hq
    exact loweringInteriorClock_eq_identity_above cut last shift (f q) hCut hq.le

/-- The clock is literal translation near every old critical point, so the
actual Morse Hessian is unchanged there. Positive derivative also rules out
new critical points. -/
theorem loweringInteriorClock_isInteriorMorse (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (hM : IsInteriorMorse f) (cut last shift : ℝ)
    (hCut : cut < last) (hShift : 0 ≤ shift)
    (hCutoff : ∀ q ∈ criticalLocus f, f q < cut) :
    IsInteriorMorse (fun q => loweringInteriorClock cut last shift (f q)) := by
  intro p hp
  let φ : ℝ → ℝ := loweringInteriorClock cut last shift
  have hφ : ContDiff ℝ ∞ φ := loweringInteriorClock_contDiff cut last shift
  have hPositive : 0 < deriv φ (f p) := by
    have h := loweringInteriorClock_deriv_ge_one cut last shift hCut hShift (f p)
    linarith
  have hpOld : IsCritical f p :=
    (native_scalar_postcomposition_critical_iff S f φ hφ p hPositive.ne').mp hp
  have hpValue : f p < cut := hCutoff p hpOld
  have hOpen : IsOpen {q : S.carrier | f q < cut} := isOpen_lt f.contMDiff.continuous continuous_const
  have hGerm : (fun q => φ (f q)) =ᶠ[𝓝 (p : S.carrier)] (fun q => f q+(-shift)) := by
    filter_upwards [hOpen.mem_nhds hpValue] with q hq
    simpa only [sub_eq_add_neg] using
      loweringInteriorClock_eq_translation_below cut last shift (f q) hCut hq.le
  have hTranslated : IsNondegenerateInteriorCriticalPoint (fun q => f q+(-shift)) p := by
    exact nondegenerate_add_const (hM p hpOld) (-shift)
  have hCoordinateGerm := coordinateFunction_congr_germ p hGerm
  exact hTranslated.congr_of_eventuallyEq hCoordinateGerm.symm

/-- Finite actual critical values generate both cutoffs. The constructed map
lowers every old critical value by the prescribed nonnegative shift while
preserving the original atlas, Morse Hessians, literal boundary germ and
entire critical set. It does not generate a cancellable pair chart. -/
theorem exists_native_lowering_clock_normalization (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f))
    (shift : ℝ) (hShift : 0 ≤ shift) :
    ∃ (cut last : ℝ) (F : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯),
      cut < last ∧ last < 1 ∧ (∀ q ∈ criticalLocus f,f q < cut) ∧
      (∀ q:S.carrier,F q=loweringInteriorClock cut last shift (f q)) ∧
      RelativeBoundaryConditions F ∧ IsInteriorMorse F ∧ (criticalLocus F).Finite ∧
      Set.InjOn F (criticalLocus F) ∧ criticalLocus F=criticalLocus f ∧
      (∀ q:S.carrier,F q≤f q) ∧
      (∀ q ∈ criticalLocus f,F q=f q-shift) ∧
      (∀ p:S.carrier,boundaryModel.IsBoundaryPoint p → F =ᶠ[𝓝 p] f) := by
  obtain ⟨cut,hCut,hCutoff⟩ := exists_critical_value_cutoff_below_boundary S f bc hFinite
  let last : ℝ := (cut+1)/2
  have hCutLast : cut < last := by dsimp only [last];linarith
  have hLast : last < 1 := by dsimp only [last];linarith
  have hRelative := loweringInteriorClock_native_relative S f bc cut last shift hCutLast hLast hShift
  let G : S.carrier → ℝ := fun q => loweringInteriorClock cut last shift (f q)
  let F : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯ := ⟨G,hRelative.1⟩
  have hCrit : criticalLocus F=criticalLocus f := by
    simpa only [F,G,ContMDiffMap.coeFn_mk] using hRelative.2.2.1
  have hNewFinite : (criticalLocus F).Finite := hCrit ▸ hFinite
  have hNewDistinct : Set.InjOn F (criticalLocus F) := by
    intro p hp q hq hEq
    have hpOld : p ∈ criticalLocus f := hCrit ▸ hp
    have hqOld : q ∈ criticalLocus f := hCrit ▸ hq
    apply hDistinct hpOld hqOld
    exact (loweringInteriorClock_strictMono cut last shift hCutLast hShift).injective hEq
  refine ⟨cut,last,F,hCutLast,hLast,hCutoff,fun _ => rfl,hRelative.2.1,
    loweringInteriorClock_isInteriorMorse S f hM cut last shift hCutLast hShift hCutoff,
    hNewFinite,hNewDistinct,hCrit,hRelative.2.2.2.1,?_,hRelative.2.2.2.2⟩
  intro q hq
  exact loweringInteriorClock_eq_translation_below cut last shift (f q) hCutLast (hCutoff q hq).le


/-- The actual boundary-preserving clock supplies arbitrary real room above
all actual critical values. This proves value normalization, not the existence
of a raw cancellable-pair coordinate chart or its full support rectangle. -/
theorem exists_native_critical_value_headroom (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f))
    (level : ℝ) :
    ∃ F : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯,
      RelativeBoundaryConditions F ∧ IsInteriorMorse F ∧ (criticalLocus F).Finite ∧
      Set.InjOn F (criticalLocus F) ∧ criticalLocus F=criticalLocus f ∧
      (∀ q ∈ criticalLocus f,F q<level) ∧ (∀ q:S.carrier,F q≤f q) ∧
      (∀ p:S.carrier,boundaryModel.IsBoundaryPoint p → F =ᶠ[𝓝 p] f) := by
  obtain ⟨cut,hCut,hCutoff⟩ := exists_critical_value_cutoff_below_boundary S f bc hFinite
  let shift : ℝ := max 0 (cut-level+1)
  have hShift : 0 ≤ shift := le_max_left _ _
  have hShiftLarge : cut-level+1 ≤ shift := le_max_right _ _
  obtain ⟨_,_,F,_,_,_,_,hFBC,hFM,hFFinite,hFDistinct,hFCrit,hFLower,hFValues,hFGerm⟩ :=
    exists_native_lowering_clock_normalization S f bc hM hFinite hDistinct shift hShift
  refine ⟨F,hFBC,hFM,hFFinite,hFDistinct,hFCrit,?_,hFLower,hFGerm⟩
  intro q hq
  rw [hFValues q hq]
  have hLess := hCutoff q hq
  linarith


/-- A real normalized raw pair model feeds the actual supported cancellation.
The generated scalar clock is applied before the local surgery, so all final
properties are relative to the original native function. No normalized
function, new critical locus, count decrease or native Disk is an input field. -/
theorem native_normalized_supported_lowering_cancellation (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f))
    (cut last shift : ℝ) (hCut : cut < last) (hLast : last < 1) (hShift : 0 ≤ shift)
    (hCutoff : ∀ q ∈ criticalLocus f,f q < cut)
    (e : OpenPartialHomeomorph S.carrier Plane)
    (hSmooth : ContMDiffOn boundaryModel ordinaryModel ∞ e e.source)
    (hInvSmooth : ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target)
    (hInterior : ∀ q ∈ e.source,boundaryModel.IsInteriorPoint q)
    (a scale η R Y C quad : ℝ) (β : ContDiffBump (0 : ℝ))
    (hScale : 0 < scale) (hη : 0 < η) (hR : 0 < R) (hY : 0 < Y) (hC : 0 ≤ C)
    (hQuad : |quad| = 1) (hIn : β.rIn = 1) (hOut : β.rOut = 2)
    (hBound : ∀ t : ℝ, |deriv β t| ≤ C)
    (hWeighted : ∀ t : ℝ, |t*deriv β t| ≤ 2*C)
    (hRGap : η*(1+8*C) < R^2) (hYGap : 3*η*R*C < Y^2)
    (hTarget : tsupport (fun x : Plane =>
      supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x) ⊆ e.target)
    (hModel : ∀ q ∈ e.source,loweringInteriorClock cut last shift (f q) =
      a+scale*cancellationScalarWithQuadratic η quad (e q)) :
    let δ : Plane → ℝ := fun x =>
      scale*(supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x)
    let F : S.carrier → ℝ := fun q => loweringInteriorClock cut last shift (f q)+nativeChartCorrection S e δ q
    ContMDiff boundaryModel 𝓘(ℝ) ∞ F ∧ RelativeBoundaryConditions F ∧ IsInteriorMorse F ∧
      (criticalLocus F).Finite ∧ (criticalLocus F).ncard < (criticalLocus f).ncard ∧
      (∀ q:S.carrier,F q≤f q) ∧ criticalLocus F=criticalLocus f \ e.source ∧
      (∀ q:S.carrier,boundaryModel.IsBoundaryPoint q → F =ᶠ[𝓝 q] f) ∧
      Set.InjOn F (criticalLocus F) := by
  have hNormalization := loweringInteriorClock_native_relative S f bc cut last shift hCut hLast hShift
  let G : S.carrier → ℝ := fun q => loweringInteriorClock cut last shift (f q)
  let Gmap : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯ := ⟨G,hNormalization.1⟩
  have hCritRaw : criticalLocus (fun q => loweringInteriorClock cut last shift (f q))=criticalLocus f :=
    hNormalization.2.2.1
  have hCritG : criticalLocus Gmap=criticalLocus f := by
    simpa only [Gmap,G,ContMDiffMap.coeFn_mk] using hCritRaw
  have hGM : IsInteriorMorse Gmap := by
    simpa only [Gmap,G,ContMDiffMap.coeFn_mk] using
      loweringInteriorClock_isInteriorMorse S f hM cut last shift hCut hShift hCutoff
  have hGFinite : (criticalLocus Gmap).Finite := hCritG ▸ hFinite
  have hGDistinct : Set.InjOn Gmap (criticalLocus Gmap) := by
    intro p hp q hq hEq
    have hpOld : p ∈ criticalLocus f := hCritG ▸ hp
    have hqOld : q ∈ criticalLocus f := hCritG ▸ hq
    apply hDistinct hpOld hqOld
    exact (loweringInteriorClock_strictMono cut last shift hCut hShift).injective hEq
  have hGModel : ∀ q ∈ e.source,Gmap q=a+scale*cancellationScalarWithQuadratic η quad (e q) := by
    intro q hq
    simpa only [Gmap,G,ContMDiffMap.coeFn_mk] using hModel q hq
  have hSurgery := native_supported_lowering_cancellation_noCriticalCertificate S Gmap hNormalization.2.1
    hGM hGFinite hGDistinct e hSmooth hInvSmooth hInterior a scale η R Y C quad β hScale hη hR hY hC
    hQuad hIn hOut hBound hWeighted hRGap hYGap hTarget hGModel
  let δ : Plane → ℝ := fun x =>
    scale*(supportedCancellationScalarWithQuadratic η R Y quad β x-cancellationScalarWithQuadratic η quad x)
  let F : S.carrier → ℝ := fun q => loweringInteriorClock cut last shift (f q)+nativeChartCorrection S e δ q
  have hResult : ContMDiff boundaryModel 𝓘(ℝ) ∞ F ∧ RelativeBoundaryConditions F ∧ IsInteriorMorse F ∧
      (criticalLocus F).Finite ∧ (criticalLocus F).ncard < (criticalLocus f).ncard ∧
      (∀ q:S.carrier,F q≤G q) ∧ criticalLocus F=criticalLocus f \ e.source ∧
      (∀ q:S.carrier,boundaryModel.IsBoundaryPoint q → F =ᶠ[𝓝 q] G) ∧
      Set.InjOn F (criticalLocus F) := by
    simpa only [Gmap,G,ContMDiffMap.coeFn_mk,hCritRaw] using hSurgery
  refine ⟨hResult.1,hResult.2.1,hResult.2.2.1,hResult.2.2.2.1,hResult.2.2.2.2.1,
    ?_,hResult.2.2.2.2.2.2.1,?_,hResult.2.2.2.2.2.2.2.2⟩
  · intro q
    exact (hResult.2.2.2.2.2.1 q).trans (hNormalization.2.2.2.1 q)
  · intro q hq
    exact (hResult.2.2.2.2.2.2.2.1 q hq).trans (hNormalization.2.2.2.2 q hq)


/-- Primitive scalar normalization data and genuine raw normalized charts,
rather than desired new-function results, feed the actual finite iteration.
The underlying-topological-Disk producer for these raw charts remains OPEN. -/
theorem exists_one_critical_relative_function_of_normalized_raw_pair_charts (S : CompactSurfaceCore.{u})
    (hCharts : ∀ (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯),
      RelativeBoundaryConditions f → IsInteriorMorse f → (criticalLocus f).Finite →
      Set.InjOn f (criticalLocus f) → 1 < (criticalLocus f).ncard →
      ∃ (cut last shift : ℝ) (e : OpenPartialHomeomorph S.carrier Plane)
        (a scale η R Y C quad : ℝ) (β : ContDiffBump (0 : ℝ)),
        cut < last ∧ last < 1 ∧ 0 ≤ shift ∧ (∀ q ∈ criticalLocus f, f q < cut) ∧
        ContMDiffOn boundaryModel ordinaryModel ∞ e e.source ∧
        ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target ∧
        (∀ q ∈ e.source, boundaryModel.IsInteriorPoint q) ∧
        0 < scale ∧ 0 < η ∧ 0 < R ∧ 0 < Y ∧ 0 ≤ C ∧ |quad| = 1 ∧ β.rIn = 1 ∧ β.rOut = 2 ∧
        (∀ t : ℝ, |deriv β t| ≤ C) ∧ (∀ t : ℝ, |t*deriv β t| ≤ 2*C) ∧
        η*(1+8*C) < R^2 ∧ 3*η*R*C < Y^2 ∧
        tsupport (fun x : Plane => supportedCancellationScalarWithQuadratic η R Y quad β x-
          cancellationScalarWithQuadratic η quad x) ⊆ e.target ∧
        (∀ q ∈ e.source, loweringInteriorClock cut last shift (f q) =
          a+scale*cancellationScalarWithQuadratic η quad (e q)))
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f)) :
    ∃ g : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯,
      RelativeBoundaryConditions g ∧ IsInteriorMorse g ∧ (criticalLocus g).Finite ∧
      Set.InjOn g (criticalLocus g) ∧ (criticalLocus g).ncard = 1 ∧
      (∀ q:S.carrier,g q≤f q) ∧
      (∀ q:S.carrier,boundaryModel.IsBoundaryPoint q → g =ᶠ[𝓝 q] f) := by
  have hReduce : ∀ n : ℕ, ∀ F : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯,
      RelativeBoundaryConditions F → IsInteriorMorse F → (criticalLocus F).Finite →
      Set.InjOn F (criticalLocus F) → (criticalLocus F).ncard = n →
      ∃ g : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯,
        RelativeBoundaryConditions g ∧ IsInteriorMorse g ∧ (criticalLocus g).Finite ∧
        Set.InjOn g (criticalLocus g) ∧ (criticalLocus g).ncard = 1 ∧
        (∀ q:S.carrier,g q≤F q) ∧
        (∀ q:S.carrier,boundaryModel.IsBoundaryPoint q → g =ᶠ[𝓝 q] F) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hBC hMorse hFin hInj hN
      by_cases hTerminal : n ≤ 1
      · have hPositive := (Set.ncard_pos hFin).mpr (criticalLocus_nonempty S F hBC)
        refine ⟨F,hBC,hMorse,hFin,hInj,?_,fun _ => le_rfl,fun _ _ => Filter.EventuallyEq.rfl⟩
        omega
      · have hBig : 1 < (criticalLocus F).ncard := by omega
        obtain ⟨cut,last,shift,e,a,scale,η,R,Y,C,quad,β,hCut,hLast,hShift,hCutoff,
          hSmooth,hInvSmooth,hInterior,hScale,hη,hR,hY,hC,hQuad,hIn,hOut,
          hBound,hWeighted,hRGap,hYGap,hTarget,hModel⟩ := hCharts F hBC hMorse hFin hInj hBig
        have hSurgery := native_normalized_supported_lowering_cancellation S F hBC hMorse hFin hInj
          cut last shift hCut hLast hShift hCutoff e hSmooth hInvSmooth hInterior
          a scale η R Y C quad β hScale hη hR hY hC hQuad hIn hOut
          hBound hWeighted hRGap hYGap hTarget hModel
        let δ : Plane → ℝ := fun x => scale*(supportedCancellationScalarWithQuadratic η R Y quad β x-
          cancellationScalarWithQuadratic η quad x)
        let H : S.carrier → ℝ := fun q => loweringInteriorClock cut last shift (F q)+nativeChartCorrection S e δ q
        let Hmap : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯ := ⟨H,hSurgery.1⟩
        have hSmaller : (criticalLocus Hmap).ncard < n := by
          simpa only [Hmap,H,δ,hN,ContMDiffMap.coeFn_mk] using hSurgery.2.2.2.2.1
        obtain ⟨g,hgBC,hgM,hgFin,hgInj,hgCount,hgLower,hgGerm⟩ :=
          ih (criticalLocus Hmap).ncard hSmaller Hmap hSurgery.2.1 hSurgery.2.2.1
            hSurgery.2.2.2.1 hSurgery.2.2.2.2.2.2.2.2 rfl
        refine ⟨g,hgBC,hgM,hgFin,hgInj,hgCount,?_,?_⟩
        · intro q
          exact (hgLower q).trans (hSurgery.2.2.2.2.2.1 q)
        · intro q hq
          exact (hgGerm q hq).trans (hSurgery.2.2.2.2.2.2.2.1 q hq)
  exact hReduce (criticalLocus f).ncard f bc hM hFinite hDistinct rfl

/-- Existing actual Morse existence, actual clocks and explicit supported
surgery produce a whole SAME native Disk once the normalized raw pair-chart
supplier has genuinely been proved. This theorem does not supply that
geometric producer or smooth an arbitrary underlying topological disk. -/
theorem exists_native_disk_of_normalized_raw_pair_chart_supplier (S : CompactSurfaceCore.{u})
    (hCharts : ∀ (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯),
      RelativeBoundaryConditions f → IsInteriorMorse f → (criticalLocus f).Finite →
      Set.InjOn f (criticalLocus f) → 1 < (criticalLocus f).ncard →
      ∃ (cut last shift : ℝ) (e : OpenPartialHomeomorph S.carrier Plane)
        (a scale η R Y C quad : ℝ) (β : ContDiffBump (0 : ℝ)),
        cut < last ∧ last < 1 ∧ 0 ≤ shift ∧ (∀ q ∈ criticalLocus f, f q < cut) ∧
        ContMDiffOn boundaryModel ordinaryModel ∞ e e.source ∧
        ContMDiffOn ordinaryModel boundaryModel ∞ e.symm e.target ∧
        (∀ q ∈ e.source, boundaryModel.IsInteriorPoint q) ∧
        0 < scale ∧ 0 < η ∧ 0 < R ∧ 0 < Y ∧ 0 ≤ C ∧ |quad| = 1 ∧ β.rIn = 1 ∧ β.rOut = 2 ∧
        (∀ t : ℝ, |deriv β t| ≤ C) ∧ (∀ t : ℝ, |t*deriv β t| ≤ 2*C) ∧
        η*(1+8*C) < R^2 ∧ 3*η*R*C < Y^2 ∧
        tsupport (fun x : Plane => supportedCancellationScalarWithQuadratic η R Y quad β x-
          cancellationScalarWithQuadratic η quad x) ⊆ e.target ∧
        (∀ q ∈ e.source, loweringInteriorClock cut last shift (f q) =
          a+scale*cancellationScalarWithQuadratic η quad (e q))) :
    Nonempty (S.carrier ≃ₘ⟮boundaryModel,boundaryModel⟯ StandardDiskManifold.Disk) := by
  obtain ⟨f,hBC,hM,hFinite,hDistinct⟩ := exists_relative_morse_distinct (S := S.carrier)
  obtain ⟨g,hgBC,hgM,hgFinite,_,hgCount,_,_⟩ :=
    exists_one_critical_relative_function_of_normalized_raw_pair_charts S hCharts f hBC hM hFinite hDistinct
  exact exists_native_disk_of_critical_ncard_le_one_without_interior_input S g hgBC hgM hgFinite
    (by omega)

/-- Distinct actual critical values force the compact global minimum to
be unique. The minimum is genuinely interior by the boundary conditions;
no chosen minimum, disk cap or all-critical uniqueness is an input. -/
theorem exists_unique_native_global_minimum
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f)
    (hDistinct : Set.InjOn f (criticalLocus f)) :
    ∃ c : SurfaceInterior S.carrier,
      IsCritical f (c : S.carrier) ∧
      (∀ q : S.carrier, f c ≤ f q) ∧
      (∀ q : S.carrier, f q = f c ↔ q = (c : S.carrier)) := by
  obtain ⟨i⟩ := exists_native_interior_point S
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set S.carrier).Nonempty)
    f.contMDiff.continuous.continuousOn
  have hMin : ∀ q : S.carrier, f p ≤ f q := fun q => hp (Set.mem_univ q)
  have hInterior : boundaryModel.IsInteriorPoint p := by
    by_contra hNot
    have hBoundary := (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hNot
    have hValue := bc.1 p hBoundary
    have hLess := bc.2.1 i
    have hCompare := hMin i
    linarith
  let c : SurfaceInterior S.carrier := ⟨p, hInterior⟩
  have hc : IsCritical f (c : S.carrier) := isCritical_of_global_min_interior S f c hMin
  refine ⟨c, hc, hMin, ?_⟩
  intro q
  constructor
  · intro hEq
    have hqInterior : boundaryModel.IsInteriorPoint q := by
      by_contra hNot
      have hBoundary := (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint q).mpr hNot
      have hValue := bc.1 q hBoundary
      have hLess := bc.2.1 c
      linarith
    have hqMin : ∀ z : S.carrier, f q ≤ f z := by
      intro z
      rw [hEq]
      exact hMin z
    have hq : IsCritical f q := isCritical_of_global_min_interior S f ⟨q,hqInterior⟩ hqMin
    exact hDistinct hq hc hEq
  · intro hEq
    rw [hEq]

/-- Compactness confines all sufficiently low values to every genuine
neighbourhood of the unique global minimum. This does not require the
absence of other critical points. -/
theorem exists_low_sublevel_inside_unique_minimum_neighbourhood
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (c : S.carrier) (hMin : ∀ q : S.carrier, f c ≤ f q)
    (hUnique : ∀ q : S.carrier, f q = f c → q = c)
    (W : Set S.carrier) (hW : IsOpen W) (hcW : c ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : S.carrier, f q ≤ f c + δ → q ∈ W := by
  classical
  by_cases hComplement : (Wᶜ).Nonempty
  · obtain ⟨p, hp, hMinComplement⟩ := hW.isClosed_compl.isCompact.exists_isMinOn
      hComplement f.contMDiff.continuous.continuousOn
    have hGap : f c < f p := by
      by_contra hNot
      have hEq : f p = f c := le_antisymm (le_of_not_gt hNot) (hMin p)
      have hpEq := hUnique p hEq
      exact hp (hpEq ▸ hcW)
    refine ⟨(f p - f c) / 2, by linarith, ?_⟩
    intro q hq
    by_contra hqNot
    have hCompare : f p ≤ f q := hMinComplement hqNot
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro q _
    by_contra hqNot
    exact hComplement ⟨q, hqNot⟩

/-- Actual Morse finiteness and distinct critical values leave a genuine
first critical-value gap. This is derived from the original function and
boundary conditions, not supplied as a regular-level certificate. -/
theorem exists_first_native_critical_value_gap
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hm : IsInteriorMorse f)
    (c : S.carrier) (hMin : ∀ q : S.carrier, f c ≤ f q)
    (hUnique : ∀ q : S.carrier, f q = f c → q = c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : S.carrier,
      f q ≤ f c + δ → IsCritical f q → q = c := by
  classical
  have hFinite := finite_criticalLocus_of_morse f.contMDiff hm
    (fun p hp => bc.noncritical hp)
  let K : Set S.carrier := criticalLocus f \ {c}
  have hKFinite : K.Finite := hFinite.subset (fun _ hq => hq.1)
  have hOpen : IsOpen Kᶜ := hKFinite.isClosed.isOpen_compl
  have hcOutside : c ∈ Kᶜ := by simp [K]
  obtain ⟨δ, hδ, hConfined⟩ := exists_low_sublevel_inside_unique_minimum_neighbourhood
    S f c hMin hUnique Kᶜ hOpen hcOutside
  refine ⟨δ, hδ, ?_⟩
  intro q hq hcq
  by_contra hNot
  exact hConfined q hq ⟨hcq, by simpa using hNot⟩

/-- Every actual distinct-value relative Morse function has a first whole
low disk cap in its unchanged original native atlas. Other critical points
are allowed. The actual positive Morse chart and confinement radius are
constructed, rather than supplied as desired cap data. -/
theorem exists_first_native_regular_low_sublevel_chart
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hm : IsInteriorMorse f)
    (hDistinct : Set.InjOn f (criticalLocus f)) :
    ∃ (c : SurfaceInterior S.carrier)
      (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane) (r : ℝ),
      IsCritical f (c : S.carrier) ∧ (∀ q : S.carrier, f c ≤ f q) ∧
      0 < r ∧ f c + r^2 < 1 ∧ Metric.closedBall 0 r ⊆ ψ.target ∧
      c ∈ ψ.source ∧ ψ c = 0 ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
      ContMDiffOn ordinaryModel boundaryModel ∞
        (fun y : Plane => (ψ.symm y : S.carrier)) ψ.target ∧
      (∀ q ∈ ψ.source, f (q : S.carrier) = f c + ∑ i : Fin 2, (ψ q i)^2) ∧
      (∀ q : S.carrier, f q ≤ f c+r^2 →
        q ∈ (Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source) ∧
      (∀ q : S.carrier, f q = f c+r^2 → ¬IsCritical f q) ∧
      range (chartDiskMap S ψ r) = {q : S.carrier | f q ≤ f c + r^2} ∧
      ContMDiff boundaryModel boundaryModel ∞ (chartDiskMap S ψ r) ∧
      IsClosedEmbedding (chartDiskMap S ψ r) ∧
      (∀ p : StandardDiskManifold.Disk,
        f (chartDiskMap S ψ r p) = f c + r^2 * ‖(p : Plane)‖^2) := by
  obtain ⟨c, hc, hMin, hUnique⟩ := exists_unique_native_global_minimum S f bc hDistinct
  obtain ⟨ψ, hcSource, hZero, hOpen, _, hSmooth, hSmoothInverse, hInverse, hValue⟩ :=
    exists_positive_morse_chart_at_minimum S f c (hm c hc) hMin Set.univ (by simp)
  obtain ⟨δSpace, hδSpace, hConfined⟩ := exists_low_sublevel_inside_unique_minimum_neighbourhood S f
    c hMin (fun q hq => (hUnique q).mp hq)
    ((Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source) hOpen
    ⟨c, hcSource, rfl⟩
  obtain ⟨δCrit, hδCrit, hNearCritical⟩ := exists_first_native_critical_value_gap S f bc hm
    c hMin (fun q hq => (hUnique q).mp hq)
  let δ : ℝ := min δSpace δCrit
  have hδ : 0 < δ := lt_min hδSpace hδCrit
  have hδSpaceBound : δ ≤ δSpace := min_le_left _ _
  have hδCriticalBound : δ ≤ δCrit := min_le_right _ _
  have hZeroTarget : (0 : Plane) ∈ ψ.target := hZero ▸ ψ.map_source hcSource
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp ψ.open_target 0 hZeroTarget
  have hBoundaryGap : 0 < 1 - f c := by have hLess := bc.2.1 c; linarith
  have hδRoot : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hGapRoot : 0 < Real.sqrt (1 - f c) := Real.sqrt_pos.2 hBoundaryGap
  have hRadiusRoom : 0 < min ε (min (Real.sqrt δ) (Real.sqrt (1-f c))) :=
    lt_min hε (lt_min hδRoot hGapRoot)
  obtain ⟨r, hr, hrBound⟩ := exists_between hRadiusRoom
  have hrε : r < ε := lt_of_lt_of_le hrBound (min_le_left _ _)
  have hrδ : r < Real.sqrt δ := lt_of_lt_of_le hrBound
    ((min_le_right _ _).trans (min_le_left _ _))
  have hrGap : r < Real.sqrt (1-f c) := lt_of_lt_of_le hrBound
    ((min_le_right _ _).trans (min_le_right _ _))
  have hrSqδ : r^2 < δ := by
    have hSq := Real.sq_sqrt (le_of_lt hδ)
    nlinarith
  have hrSqGap : f c + r^2 < 1 := by
    have hSq := Real.sq_sqrt (le_of_lt hBoundaryGap)
    nlinarith
  have hClosedBall : Metric.closedBall (0 : Plane) r ⊆ ψ.target := by
    intro y hy
    apply hBall
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hrε)
  have hSmall : ∀ q : S.carrier, f q ≤ f c+r^2 →
      q ∈ (Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source := by
    intro q hq
    exact hConfined q (by linarith)
  have hRegular : ∀ q : S.carrier, f q = f c+r^2 → ¬IsCritical f q := by
    intro q hLevel hCritical
    have hEq : q = (c : S.carrier) := hNearCritical q (by linarith) hCritical
    rw [hEq] at hLevel
    nlinarith
  exact ⟨c, ψ, r, hc, hMin, hr, hrSqGap, hClosedBall, hcSource, hZero,
    hSmooth, hSmoothInverse, hInverse, hValue, hSmall, hRegular,
    range_chartDiskMap_eq_low_sublevel S f c ψ r hr hClosedBall hValue hSmall,
    chartDiskMap_contMDiff S ψ r hr.le hClosedBall hInverse,
    chartDiskMap_isClosedEmbedding S ψ r hr hClosedBall hInverse,
    chartDiskMap_value S f c ψ r hr.le hClosedBall hValue⟩
/-- Every actual distinct-value relative Morse function has a first whole
low disk cap in its unchanged original native atlas. Other critical points
are allowed. The actual positive Morse chart and confinement radius are
constructed, rather than supplied as desired cap data. -/
theorem exists_first_native_low_sublevel_disk_core
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hm : IsInteriorMorse f)
    (hDistinct : Set.InjOn f (criticalLocus f)) :
    ∃ (c : SurfaceInterior S.carrier)
      (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane) (r : ℝ),
      IsCritical f (c : S.carrier) ∧ (∀ q : S.carrier, f c ≤ f q) ∧
      0 < r ∧ f c + r^2 < 1 ∧ Metric.closedBall 0 r ⊆ ψ.target ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      range (chartDiskMap S ψ r) = {q : S.carrier | f q ≤ f c + r^2} ∧
      ContMDiff boundaryModel boundaryModel ∞ (chartDiskMap S ψ r) ∧
      IsClosedEmbedding (chartDiskMap S ψ r) ∧
      (∀ p : StandardDiskManifold.Disk,
        f (chartDiskMap S ψ r p) = f c + r^2 * ‖(p : Plane)‖^2) := by
  obtain ⟨c, ψ, r, hc, hMin, hr, hGap, hBall, _, _, hSmooth, _, _, _, _, _,
    hRange, hMap, hClosed, hValue⟩ := exists_first_native_regular_low_sublevel_chart S f bc hm hDistinct
  exact ⟨c, ψ, r, hc, hMin, hr, hGap, hBall, hSmooth, hRange, hMap, hClosed, hValue⟩


/-- The actual positive chart constructs BOTH smooth directions between
the literal native Disk and the genuine regular sublevel. The original
surface atlas is unchanged, and the sublevel has the existing native atlas
constructed from its actual immersion. -/
theorem native_low_sublevel_disk_diffeomorph_of_chart
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (c : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane) (r : ℝ)
    (hr : 0 < r) (hBelow : f c+r^2 < 1)
    (hBall : Metric.closedBall 0 r ⊆ ψ.target)
    (hForward : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (hInverse : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun y : Plane => (ψ.symm y : S.carrier)) ψ.target)
    (hModel : ∀ q ∈ ψ.source, f (q : S.carrier) = f c+∑ i : Fin 2, (ψ q i)^2)
    (hSmall : ∀ q : S.carrier, f q ≤ f c+r^2 →
      q ∈ (Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source)
    (hRegular : ∀ q : S.carrier, f q = f c+r^2 → ¬IsCritical f q) :
    let := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (f c+r^2) hBelow hRegular
    Nonempty (StandardDiskManifold.Disk ≃ₘ⟮boundaryModel,boundaryModel⟯
      SurfaceRegularSublevelAtlas.Sublevel f (f c+r^2)) := by
  let := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (f c+r^2) hBelow hRegular
  let := SurfaceRegularSublevelAtlas.native_sublevel_isManifold f bc.1 (f c+r^2) hBelow hRegular
  let I := SurfaceRegularSublevelAtlas.sublevelToInterior f bc.1 (f c+r^2) hBelow
  have hInSource (q : SurfaceRegularSublevelAtlas.Sublevel f (f c+r^2)) : I q ∈ ψ.source := by
    obtain ⟨x, hx, hxEq⟩ := hSmall q.val q.property
    have hEq : I q = x := Subtype.ext hxEq.symm
    rw [hEq]
    exact hx
  have hRange := range_chartDiskMap_eq_low_sublevel S f c ψ r hr hBall hModel hSmall
  let k : StandardDiskManifold.Disk → SurfaceRegularSublevelAtlas.Sublevel f (f c+r^2) :=
    fun p => ⟨chartDiskMap S ψ r p, by
      have hMem : chartDiskMap S ψ r p ∈ range (chartDiskMap S ψ r) := mem_range_self p
      rw [hRange] at hMem
      exact hMem⟩
  have hCoordinateBound (q : SurfaceRegularSublevelAtlas.Sublevel f (f c+r^2)) :
      ‖ψ (I q)‖ ≤ r := by
    have hEq := hModel (I q) (hInSource q)
    have hLe := q.property
    have hNormSq := EuclideanSpace.real_norm_sq_eq (ψ (I q))
    change f q.val = f c+∑ i : Fin 2, (ψ (I q) i)^2 at hEq
    nlinarith [norm_nonneg (ψ (I q))]
  let g : SurfaceRegularSublevelAtlas.Sublevel f (f c+r^2) → StandardDiskManifold.Disk :=
    fun q => ⟨r⁻¹ • ψ (I q), by
      have hScaled : ‖r⁻¹ • ψ (I q)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        calc
          r⁻¹ * ‖ψ (I q)‖ ≤ r⁻¹*r := mul_le_mul_of_nonneg_left (hCoordinateBound q) (by positivity)
          _ = 1 := inv_mul_cancel₀ hr.ne'
      simpa only [KnotHolonomy.Dots.SharedGeometry.closedD2, Metric.mem_closedBall,
        dist_zero_right] using hScaled⟩
  have hLeft : Function.LeftInverse g k := by
    intro p
    apply Subtype.ext
    change r⁻¹ • ψ (I (k p)) = (p : Plane)
    have hI : I (k p) = ψ.symm (r • (p : Plane)) := by apply Subtype.ext; rfl
    rw [hI, ψ.right_inv (scaled_disk_mem_chart_target S ψ r hr.le hBall p)]
    simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hRight : Function.RightInverse g k := by
    intro q
    apply Subtype.ext
    change (ψ.symm (r • (r⁻¹ • ψ (I q))) : S.carrier) = q.val
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ψ.left_inv (hInSource q)]
    rfl
  have hk : ContMDiff boundaryModel boundaryModel ∞ k := by
    apply (SurfaceRegularSublevelAtlas.native_sublevel_lift_contMDiff_iff_original
      f bc.1 (f c+r^2) hBelow hRegular boundaryModel k).mpr
    exact chartDiskMap_contMDiff S ψ r hr.le hBall hInverse
  have hI : ContMDiff boundaryModel ordinaryModel ∞ I :=
    SurfaceRegularSublevelAtlas.native_sublevel_inclusion_contMDiff f bc.1 (f c+r^2) hBelow hRegular
  have hCoordinates : ContMDiff boundaryModel ordinaryModel ∞ (fun q => ψ (I q)) :=
    hForward.comp_contMDiff hI hInSource
  have hg : ContMDiff boundaryModel boundaryModel ∞ g := by
    apply (contMDiff_disk_target_iff_ambient boundaryModel g).mpr
    have hScale : ContDiff ℝ ∞ (fun y : Plane => r⁻¹ • y) := by
      convert! (((r⁻¹) • (ContinuousLinearMap.id ℝ Plane)).contDiff :
        ContDiff ℝ ∞ ((r⁻¹) • (ContinuousLinearMap.id ℝ Plane))) using 1
    convert! hScale.contMDiff.comp hCoordinates using 1
  exact ⟨{
    toEquiv := {toFun := k, invFun := g, left_inv := hLeft, right_inv := hRight}
    contMDiff_toFun := hk
    contMDiff_invFun := hg }⟩

/-- From the actual relative Morse function alone, produce an actual first
regular sublevel with its unchanged subtype topology and existing native
atlas, genuinely diffeomorphic in BOTH directions to the literal Disk.
No topological disk, desired inverse or pair chart is an input. -/
theorem exists_first_native_disk_sublevel
    (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel, S.carrier; 𝓘(ℝ), ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hm : IsInteriorMorse f)
    (hDistinct : Set.InjOn f (criticalLocus f)) :
    ∃ (c : SurfaceInterior S.carrier) (r : ℝ),
      IsCritical f (c : S.carrier) ∧ (∀ q : S.carrier, f c ≤ f q) ∧
      ∃ (_hr : 0 < r) (hBelow : f c+r^2 < 1)
        (hRegular : ∀ q : S.carrier, f q = f c+r^2 → ¬IsCritical f q),
        let := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (f c+r^2) hBelow hRegular
        Nonempty (SurfaceRegularSublevelAtlas.Sublevel f (f c+r^2)
          ≃ₘ⟮boundaryModel,boundaryModel⟯ StandardDiskManifold.Disk) := by
  obtain ⟨c, ψ, r, hc, hMin, hr, hBelow, hBall, _, _, hForward, _, hInverse,
    hModel, hSmall, hRegular, _, _, _, _⟩ :=
    exists_first_native_regular_low_sublevel_chart S f bc hm hDistinct
  refine ⟨c, r, hc, hMin, hr, hBelow, hRegular, ?_⟩
  let := SurfaceRegularSublevelAtlas.nativeSublevelChartedSpace f bc.1 (f c+r^2) hBelow hRegular
  obtain ⟨D⟩ := native_low_sublevel_disk_diffeomorph_of_chart S f bc c ψ r hr hBelow hBall
    hForward hInverse hModel hSmall hRegular
  exact ⟨D.symm⟩

/-- The actual supported cubic chart must have room above the genuine
global minimum. Translation of all critical values does not remove this
constraint. The point (-R,0) belongs to actual support because its literal
correction is -6ηR; no target point or room certificate is an input. -/
theorem signed_cubic_cancellation_chart_global_min_room_bound
    (S : CompactSurfaceCore.{u}) (f : S.carrier → ℝ) (c : S.carrier)
    (hMin : ∀ q : S.carrier, f c ≤ f q)
    (e : OpenPartialHomeomorph S.carrier Plane)
    (a scale η R Y quad : ℝ) (β : ContDiffBump (0 : ℝ))
    (hη : 0 < η) (hR : 0 < R) (hIn : β.rIn = 1)
    (hTarget : tsupport (fun x : Plane =>
      supportedCancellationScalarWithQuadratic η R Y quad β x-
        cancellationScalarWithQuadratic η quad x) ⊆ e.target)
    (hModel : ∀ q ∈ e.source, f q = a+scale*cancellationScalarWithQuadratic η quad (e q)) :
    f c ≤ a+scale*(-R^3/3+η*R) := by
  let x : Plane := EuclideanSpace.single (0 : Fin 2) (-R)
  have hx0 : x 0 = -R := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have hBU : β (x 0/R) = 1 := by
    apply β.one_of_mem_closedBall
    rw [hx0,neg_div,div_self hR.ne',hIn]
    norm_num [Metric.mem_closedBall]
  have hBV : β (x 1/Y) = 1 := by
    apply β.one_of_mem_closedBall
    rw [hx1,zero_div,hIn]
    norm_num [Metric.mem_closedBall]
  let δ : Plane → ℝ := fun y => supportedCancellationScalarWithQuadratic η R Y quad β y-
    cancellationScalarWithQuadratic η quad y
  have hValue : δ x = -(6*η*R) := by
    dsimp only [δ,supportedCancellationScalarWithQuadratic,cancellationScalarWithQuadratic,
      supportedCancellationScalar]
    rw [hBU,hBV,hx0]
    ring
  have hxSupport : x ∈ Function.support δ := by
    change δ x ≠ 0
    rw [hValue]
    exact neg_ne_zero.mpr (by positivity)
  have hxTarget : x ∈ e.target := hTarget (subset_tsupport δ hxSupport)
  have hpSource : e.symm x ∈ e.source := e.map_target hxTarget
  have hpValue : f (e.symm x) = a+scale*(-R^3/3+η*R) := by
    rw [hModel (e.symm x) hpSource,e.right_inv hxTarget]
    dsimp only [cancellationScalarWithQuadratic,cancellationScalar]
    rw [hx0,hx1]
    ring
  rw [←hpValue]
  exact hMin (e.symm x)

/-- An explicit non-affine lowering clock. Its nonincreasing cutoff gives
positive derivative terms, while preserving the literal boundary germ. -/
def exponentialLoweringClock (cut last amplitude rate t : ℝ) : ℝ :=
  t-amplitude*Real.exp (-rate*t)*(1-Real.smoothTransition ((t-cut)/(last-cut)))

theorem exponentialLoweringClock_contDiff (cut last amplitude rate : ℝ) :
    ContDiff ℝ ∞ (exponentialLoweringClock cut last amplitude rate) := by
  have hLinear : ContDiff ℝ ∞ (fun t : ℝ => -rate*t) := contDiff_const.mul contDiff_id
  have hTransition : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((t-cut)/(last-cut))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (last-cut))
  convert! contDiff_id.sub ((contDiff_const.mul hLinear.exp).mul
    (contDiff_const.sub hTransition)) using 1

theorem exponentialLoweringClock_hasDerivAt (cut last amplitude rate t : ℝ) :
    HasDerivAt (exponentialLoweringClock cut last amplitude rate)
      (1+amplitude*rate*Real.exp (-rate*t)*(1-Real.smoothTransition ((t-cut)/(last-cut)))+
        amplitude*Real.exp (-rate*t)/(last-cut)*deriv Real.smoothTransition ((t-cut)/(last-cut))) t := by
  have hOnce : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hDiff : Differentiable ℝ Real.smoothTransition := hOnce.differentiable (by norm_num)
  have hU := ((hasDerivAt_id t).sub_const cut).div_const (last-cut)
  have hTransition := (hDiff ((t-cut)/(last-cut))).hasDerivAt.comp t hU
  have hExp := ((hasDerivAt_id t).const_mul (-rate)).exp
  convert! (hasDerivAt_id t).sub ((hExp.const_mul amplitude).mul
    ((hasDerivAt_const t (1 : ℝ)).sub hTransition)) using 1;
    simp only [Function.comp_apply, Pi.sub_apply, id_eq]; ring

theorem exponentialLoweringClock_deriv_ge_one (cut last amplitude rate t : ℝ)
    (hCut : cut < last) (hAmplitude : 0 ≤ amplitude) (hRate : 0 ≤ rate) :
    1 ≤ deriv (exponentialLoweringClock cut last amplitude rate) t := by
  rw [(exponentialLoweringClock_hasDerivAt cut last amplitude rate t).deriv]
  have hCutoff : 0 ≤ 1-Real.smoothTransition ((t-cut)/(last-cut)) :=
    sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hTransition : 0 ≤ deriv Real.smoothTransition ((t-cut)/(last-cut)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hGap : 0 < last-cut := sub_pos.mpr hCut
  have hTerm1 : 0 ≤ amplitude*rate*Real.exp (-rate*t)*(1-Real.smoothTransition ((t-cut)/(last-cut))) :=
    by positivity
  have hTerm2 : 0 ≤ amplitude*Real.exp (-rate*t)/(last-cut)*deriv Real.smoothTransition ((t-cut)/(last-cut)) :=
    by positivity
  linarith

theorem exponentialLoweringClock_strictMono (cut last amplitude rate : ℝ)
    (hCut : cut < last) (hAmplitude : 0 ≤ amplitude) (hRate : 0 ≤ rate) :
    StrictMono (exponentialLoweringClock cut last amplitude rate) := by
  apply strictMono_of_deriv_pos
  intro t
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (exponentialLoweringClock_deriv_ge_one cut last amplitude rate t hCut hAmplitude hRate)

theorem exponentialLoweringClock_le (cut last amplitude rate t : ℝ)
    (hAmplitude : 0 ≤ amplitude) : exponentialLoweringClock cut last amplitude rate t ≤ t := by
  have hCutoff : 0 ≤ 1-Real.smoothTransition ((t-cut)/(last-cut)) :=
    sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hTerm : 0 ≤ amplitude*Real.exp (-rate*t)*(1-Real.smoothTransition ((t-cut)/(last-cut))) :=
    by positivity
  unfold exponentialLoweringClock
  linarith

theorem exponentialLoweringClock_eq_identity_above (cut last amplitude rate t : ℝ)
    (hCut : cut < last) (ht : last ≤ t) :
    exponentialLoweringClock cut last amplitude rate t = t := by
  have hU : 1 ≤ (t-cut)/(last-cut) := (le_div_iff₀ (sub_pos.mpr hCut)).mpr (by linarith)
  unfold exponentialLoweringClock
  rw [Real.smoothTransition.one_of_one_le hU]
  ring

theorem exponentialLoweringClock_eq_exponential_below (cut last amplitude rate t : ℝ)
    (hCut : cut < last) (ht : t ≤ cut) :
    exponentialLoweringClock cut last amplitude rate t = t-amplitude*Real.exp (-rate*t) := by
  have hU : (t-cut)/(last-cut) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold exponentialLoweringClock
  rw [Real.smoothTransition.zero_of_nonpos hU]
  ring


/-- The explicit non-affine clock is globally smooth in the original native
atlas. It preserves the literal relative boundary conditions and the entire
actual critical locus, lowers every point, and is literal identity on a whole
boundary neighborhood. No Morse Hessian or cancellation chart is an input. -/
theorem exponentialLoweringClock_native_relative (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (cut last amplitude rate : ℝ)
    (hCut : cut < last) (hLast : last < 1)
    (hAmplitude : 0 ≤ amplitude) (hRate : 0 ≤ rate) :
    let F : S.carrier → ℝ := fun q => exponentialLoweringClock cut last amplitude rate (f q)
    ContMDiff boundaryModel 𝓘(ℝ) ∞ F ∧ RelativeBoundaryConditions F ∧
      criticalLocus F = criticalLocus f ∧ (∀ q:S.carrier,F q≤f q) ∧
      (∀ p:S.carrier,boundaryModel.IsBoundaryPoint p → F =ᶠ[𝓝 p] f) := by
  let φ : ℝ → ℝ := exponentialLoweringClock cut last amplitude rate
  have hφ : ContDiff ℝ ∞ φ := exponentialLoweringClock_contDiff cut last amplitude rate
  have hPositive : ∀ t : ℝ, 0 < deriv φ t := by
    intro t
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (exponentialLoweringClock_deriv_ge_one cut last amplitude rate t hCut hAmplitude hRate)
  have hMono : StrictMono φ :=
    exponentialLoweringClock_strictMono cut last amplitude rate hCut hAmplitude hRate
  have hBoundary : φ 1 = 1 :=
    exponentialLoweringClock_eq_identity_above cut last amplitude rate 1 hCut hLast.le
  refine ⟨hφ.contMDiff.comp f.contMDiff,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro p hp
    change φ (f p) = 1
    rw [bc.1 p hp]
    exact hBoundary
  · intro p
    have h := hMono (bc.2.1 p)
    rwa [hBoundary] at h
  · intro p hp
    rw [native_scalar_postcomposition_mvfderiv S f φ hφ p]
    change deriv φ (f p)*mvfderiv boundaryModel f p
      (SurfaceBoundaryDefiningFunction.chartTangent p normalVector) < 0
    exact mul_neg_of_pos_of_neg (hPositive (f p)) (bc.2.2 p hp)
  · ext p
    exact native_scalar_postcomposition_critical_iff S f φ hφ p (hPositive (f p)).ne'
  · intro q
    exact exponentialLoweringClock_le cut last amplitude rate (f q) hAmplitude
  · intro p hp
    have hValue : last < f p := by rw [bc.1 p hp]; exact hLast
    have hOpen : IsOpen {q : S.carrier | last < f q} :=
      isOpen_lt continuous_const f.contMDiff.continuous
    filter_upwards [hOpen.mem_nhds hValue] with q hq
    exact exponentialLoweringClock_eq_identity_above cut last amplitude rate (f q) hCut hq.le

/-- Strict monotonicity and the proven exact critical-set equality transport
finite critical points and distinct critical values. This does not claim
nondegenerate Hessians, which require the separate actual second-derivative
chain argument for the non-affine clock. -/
theorem exponentialLoweringClock_native_finite_distinct (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f))
    (cut last amplitude rate : ℝ) (hCut : cut < last) (hLast : last < 1)
    (hAmplitude : 0 ≤ amplitude) (hRate : 0 ≤ rate) :
    let F : S.carrier → ℝ := fun q => exponentialLoweringClock cut last amplitude rate (f q)
    (criticalLocus F).Finite ∧ Set.InjOn F (criticalLocus F) := by
  have hRelative := exponentialLoweringClock_native_relative S f bc cut last amplitude rate
    hCut hLast hAmplitude hRate
  have hCrit := hRelative.2.2.1
  refine ⟨hCrit ▸ hFinite, ?_⟩
  intro p hp q hq hEq
  apply hDistinct (hCrit ▸ hp) (hCrit ▸ hq)
  exact (exponentialLoweringClock_strictMono cut last amplitude rate hCut hAmplitude hRate).injective hEq


/-- Actual distinct lower values permit explicit non-affine room
normalization. The rate and amplitude are constructed with exp/log; no
support room, transformed function or cancellation chart is an input.
This is a scalar value statement, and does not manufacture a pair chart. -/
theorem exists_exponentialLoweringClock_lower_gap_ratio
    (minimum lower upper cut last room : ℝ)
    (hMinimum : minimum < lower) (hLower : lower < upper)
    (hUpper : upper ≤ cut) (hCut : cut < last) (hRoom : 0 ≤ room) :
    ∃ amplitude rate : ℝ, 0 < amplitude ∧ 0 < rate ∧
      room*(exponentialLoweringClock cut last amplitude rate upper-
        exponentialLoweringClock cut last amplitude rate lower) <
      exponentialLoweringClock cut last amplitude rate lower-
        exponentialLoweringClock cut last amplitude rate minimum := by
  let K : ℝ := room*(upper-lower+1)+1
  have hK : 0 < K := by dsimp only [K]; positivity
  let rate : ℝ := Real.log (K+1)/(lower-minimum)
  have hRate : 0 < rate := div_pos (Real.log_pos (by linarith)) (sub_pos.mpr hMinimum)
  let amplitude : ℝ := Real.exp (rate*lower)
  have hAmplitude : 0 < amplitude := Real.exp_pos _
  have hAtLower : amplitude*Real.exp (-rate*lower) = 1 := by
    dsimp only [amplitude]
    rw [←Real.exp_add]
    rw [show rate*lower+-rate*lower = 0 by ring, Real.exp_zero]
  have hAtMinimum : amplitude*Real.exp (-rate*minimum) = K+1 := by
    dsimp only [amplitude]
    rw [←Real.exp_add]
    have hExponent : rate*lower+-rate*minimum = Real.log (K+1) := by
      calc
        rate*lower+-rate*minimum = rate*(lower-minimum) := by ring
        _ = Real.log (K+1) := by dsimp only [rate]; exact div_mul_cancel₀ _ (sub_pos.mpr hMinimum).ne'
    rw [hExponent,Real.exp_log (by linarith)]
  have hLowerValue : exponentialLoweringClock cut last amplitude rate lower = lower-1 := by
    rw [exponentialLoweringClock_eq_exponential_below cut last amplitude rate lower
      hCut (hLower.le.trans hUpper),hAtLower]
  have hMinimumValue : exponentialLoweringClock cut last amplitude rate minimum = minimum-(K+1) := by
    rw [exponentialLoweringClock_eq_exponential_below cut last amplitude rate minimum
      hCut (hMinimum.le.trans (hLower.le.trans hUpper)),hAtMinimum]
  have hUpperBound : exponentialLoweringClock cut last amplitude rate upper-
      exponentialLoweringClock cut last amplitude rate lower ≤ upper-lower+1 := by
    rw [hLowerValue,exponentialLoweringClock_eq_exponential_below cut last amplitude rate upper hCut hUpper]
    have hTerm : 0 ≤ amplitude*Real.exp (-rate*upper) := by positivity
    linarith
  refine ⟨amplitude,rate,hAmplitude,hRate,?_⟩
  have hCompare := mul_le_mul_of_nonneg_left hUpperBound hRoom
  rw [hLowerValue] at hCompare
  rw [hLowerValue,hMinimumValue]
  dsimp only [K] at *
  nlinarith


section ScalarHessianTransport
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual scalar outer derivative acts on the actual inner differential.
Both differentiability hypotheses are ordinary calculus assertions. -/
theorem scalar_postcomposition_fderiv (φ : ℝ → ℝ) (f : E → ℝ) (x : E)
    (hφ : DifferentiableAt ℝ φ (f x)) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (φ ∘ f) x = deriv φ (f x) • fderiv ℝ f x := by
  have hChain : fderiv ℝ (φ ∘ f) x =
      (fderiv ℝ φ (f x)).comp (fderiv ℝ f x) :=
    (hφ.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [hChain]
  ext v
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul, smul_apply, smul_eq_mul]

/-- At an actual C² critical point, differentiating the actual first
chain rule gives the true transformed Hessian. The gradient-zero term
vanishes; no transformed Hessian identity is supplied as a hypothesis. -/
theorem scalar_postcomposition_hessian_at_critical
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (f : E → ℝ) (x : E)
    (hf : ContDiffAt ℝ 2 f x) (hCritical : fderiv ℝ f x = 0) :
    fderiv ℝ (fderiv ℝ (φ ∘ f)) x = deriv φ (f x) • fderiv ℝ (fderiv ℝ f) x := by
  have hDiff : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hDiffDerivative : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hCoefficient : DifferentiableAt ℝ (fun y => deriv φ (f y)) x :=
    (hφ.differentiable_deriv_two (f x)).comp x hDiff
  have hDerivativeGerm : fderiv ℝ (φ ∘ f) =ᶠ[𝓝 x]
      (fun y => deriv φ (f y) • fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact scalar_postcomposition_fderiv φ f y
      (hφ.differentiable (by norm_num) (f y)) (hy.differentiableAt (by norm_num))
  rw [hDerivativeGerm.fderiv_eq, fderiv_fun_smul hCoefficient hDiffDerivative, hCritical]
  simp

/-- A nonzero scalar multiple has an actual continuous-linear inverse,
constructed from the existing genuine inverse and the scalar reciprocal. -/
theorem scalar_multiple_isInvertible {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : E →L[ℝ] F) (hH : H.IsInvertible) (a : ℝ) (ha : a ≠ 0) :
    (a • H).IsInvertible := by
  obtain ⟨e, he⟩ := hH
  rw [←he]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := a⁻¹ • (e.symm : F →L[ℝ] E))
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearEquiv.coe_coe, map_smul, e.apply_symm_apply, smul_smul,
      inv_mul_cancel₀ ha, one_smul, ContinuousLinearMap.id_apply]
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearEquiv.coe_coe, map_smul, e.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ ha, one_smul, ContinuousLinearMap.id_apply]

/-- An actual nondegenerate critical point stays nondegenerate under a
C² scalar postcomposition whose genuine scalar derivative is nonzero. -/
theorem scalar_postcomposition_nondegenerate
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (f : E → ℝ) (x : E)
    (h : TauCeti.IsNondegenerateCriticalPoint f x)
    (hDerivative : deriv φ (f x) ≠ 0) :
    TauCeti.IsNondegenerateCriticalPoint (φ ∘ f) x := by
  refine ⟨hφ.contDiffAt.comp x h.contDiffAt, ?_, ?_⟩
  · rw [scalar_postcomposition_fderiv φ f x
      (hφ.differentiable (by norm_num) (f x)) (h.contDiffAt.differentiableAt (by norm_num)),
      h.fderiv_eq_zero, smul_zero]
  · rw [scalar_postcomposition_hessian_at_critical φ hφ f x h.contDiffAt h.fderiv_eq_zero]
    exact scalar_multiple_isInvertible _ h.isInvertible _ hDerivative
end ScalarHessianTransport

/-- The scalar Hessian argument applies to the actual preferred ordinary
Plane chart of each original native critical point. No source atlas changes
and no Morse transport certificate are used. -/
theorem native_scalar_postcomposition_isInteriorMorse (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯) (hM : IsInteriorMorse f)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hDerivative : ∀ p : S.carrier, deriv φ (f p) ≠ 0) :
    IsInteriorMorse (fun q => φ (f q)) := by
  intro p hp
  have hpOld : IsCritical f p :=
    (native_scalar_postcomposition_critical_iff S f φ hφ p (hDerivative p)).mp hp
  have hPoint : TauCeti.IsNondegenerateCriticalPoint
      (coordinateFunction f p) (interiorChart p p) := hM p hpOld
  have hValue : coordinateFunction f p (interiorChart p p) = f p := by
    dsimp only [coordinateFunction]
    rw [(interiorChart p).left_inv (mem_chart_source Plane p)]
  change TauCeti.IsNondegenerateCriticalPoint
    (φ ∘ coordinateFunction f p) (interiorChart p p)
  apply scalar_postcomposition_nondegenerate φ (hφ.of_le (by norm_num))
    (coordinateFunction f p) (interiorChart p p) hPoint
  rw [hValue]
  exact hDerivative p

/-- The explicit non-affine clock now preserves actual original-native
Morse nondegeneracy, using its constructed positive scalar derivative and
the proven true Hessian chain rule. -/
theorem exponentialLoweringClock_isInteriorMorse (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯) (hM : IsInteriorMorse f)
    (cut last amplitude rate : ℝ) (hCut : cut < last)
    (hAmplitude : 0 ≤ amplitude) (hRate : 0 ≤ rate) :
    IsInteriorMorse (fun q => exponentialLoweringClock cut last amplitude rate (f q)) := by
  apply native_scalar_postcomposition_isInteriorMorse S f hM
    (exponentialLoweringClock cut last amplitude rate)
    (exponentialLoweringClock_contDiff cut last amplitude rate)
  intro p
  have h := exponentialLoweringClock_deriv_ge_one cut last amplitude rate (f p)
    hCut hAmplitude hRate
  linarith


/-- The explicit clock is genuinely onto the real line. A literal upper
identity region and its pointwise lowering give finite intermediate-value
brackets, without an assumed inverse or limits certificate. -/
theorem exponentialLoweringClock_surjective (cut last amplitude rate : ℝ)
    (hCut : cut < last) (hAmplitude : 0 ≤ amplitude) :
    Surjective (exponentialLoweringClock cut last amplitude rate) := by
  intro y
  let U : ℝ := max last y
  have hY : y ≤ U := le_max_right _ _
  have hLast : last ≤ U := le_max_left _ _
  have hBracket : y ∈ Icc (exponentialLoweringClock cut last amplitude rate y)
      (exponentialLoweringClock cut last amplitude rate U) := by
    refine ⟨exponentialLoweringClock_le cut last amplitude rate y hAmplitude, ?_⟩
    rw [exponentialLoweringClock_eq_identity_above cut last amplitude rate U hCut hLast]
    exact hY
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hY
    (exponentialLoweringClock_contDiff cut last amplitude rate).continuous.continuousOn hBracket
  exact ⟨t, ht⟩

/-- Both smooth directions of the actual real clock are constructed from
its explicit positive derivative and proven surjectivity. -/
def exponentialLoweringDiffeomorph (cut last amplitude rate : ℝ)
    (hCut : cut < last) (hAmplitude : 0 ≤ amplitude) (hRate : 0 ≤ rate) :
    ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ :=
  realDiffeomorphOfPositiveDerivative (exponentialLoweringClock cut last amplitude rate)
    (exponentialLoweringClock_contDiff cut last amplitude rate)
    (fun t => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (exponentialLoweringClock_deriv_ge_one cut last amplitude rate t hCut hAmplitude hRate))
    (exponentialLoweringClock_surjective cut last amplitude rate hCut hAmplitude)

@[simp] theorem exponentialLoweringDiffeomorph_apply (cut last amplitude rate : ℝ)
    (hCut : cut < last) (hAmplitude : 0 ≤ amplitude) (hRate : 0 ≤ rate) (t : ℝ) :
    exponentialLoweringDiffeomorph cut last amplitude rate hCut hAmplitude hRate t =
      exponentialLoweringClock cut last amplitude rate t := rfl

/-- Actual ordered critical points above an actual global minimum admit
non-affine value-room normalization on the SAME native surface. All scalar
parameters and the smooth map are constructed. The actual Morse Hessian,
critical set, distinct values and literal boundary germ are preserved.
A normalized cancellable-pair chart remains a separate geometric supplier. -/
theorem exists_native_exponential_pair_room_normalization
    (S : CompactSurfaceCore.{u}) (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f))
    (c p q : S.carrier) (hMin : ∀ x : S.carrier, f c ≤ f x)
    (hp : IsCritical f p) (hq : IsCritical f q)
    (hMinLower : f c < f p) (hLowerUpper : f p < f q)
    (room : ℝ) (hRoom : 0 ≤ room) :
    ∃ (cut last amplitude rate : ℝ) (F : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯),
      cut < last ∧ last < 1 ∧ 0 < amplitude ∧ 0 < rate ∧
      (∀ x : S.carrier, F x = exponentialLoweringClock cut last amplitude rate (f x)) ∧
      RelativeBoundaryConditions F ∧ IsInteriorMorse F ∧ (criticalLocus F).Finite ∧
      Set.InjOn F (criticalLocus F) ∧ criticalLocus F = criticalLocus f ∧
      (∀ x : S.carrier, F x ≤ f x) ∧ (∀ x : S.carrier, F c ≤ F x) ∧
      room*(F q-F p) < F p-F c ∧
      (∀ x : S.carrier, boundaryModel.IsBoundaryPoint x → F =ᶠ[𝓝 x] f) := by
  obtain ⟨cut, hCutBoundary, hCutoff⟩ := exists_critical_value_cutoff_below_boundary S f bc hFinite
  let last : ℝ := (cut+1)/2
  have hCut : cut < last := by dsimp only [last]; linarith
  have hLast : last < 1 := by dsimp only [last]; linarith
  obtain ⟨amplitude, rate, hAmplitude, hRate, hRatio⟩ :=
    exists_exponentialLoweringClock_lower_gap_ratio (f c) (f p) (f q) cut last room
      hMinLower hLowerUpper (hCutoff q hq).le hCut hRoom
  have hRelative := exponentialLoweringClock_native_relative S f bc cut last amplitude rate
    hCut hLast hAmplitude.le hRate.le
  let G : S.carrier → ℝ := fun x => exponentialLoweringClock cut last amplitude rate (f x)
  let F : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯ := ⟨G,hRelative.1⟩
  have hCrit : criticalLocus F = criticalLocus f := by
    simpa only [F,G,ContMDiffMap.coeFn_mk] using hRelative.2.2.1
  have hFM : IsInteriorMorse F := exponentialLoweringClock_isInteriorMorse S f hM
    cut last amplitude rate hCut hAmplitude.le hRate.le
  have hFiniteDistinct := exponentialLoweringClock_native_finite_distinct S f bc hFinite hDistinct
    cut last amplitude rate hCut hLast hAmplitude.le hRate.le
  have hMinimum : ∀ x : S.carrier, F c ≤ F x := by
    intro x
    exact (exponentialLoweringClock_strictMono cut last amplitude rate hCut
      hAmplitude.le hRate.le).monotone (hMin x)
  refine ⟨cut,last,amplitude,rate,F,hCut,hLast,hAmplitude,hRate,fun _ => rfl,
    hRelative.2.1,hFM,hFiniteDistinct.1,hFiniteDistinct.2,hCrit,hRelative.2.2.2.1,
    hMinimum,?_,hRelative.2.2.2.2⟩
  exact hRatio


/-- Three actual distinct-valued critical points provide two ordered
critical points strictly above the genuine unique global minimum. The
minimum, maximum and third point are produced from actual compactness and
finite cardinality. This does not claim that the pair is cancellable. -/
theorem exists_ordered_native_critical_pair_above_minimum
    (S : CompactSurfaceCore.{u}) (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hFinite : (criticalLocus f).Finite)
    (hDistinct : Set.InjOn f (criticalLocus f)) (hCount : 2 < (criticalLocus f).ncard) :
    ∃ (c : SurfaceInterior S.carrier) (p q : S.carrier),
      IsCritical f (c : S.carrier) ∧ (∀ x : S.carrier, f c ≤ f x) ∧
      IsCritical f p ∧ IsCritical f q ∧ f c < f p ∧ f p < f q := by
  obtain ⟨c,hc,hMin,hUnique⟩ := exists_unique_native_global_minimum S f bc hDistinct
  obtain ⟨q,hq,hMax⟩ := hFinite.isCompact.exists_isMaxOn
    (show (criticalLocus f).Nonempty from ⟨c,hc⟩) f.contMDiff.continuous.continuousOn
  have hNotSubset : ¬criticalLocus f ⊆ ({(c : S.carrier),q} : Set S.carrier) := by
    intro hSubset
    have hCard := Set.ncard_le_ncard hSubset
    have hPairCard : ({(c : S.carrier),q} : Set S.carrier).ncard ≤ 2 := by
      simpa only [Set.ncard_singleton] using
        Set.ncard_insert_le (c : S.carrier) ({q} : Set S.carrier)
    omega
  obtain ⟨p,hp,hOutside⟩ := Set.not_subset.mp hNotSubset
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hOutside
  have hMinLower : f c < f p := by
    by_contra hNot
    have hEq : f p = f c := le_antisymm (not_lt.mp hNot) (hMin p)
    exact hOutside.1 ((hUnique p).mp hEq)
  have hLowerUpper : f p < f q := by
    by_contra hNot
    have hEq : f p = f q := le_antisymm (hMax hp) (not_lt.mp hNot)
    exact hOutside.2 (hDistinct hp hq hEq)
  exact ⟨c,p,q,hc,hMin,hp,hq,hMinLower,hLowerUpper⟩

/-- Actual finite cardinality now supplies the critical-point values for
the nonlinear room construction. The points, scalar parameters and whole
native function are generated, while preserving actual Morse geometry.
Index/arc/unique-intersection and raw pair chart production remain open. -/
theorem exists_native_pair_room_of_three_critical_points
    (S : CompactSurfaceCore.{u}) (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f))
    (hCount : 2 < (criticalLocus f).ncard) (room : ℝ) (hRoom : 0 ≤ room) :
    ∃ (c : SurfaceInterior S.carrier) (p q : S.carrier)
      (cut last amplitude rate : ℝ) (F : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯),
      IsCritical f (c : S.carrier) ∧ (∀ x : S.carrier, f c ≤ f x) ∧
      IsCritical f p ∧ IsCritical f q ∧ f c < f p ∧ f p < f q ∧
      cut < last ∧ last < 1 ∧ 0 < amplitude ∧ 0 < rate ∧
      (∀ x : S.carrier, F x = exponentialLoweringClock cut last amplitude rate (f x)) ∧
      RelativeBoundaryConditions F ∧ IsInteriorMorse F ∧ (criticalLocus F).Finite ∧
      Set.InjOn F (criticalLocus F) ∧ criticalLocus F = criticalLocus f ∧
      (∀ x : S.carrier, F x ≤ f x) ∧ (∀ x : S.carrier, F c ≤ F x) ∧
      room*(F q-F p) < F p-F c ∧
      (∀ x : S.carrier, boundaryModel.IsBoundaryPoint x → F =ᶠ[𝓝 x] f) := by
  obtain ⟨c,p,q,hc,hMin,hp,hq,hMinLower,hLowerUpper⟩ :=
    exists_ordered_native_critical_pair_above_minimum S f bc hFinite hDistinct hCount
  obtain ⟨cut,last,amplitude,rate,F,hCut,hLast,hAmplitude,hRate,hValue,
      bcF,hMF,hFFinite,hFDistinct,hCrit,hLower,hFMin,hRatio,hGerm⟩ :=
    exists_native_exponential_pair_room_normalization S f bc hM hFinite hDistinct
      c p q hMin hp hq hMinLower hLowerUpper room hRoom
  exact ⟨c,p,q,cut,last,amplitude,rate,F,hc,hMin,hp,hq,hMinLower,hLowerUpper,
    hCut,hLast,hAmplitude,hRate,hValue,bcF,hMF,hFFinite,hFDistinct,hCrit,hLower,hFMin,hRatio,hGerm⟩


/-- The true scalar Hessian law in the unchanged original preferred
Plane chart. Actual native criticality supplies the real gradient zero. -/
theorem native_scalar_postcomposition_coordinate_hessian
    (S : CompactSurfaceCore.{u}) (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (p : SurfaceInterior S.carrier)
    (hp : IsCritical f (p : S.carrier)) :
    coordinateHessian (fun x => φ (f x)) p p =
      deriv φ (f p) • coordinateHessian f p p := by
  have hTarget : interiorChart p p ∈ (interiorChart p).target :=
    (interiorChart p).map_source (mem_chart_source Plane p)
  have hCoordinates : ContDiffAt ℝ 2 (coordinateFunction f p) (interiorChart p p) :=
    (coordinateFunction_contDiffAt f.contMDiff p hTarget).of_le (by norm_num)
  have hCritical : fderiv ℝ (coordinateFunction f p) (interiorChart p p) = 0 :=
    (preferred_coordinateCritical_iff f.contMDiff p).mpr hp
  have hValue : coordinateFunction f p (interiorChart p p) = f p := by
    dsimp only [coordinateFunction]
    rw [(interiorChart p).left_inv (mem_chart_source Plane p)]
  change fderiv ℝ (fderiv ℝ (φ ∘ coordinateFunction f p)) (interiorChart p p) =
    deriv φ (f p) • fderiv ℝ (fderiv ℝ (coordinateFunction f p)) (interiorChart p p)
  rw [←hValue]
  exact scalar_postcomposition_hessian_at_critical φ (hφ.of_le (by norm_num))
    (coordinateFunction f p) (interiorChart p p) hCoordinates hCritical

/-- Positive scalar postcomposition preserves the signs of every actual
original-coordinate quadratic Hessian value. These are actual form values,
not an assumed index marker or chosen normal-form signature. -/
theorem native_scalar_postcomposition_hessian_quadratic_signs
    (S : CompactSurfaceCore.{u}) (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (p : SurfaceInterior S.carrier)
    (hp : IsCritical f (p : S.carrier)) (hPositive : 0 < deriv φ (f p)) :
    ∀ v : Plane,
      (0 < coordinateHessian (fun x => φ (f x)) p p v v ↔
        0 < coordinateHessian f p p v v) ∧
      (coordinateHessian (fun x => φ (f x)) p p v v < 0 ↔
        coordinateHessian f p p v v < 0) := by
  intro v
  have hValue : coordinateHessian (fun x => φ (f x)) p p v v =
      deriv φ (f p)*coordinateHessian f p p v v := by
    rw [native_scalar_postcomposition_coordinate_hessian S f φ hφ p hp]
    rfl
  rw [hValue]
  constructor
  · constructor
    · intro hNew
      by_contra hOld
      have hLe := mul_nonpos_of_nonneg_of_nonpos hPositive.le (not_lt.mp hOld)
      linarith
    · intro hOld
      exact mul_pos hPositive hOld
  · constructor
    · intro hNew
      by_contra hOld
      have hLe := mul_nonneg hPositive.le (not_lt.mp hOld)
      linarith
    · intro hOld
      exact mul_neg_of_pos_of_neg hPositive hOld

/-- The explicit exponential clock supplies positive actual Hessian scaling
and all quadratic signs at every genuine original native critical point. -/
theorem exponentialLoweringClock_native_coordinate_hessian
    (S : CompactSurfaceCore.{u}) (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (cut last amplitude rate : ℝ) (hCut : cut < last)
    (hAmplitude : 0 ≤ amplitude) (hRate : 0 ≤ rate)
    (p : SurfaceInterior S.carrier) (hp : IsCritical f (p : S.carrier)) :
    coordinateHessian (fun x => exponentialLoweringClock cut last amplitude rate (f x)) p p =
      deriv (exponentialLoweringClock cut last amplitude rate) (f p) • coordinateHessian f p p ∧
      ∀ v : Plane,
        (0 < coordinateHessian (fun x => exponentialLoweringClock cut last amplitude rate (f x)) p p v v ↔
          0 < coordinateHessian f p p v v) ∧
        (coordinateHessian (fun x => exponentialLoweringClock cut last amplitude rate (f x)) p p v v < 0 ↔
          coordinateHessian f p p v v < 0) := by
  have hφ := exponentialLoweringClock_contDiff cut last amplitude rate
  have hPositive : 0 < deriv (exponentialLoweringClock cut last amplitude rate) (f p) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (exponentialLoweringClock_deriv_ge_one cut last amplitude rate (f p) hCut hAmplitude hRate)
  exact ⟨native_scalar_postcomposition_coordinate_hessian S f _ hφ p hp,
    native_scalar_postcomposition_hessian_quadratic_signs S f _ hφ p hp hPositive⟩


/-- Actual relative boundary transversality places every actual critical
point in the intrinsic interior of the unchanged native surface. -/
theorem native_critical_point_isInterior (S : CompactSurfaceCore.{u})
    (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯) (bc : RelativeBoundaryConditions f)
    (p : S.carrier) (hp : IsCritical f p) : boundaryModel.IsInteriorPoint p := by
  by_contra hNot
  have hBoundary : boundaryModel.IsBoundaryPoint p :=
    (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hNot
  exact bc.noncritical hBoundary hp

/-- Actual finite cardinality supplies the points, nonlinear scaling
supplies relative lower value room, and literal critical translation supplies
arbitrary upper critical headroom at the same time. All actual native
properties and the boundary germ are preserved. These value bounds still
do not manufacture a geometrically cancellable pair or its raw chart. -/
theorem exists_native_simultaneous_critical_value_room
    (S : CompactSurfaceCore.{u}) (f : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯)
    (bc : RelativeBoundaryConditions f) (hM : IsInteriorMorse f)
    (hFinite : (criticalLocus f).Finite) (hDistinct : Set.InjOn f (criticalLocus f))
    (hCount : 2 < (criticalLocus f).ncard) (room level : ℝ) (hRoom : 0 ≤ room) :
    ∃ (c : SurfaceInterior S.carrier) (p q : S.carrier)
      (G : C^∞⟮boundaryModel,S.carrier;𝓘(ℝ),ℝ⟯),
      IsCritical f (c : S.carrier) ∧ IsCritical f p ∧ IsCritical f q ∧
      f c < f p ∧ f p < f q ∧
      RelativeBoundaryConditions G ∧ IsInteriorMorse G ∧ (criticalLocus G).Finite ∧
      Set.InjOn G (criticalLocus G) ∧ criticalLocus G = criticalLocus f ∧
      (∀ x : S.carrier, G x ≤ f x) ∧ (∀ x : S.carrier, G c ≤ G x) ∧
      (∀ x ∈ criticalLocus G, G x < level) ∧ room*(G q-G p) < G p-G c ∧
      (∀ x : S.carrier, boundaryModel.IsBoundaryPoint x → G =ᶠ[𝓝 x] f) := by
  obtain ⟨c,p,q,_,_,_,_,F,hc,_,hp,hq,hMinLower,hLowerUpper,_,_,_,_,_,
      bcF,hMF,hFFinite,hFDistinct,hCritF,hLowerF,hMinF,hRatioF,hGermF⟩ :=
    exists_native_pair_room_of_three_critical_points S f bc hM hFinite hDistinct hCount room hRoom
  obtain ⟨upperCut,_,hUpperCutoff⟩ := exists_critical_value_cutoff_below_boundary S F bcF hFFinite
  let shift : ℝ := max 0 (upperCut-level+1)
  have hShift : 0 ≤ shift := le_max_left _ _
  have hShiftLarge : upperCut-level+1 ≤ shift := le_max_right _ _
  obtain ⟨cut,last,G,hCut,_,_,hClock,bcG,hMG,hGFinite,hGDistinct,hCritGF,hLowerG,hValuesG,hGermG⟩ :=
    exists_native_lowering_clock_normalization S F bcF hMF hFFinite hFDistinct shift hShift
  have hcF : (c : S.carrier) ∈ criticalLocus F := by rw [hCritF]; exact hc
  have hpF : p ∈ criticalLocus F := by rw [hCritF]; exact hp
  have hqF : q ∈ criticalLocus F := by rw [hCritF]; exact hq
  have hMinG : ∀ x : S.carrier, G c ≤ G x := by
    intro x
    rw [hClock c,hClock x]
    exact (loweringInteriorClock_strictMono cut last shift hCut hShift).monotone (hMinF x)
  have hHeadroom : ∀ x ∈ criticalLocus G, G x < level := by
    intro x hx
    have hxF : x ∈ criticalLocus F := hCritGF ▸ hx
    rw [hValuesG x hxF]
    have hLess := hUpperCutoff x hxF
    linarith
  have hRatio : room*(G q-G p) < G p-G c := by
    have hPQ : G q-G p = F q-F p := by rw [hValuesG q hqF,hValuesG p hpF]; ring
    have hPC : G p-G c = F p-F c := by rw [hValuesG p hpF,hValuesG c hcF]; ring
    rw [hPQ,hPC]
    exact hRatioF
  refine ⟨c,p,q,G,hc,hp,hq,hMinLower,hLowerUpper,bcG,hMG,hGFinite,hGDistinct,
    hCritGF.trans hCritF,?_,hMinG,hHeadroom,hRatio,?_⟩
  · intro x
    exact (hLowerG x).trans (hLowerF x)
  · intro x hx
    exact (hGermG x hx).trans (hGermF x hx)


/-! ## Actual local transverse analysis in the original finite-dimensional plane

Both arguments of the actual Taylor average vary here. The native coordinate
extension below preserves the original germ. Local normal forms, connecting
arcs and the whole disk recognition are not supplied as assumptions. -/

/-- The actual averaged Hessian is jointly smooth in its base and displacement. -/
theorem contDiff_hessianAverage_joint (h : Plane → ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun xv : Plane × Plane => TauCeti.hessianAverage h xv.1 xv.2) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ h)) :=
    (hh.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  let : IsBoundedSMul ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Plane →L[ℝ] Plane →L[ℝ] ℝ)
  have hi : ContDiff ℝ ∞ (fun z : (Plane × Plane) × ℝ =>
      (2 * (1-z.2)) • fderiv ℝ (fderiv ℝ h) (z.1.1+z.2 • z.1.2)) := by
    have hc : ContDiff ℝ ∞ (fun z : (Plane × Plane) × ℝ => z.1.1+z.2 • z.1.2) :=
      by fun_prop
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : (Plane × Plane) × ℝ => 2*(1-z.2))).smul
      (hd.comp hc)
  have hs := contDiff_integral_Icc_of_contDiff (⊤ : ℕ∞)
    (fun xv : Plane × Plane => fun t : ℝ =>
      (2*(1-t)) • fderiv ℝ (fderiv ℝ h) (xv.1+t • xv.2)) hi
  have hEq : (fun xv : Plane × Plane => TauCeti.hessianAverage h xv.1 xv.2) =
      (fun xv : Plane × Plane => ∫ t in Set.Icc (0 : ℝ) 1,
        (2*(1-t)) • fderiv ℝ (fderiv ℝ h) (xv.1+t • xv.2)) := by
    funext xv
    rw [TauCeti.hessianAverage_eq_integral_Icc]
  rw [hEq]
  exact hs

/-- Literal coordinate unit vectors in the existing ordinary plane. -/
def transverseBasis (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- The actual second-order coefficient along the vertical displacement. -/
def transverseTaylorCoefficient (h : Plane → ℝ) (u v : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * TauCeti.hessianAverage h
    (u • transverseBasis 0) (v • transverseBasis 1)
    (transverseBasis 1) (transverseBasis 1)

/-- Joint smoothness is proved from the compact parameter integral. -/
theorem transverseTaylorCoefficient_contDiff (h : Plane → ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun uv : ℝ × ℝ => transverseTaylorCoefficient h uv.1 uv.2) := by
  have hc : ContDiff ℝ ∞ (fun uv : ℝ × ℝ =>
      (uv.1 • transverseBasis 0, uv.2 • transverseBasis 1)) := by fun_prop
  have hA := (contDiff_hessianAverage_joint h hh).comp hc
  have hN : ContDiff ℝ ∞ (fun uv : ℝ × ℝ => TauCeti.hessianAverage h
      (uv.1 • transverseBasis 0) (uv.2 • transverseBasis 1) (transverseBasis 1)) :=
    hA.clm_apply (contDiff_const (c := transverseBasis 1))
  have hNN := hN.clm_apply (contDiff_const (c := transverseBasis 1))
  exact contDiff_const.mul hNN

/-- At zero displacement the actual coefficient is half the normal Hessian. -/
theorem transverseTaylorCoefficient_zero (h : Plane → ℝ) (u : ℝ) :
    transverseTaylorCoefficient h u 0 = (2 : ℝ)⁻¹ *
      fderiv ℝ (fderiv ℝ h) (u • transverseBasis 0)
        (transverseBasis 1) (transverseBasis 1) := by
  simp only [transverseTaylorCoefficient, zero_smul, TauCeti.hessianAverage_zero]

/-- The coefficient satisfies the literal Taylor identity whenever the real
vertical first derivative vanishes, without a normal-form certificate. -/
theorem transverseTaylorCoefficient_identity (h : Plane → ℝ) (hh : ContDiff ℝ ∞ h)
    (u v : ℝ) (hVertical : fderiv ℝ h (u • transverseBasis 0) (transverseBasis 1) = 0) :
    h (u • transverseBasis 0+v • transverseBasis 1) =
      h (u • transverseBasis 0)+v^2 * transverseTaylorCoefficient h u v := by
  have hT := TauCeti.map_add_eq_add_hessianAverage (hh.of_le (by norm_num))
    (u • transverseBasis 0) (v • transverseBasis 1)
  simp only [map_smul, hVertical, smul_apply, smul_eq_mul, mul_zero, add_zero] at hT
  rw [hT, transverseTaylorCoefficient]
  ring

/-- The unchanged native chart supplies an actual globally smooth function
with the same original local germ. Only genuine native smoothness is input. -/
theorem exists_native_global_coordinate_germ (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (p : SurfaceInterior S.carrier) :
    ∃ G : Plane → ℝ, ContDiff ℝ ∞ G ∧
      G =ᶠ[𝓝 (interiorChart p p)] coordinateFunction f p := by
  have hg : ContDiffOn ℝ ∞ (coordinateFunction f p) (interiorChart p).target := by
    intro y hy
    exact (coordinateFunction_contDiffAt hf p hy).contDiffWithinAt
  exact SurfaceMorseCharts.exists_global_smooth_germ_on_open
    (interiorChart p).open_target hg
    ((interiorChart p).map_source (mem_chart_source Plane p))


/-- A genuine globally smooth finite-dimensional map with invertible derivative
produces an actual local inverse smooth on every point of its target. The
restriction uses the open invertibility locus, rather than promoting at-∞
smoothness to a neighbourhood statement. -/
theorem exists_smooth_local_product_inverse (g : ℝ × ℝ → ℝ × ℝ)
    (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ)
    (hInv : (fderiv ℝ g p).IsInvertible) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p ∈ e.source ∧ (e : ℝ × ℝ → ℝ × ℝ) = g ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨L,hL⟩ := hInv
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hdL : HasFDerivAt g (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    rw [hL]
    exact (hd p).hasFDerivAt
  let q := hg.contDiffAt.toOpenPartialHomeomorph g hdL (by simp)
  let U : Set (ℝ × ℝ) := {x | (fderiv ℝ g x).IsInvertible}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hg.fderiv_right (m := ∞) (by simp)).continuous
  let e := q.restr U
  have he : (e : ℝ × ℝ → ℝ × ℝ) = g := rfl
  have heSource : e.source = q.source ∩ U := q.restr_source' U hU
  have hp : p ∈ e.source := by
    rw [heSource]
    exact ⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hdL (by simp),⟨L,hL⟩⟩
  refine ⟨e,hp,he,?_,?_⟩
  · rw [he]
    exact hg.contDiffOn
  · intro y hy
    have hySource := e.map_target hy
    have hyInv : (fderiv ℝ g (e.symm y)).IsInvertible :=
      (heSource ▸ hySource).2
    obtain ⟨Ly,hLy⟩ := hyInv
    have hdy : HasFDerivAt e (Ly : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e.symm y) := by
      rw [he,hLy]
      exact (hd (e.symm y)).hasFDerivAt
    have hgy : ContDiffAt ℝ ∞ e (e.symm y) := by
      rw [he]
      exact hg.contDiffAt
    exact (e.contDiffAt_symm hy hdy hgy).contDiffWithinAt


/-- The real triangular linear map has a constructed continuous linear inverse
when its genuine vertical coefficient is nonzero. -/
def scalarProductTriangularEquiv (a b : ℝ) (hb : b ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun x := (x.1,a*x.1+b*x.2)
  invFun y := (y.1,(y.2-a*y.1)/b)
  left_inv := by
    intro x
    apply Prod.ext
    · rfl
    · dsimp
      field_simp
      ring
  right_inv := by
    intro y
    apply Prod.ext
    · rfl
    · dsimp
      field_simp
      ring
  map_add' := by
    intro x y
    apply Prod.ext
    · rfl
    · dsimp
      ring
  map_smul' := by
    intro c x
    apply Prod.ext
    · rfl
    · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An actual linear differential on the product is determined by its two
coordinate vectors. -/
theorem scalarProductLinear_apply (L : (ℝ × ℝ) →L[ℝ] ℝ) (x : ℝ × ℝ) :
    L x = L (1,0)*x.1+L (0,1)*x.2 := by
  have hx : x = x.1 • (1,0)+x.2 • (0,1) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hx,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

/-- A globally smooth actual equation and its nonzero vertical derivative
produce a local smooth critical graph on a genuine interval. No graph or
implicit inverse is an input. -/
theorem exists_smooth_implicit_scalar_curve (g : ℝ × ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ)
    (hVertical : fderiv ℝ g p (0,1) ≠ 0) :
    ∃ (radius : ℝ) (ψ : ℝ → ℝ), 0 < radius ∧ ψ p.1 = p.2 ∧
      ContDiffOn ℝ ∞ ψ (Ioo (p.1-radius) (p.1+radius)) ∧
      ∀ u ∈ Ioo (p.1-radius) (p.1+radius), g (u,ψ u) = g p := by
  let T : ℝ × ℝ → ℝ × ℝ := fun x => (x.1,g x)
  have hT : ContDiff ℝ ∞ T := contDiff_fst.prodMk hg
  have hdg : Differentiable ℝ g := hg.differentiable (by simp)
  have hDT : HasFDerivAt T
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p)) p :=
    hasFDerivAt_fst.prodMk (hdg p).hasFDerivAt
  let L := scalarProductTriangularEquiv (fderiv ℝ g p (1,0))
    (fderiv ℝ g p (0,1)) hVertical
  have hL : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ T p := by
    rw [hDT.fderiv]
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · rfl
    · exact (scalarProductLinear_apply (fderiv ℝ g p) x).symm
  obtain ⟨e,hp,he,hSmooth,hInverse⟩ :=
    exists_smooth_local_product_inverse T hT p ⟨L,hL⟩
  let U : Set ℝ := {u | (u,g p) ∈ e.target}
  have hU : IsOpen U := e.open_target.preimage (by fun_prop)
  have hpU : p.1 ∈ U := by
    change (p.1,g p) ∈ e.target
    simpa only [he,T] using e.map_source hp
  obtain ⟨radius,hRadius,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  have hInterval : Ioo (p.1-radius) (p.1+radius) ⊆ U := by
    intro u hu
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  let ψ : ℝ → ℝ := fun u => (e.symm (u,g p)).2
  have hBase : e.symm (p.1,g p) = p := by
    simpa only [he,T] using e.left_inv hp
  refine ⟨radius,ψ,hRadius,?_,?_,?_⟩
  · exact congr_arg Prod.snd hBase
  · exact (hInverse.comp (by fun_prop : ContDiffOn ℝ ∞
      (fun u : ℝ => (u,g p)) (Ioo (p.1-radius) (p.1+radius)))
      (fun u hu => hInterval hu)).snd
  · intro u hu
    have hy : (u,g p) ∈ e.target := hInterval hu
    have hEq := e.right_inv hy
    rw [he] at hEq
    have hFirst : (e.symm (u,g p)).1 = u := congr_arg Prod.fst hEq
    have hSecond := congr_arg Prod.snd hEq
    change g (e.symm (u,g p)) = g p at hSecond
    have hPoint : e.symm (u,g p) = (u,ψ u) := Prod.ext hFirst rfl
    rw [hPoint] at hSecond
    exact hSecond


/-- Local smoothness on an actual open domain suffices for BOTH smooth
inverse directions, since that domain is explicitly retained in the source.
This is not an automatic at-∞ to neighbourhood promotion. -/
theorem exists_smooth_local_product_inverse_on_open (g : ℝ × ℝ → ℝ × ℝ)
    (V : Set (ℝ × ℝ)) (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    (p : ℝ × ℝ) (hpV : p ∈ V) (hInv : (fderiv ℝ g p).IsInvertible) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p ∈ e.source ∧ e.source ⊆ V ∧ (e : ℝ × ℝ → ℝ × ℝ) = g ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hgp : ContDiffAt ℝ ∞ g p := hg.contDiffAt (hV.mem_nhds hpV)
  have hVev : ∀ᶠ x in 𝓝 p, x ∈ V := hV.mem_nhds hpV
  have hInvEv : ∀ᶠ x in 𝓝 p, (fderiv ℝ g x).IsInvertible :=
    Filter.Tendsto.eventually (hgp.fderiv_right (m := ∞) (by simp)).continuousAt
      hInv.eventually_nhds
  have hEv : ∀ᶠ x in 𝓝 p, x ∈ V ∧ (fderiv ℝ g x).IsInvertible := hVev.and hInvEv
  obtain ⟨U,hSub,hU,hpU⟩ := mem_nhds_iff.mp hEv
  obtain ⟨L,hL⟩ := hInv
  have hdL : HasFDerivAt g (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    rw [hL]
    exact (hgp.differentiableAt (by simp)).hasFDerivAt
  let q := hgp.toOpenPartialHomeomorph g hdL (by simp)
  let e := q.restr U
  have he : (e : ℝ × ℝ → ℝ × ℝ) = g := rfl
  have heSource : e.source = q.source ∩ U := q.restr_source' U hU
  have hSubset : e.source ⊆ V := by
    intro x hx
    exact (hSub (heSource ▸ hx).2).1
  have hp : p ∈ e.source := by
    rw [heSource]
    exact ⟨hgp.mem_toOpenPartialHomeomorph_source hdL (by simp),hpU⟩
  refine ⟨e,hp,hSubset,he,?_,?_⟩
  · rw [he]
    exact hg.mono hSubset
  · intro y hy
    have hySource := e.map_target hy
    have hyInv : (fderiv ℝ g (e.symm y)).IsInvertible :=
      (hSub (heSource ▸ hySource).2).2
    obtain ⟨Ly,hLy⟩ := hyInv
    have hgy : ContDiffAt ℝ ∞ e (e.symm y) := by
      rw [he]
      exact hg.contDiffAt (hV.mem_nhds (hSubset hySource))
    have hdy : HasFDerivAt e (Ly : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e.symm y) := by
      rw [hLy]
      rw [← he]
      exact (hgy.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy hdy hgy).contDiffWithinAt

/-- Actual linear coordinates of the existing Euclidean plane, without
changing any native surface atlas. -/
def planeCoordinateEquiv : Plane ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

theorem planeCoordinateEquiv_apply (x : Plane) :
    planeCoordinateEquiv x = (x 0,x 1) := rfl

theorem planeCoordinateEquiv_symm_normal :
    planeCoordinateEquiv.symm (0,1) = transverseBasis 1 := by
  apply planeCoordinateEquiv.injective
  rw [planeCoordinateEquiv.apply_symm_apply,planeCoordinateEquiv_apply]
  simp [transverseBasis]


/-- The actual normal differential expressed in the fixed product coordinates. -/
def transverseVerticalDerivative (h : Plane → ℝ) (uv : ℝ × ℝ) : ℝ :=
  fderiv ℝ h (planeCoordinateEquiv.symm uv) (transverseBasis 1)

theorem transverseVerticalDerivative_contDiff (h : Plane → ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (transverseVerticalDerivative h) := by
  have hd := (hh.fderiv_right (m := ∞) (by simp)).comp planeCoordinateEquiv.symm.contDiff
  exact hd.clm_apply (contDiff_const (c := transverseBasis 1))

/-- The vertical derivative of the actual equation is the original normal
Hessian, not an assumed scalar proxy for nondegeneracy. -/
theorem transverseVerticalDerivative_normal_fderiv (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (p : Plane) :
    fderiv ℝ (transverseVerticalDerivative h) (planeCoordinateEquiv p) (0,1) =
      fderiv ℝ (fderiv ℝ h) p (transverseBasis 1) (transverseBasis 1) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (m := ∞) (by simp)
  have hD0 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) p)
      (planeCoordinateEquiv.symm (planeCoordinateEquiv p)) := by
    simpa only [planeCoordinateEquiv.symm_apply_apply] using
      ((hd.differentiable (by simp)) p).hasFDerivAt
  have hD := hD0.comp (planeCoordinateEquiv p) planeCoordinateEquiv.symm.hasFDerivAt
  have hE := (ContinuousLinearMap.apply ℝ ℝ (transverseBasis 1)).hasFDerivAt.comp
    (planeCoordinateEquiv p) hD
  change fderiv ℝ
    ((ContinuousLinearMap.apply ℝ ℝ (transverseBasis 1)) ∘ fderiv ℝ h ∘ planeCoordinateEquiv.symm)
    (planeCoordinateEquiv p) (0,1) = _
  rw [hE.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    ContinuousLinearEquiv.coe_apply,planeCoordinateEquiv_symm_normal]

/-- A real implicit critical graph is generated from the actual original
normal Hessian. Its smoothness holds on a whole interval, not merely at
one point. -/
theorem exists_actual_transverse_critical_curve (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (p : Plane)
    (hVertical : fderiv ℝ h p (transverseBasis 1) = 0)
    (hNormal : fderiv ℝ (fderiv ℝ h) p
      (transverseBasis 1) (transverseBasis 1) ≠ 0) :
    ∃ (radius : ℝ) (ψ : ℝ → ℝ), 0 < radius ∧ ψ (p 0) = p 1 ∧
      ContDiffOn ℝ ∞ ψ (Ioo (p 0-radius) (p 0+radius)) ∧
      ∀ u ∈ Ioo (p 0-radius) (p 0+radius),
        fderiv ℝ h (planeCoordinateEquiv.symm (u,ψ u)) (transverseBasis 1) = 0 := by
  have hNonzero : fderiv ℝ (transverseVerticalDerivative h)
      (planeCoordinateEquiv p) (0,1) ≠ 0 := by
    rw [transverseVerticalDerivative_normal_fderiv h hh p]
    exact hNormal
  obtain ⟨radius,ψ,hRadius,hBase,hSmooth,hEquation⟩ := exists_smooth_implicit_scalar_curve
    (transverseVerticalDerivative h) (transverseVerticalDerivative_contDiff h hh)
    (planeCoordinateEquiv p) hNonzero
  simp only [planeCoordinateEquiv_apply] at hBase hSmooth hEquation
  have hZero : transverseVerticalDerivative h (planeCoordinateEquiv p) = 0 := by
    simpa only [transverseVerticalDerivative,planeCoordinateEquiv.symm_apply_apply] using hVertical
  refine ⟨radius,ψ,hRadius,hBase,hSmooth,?_⟩
  intro u hu
  exact (hEquation u hu).trans hZero

/-- The original native global extension also returns both actual derivative
jets, by equality of germs. No independent Hessian/nondegeneracy certificate
is supplied. -/
theorem exists_native_global_coordinate_germ_with_jets (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (p : SurfaceInterior S.carrier) :
    ∃ G : Plane → ℝ, ContDiff ℝ ∞ G ∧
      G =ᶠ[𝓝 (interiorChart p p)] coordinateFunction f p ∧
      fderiv ℝ G (interiorChart p p) = fderiv ℝ (coordinateFunction f p) (interiorChart p p) ∧
      fderiv ℝ (fderiv ℝ G) (interiorChart p p) = coordinateHessian f p p := by
  obtain ⟨G,hG,hEq⟩ := exists_native_global_coordinate_germ S f hf p
  exact ⟨G,hG,hEq,hEq.fderiv_eq,hEq.fderiv.fderiv_eq⟩


/-- The Taylor coefficient at the actual implicit curve, defined by the
existing compact integral of the original Hessian. -/
def transverseCurveTaylorCoefficient (h : Plane → ℝ) (ψ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * TauCeti.hessianAverage h
    (planeCoordinateEquiv.symm (u,ψ u)) (v • transverseBasis 1)
    (transverseBasis 1) (transverseBasis 1)

/-- The moving-base coefficient is smooth on the entire actual curve strip. -/
theorem transverseCurveTaylorCoefficient_contDiffOn (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (ψ : ℝ → ℝ) (I : Set ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ I) :
    ContDiffOn ℝ ∞ (fun uv : ℝ × ℝ => transverseCurveTaylorCoefficient h ψ uv.1 uv.2)
      (I ×ˢ (univ : Set ℝ)) := by
  have hψfst : ContDiffOn ℝ ∞ (fun uv : ℝ × ℝ => ψ uv.1) (I ×ˢ (univ : Set ℝ)) :=
    hψ.comp contDiffOn_fst (fun uv hu => hu.1)
  have hBase : ContDiffOn ℝ ∞ (fun uv : ℝ × ℝ =>
      planeCoordinateEquiv.symm (uv.1,ψ uv.1)) (I ×ˢ (univ : Set ℝ)) :=
    planeCoordinateEquiv.symm.contDiff.comp_contDiffOn (contDiffOn_fst.prodMk hψfst)
  have hDisp : ContDiffOn ℝ ∞ (fun uv : ℝ × ℝ => uv.2 • transverseBasis 1)
      (I ×ˢ (univ : Set ℝ)) := by fun_prop
  have hA := (contDiff_hessianAverage_joint h hh).comp_contDiffOn (hBase.prodMk hDisp)
  have hN := hA.clm_apply (contDiffOn_const (c := transverseBasis 1))
  have hNN := hN.clm_apply (contDiffOn_const (c := transverseBasis 1))
  exact contDiffOn_const.mul hNN

/-- Actual vanishing of the normal differential along the generated curve
gives the literal transverse quadratic identity. -/
theorem transverseCurveTaylorCoefficient_identity (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (ψ : ℝ → ℝ) (u v : ℝ)
    (hVertical : fderiv ℝ h (planeCoordinateEquiv.symm (u,ψ u)) (transverseBasis 1) = 0) :
    h (planeCoordinateEquiv.symm (u,ψ u)+v • transverseBasis 1) =
      h (planeCoordinateEquiv.symm (u,ψ u))+v^2 * transverseCurveTaylorCoefficient h ψ u v := by
  have hT := TauCeti.map_add_eq_add_hessianAverage (hh.of_le (by norm_num))
    (planeCoordinateEquiv.symm (u,ψ u)) (v • transverseBasis 1)
  simp only [map_smul,hVertical,smul_apply,smul_eq_mul,mul_zero,add_zero] at hT
  rw [hT,transverseCurveTaylorCoefficient]
  ring

/-- At the original base point the moving coefficient is precisely half
the actual original normal Hessian. -/
theorem transverseCurveTaylorCoefficient_at_base (h : Plane → ℝ) (ψ : ℝ → ℝ)
    (p : Plane) (hψ : ψ (p 0) = p 1) :
    transverseCurveTaylorCoefficient h ψ (p 0) 0 =
      (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ h) p (transverseBasis 1) (transverseBasis 1) := by
  have hBase : planeCoordinateEquiv.symm (p 0,ψ (p 0)) = p := by
    rw [hψ,← planeCoordinateEquiv_apply p,planeCoordinateEquiv.symm_apply_apply]
  simp only [transverseCurveTaylorCoefficient,zero_smul,TauCeti.hessianAverage_zero,hBase]


/-- The actual generated curve and original normal Hessian supply a genuine
open coefficient-sign neighbourhood. The smooth coefficient is constructed
by the compact Taylor integral. -/
theorem exists_signed_transverse_curve_coefficient (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (p : Plane)
    (hVertical : fderiv ℝ h p (transverseBasis 1) = 0)
    (hNormal : fderiv ℝ (fderiv ℝ h) p
      (transverseBasis 1) (transverseBasis 1) ≠ 0) :
    ∃ (radius : ℝ) (ψ : ℝ → ℝ) (quad : ℝ) (W : Set (ℝ × ℝ)),
      0 < radius ∧ ψ (p 0) = p 1 ∧
      ContDiffOn ℝ ∞ ψ (Ioo (p 0-radius) (p 0+radius)) ∧
      (∀ u ∈ Ioo (p 0-radius) (p 0+radius),
        fderiv ℝ h (planeCoordinateEquiv.symm (u,ψ u)) (transverseBasis 1) = 0) ∧
      |quad| = 1 ∧ IsOpen W ∧ (p 0,0) ∈ W ∧
      W ⊆ Ioo (p 0-radius) (p 0+radius) ×ˢ (univ : Set ℝ) ∧
      ContDiffOn ℝ ∞ (fun uv : ℝ × ℝ => transverseCurveTaylorCoefficient h ψ uv.1 uv.2) W ∧
      ∀ uv ∈ W, 0 < quad*transverseCurveTaylorCoefficient h ψ uv.1 uv.2 := by
  obtain ⟨radius,ψ,hRadius,hBase,hSmooth,hCritical⟩ :=
    exists_actual_transverse_critical_curve h hh p hVertical hNormal
  let I := Ioo (p 0-radius) (p 0+radius)
  let strip : Set (ℝ × ℝ) := I ×ˢ (univ : Set ℝ)
  let A : ℝ × ℝ → ℝ := fun uv => transverseCurveTaylorCoefficient h ψ uv.1 uv.2
  have hA : ContDiffOn ℝ ∞ A strip :=
    transverseCurveTaylorCoefficient_contDiffOn h hh ψ I hSmooth
  have hA0 : A (p 0,0) ≠ 0 := by
    rw [show A (p 0,0) = transverseCurveTaylorCoefficient h ψ (p 0) 0 from rfl,
      transverseCurveTaylorCoefficient_at_base h ψ p hBase]
    exact mul_ne_zero (by norm_num) hNormal
  have hSigned : ∃ quad : ℝ, |quad| = 1 ∧ 0 < quad*A (p 0,0) := by
    rcases lt_or_gt_of_ne hA0 with hNeg | hPos
    · exact ⟨-1,by norm_num,by nlinarith⟩
    · exact ⟨1,by norm_num,by simpa using hPos⟩
  obtain ⟨quad,hQuad,hPositive⟩ := hSigned
  let W : Set (ℝ × ℝ) := strip ∩ (fun uv => quad*A uv) ⁻¹' Ioi 0
  have hStrip : IsOpen strip := isOpen_Ioo.prod isOpen_univ
  have hW : IsOpen W :=
    (hA.continuousOn.const_mul quad).isOpen_inter_preimage hStrip isOpen_Ioi
  have hpW : (p 0,0) ∈ W :=
    ⟨⟨⟨by dsimp [I];linarith,by dsimp [I];linarith⟩,mem_univ _⟩,hPositive⟩
  refine ⟨radius,ψ,quad,W,hRadius,hBase,hSmooth,hCritical,hQuad,hW,hpW,
    inter_subset_left,hA.mono inter_subset_left,?_⟩
  intro uv huv
  exact huv.2

/-- Positive signed Taylor coefficient supplies the exact square identity. -/
theorem signed_transverse_square_identity (quad coefficient v : ℝ)
    (hQuad : |quad| = 1) (hPositive : 0 < quad*coefficient) :
    v^2*coefficient = quad*(v*Real.sqrt (quad*coefficient))^2 := by
  have hSquare : quad^2 = 1 := by
    rw [← sq_abs quad,hQuad]
    norm_num
  rw [mul_pow,Real.sq_sqrt (le_of_lt hPositive)]
  calc
    v^2*coefficient = v^2*(quad^2*coefficient) := by rw [hSquare];ring
    _ = quad*(v^2*(quad*coefficient)) := by ring

/-- Actual horizontal-preserving graph subtraction is an open partial
homeomorphism on the whole smooth curve strip. -/
def transverseCurveShift (ψ : ℝ → ℝ) (I : Set ℝ) (hI : IsOpen I)
    (hψ : ContDiffOn ℝ ∞ ψ I) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toPartialEquiv := {
    toFun x := (x.1,x.2-ψ x.1)
    invFun y := (y.1,y.2+ψ y.1)
    source := I ×ˢ (univ : Set ℝ)
    target := I ×ˢ (univ : Set ℝ)
    map_source' := fun _ hx => ⟨hx.1,mem_univ _⟩
    map_target' := fun _ hy => ⟨hy.1,mem_univ _⟩
    left_inv' := by
      intro x _
      apply Prod.ext
      · rfl
      · dsimp;ring
    right_inv' := by
      intro y _
      apply Prod.ext
      · rfl
      · dsimp;ring
  }
  open_source := hI.prod isOpen_univ
  open_target := hI.prod isOpen_univ
  continuousOn_toFun := by
    have hc : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => ψ x.1) (I ×ˢ (univ : Set ℝ)) :=
      hψ.comp contDiffOn_fst (fun x hx => hx.1)
    exact (contDiffOn_fst.prodMk (contDiffOn_snd.sub hc)).continuousOn
  continuousOn_invFun := by
    have hc : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => ψ x.1) (I ×ˢ (univ : Set ℝ)) :=
      hψ.comp contDiffOn_fst (fun x hx => hx.1)
    exact (contDiffOn_fst.prodMk (contDiffOn_snd.add hc)).continuousOn

theorem transverseCurveShift_contDiffOn (ψ : ℝ → ℝ) (I : Set ℝ) (hI : IsOpen I)
    (hψ : ContDiffOn ℝ ∞ ψ I) :
    ContDiffOn ℝ ∞ (transverseCurveShift ψ I hI hψ)
      (transverseCurveShift ψ I hI hψ).source := by
  have hc : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => ψ x.1) (I ×ˢ (univ : Set ℝ)) :=
    hψ.comp contDiffOn_fst (fun x hx => hx.1)
  exact contDiffOn_fst.prodMk (contDiffOn_snd.sub hc)

theorem transverseCurveShift_symm_contDiffOn (ψ : ℝ → ℝ) (I : Set ℝ) (hI : IsOpen I)
    (hψ : ContDiffOn ℝ ∞ ψ I) :
    ContDiffOn ℝ ∞ (transverseCurveShift ψ I hI hψ).symm
      (transverseCurveShift ψ I hI hψ).target := by
  have hc : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => ψ x.1) (I ×ˢ (univ : Set ℝ)) :=
    hψ.comp contDiffOn_fst (fun x hx => hx.1)
  exact contDiffOn_fst.prodMk (contDiffOn_snd.add hc)


/-- The literal signed square-root normalization preserves the horizontal
coordinate. -/
def transverseSquareRootMap (quad : ℝ) (A : ℝ × ℝ → ℝ) (uv : ℝ × ℝ) : ℝ × ℝ :=
  (uv.1,uv.2*Real.sqrt (quad*A uv))

/-- Positivity of the actual Taylor coefficient yields a constructed local
OPH whose two directions are smooth on every source/target point. -/
theorem exists_transverse_squareRoot_inverse (quad : ℝ) (A : ℝ × ℝ → ℝ)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W)
    (hPositive : ∀ uv ∈ W, 0 < quad*A uv) (u : ℝ) (hBase : (u,0) ∈ W) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (u,0) ∈ e.source ∧ e.source ⊆ W ∧
      (e : ℝ × ℝ → ℝ × ℝ) = transverseSquareRootMap quad A ∧
      e (u,0) = (u,0) ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let F : ℝ × ℝ → ℝ := fun uv => Real.sqrt (quad*A uv)
  have hF : ContDiffOn ℝ ∞ F W :=
    (contDiffOn_const.mul hA).sqrt (fun uv huv => ne_of_gt (hPositive uv huv))
  have hMap : ContDiffOn ℝ ∞ (transverseSquareRootMap quad A) W :=
    contDiffOn_fst.prodMk (contDiffOn_snd.mul hF)
  have hFAt : ContDiffAt ℝ ∞ F (u,0) := hF.contDiffAt (hW.mem_nhds hBase)
  let c := Real.sqrt (quad*A (u,0))
  have hc : 0 < c := Real.sqrt_pos.mpr (hPositive (u,0) hBase)
  have hDS := hasFDerivAt_snd.mul (hFAt.differentiableAt (by simp)).hasFDerivAt
  have hDM := hasFDerivAt_fst.prodMk hDS
  let L := scalarProductTriangularEquiv 0 c (ne_of_gt hc)
  have hL : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      fderiv ℝ (transverseSquareRootMap quad A) (u,0) := by
    change (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      fderiv ℝ (fun uv : ℝ × ℝ => (uv.1,((Prod.snd : ℝ × ℝ → ℝ) * F) uv)) (u,0)
    rw [hDM.fderiv]
    apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    · change 0*z.1+c*z.2 =
        ((0 : ℝ) • fderiv ℝ F (u,0)+F (u,0) • ContinuousLinearMap.snd ℝ ℝ ℝ) z
      simp [c,F]
  obtain ⟨e,hp,hSubset,he,hSmooth,hInverse⟩ :=
    exists_smooth_local_product_inverse_on_open (transverseSquareRootMap quad A)
      W hW hMap (u,0) hBase ⟨L,hL⟩
  refine ⟨e,hp,hSubset,he,?_,hSmooth,hInverse⟩
  rw [he]
  simp [transverseSquareRootMap]


/-- Actual original-native criticality and the genuine original normal
Hessian discharge all scalar inputs of the curve/sign construction. -/
theorem exists_native_signed_transverse_curve (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (p : SurfaceInterior S.carrier) (hCritical : IsCritical f (p : S.carrier))
    (hNormal : coordinateHessian f p p (transverseBasis 1) (transverseBasis 1) ≠ 0) :
    ∃ (G : Plane → ℝ) (radius : ℝ) (ψ : ℝ → ℝ) (quad : ℝ) (W : Set (ℝ × ℝ)),
      ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 (interiorChart p p)] coordinateFunction f p ∧
      0 < radius ∧ ψ ((interiorChart p p) 0) = (interiorChart p p) 1 ∧
      ContDiffOn ℝ ∞ ψ (Ioo ((interiorChart p p) 0-radius) ((interiorChart p p) 0+radius)) ∧
      (∀ u ∈ Ioo ((interiorChart p p) 0-radius) ((interiorChart p p) 0+radius),
        fderiv ℝ G (planeCoordinateEquiv.symm (u,ψ u)) (transverseBasis 1) = 0) ∧
      |quad| = 1 ∧ IsOpen W ∧ ((interiorChart p p) 0,0) ∈ W ∧
      W ⊆ Ioo ((interiorChart p p) 0-radius) ((interiorChart p p) 0+radius) ×ˢ (univ : Set ℝ) ∧
      ContDiffOn ℝ ∞ (fun uv : ℝ × ℝ => transverseCurveTaylorCoefficient G ψ uv.1 uv.2) W ∧
      ∀ uv ∈ W, 0 < quad*transverseCurveTaylorCoefficient G ψ uv.1 uv.2 := by
  obtain ⟨G,hG,hGerm,hFirst,hSecond⟩ := exists_native_global_coordinate_germ_with_jets S f hf p
  have hPreferred := (preferred_coordinateCritical_iff hf p).mpr hCritical
  have hVertical : fderiv ℝ G (interiorChart p p) (transverseBasis 1) = 0 := by
    rw [hFirst,hPreferred]
    rfl
  have hGNormal : fderiv ℝ (fderiv ℝ G) (interiorChart p p)
      (transverseBasis 1) (transverseBasis 1) ≠ 0 := by
    rw [hSecond]
    exact hNormal
  obtain ⟨radius,ψ,quad,W,hRest⟩ :=
    exists_signed_transverse_curve_coefficient G hG (interiorChart p p) hVertical hGNormal
  exact ⟨G,radius,ψ,quad,W,hG,hGerm,hRest⟩


/-- A constructed smooth local inverse can be restricted to an actual
whole target rectangle. The inverse source is restricted before symmetrizing,
so the entire rectangle is covered. -/
theorem exists_smooth_product_target_rectangle
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (p : ℝ × ℝ) (u : ℝ)
    (hp : p ∈ e.source) (hValue : e p = (u,0))
    (hSmooth : ContDiffOn ℝ ∞ e e.source) (hInverse : ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ (radius : ℝ) (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      0 < radius ∧ p ∈ d.source ∧ d.source ⊆ e.source ∧
      d.target = {y : ℝ × ℝ | |y.1-u| < radius ∧ |y.2| < radius} ∧
      (d : ℝ × ℝ → ℝ × ℝ) = e ∧ (d.symm : ℝ × ℝ → ℝ × ℝ) = e.symm ∧
      ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  have hy : (u,0) ∈ e.target := hValue ▸ e.map_source hp
  obtain ⟨radius,hRadius,hBall⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hy)
  let box : Set (ℝ × ℝ) := {y | |y.1-u| < radius ∧ |y.2| < radius}
  have hBox : IsOpen box :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hBoxSubset : box ⊆ e.target := by
    intro y hyBox
    apply hBall
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]
    exact max_lt_iff.mpr hyBox
  let d := (e.symm.restrOpen box hBox).symm
  have he : (d : ℝ × ℝ → ℝ × ℝ) = e := rfl
  have heInverse : (d.symm : ℝ × ℝ → ℝ × ℝ) = e.symm := rfl
  have hTarget : d.target = box := by
    change e.target ∩ box = box
    exact inter_eq_right.mpr hBoxSubset
  have hyD : (u,0) ∈ d.target := by
    rw [hTarget]
    exact ⟨by simpa using hRadius,by simpa using hRadius⟩
  have hInversePoint : d.symm (u,0) = p := by
    rw [heInverse,← hValue]
    exact e.left_inv hp
  have hpD : p ∈ d.source := hInversePoint ▸ d.map_target hyD
  have hSubset : d.source ⊆ e.source := by
    intro x hx
    have hySource := d.map_source hx
    rw [hTarget] at hySource
    change e x ∈ box at hySource
    have hLeft := d.left_inv hx
    change e.symm (e x) = x at hLeft
    exact hLeft ▸ e.map_target (hBoxSubset hySource)
  refine ⟨radius,d,hRadius,hpD,hSubset,hTarget,he,heInverse,?_,?_⟩
  · rw [he]
    exact hSmooth.mono hSubset
  · rw [heInverse]
    exact hInverse.mono (by rw [hTarget];exact hBoxSubset)


/-- Literal reconstruction after subtracting the actual curve height. -/
theorem planeCoordinateEquiv_symm_shift (x : ℝ × ℝ) (a : ℝ) :
    planeCoordinateEquiv.symm x = planeCoordinateEquiv.symm (x.1,a)+
      (x.2-a) • transverseBasis 1 := by
  apply planeCoordinateEquiv.injective
  have hNormal : planeCoordinateEquiv (transverseBasis 1) = (0,1) := by
    rw [← planeCoordinateEquiv_symm_normal,planeCoordinateEquiv.apply_symm_apply]
  rw [map_add,map_smul,planeCoordinateEquiv.apply_symm_apply,
    planeCoordinateEquiv.apply_symm_apply,hNormal]
  apply Prod.ext
  · simp
  · change x.2=a+(x.2-a)*1
    ring

/-- The curve, signed coefficient and square-root inverse compose to a real
horizontal-preserving local normal form. The inputs are only the actual
function and its real vertical first/second derivatives. -/
theorem exists_product_transverse_normal_model (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (p : Plane)
    (hVertical : fderiv ℝ h p (transverseBasis 1) = 0)
    (hNormal : fderiv ℝ (fderiv ℝ h) p
      (transverseBasis 1) (transverseBasis 1) ≠ 0) :
    ∃ (quad : ℝ) (ψ : ℝ → ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      |quad| = 1 ∧ planeCoordinateEquiv p ∈ e.source ∧
      e (planeCoordinateEquiv p) = (p 0,0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, (e x).1 = x.1 ∧
        h (planeCoordinateEquiv.symm x) = h (planeCoordinateEquiv.symm (x.1,ψ x.1))+
          quad*((e x).2)^2) ∧
      (∀ x ∈ e.source, (e x).2 = 0 → x.2 = ψ x.1) := by
  obtain ⟨radius,ψ,quad,W,hRadius,hBase,hψ,hCritical,hQuad,hW,hpW,hWSubset,hA,hPositive⟩ :=
    exists_signed_transverse_curve_coefficient h hh p hVertical hNormal
  let I := Ioo (p 0-radius) (p 0+radius)
  let A : ℝ × ℝ → ℝ := fun uv => transverseCurveTaylorCoefficient h ψ uv.1 uv.2
  obtain ⟨a,hpa,haSubset,ha,haValue,haSmooth,haInverse⟩ :=
    exists_transverse_squareRoot_inverse quad A W hW hA hPositive (p 0) hpW
  let s := transverseCurveShift ψ I isOpen_Ioo hψ
  let e := s.trans a
  have heSource : e.source = s.source ∩ s ⁻¹' a.source := s.trans_source a
  have heTarget : e.target = a.target ∩ a.symm ⁻¹' s.target := s.trans_target a
  have hsPoint : s (planeCoordinateEquiv p) = (p 0,0) := by
    rw [planeCoordinateEquiv_apply]
    change (p 0,p 1-ψ (p 0)) = (p 0,0)
    rw [hBase,sub_self]
  have hpS : planeCoordinateEquiv p ∈ s.source := by
    change (planeCoordinateEquiv p).1 ∈ I ∧ (planeCoordinateEquiv p).2 ∈ (univ : Set ℝ)
    rw [planeCoordinateEquiv_apply]
    exact ⟨⟨by dsimp [I];linarith,by dsimp [I];linarith⟩,mem_univ _⟩
  have hpE : planeCoordinateEquiv p ∈ e.source := by
    rw [heSource]
    exact ⟨hpS,by change s (planeCoordinateEquiv p) ∈ a.source;rw [hsPoint];exact hpa⟩
  have hsMaps : MapsTo s e.source a.source := fun _ hx => (heSource ▸ hx).2
  have hsSubset : e.source ⊆ s.source := fun _ hx => (heSource ▸ hx).1
  have haMaps : MapsTo a.symm e.target s.target := fun _ hy => (heTarget ▸ hy).2
  have haTargetSubset : e.target ⊆ a.target := fun _ hy => (heTarget ▸ hy).1
  have heSmooth : ContDiffOn ℝ ∞ e e.source := by
    change ContDiffOn ℝ ∞ (a ∘ s) e.source
    exact haSmooth.comp ((transverseCurveShift_contDiffOn ψ I isOpen_Ioo hψ).mono hsSubset) hsMaps
  have heInverse : ContDiffOn ℝ ∞ e.symm e.target := by
    change ContDiffOn ℝ ∞ (s.symm ∘ a.symm) e.target
    exact (transverseCurveShift_symm_contDiffOn ψ I isOpen_Ioo hψ).comp
      (haInverse.mono haTargetSubset) haMaps
  have hPoint : e (planeCoordinateEquiv p) = (p 0,0) := by
    change a (s (planeCoordinateEquiv p)) = (p 0,0)
    rw [hsPoint,haValue]
  have hCoordinate : ∀ x ∈ e.source, e x =
      (x.1,(x.2-ψ x.1)*Real.sqrt (quad*A (s x))) := by
    intro x _
    change a (s x) = _
    rw [ha]
    rfl
  have hPositiveAt : ∀ x ∈ e.source, 0 < quad*A (s x) := by
    intro x hx
    exact hPositive (s x) (haSubset (hsMaps hx))
  refine ⟨quad,ψ,e,hQuad,hpE,hPoint,heSmooth,heInverse,?_,?_⟩
  · intro x hx
    have hCoord := hCoordinate x hx
    refine ⟨by rw [hCoord],?_⟩
    have hxI : x.1 ∈ I := (hsSubset hx).1
    have hTaylor := transverseCurveTaylorCoefficient_identity h hh ψ x.1 (x.2-ψ x.1)
      (hCritical x.1 hxI)
    rw [← planeCoordinateEquiv_symm_shift x (ψ x.1)] at hTaylor
    calc
      h (planeCoordinateEquiv.symm x) = h (planeCoordinateEquiv.symm (x.1,ψ x.1))+
          (x.2-ψ x.1)^2*A (s x) := hTaylor
      _ = h (planeCoordinateEquiv.symm (x.1,ψ x.1))+quad*((e x).2)^2 := by
        rw [signed_transverse_square_identity quad (A (s x)) (x.2-ψ x.1) hQuad
          (hPositiveAt x hx),hCoord]
  · intro x hx hZero
    have hMul : (x.2-ψ x.1)*Real.sqrt (quad*A (s x)) = 0 := by
      simpa only [hCoordinate x hx] using hZero
    have hSqrt : Real.sqrt (quad*A (s x)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hPositiveAt x hx))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right hSqrt)


/-- The constructed transverse model covers a whole rectangle, and its zero
axis is the actual generated critical curve, expressed using the genuine inverse. -/
theorem exists_product_transverse_normal_form (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (p : Plane)
    (hVertical : fderiv ℝ h p (transverseBasis 1) = 0)
    (hNormal : fderiv ℝ (fderiv ℝ h) p
      (transverseBasis 1) (transverseBasis 1) ≠ 0) :
    ∃ (quad radius : ℝ) (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      |quad| = 1 ∧ 0 < radius ∧ planeCoordinateEquiv p ∈ d.source ∧
      d (planeCoordinateEquiv p) = (p 0,0) ∧
      d.target = {y : ℝ × ℝ | |y.1-p 0| < radius ∧ |y.2| < radius} ∧
      ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target ∧
      (∀ x ∈ d.source, (d x).1 = x.1 ∧
        h (planeCoordinateEquiv.symm x) =
          h (planeCoordinateEquiv.symm (d.symm (x.1,0)))+quad*((d x).2)^2) := by
  obtain ⟨quad,ψ,e,hQuad,hp,hValue,hSmooth,hInverse,hModel,hAxis⟩ :=
    exists_product_transverse_normal_model h hh p hVertical hNormal
  obtain ⟨radius,d,hRadius,hpD,hSubset,hTarget,he,heInverse,hdSmooth,hdInverse⟩ :=
    exists_smooth_product_target_rectangle e (planeCoordinateEquiv p) (p 0)
      hp hValue hSmooth hInverse
  refine ⟨quad,radius,d,hQuad,hRadius,hpD,?_,hTarget,hdSmooth,hdInverse,?_⟩
  · rw [he]
    exact hValue
  · intro x hx
    obtain ⟨hFirst,hEnergy⟩ := hModel x (hSubset hx)
    have hdFirst : (d x).1 = x.1 := by rw [he];exact hFirst
    have hy : (x.1,0) ∈ d.target := by
      have hxTarget := d.map_source hx
      rw [hTarget] at hxTarget ⊢
      exact ⟨by simpa only [hdFirst] using hxTarget.1,by simpa using hRadius⟩
    let z := d.symm (x.1,0)
    have hz : z ∈ d.source := d.map_target hy
    have hzValue : d z = (x.1,0) := d.right_inv hy
    have heValue : e z = (x.1,0) := by rw [← he];exact hzValue
    have hzFirst : z.1 = x.1 := by
      have h := (hModel z (hSubset hz)).1
      rw [heValue] at h
      exact h.symm
    have hzSecond : z.2 = ψ z.1 :=
      hAxis z (hSubset hz) (by rw [heValue])
    have hzPair : z = (x.1,ψ x.1) := Prod.ext hzFirst (hzFirst ▸ hzSecond)
    refine ⟨hdFirst,?_⟩
    change h (planeCoordinateEquiv.symm x) = h (planeCoordinateEquiv.symm z)+_
    rw [hzPair,he]
    exact hEnergy


/-- Conjugation uses the fixed Euclidean/product equivalence. No atlas is chosen. -/
def planeProductConjugate (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    OpenPartialHomeomorph Plane Plane :=
  planeCoordinateEquiv.toHomeomorph.transOpenPartialHomeomorph
    (planeCoordinateEquiv.toHomeomorph.transOpenPartialHomeomorph d.symm).symm

theorem planeProductConjugate_source (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    (planeProductConjugate d).source = planeCoordinateEquiv ⁻¹' d.source := rfl

theorem planeProductConjugate_target (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    (planeProductConjugate d).target = planeCoordinateEquiv ⁻¹' d.target := rfl

theorem planeProductConjugate_apply (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (x : Plane) :
    planeProductConjugate d x = planeCoordinateEquiv.symm (d (planeCoordinateEquiv x)) := rfl

theorem planeProductConjugate_symm_apply (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (x : Plane) :
    (planeProductConjugate d).symm x = planeCoordinateEquiv.symm (d.symm (planeCoordinateEquiv x)) := rfl

theorem planeProductConjugate_contDiffOn (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hd : ContDiffOn ℝ ∞ d d.source) :
    ContDiffOn ℝ ∞ (planeProductConjugate d) (planeProductConjugate d).source := by
  have hIn : ContDiffOn ℝ ∞ planeCoordinateEquiv
      (planeCoordinateEquiv ⁻¹' d.source) := planeCoordinateEquiv.contDiff.contDiffOn
  have hOut : ContDiffOn ℝ ∞ planeCoordinateEquiv.symm (univ : Set (ℝ × ℝ)) :=
    planeCoordinateEquiv.symm.contDiff.contDiffOn
  exact hOut.comp (hd.comp hIn (fun _ hx => hx)) (fun _ _ => mem_univ _)

theorem planeProductConjugate_symm_contDiffOn (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hd : ContDiffOn ℝ ∞ d.symm d.target) :
    ContDiffOn ℝ ∞ (planeProductConjugate d).symm (planeProductConjugate d).target := by
  have hIn : ContDiffOn ℝ ∞ planeCoordinateEquiv
      (planeCoordinateEquiv ⁻¹' d.target) := planeCoordinateEquiv.contDiff.contDiffOn
  have hOut : ContDiffOn ℝ ∞ planeCoordinateEquiv.symm (univ : Set (ℝ × ℝ)) :=
    planeCoordinateEquiv.symm.contDiff.contDiffOn
  exact hOut.comp (hd.comp hIn (fun _ hx => hx)) (fun _ _ => mem_univ _)

/-- The fixed planar zero axis is the literal Euclidean coordinate vector. -/
theorem planeCoordinateEquiv_symm_axis (u : ℝ) :
    planeCoordinateEquiv.symm (u,0) = EuclideanSpace.single 0 u := by
  apply planeCoordinateEquiv.injective
  rw [planeCoordinateEquiv.apply_symm_apply,planeCoordinateEquiv_apply]
  simp

/-- An actual scalar function, its first derivative and a genuine nonzero normal
Hessian generate a whole-rectangle planar OPH, smooth in both directions,
and the exact transverse quadratic identity using its actual inverse axis. -/
theorem exists_local_transverse_normal_form (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (p : Plane)
    (hVertical : fderiv ℝ h p (transverseBasis 1) = 0)
    (hNormal : fderiv ℝ (fderiv ℝ h) p
      (transverseBasis 1) (transverseBasis 1) ≠ 0) :
    ∃ (quad radius : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      |quad| = 1 ∧ 0 < radius ∧ p ∈ e.source ∧
      e p = EuclideanSpace.single 0 (p 0) ∧
      e.target = {y : Plane | |y 0-p 0| < radius ∧ |y 1| < radius} ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, e x 0 = x 0 ∧
        h x = h (e.symm (EuclideanSpace.single 0 (x 0)))+quad*(e x 1)^2) := by
  obtain ⟨quad,radius,d,hQuad,hRadius,hp,hValue,hTarget,hSmooth,hInverse,hModel⟩ :=
    exists_product_transverse_normal_form h hh p hVertical hNormal
  let e := planeProductConjugate d
  have heTarget : e.target = {y : Plane | |y 0-p 0| < radius ∧ |y 1| < radius} := by
    rw [planeProductConjugate_target,hTarget]
    rfl
  have hePoint : e p = EuclideanSpace.single 0 (p 0) := by
    rw [planeProductConjugate_apply,hValue,planeCoordinateEquiv_symm_axis]
  refine ⟨quad,radius,e,hQuad,hRadius,hp,hePoint,heTarget,
    planeProductConjugate_contDiffOn d hSmooth,
    planeProductConjugate_symm_contDiffOn d hInverse,?_⟩
  intro x hx
  obtain ⟨hFirst,hEnergy⟩ := hModel (planeCoordinateEquiv x) hx
  have hCoordinates : planeCoordinateEquiv (e x) = d (planeCoordinateEquiv x) := by
    rw [planeProductConjugate_apply,planeCoordinateEquiv.apply_symm_apply]
  have hZeroCoordinates : planeCoordinateEquiv (EuclideanSpace.single 0 (x 0)) = (x 0,0) := by
    rw [← planeCoordinateEquiv_symm_axis,planeCoordinateEquiv.apply_symm_apply]
  have hInverseAxis : e.symm (EuclideanSpace.single 0 (x 0)) =
      planeCoordinateEquiv.symm (d.symm ((planeCoordinateEquiv x).1,0)) := by
    rw [planeProductConjugate_symm_apply,hZeroCoordinates]
    rfl
  refine ⟨?_,?_⟩
  · change (planeCoordinateEquiv (e x)).1 = (planeCoordinateEquiv x).1
    rw [hCoordinates]
    exact hFirst
  · rw [hInverseAxis]
    have hSecond := congr_arg (fun z : ℝ × ℝ => z.2) hCoordinates
    change e x 1 = (d (planeCoordinateEquiv x)).2 at hSecond
    rw [hSecond]
    simpa only [planeCoordinateEquiv.symm_apply_apply] using hEnergy


/-- Restrict the actual source before choosing the whole target rectangle.
Both smooth directions and literal functions are retained. -/
theorem exists_smooth_product_target_rectangle_in_source
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (p : ℝ × ℝ) (u : ℝ)
    (hp : p ∈ e.source) (hValue : e p = (u,0))
    (hSmooth : ContDiffOn ℝ ∞ e e.source) (hInverse : ContDiffOn ℝ ∞ e.symm e.target)
    (V : Set (ℝ × ℝ)) (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ (radius : ℝ) (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      0 < radius ∧ p ∈ d.source ∧ d.source ⊆ e.source ∧ d.source ⊆ V ∧
      d.target = {y : ℝ × ℝ | |y.1-u| < radius ∧ |y.2| < radius} ∧
      (d : ℝ × ℝ → ℝ × ℝ) = e ∧ (d.symm : ℝ × ℝ → ℝ × ℝ) = e.symm ∧
      ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  let a := e.restrOpen V hV
  have hpA : p ∈ a.source := ⟨hp,hpV⟩
  have haSmooth : ContDiffOn ℝ ∞ a a.source := hSmooth.mono inter_subset_left
  have haInverse : ContDiffOn ℝ ∞ a.symm a.target := hInverse.mono inter_subset_left
  obtain ⟨radius,d,hRadius,hpD,hSubset,hTarget,he,heInverse,hdSmooth,hdInverse⟩ :=
    exists_smooth_product_target_rectangle a p u hpA hValue haSmooth haInverse
  exact ⟨radius,d,hRadius,hpD,
    fun x hx => (hSubset hx).1,fun x hx => (hSubset hx).2,
    hTarget,he,heInverse,hdSmooth,hdInverse⟩

/-- The actual generated normal model may be kept inside any prescribed
original open neighbourhood, while still covering a whole target rectangle. -/
theorem exists_product_transverse_normal_form_in_open (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (p : Plane)
    (hVertical : fderiv ℝ h p (transverseBasis 1) = 0)
    (hNormal : fderiv ℝ (fderiv ℝ h) p
      (transverseBasis 1) (transverseBasis 1) ≠ 0)
    (V : Set Plane) (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ (quad radius : ℝ) (d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      |quad| = 1 ∧ 0 < radius ∧ planeCoordinateEquiv p ∈ d.source ∧
      d.source ⊆ planeCoordinateEquiv.symm ⁻¹' V ∧
      d (planeCoordinateEquiv p) = (p 0,0) ∧
      d.target = {y : ℝ × ℝ | |y.1-p 0| < radius ∧ |y.2| < radius} ∧
      ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target ∧
      (∀ x ∈ d.source, (d x).1 = x.1 ∧
        h (planeCoordinateEquiv.symm x) =
          h (planeCoordinateEquiv.symm (d.symm (x.1,0)))+quad*((d x).2)^2) := by
  obtain ⟨quad,ψ,e,hQuad,hp,hValue,hSmooth,hInverse,hModel,hAxis⟩ :=
    exists_product_transverse_normal_model h hh p hVertical hNormal
  have hOpen : IsOpen (planeCoordinateEquiv.symm ⁻¹' V) :=
    hV.preimage planeCoordinateEquiv.symm.continuous
  have hpOpen : planeCoordinateEquiv p ∈ planeCoordinateEquiv.symm ⁻¹' V := by
    simpa only [mem_preimage,planeCoordinateEquiv.symm_apply_apply] using hpV
  obtain ⟨radius,d,hRadius,hpD,hSubset,hVSubset,hTarget,he,heInverse,hdSmooth,hdInverse⟩ :=
    exists_smooth_product_target_rectangle_in_source e (planeCoordinateEquiv p) (p 0)
      hp hValue hSmooth hInverse (planeCoordinateEquiv.symm ⁻¹' V) hOpen hpOpen
  refine ⟨quad,radius,d,hQuad,hRadius,hpD,hVSubset,?_,hTarget,hdSmooth,hdInverse,?_⟩
  · rw [he]
    exact hValue
  · intro x hx
    obtain ⟨hFirst,hEnergy⟩ := hModel x (hSubset hx)
    have hdFirst : (d x).1 = x.1 := by rw [he];exact hFirst
    have hy : (x.1,0) ∈ d.target := by
      have hxTarget := d.map_source hx
      rw [hTarget] at hxTarget ⊢
      exact ⟨by simpa only [hdFirst] using hxTarget.1,by simpa using hRadius⟩
    let z := d.symm (x.1,0)
    have hz : z ∈ d.source := d.map_target hy
    have hzValue : d z = (x.1,0) := d.right_inv hy
    have heValue : e z = (x.1,0) := by rw [← he];exact hzValue
    have hzFirst : z.1 = x.1 := by
      have h := (hModel z (hSubset hz)).1
      rw [heValue] at h
      exact h.symm
    have hzSecond : z.2 = ψ z.1 :=
      hAxis z (hSubset hz) (by rw [heValue])
    have hzPair : z = (x.1,ψ x.1) := Prod.ext hzFirst (hzFirst ▸ hzSecond)
    refine ⟨hdFirst,?_⟩
    change h (planeCoordinateEquiv.symm x) = h (planeCoordinateEquiv.symm z)+_
    rw [hzPair,he]
    exact hEnergy

/-- The whole rectangle normal form is proved for the actual original native
coordinate function. The global extension is used only internally, and both
points in the exact energy identity remain inside its original same-germ set. -/
theorem exists_native_local_transverse_normal_form (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (p : SurfaceInterior S.carrier) (hCritical : IsCritical f (p : S.carrier))
    (hNormal : coordinateHessian f p p (transverseBasis 1) (transverseBasis 1) ≠ 0) :
    ∃ (quad radius : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      |quad| = 1 ∧ 0 < radius ∧ interiorChart p p ∈ e.source ∧
      e.source ⊆ (interiorChart p).target ∧
      e (interiorChart p p) = EuclideanSpace.single 0 ((interiorChart p p) 0) ∧
      e.target = {y : Plane | |y 0-(interiorChart p p) 0| < radius ∧ |y 1| < radius} ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, e x 0 = x 0 ∧
        coordinateFunction f p x =
          coordinateFunction f p (e.symm (EuclideanSpace.single 0 (x 0)))+quad*(e x 1)^2) := by
  obtain ⟨G,hG,hGerm,hFirst,hSecond⟩ := exists_native_global_coordinate_germ_with_jets S f hf p
  have hPreferred := (preferred_coordinateCritical_iff hf p).mpr hCritical
  have hVertical : fderiv ℝ G (interiorChart p p) (transverseBasis 1) = 0 := by
    rw [hFirst,hPreferred]
    rfl
  have hGNormal : fderiv ℝ (fderiv ℝ G) (interiorChart p p)
      (transverseBasis 1) (transverseBasis 1) ≠ 0 := by
    rw [hSecond]
    exact hNormal
  obtain ⟨U,hU,hOpenU,hpU⟩ := mem_nhds_iff.mp hGerm
  let V := U ∩ (interiorChart p).target
  have hV : IsOpen V := hOpenU.inter (interiorChart p).open_target
  have hpV : interiorChart p p ∈ V :=
    ⟨hpU,(interiorChart p).map_source (mem_chart_source Plane p)⟩
  have hEqual : ∀ x ∈ V, G x = coordinateFunction f p x := fun x hx => hU hx.1
  obtain ⟨quad,radius,d,hQuad,hRadius,hp,hSubset,hValue,hTarget,hSmooth,hInverse,hModel⟩ :=
    exists_product_transverse_normal_form_in_open G hG (interiorChart p p)
      hVertical hGNormal V hV hpV
  let e := planeProductConjugate d
  have heTarget : e.target = {y : Plane |
      |y 0-(interiorChart p p) 0| < radius ∧ |y 1| < radius} := by
    rw [planeProductConjugate_target,hTarget]
    rfl
  have heSubset : e.source ⊆ V := by
    intro x hx
    have h := hSubset hx
    change planeCoordinateEquiv.symm (planeCoordinateEquiv x) ∈ V at h
    simpa only [planeCoordinateEquiv.symm_apply_apply] using h
  have hePoint : e (interiorChart p p) =
      EuclideanSpace.single 0 ((interiorChart p p) 0) := by
    rw [planeProductConjugate_apply,hValue,planeCoordinateEquiv_symm_axis]
  refine ⟨quad,radius,e,hQuad,hRadius,hp,fun x hx => (heSubset hx).2,hePoint,heTarget,
    planeProductConjugate_contDiffOn d hSmooth,
    planeProductConjugate_symm_contDiffOn d hInverse,?_⟩
  intro x hx
  obtain ⟨hFirstCoordinate,hEnergy⟩ := hModel (planeCoordinateEquiv x) hx
  have hCoordinates : planeCoordinateEquiv (e x) = d (planeCoordinateEquiv x) := by
    rw [planeProductConjugate_apply,planeCoordinateEquiv.apply_symm_apply]
  have hHorizontal : e x 0 = x 0 := by
    change (planeCoordinateEquiv (e x)).1 = (planeCoordinateEquiv x).1
    rw [hCoordinates]
    exact hFirstCoordinate
  have hZeroCoordinates : planeCoordinateEquiv (EuclideanSpace.single 0 (x 0)) = (x 0,0) := by
    rw [← planeCoordinateEquiv_symm_axis,planeCoordinateEquiv.apply_symm_apply]
  have hInverseAxis : e.symm (EuclideanSpace.single 0 (x 0)) =
      planeCoordinateEquiv.symm (d.symm ((planeCoordinateEquiv x).1,0)) := by
    rw [planeProductConjugate_symm_apply,hZeroCoordinates]
    rfl
  have hSecondCoordinate := congr_arg (fun z : ℝ × ℝ => z.2) hCoordinates
  change e x 1 = (d (planeCoordinateEquiv x)).2 at hSecondCoordinate
  have hAxisTarget : EuclideanSpace.single 0 (x 0) ∈ e.target := by
    have hxTarget := e.map_source hx
    rw [heTarget] at hxTarget ⊢
    simpa using
      (show |x 0-(interiorChart p p) 0| < radius ∧ (0 : ℝ) < radius from
        ⟨by simpa only [hHorizontal] using hxTarget.1,hRadius⟩)
  have hAxisSource := e.map_target hAxisTarget
  have hEnergyG : G x = G (e.symm (EuclideanSpace.single 0 (x 0)))+quad*(e x 1)^2 := by
    rw [hInverseAxis,hSecondCoordinate]
    simpa only [planeCoordinateEquiv.symm_apply_apply] using hEnergy
  refine ⟨hHorizontal,?_⟩
  rw [← hEqual x (heSubset hx),← hEqual _ (heSubset hAxisSource)]
  exact hEnergyG


/-- The literal Euclidean zero-axis parameter is globally smooth. -/
theorem contDiff_planar_zero_axis :
    ContDiff ℝ ∞ (fun s : ℝ => (EuclideanSpace.single 0 s : Plane)) := by
  have hPair : ContDiff ℝ ∞ (fun s : ℝ => (s,(0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  simpa only [Function.comp_def,planeCoordinateEquiv_symm_axis] using
    planeCoordinateEquiv.symm.contDiff.comp hPair

/-- The full inverse axis is smooth on the entire actual target interval. -/
theorem transverse_inverse_axis_contDiffOn (e : OpenPartialHomeomorph Plane Plane)
    (center radius : ℝ) (hRadius : 0 < radius)
    (hTarget : e.target = {y : Plane | |y 0-center| < radius ∧ |y 1| < radius})
    (hInverse : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (fun s : ℝ => e.symm (EuclideanSpace.single 0 s))
      (Ioo (center-radius) (center+radius)) := by
  apply hInverse.comp contDiff_planar_zero_axis.contDiffOn
  intro s hs
  have hAbs : |s-center| < radius := abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [hTarget]
  simpa using (show |s-center| < radius ∧ (0 : ℝ) < radius from ⟨hAbs,hRadius⟩)

/-- Native scalar smoothness is used on every point of its original chart
rather than promoting a single ContDiffAt-infinity germ to a smooth neighbourhood. -/
theorem native_transverse_axis_contDiffOn (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (p : SurfaceInterior S.carrier) (e : OpenPartialHomeomorph Plane Plane)
    (center radius : ℝ) (hRadius : 0 < radius)
    (hSource : e.source ⊆ (interiorChart p).target)
    (hTarget : e.target = {y : Plane | |y 0-center| < radius ∧ |y 1| < radius})
    (hInverse : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞
      (fun s : ℝ => coordinateFunction f p (e.symm (EuclideanSpace.single 0 s)))
      (Ioo (center-radius) (center+radius)) := by
  have hCoordinates : ContDiffOn ℝ ∞ (coordinateFunction f p) (interiorChart p).target := by
    intro y hy
    exact (coordinateFunction_contDiffAt hf p hy).contDiffWithinAt
  apply hCoordinates.comp (transverse_inverse_axis_contDiffOn e center radius hRadius hTarget hInverse)
  intro s hs
  apply hSource
  apply e.map_target
  have hAbs : |s-center| < radius := abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [hTarget]
  simpa using (show |s-center| < radius ∧ (0 : ℝ) < radius from ⟨hAbs,hRadius⟩)

/-- The original native scalar has a smooth actual inverse-axis function and
an exact quadratic expression at every point of the whole target rectangle. -/
theorem exists_native_transverse_model_with_smooth_axis (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (p : SurfaceInterior S.carrier) (hCritical : IsCritical f (p : S.carrier))
    (hNormal : coordinateHessian f p p (transverseBasis 1) (transverseBasis 1) ≠ 0) :
    ∃ (quad radius : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      |quad| = 1 ∧ 0 < radius ∧ interiorChart p p ∈ e.source ∧
      e.source ⊆ (interiorChart p).target ∧
      e (interiorChart p p) = EuclideanSpace.single 0 ((interiorChart p p) 0) ∧
      e.target = {y : Plane | |y 0-(interiorChart p p) 0| < radius ∧ |y 1| < radius} ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞
        (fun s : ℝ => coordinateFunction f p (e.symm (EuclideanSpace.single 0 s)))
        (Ioo ((interiorChart p p) 0-radius) ((interiorChart p p) 0+radius)) ∧
      (∀ y ∈ e.target, coordinateFunction f p (e.symm y) =
        coordinateFunction f p (e.symm (EuclideanSpace.single 0 (y 0)))+quad*(y 1)^2) := by
  obtain ⟨quad,radius,e,hQuad,hRadius,hp,hSource,hPoint,hTarget,hSmooth,hInverse,hModel⟩ :=
    exists_native_local_transverse_normal_form S f hf p hCritical hNormal
  refine ⟨quad,radius,e,hQuad,hRadius,hp,hSource,hPoint,hTarget,hSmooth,hInverse,
    native_transverse_axis_contDiffOn S f hf p e ((interiorChart p p) 0) radius
      hRadius hSource hTarget hInverse,?_⟩
  intro y hy
  obtain ⟨hHorizontal,hEnergy⟩ := hModel (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hHorizontal hEnergy
  rw [← hHorizontal] at hEnergy
  exact hEnergy


/-- A real linear coordinate change transports the actual Hessian in both
slots. This is a derivative identity, not a nondegeneracy certificate input. -/
theorem hessian_precompose_continuousLinearEquiv (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (L : Plane ≃L[ℝ] Plane) (p v w : Plane) :
    fderiv ℝ (fderiv ℝ (h ∘ L)) (L.symm p) v w =
      fderiv ℝ (fderiv ℝ h) p (L v) (L w) := by
  let C : (Plane →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip (L : Plane →L[ℝ] Plane)
  have hFirst : fderiv ℝ (h ∘ L) = C ∘ fderiv ℝ h ∘ L := by
    funext x
    change fderiv ℝ (h ∘ L) x = (fderiv ℝ h (L x)).comp (L : Plane →L[ℝ] Plane)
    rw [fderiv_comp x ((hh.differentiable (by simp)) (L x)) L.hasFDerivAt.differentiableAt,
      L.hasFDerivAt.fderiv]
  have hdf : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  have hD0 := ((hdf.differentiable (by simp)) (L (L.symm p))).hasFDerivAt
  have hD1 := hD0.comp (L.symm p) L.hasFDerivAt
  have hD2 := C.hasFDerivAt.comp (L.symm p) hD1
  rw [hFirst,hD2.fderiv]
  simp [C,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply,ContinuousLinearEquiv.apply_symm_apply]

/-- Actual invertibility and symmetry force a genuine nonisotropic normal.
The conclusion only chooses a vector for the real Hessian. -/
theorem exists_nonisotropic_normal_of_symmetric_invertible
    (H : Plane →L[ℝ] (Plane →L[ℝ] ℝ))
    (hSymmetric : ∀ v w : Plane, H v w = H w v) (hInvertible : H.IsInvertible) :
    ∃ v : Plane, H v v ≠ 0 := by
  by_contra hNot
  push Not at hNot
  have hPolar : ∀ v w : Plane, H v w = 0 := by
    intro v w
    have hDiagonal := hNot (v+w)
    simp only [map_add,add_apply,hNot v,hNot w,hSymmetric w v] at hDiagonal
    linarith
  have hZero : H = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simpa using hPolar v w
  obtain ⟨e,he⟩ := hInvertible
  have hn : transverseBasis 1 ≠ 0 := by
    intro h
    have hValue := congr_arg (fun z : Plane => z 1) h
    simp [transverseBasis] at hValue
  have heZero : e (transverseBasis 1) = e 0 := by
    change (e : Plane →L[ℝ] (Plane →L[ℝ] ℝ)) (transverseBasis 1) =
      (e : Plane →L[ℝ] (Plane →L[ℝ] ℝ)) 0
    rw [he,hZero]
    simp
  exact hn (e.injective heZero)

/-- The original globally smooth real function supplies Hessian symmetry
itself; its real invertible Hessian then yields a nonisotropic normal. -/
theorem exists_actual_nonisotropic_hessian_normal (h : Plane → ℝ)
    (hh : ContDiff ℝ ∞ h) (p : Plane)
    (hInvertible : (fderiv ℝ (fderiv ℝ h) p).IsInvertible) :
    ∃ v : Plane, fderiv ℝ (fderiv ℝ h) p v v ≠ 0 := by
  apply exists_nonisotropic_normal_of_symmetric_invertible _ _ hInvertible
  exact hh.contDiffAt.isSymmSndFDerivAt (by simp)


/-- A nonzero real plane vector is the image of the fixed normal under an
explicit continuous linear equivalence. The construction uses actual nonzero
coordinates and the already proved real triangular equivalence. -/
theorem exists_plane_linearEquiv_map_normal (v : Plane) (hv : v ≠ 0) :
    ∃ L : Plane ≃L[ℝ] Plane, L (transverseBasis 1) = v := by
  let swap := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hNormal : planeCoordinateEquiv (transverseBasis 1) = (0,1) := by
    rw [← planeCoordinateEquiv_symm_normal,planeCoordinateEquiv.apply_symm_apply]
  by_cases hv1 : v 1 ≠ 0
  · let B := (((scalarProductTriangularEquiv 0 (v 1) hv1).trans swap).trans
      (scalarProductTriangularEquiv (v 0/v 1) 1 (by norm_num))).trans swap
    let L := (planeCoordinateEquiv.trans B).trans planeCoordinateEquiv.symm
    refine ⟨L,?_⟩
    apply planeCoordinateEquiv.injective
    change planeCoordinateEquiv (planeCoordinateEquiv.symm (B
      (planeCoordinateEquiv (transverseBasis 1)))) = planeCoordinateEquiv v
    rw [planeCoordinateEquiv.apply_symm_apply,hNormal]
    change B (0,1) = (v 0,v 1)
    simp [B,swap,scalarProductTriangularEquiv,hv1]
  · have hv1Zero : v 1 = 0 := not_ne_iff.mp hv1
    have hv0 : v 0 ≠ 0 := by
      intro hv0Zero
      apply hv
      apply planeCoordinateEquiv.injective
      rw [planeCoordinateEquiv_apply,planeCoordinateEquiv_apply]
      simp [hv0Zero,hv1Zero]
    let B := (scalarProductTriangularEquiv 0 (v 0) hv0).trans swap
    let L := (planeCoordinateEquiv.trans B).trans planeCoordinateEquiv.symm
    refine ⟨L,?_⟩
    apply planeCoordinateEquiv.injective
    change planeCoordinateEquiv (planeCoordinateEquiv.symm (B
      (planeCoordinateEquiv (transverseBasis 1)))) = planeCoordinateEquiv v
    rw [planeCoordinateEquiv.apply_symm_apply,hNormal]
    change B (0,1) = (v 0,v 1)
    simp [B,swap,scalarProductTriangularEquiv,hv1Zero]

/-- The actual real Hessian produces its own coordinate equivalence with
nonzero transformed normal coefficient. No chosen-normal certificate is input. -/
theorem exists_actual_nondegenerate_transverse_linear_coordinates
    (h : Plane → ℝ) (hh : ContDiff ℝ ∞ h) (p : Plane)
    (hInvertible : (fderiv ℝ (fderiv ℝ h) p).IsInvertible) :
    ∃ L : Plane ≃L[ℝ] Plane,
      fderiv ℝ (fderiv ℝ (h ∘ L)) (L.symm p)
        (transverseBasis 1) (transverseBasis 1) ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_actual_nonisotropic_hessian_normal h hh p hInvertible
  have hvNonzero : v ≠ 0 := by
    intro hZero
    apply hv
    rw [hZero]
    simp
  obtain ⟨L,hL⟩ := exists_plane_linearEquiv_map_normal v hvNonzero
  refine ⟨L,?_⟩
  rw [hessian_precompose_continuousLinearEquiv h hh,hL]
  exact hv

/-- Existing actual native Morse nondegeneracy supplies the genuine Hessian
invertibility; the global same-germ and its jets transfer it to the scalar
function and construct a real normalizing linear equivalence. -/
theorem exists_native_morse_transverse_linear_coordinates (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    ∃ (G : Plane → ℝ) (L : Plane ≃L[ℝ] Plane),
      ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 (interiorChart p p)] coordinateFunction f p ∧
      ContDiff ℝ ∞ (G ∘ L) ∧
      fderiv ℝ (G ∘ L) (L.symm (interiorChart p p)) = 0 ∧
      fderiv ℝ (fderiv ℝ (G ∘ L)) (L.symm (interiorChart p p))
        (transverseBasis 1) (transverseBasis 1) ≠ 0 := by
  obtain ⟨G,hG,hGerm,hFirst,hSecond⟩ := exists_native_global_coordinate_germ_with_jets S f hf p
  have hInvertible : (fderiv ℝ (fderiv ℝ G) (interiorChart p p)).IsInvertible := by
    rw [hSecond]
    exact (hm p hCritical).isInvertible
  obtain ⟨L,hNormal⟩ := exists_actual_nondegenerate_transverse_linear_coordinates
    G hG (interiorChart p p) hInvertible
  refine ⟨G,L,hG,hGerm,hG.comp L.contDiff,?_,hNormal⟩
  have hPreferred := (preferred_coordinateCritical_iff hf p).mpr hCritical
  rw [fderiv_comp _ ((hG.differentiable (by simp)) _) L.hasFDerivAt.differentiableAt,
    L.apply_symm_apply,hFirst,hPreferred]
  simp


/-- Every actual original-native Morse critical point generates its own normal
coordinates and whole rectangle, with both smooth directions and a smooth
actual inverse axis. A chosen-normal coefficient is no longer an external input.
This is a point normal form, not a whole cancelling-pair chart. -/
theorem exists_native_morse_point_transverse_normal_form (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    ∃ (L : Plane ≃L[ℝ] Plane) (quad radius : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      |quad| = 1 ∧ 0 < radius ∧ interiorChart p p ∈ e.source ∧
      e.source ⊆ (interiorChart p).target ∧
      e (interiorChart p p) = EuclideanSpace.single 0 ((L.symm (interiorChart p p)) 0) ∧
      e.target = {y : Plane | |y 0-(L.symm (interiorChart p p)) 0| < radius ∧ |y 1| < radius} ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞
        (fun t : ℝ => coordinateFunction f p (e.symm (EuclideanSpace.single 0 t)))
        (Ioo ((L.symm (interiorChart p p)) 0-radius) ((L.symm (interiorChart p p)) 0+radius)) ∧
      (∀ y ∈ e.target, coordinateFunction f p (e.symm y) =
        coordinateFunction f p (e.symm (EuclideanSpace.single 0 (y 0)))+quad*(y 1)^2) := by
  obtain ⟨G,L,hG,hGerm,hGL,hCriticalG,hNormal⟩ :=
    exists_native_morse_transverse_linear_coordinates S f hf hm p hCritical
  obtain ⟨U,hU,hOpenU,hpU⟩ := mem_nhds_iff.mp hGerm
  let V := U ∩ (interiorChart p).target
  have hV : IsOpen V := hOpenU.inter (interiorChart p).open_target
  have hpV : interiorChart p p ∈ V :=
    ⟨hpU,(interiorChart p).map_source (mem_chart_source Plane p)⟩
  have hEqual : ∀ x ∈ V, G x = coordinateFunction f p x := fun x hx => hU hx.1
  have hOpenL : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have hpL : L.symm (interiorChart p p) ∈ L ⁻¹' V := by
    simpa only [mem_preimage,L.apply_symm_apply] using hpV
  have hVertical : fderiv ℝ (G ∘ L) (L.symm (interiorChart p p)) (transverseBasis 1) = 0 := by
    rw [hCriticalG]
    rfl
  obtain ⟨quad,radius,d,hQuad,hRadius,hpD,hSubset,hValue,hTarget,hSmooth,hInverse,hModel⟩ :=
    exists_product_transverse_normal_form_in_open (G ∘ L) hGL
      (L.symm (interiorChart p p)) hVertical hNormal (L ⁻¹' V) hOpenL hpL
  let a := planeProductConjugate d
  let e := L.symm.toHomeomorph.transOpenPartialHomeomorph a
  have heSubset : e.source ⊆ V := by
    intro x hx
    have h := hSubset hx
    change L (planeCoordinateEquiv.symm (planeCoordinateEquiv (L.symm x))) ∈ V at h
    simpa only [planeCoordinateEquiv.symm_apply_apply,L.apply_symm_apply] using h
  have heChart : e.source ⊆ (interiorChart p).target := fun x hx => (heSubset hx).2
  have heTarget : e.target = {y : Plane |
      |y 0-(L.symm (interiorChart p p)) 0| < radius ∧ |y 1| < radius} := by
    change a.target = _
    rw [planeProductConjugate_target,hTarget]
    rfl
  have hpE : interiorChart p p ∈ e.source := hpD
  have hePoint : e (interiorChart p p) =
      EuclideanSpace.single 0 ((L.symm (interiorChart p p)) 0) := by
    change planeCoordinateEquiv.symm (d (planeCoordinateEquiv (L.symm (interiorChart p p)))) = _
    rw [hValue,planeCoordinateEquiv_symm_axis]
  have heSmooth : ContDiffOn ℝ ∞ e e.source := by
    have hL : ContDiffOn ℝ ∞ L.symm e.source := L.symm.contDiff.contDiffOn
    change ContDiffOn ℝ ∞ (a ∘ L.symm) e.source
    exact (planeProductConjugate_contDiffOn d hSmooth).comp hL (fun x hx => hx)
  have heInverse : ContDiffOn ℝ ∞ e.symm e.target := by
    have hL : ContDiffOn ℝ ∞ L (univ : Set Plane) := L.contDiff.contDiffOn
    change ContDiffOn ℝ ∞ (L ∘ a.symm) a.target
    exact hL.comp (planeProductConjugate_symm_contDiffOn d hInverse) (fun _ _ => mem_univ _)
  refine ⟨L,quad,radius,e,hQuad,hRadius,hpE,heChart,hePoint,heTarget,heSmooth,heInverse,
    native_transverse_axis_contDiffOn S f hf p e ((L.symm (interiorChart p p)) 0) radius
      hRadius heChart heTarget heInverse,?_⟩
  intro y hy
  have hyD : planeCoordinateEquiv y ∈ d.target := hy
  obtain ⟨hHorizontal,hEnergy⟩ := hModel (d.symm (planeCoordinateEquiv y)) (d.map_target hyD)
  rw [d.right_inv hyD] at hHorizontal hEnergy
  rw [← hHorizontal] at hEnergy
  have hAxisCoordinates : planeCoordinateEquiv (EuclideanSpace.single 0 (y 0)) = (y 0,0) := by
    rw [← planeCoordinateEquiv_symm_axis,planeCoordinateEquiv.apply_symm_apply]
  have hInversePoint : e.symm y = L (planeCoordinateEquiv.symm (d.symm (planeCoordinateEquiv y))) := rfl
  have hInverseAxis : e.symm (EuclideanSpace.single 0 (y 0)) =
      L (planeCoordinateEquiv.symm (d.symm ((planeCoordinateEquiv y).1,0))) := by
    change L (planeCoordinateEquiv.symm (d.symm
      (planeCoordinateEquiv (EuclideanSpace.single 0 (y 0))))) = _
    rw [hAxisCoordinates]
    rfl
  have hEnergyG : G (e.symm y) = G (e.symm (EuclideanSpace.single 0 (y 0)))+quad*(y 1)^2 := by
    rw [hInversePoint,hInverseAxis]
    exact hEnergy
  have hAxisTarget : EuclideanSpace.single 0 (y 0) ∈ e.target := by
    have hBounds := hy
    rw [heTarget] at hBounds ⊢
    simpa using (show |y 0-(L.symm (interiorChart p p)) 0| < radius ∧ (0 : ℝ) < radius from
      ⟨hBounds.1,hRadius⟩)
  rw [← hEqual _ (heSubset (e.map_target hy)),
    ← hEqual _ (heSubset (e.map_target hAxisTarget))]
  exact hEnergyG


/-- The constructed inverse axis is a genuine curve in the original native
surface, using its existing interior chart and existing smooth inclusion. -/
theorem native_inverse_axis_contMDiffOn (S : CompactSurfaceCore.{u})
    (p : SurfaceInterior S.carrier) (e : OpenPartialHomeomorph Plane Plane)
    (center radius : ℝ) (hRadius : 0 < radius)
    (hSource : e.source ⊆ (interiorChart p).target)
    (hTarget : e.target = {y : Plane | |y 0-center| < radius ∧ |y 1| < radius})
    (hInverse : ContDiffOn ℝ ∞ e.symm e.target) :
    ContMDiffOn 𝓘(ℝ) boundaryModel ∞
      (fun t : ℝ => ((interiorChart p).symm (e.symm (EuclideanSpace.single 0 t)) : S.carrier))
      (Ioo (center-radius) (center+radius)) := by
  have hAxis : ContMDiffOn 𝓘(ℝ) ordinaryModel ∞
      (fun t : ℝ => e.symm (EuclideanSpace.single 0 t))
      (Ioo (center-radius) (center+radius)) :=
    contMDiffOn_iff_contDiffOn.mpr
      (transverse_inverse_axis_contDiffOn e center radius hRadius hTarget hInverse)
  have hChart : ContMDiffOn ordinaryModel ordinaryModel ∞
      (interiorChart p).symm (interiorChart p).target :=
    contMDiffOn_chart_symm (I := ordinaryModel) (n := ∞) (x := p)
  have hLift : ContMDiffOn 𝓘(ℝ) ordinaryModel ∞
      (fun t : ℝ => (interiorChart p).symm (e.symm (EuclideanSpace.single 0 t)))
      (Ioo (center-radius) (center+radius)) := by
    apply hChart.comp hAxis
    intro t ht
    apply hSource
    apply e.map_target
    have hAbs : |t-center| < radius := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [hTarget]
    simpa using (show |t-center| < radius ∧ (0 : ℝ) < radius from ⟨hAbs,hRadius⟩)
  exact interior_inclusion_contMDiff.comp_contMDiffOn hLift

/-- The actual native inverse-axis curve has no self-intersection on the
entire target interval, by the actual partial-homeomorphism inverses. -/
theorem native_inverse_axis_injOn (S : CompactSurfaceCore.{u})
    (p : SurfaceInterior S.carrier) (e : OpenPartialHomeomorph Plane Plane)
    (center radius : ℝ) (hRadius : 0 < radius)
    (hSource : e.source ⊆ (interiorChart p).target)
    (hTarget : e.target = {y : Plane | |y 0-center| < radius ∧ |y 1| < radius}) :
    Set.InjOn
      (fun t : ℝ => ((interiorChart p).symm (e.symm (EuclideanSpace.single 0 t)) : S.carrier))
      (Ioo (center-radius) (center+radius)) := by
  have hAxis : ∀ t ∈ Ioo (center-radius) (center+radius),
      EuclideanSpace.single 0 t ∈ e.target := by
    intro t ht
    have hAbs : |t-center| < radius := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [hTarget]
    simpa using (show |t-center| < radius ∧ (0 : ℝ) < radius from ⟨hAbs,hRadius⟩)
  intro s hs t ht hEqual
  have hLiftEqual : (interiorChart p).symm (e.symm (EuclideanSpace.single 0 s)) =
      (interiorChart p).symm (e.symm (EuclideanSpace.single 0 t)) := Subtype.ext hEqual
  have hCoordinates := (interiorChart p).symm.injOn
    (hSource (e.map_target (hAxis s hs))) (hSource (e.map_target (hAxis t ht))) hLiftEqual
  have hPlane := e.symm.injOn (hAxis s hs) (hAxis t ht) hCoordinates
  have hValue := congr_arg (fun z : Plane => z 0) hPlane
  simpa using hValue

/-- Every actual native Morse critical point lies on a constructed smooth,
injective local native curve. This supplies a real point arc in the original
surface; it does not assert that two arbitrary critical points share a
cancelling arc or matching Morse indices. -/
theorem exists_native_morse_point_curve (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    ∃ (center radius : ℝ) (γ : ℝ → S.carrier),
      0 < radius ∧ γ center = (p : S.carrier) ∧
      ContMDiffOn 𝓘(ℝ) boundaryModel ∞ γ (Ioo (center-radius) (center+radius)) ∧
      Set.InjOn γ (Ioo (center-radius) (center+radius)) ∧
      ContDiffOn ℝ ∞ (fun t => f (γ t)) (Ioo (center-radius) (center+radius)) := by
  obtain ⟨L,quad,radius,e,hQuad,hRadius,hp,hSource,hPoint,hTarget,hSmooth,hInverse,hAxis,hModel⟩ :=
    exists_native_morse_point_transverse_normal_form S f hf hm p hCritical
  let center := (L.symm (interiorChart p p)) 0
  let γ : ℝ → S.carrier := fun t =>
    ((interiorChart p).symm (e.symm (EuclideanSpace.single 0 t)) : S.carrier)
  refine ⟨center,radius,γ,hRadius,?_,
    native_inverse_axis_contMDiffOn S p e center radius hRadius hSource hTarget hInverse,
    native_inverse_axis_injOn S p e center radius hRadius hSource hTarget,?_⟩
  · change ((interiorChart p).symm (e.symm (EuclideanSpace.single 0 center)) : S.carrier) = _
    rw [← hPoint,e.left_inv hp,(interiorChart p).left_inv (mem_chart_source Plane p)]
  · exact hAxis



/-- The existing original-native interior inclusion has its actual identity
coordinate germ, hence its differential is identity. This uses the SAME atlas. -/
theorem native_original_interior_inclusion_mfderiv_eq_id (S : CompactSurfaceCore.{u})
    (p : SurfaceInterior S.carrier) :
    mfderiv ordinaryModel boundaryModel (Subtype.val : SurfaceInterior S.carrier → S.carrier) p =
      ContinuousLinearMap.id ℝ Plane := by
  have hDiff : MDifferentiableAt ordinaryModel boundaryModel
      (Subtype.val : SurfaceInterior S.carrier → S.carrier) p :=
    interior_inclusion_contMDiff.mdifferentiableAt (by simp)
  rw [hDiff.mfderiv_abuse]
  have hEq := (interior_inclusion_coordinates_eventuallyEq p).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id] at hEq
  simpa only [writtenInExtChartAt,ordinaryModel,extChartAt,interior_chartAt,
    Function.comp_def,mfld_simps,fderivWithin_univ] using hEq

/-- The literal scalar zero axis has an injective differential, because it is
an actual continuous linear inclusion conjugated by the proved plane equivalence. -/
theorem planar_zero_axis_mfderiv_injective (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ) ordinaryModel
      (fun s : ℝ => (EuclideanSpace.single (0 : Fin 2) s : Plane)) t) := by
  let A : ℝ →L[ℝ] Plane := planeCoordinateEquiv.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hA : ∀ s : ℝ, A s = EuclideanSpace.single 0 s := fun s =>
    planeCoordinateEquiv_symm_axis s
  have hFun : (fun s : ℝ => (EuclideanSpace.single (0 : Fin 2) s : Plane)) = A := funext fun s => (hA s).symm
  rw [hFun,A.mfderiv_eq]
  change Function.Injective (A : ℝ → Plane)
  intro x y hEqual
  rw [hA x,hA y] at hEqual
  simpa using congr_arg (fun z : Plane => z 0) hEqual

/-- The actual inverse-axis curve in the SAME native surface is regular on
every point of the whole target interval. Both smooth OPH directions discharge
the inverse derivative injectivity; native inclusion uses its actual identity germ. -/
theorem native_inverse_axis_mfderiv_injective (S : CompactSurfaceCore.{u})
    (p : SurfaceInterior S.carrier) (e : OpenPartialHomeomorph Plane Plane)
    (center radius : ℝ) (hRadius : 0 < radius)
    (hSource : e.source ⊆ (interiorChart p).target)
    (hTarget : e.target = {y : Plane | |y 0-center| < radius ∧ |y 1| < radius})
    (hSmooth : ContDiffOn ℝ ∞ e e.source) (hInverse : ContDiffOn ℝ ∞ e.symm e.target)
    (t : ℝ) (ht : t ∈ Ioo (center-radius) (center+radius)) :
    Function.Injective (mfderiv 𝓘(ℝ) boundaryModel
      (fun s : ℝ => ((interiorChart p).symm (e.symm (EuclideanSpace.single 0 s)) : S.carrier)) t) := by
  let axis : ℝ → Plane := fun s => EuclideanSpace.single 0 s
  let δ : ℝ → Plane := e.symm ∘ axis
  let lift : ℝ → SurfaceInterior S.carrier := (interiorChart p).symm ∘ δ
  have htAxis : axis t ∈ e.target := by
    have hAbs : |t-center| < radius := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [hTarget]
    simpa [axis] using (show |t-center| < radius ∧ (0 : ℝ) < radius from ⟨hAbs,hRadius⟩)
  have he : e.MDifferentiable ordinaryModel ordinaryModel :=
    ⟨(contMDiffOn_iff_contDiffOn.mpr hSmooth).mdifferentiableOn (by simp),
      (contMDiffOn_iff_contDiffOn.mpr hInverse).mdifferentiableOn (by simp)⟩
  have hAxisDiff : MDifferentiableAt 𝓘(ℝ) ordinaryModel axis t :=
    (contMDiff_iff_contDiff.mpr contDiff_planar_zero_axis).mdifferentiableAt (by simp)
  have heInverseDiff : MDifferentiableAt ordinaryModel ordinaryModel e.symm (axis t) :=
    he.mdifferentiableAt_symm htAxis
  have hDeltaDiff : MDifferentiableAt 𝓘(ℝ) ordinaryModel δ t :=
    heInverseDiff.comp t hAxisDiff
  have hDeltaInjective : Function.Injective (mfderiv 𝓘(ℝ) ordinaryModel δ t) := by
    change Function.Injective (mfderiv 𝓘(ℝ) ordinaryModel (e.symm ∘ axis) t)
    rw [mfderiv_comp t heInverseDiff hAxisDiff]
    exact (he.symm.mfderiv_injective htAxis).comp (planar_zero_axis_mfderiv_injective t)
  have htChart : δ t ∈ (interiorChart p).target := hSource (e.map_target htAxis)
  have hChart : (interiorChart p).MDifferentiable ordinaryModel ordinaryModel :=
    mdifferentiable_chart p
  have hChartInverseDiff := hChart.mdifferentiableAt_symm htChart
  have hLiftDiff : MDifferentiableAt 𝓘(ℝ) ordinaryModel lift t :=
    hChartInverseDiff.comp t hDeltaDiff
  have hInclusionDiff : MDifferentiableAt ordinaryModel boundaryModel
      (Subtype.val : SurfaceInterior S.carrier → S.carrier) (lift t) :=
    interior_inclusion_contMDiff.mdifferentiableAt (by simp)
  have hInclusionInjective : Function.Injective (mfderiv ordinaryModel boundaryModel
      (Subtype.val : SurfaceInterior S.carrier → S.carrier) (lift t)) := by
    rw [native_original_interior_inclusion_mfderiv_eq_id S (lift t)]
    exact fun _ _ h => h
  have hLiftInjective : Function.Injective (mfderiv 𝓘(ℝ) ordinaryModel lift t) := by
    change Function.Injective (mfderiv 𝓘(ℝ) ordinaryModel ((interiorChart p).symm ∘ δ) t)
    rw [mfderiv_comp t hChartInverseDiff hDeltaDiff]
    exact (hChart.symm.mfderiv_injective htChart).comp hDeltaInjective
  change Function.Injective (mfderiv 𝓘(ℝ) boundaryModel
    ((Subtype.val : SurfaceInterior S.carrier → S.carrier) ∘ lift) t)
  rw [mfderiv_comp t hInclusionDiff hLiftDiff]
  exact hInclusionInjective.comp hLiftInjective

/-- Every actual original-native Morse critical point generates a smooth
injective and regular local native curve, with its actual scalar restriction.
The result is local at one point; a whole cancelling pair is not asserted. -/
theorem exists_native_morse_point_regular_curve (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    ∃ (center radius : ℝ) (γ : ℝ → S.carrier),
      0 < radius ∧ γ center = (p : S.carrier) ∧
      ContMDiffOn 𝓘(ℝ) boundaryModel ∞ γ (Ioo (center-radius) (center+radius)) ∧
      Set.InjOn γ (Ioo (center-radius) (center+radius)) ∧
      (∀ t ∈ Ioo (center-radius) (center+radius),
        Function.Injective (mfderiv 𝓘(ℝ) boundaryModel γ t)) ∧
      ContDiffOn ℝ ∞ (fun t => f (γ t)) (Ioo (center-radius) (center+radius)) := by
  obtain ⟨L,quad,radius,e,hQuad,hRadius,hp,hSource,hPoint,hTarget,hSmooth,hInverse,hAxis,hModel⟩ :=
    exists_native_morse_point_transverse_normal_form S f hf hm p hCritical
  let center := (L.symm (interiorChart p p)) 0
  let γ : ℝ → S.carrier := fun t =>
    ((interiorChart p).symm (e.symm (EuclideanSpace.single 0 t)) : S.carrier)
  refine ⟨center,radius,γ,hRadius,?_,
    native_inverse_axis_contMDiffOn S p e center radius hRadius hSource hTarget hInverse,
    native_inverse_axis_injOn S p e center radius hRadius hSource hTarget,
    (fun t ht => native_inverse_axis_mfderiv_injective S p e center radius hRadius
      hSource hTarget hSmooth hInverse t ht),hAxis⟩
  change ((interiorChart p).symm (e.symm (EuclideanSpace.single 0 center)) : S.carrier) = _
  rw [← hPoint,e.left_inv hp,(interiorChart p).left_inv (mem_chart_source Plane p)]



/-- At a genuine critical point, the Hessian under an actual smooth coordinate
map is the pullback by its actual first differential. Smoothness holds on every
point of the given open domain; no At-infinity neighbourhood promotion is used. -/
theorem hessian_precompose_smooth_on_open_at_critical
    (h : Plane → ℝ) (hh : ContDiff ℝ ∞ h) (ψ : Plane → Plane)
    (U : Set Plane) (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (x : Plane) (hx : x ∈ U) (hCritical : fderiv ℝ h (ψ x) = 0) (v w : Plane) :
    fderiv ℝ (fderiv ℝ (h ∘ ψ)) x v w =
      fderiv ℝ (fderiv ℝ h) (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) := by
  have hDiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hPsiDiff : DifferentiableAt ℝ ψ x :=
    (hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hHessianDiff : Differentiable ℝ (fderiv ℝ h) :=
    (contDiff_infty_iff_fderiv.mp hh).2.differentiable (by simp)
  have hPsiDerivativeSmooth : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hψ |>.2
  have hPsiDerivativeDiff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hPsiDerivativeSmooth.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hOuter := (hHessianDiff (ψ x)).hasFDerivAt.comp x hPsiDiff.hasFDerivAt
  have hProduct := hOuter.clm_comp hPsiDerivativeDiff.hasFDerivAt
  have hFirstGerm : fderiv ℝ (h ∘ ψ) =ᶠ[𝓝 x]
      (fun z => (fderiv ℝ h (ψ z)).comp (fderiv ℝ ψ z)) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact fderiv_comp z (hDiff (ψ z))
      ((hψ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  have hSecond := hFirstGerm.fderiv_eq (𝕜 := ℝ)
  have hProductEq := hProduct.fderiv
  simp only [Function.comp_def] at hProductEq
  rw [hProductEq] at hSecond
  have hValue := congr_arg (fun A : Plane →L[ℝ] Plane →L[ℝ] ℝ => A v w) hSecond
  simpa [ContinuousLinearMap.comp_apply,hCritical] using hValue



/-- The actual two smooth directions of an ordinary partial homeomorphism
prove both inverse-derivative identities and hence derivative bijectivity. -/
theorem ordinary_openPartialHomeomorph_symm_fderiv_bijective
    (e : OpenPartialHomeomorph Plane Plane)
    (he : ContDiffOn ℝ ∞ e e.source) (heInverse : ContDiffOn ℝ ∞ e.symm e.target)
    (x : Plane) (hx : x ∈ e.target) :
    Function.Bijective (fderiv ℝ e.symm x) := by
  have hInvDiff : DifferentiableAt ℝ e.symm x :=
    (heInverse.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hDiff : DifferentiableAt ℝ e (e.symm x) :=
    (he.contDiffAt (e.open_source.mem_nhds (e.map_target hx))).differentiableAt (by simp)
  have hRight : (e ∘ e.symm) =ᶠ[𝓝 x] (id : Plane → Plane) := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  have hLeft : (e.symm ∘ e) =ᶠ[𝓝 (e.symm x)] (id : Plane → Plane) := by
    filter_upwards [e.open_source.mem_nhds (e.map_target hx)] with y hy
    exact e.left_inv hy
  have hRightDerivative := hRight.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hDiff hInvDiff,fderiv_id] at hRightDerivative
  have hInvDiffImage : DifferentiableAt ℝ e.symm (e (e.symm x)) := by
    rw [e.right_inv hx]
    exact hInvDiff
  have hLeftDerivative := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (e.symm x) hInvDiffImage hDiff,e.right_inv hx,fderiv_id] at hLeftDerivative
  constructor
  · intro v w hEqual
    have hValue := congr_arg (fderiv ℝ e (e.symm x)) hEqual
    change ((fderiv ℝ e (e.symm x)).comp (fderiv ℝ e.symm x)) v =
      ((fderiv ℝ e (e.symm x)).comp (fderiv ℝ e.symm x)) w at hValue
    simpa only [hRightDerivative,ContinuousLinearMap.id_apply] using hValue
  · intro v
    refine ⟨fderiv ℝ e (e.symm x) v,?_⟩
    change ((fderiv ℝ e.symm x).comp (fderiv ℝ e (e.symm x))) v = v
    rw [hLeftDerivative]
    rfl

/-- An actual critical Hessian remains injective under the constructed ordinary
smooth partial-homeomorphism inverse. No derivative/inverse certificate is input:
both derivative directions are proved from the two genuine smooth map directions. -/
theorem hessian_precompose_openPartialHomeomorph_symm_injective
    (h : Plane → ℝ) (hh : ContDiff ℝ ∞ h) (e : OpenPartialHomeomorph Plane Plane)
    (he : ContDiffOn ℝ ∞ e e.source) (heInverse : ContDiffOn ℝ ∞ e.symm e.target)
    (x : Plane) (hx : x ∈ e.target) (hCritical : fderiv ℝ h (e.symm x) = 0)
    (hHessian : (fderiv ℝ (fderiv ℝ h) (e.symm x)).IsInvertible) :
    Function.Injective (fderiv ℝ (fderiv ℝ (h ∘ e.symm)) x) := by
  have hDerivative := ordinary_openPartialHomeomorph_symm_fderiv_bijective
    e he heInverse x hx
  intro v w hEqual
  apply hDerivative.1
  apply hHessian.injective
  ext z
  obtain ⟨a,ha⟩ := hDerivative.2 z
  rw [← ha]
  have hValue := congr_arg (fun A : Plane →L[ℝ] ℝ => A a) hEqual
  rw [hessian_precompose_smooth_on_open_at_critical h hh e.symm e.target e.open_target
      heInverse x hx hCritical v a,
    hessian_precompose_smooth_on_open_at_critical h hh e.symm e.target e.open_target
      heInverse x hx hCritical w a] at hValue
  exact hValue



/-- A genuine original-native critical point remains critical in the actual
partial-homeomorphism inverse coordinates; only the actual inverse smoothness
and actual criticality are inputs. -/
theorem native_coordinate_partialHomeomorph_symm_fderiv_eq_zero
    (S : CompactSurfaceCore.{u}) (f : S.carrier → ℝ)
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) (e : OpenPartialHomeomorph Plane Plane)
    (heInverse : ContDiffOn ℝ ∞ e.symm e.target) (hp : interiorChart p p ∈ e.source) :
    fderiv ℝ (coordinateFunction f p ∘ e.symm) (e (interiorChart p p)) = 0 := by
  have hCoordinateDiff : DifferentiableAt ℝ (coordinateFunction f p)
      (e.symm (e (interiorChart p p))) := by
    rw [e.left_inv hp]
    exact (coordinateFunction_contDiffAt hf p
      ((interiorChart p).map_source (mem_chart_source Plane p))).differentiableAt (by simp)
  have hInverseDiff : DifferentiableAt ℝ e.symm (e (interiorChart p p)) :=
    (heInverse.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt (by simp)
  rw [fderiv_comp _ hCoordinateDiff hInverseDiff,e.left_inv hp,
    (preferred_coordinateCritical_iff hf p).mpr hCritical]
  simp

/-- The actual original-native Morse Hessian, its SAME coordinate germ and
its actual first/second jets discharge Hessian nondegeneracy after the actual
smooth inverse coordinates. No global scalar/Hessian certificate is input. -/
theorem native_coordinate_partialHomeomorph_symm_hessian_injective
    (S : CompactSurfaceCore.{u}) (f : S.carrier → ℝ)
    (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f) (hm : IsInteriorMorse f)
    (p : SurfaceInterior S.carrier) (hCritical : IsCritical f (p : S.carrier))
    (e : OpenPartialHomeomorph Plane Plane)
    (he : ContDiffOn ℝ ∞ e e.source) (heInverse : ContDiffOn ℝ ∞ e.symm e.target)
    (hp : interiorChart p p ∈ e.source) :
    Function.Injective (fderiv ℝ (fderiv ℝ (coordinateFunction f p ∘ e.symm))
      (e (interiorChart p p))) := by
  obtain ⟨G,hG,hGerm,hFirst,hSecond⟩ := exists_native_global_coordinate_germ_with_jets S f hf p
  let x := e (interiorChart p p)
  have hx : x ∈ e.target := e.map_source hp
  have hCriticalG : fderiv ℝ G (e.symm x) = 0 := by
    rw [e.left_inv hp,hFirst]
    exact (preferred_coordinateCritical_iff hf p).mpr hCritical
  have hHessianG : (fderiv ℝ (fderiv ℝ G) (e.symm x)).IsInvertible := by
    rw [e.left_inv hp,hSecond]
    exact (hm p hCritical).isInvertible
  have hTendsto : Tendsto e.symm (𝓝 x) (𝓝 (interiorChart p p)) := by
    have h := (heInverse.contDiffAt (e.open_target.mem_nhds hx)).continuousAt.tendsto
    have hValue : e.symm x = interiorChart p p := e.left_inv hp
    rw [hValue] at h
    exact h
  have hComposedGerm : (G ∘ e.symm) =ᶠ[𝓝 x] (coordinateFunction f p ∘ e.symm) :=
    hGerm.comp_tendsto hTendsto
  have hComposedHessian : fderiv ℝ (fderiv ℝ (G ∘ e.symm)) x =
      fderiv ℝ (fderiv ℝ (coordinateFunction f p ∘ e.symm)) x :=
    hComposedGerm.fderiv.fderiv_eq
  have hResult := hessian_precompose_openPartialHomeomorph_symm_injective
    G hG e he heInverse x hx hCriticalG hHessianG
  rw [hComposedHessian] at hResult
  exact hResult



/-- Actual one-dimensional scalar differentiation composed with the literal
coordinate covector of the existing Euclidean Plane. -/
theorem scalar_coordinate_comp_hasFDerivAt (g : ℝ → ℝ) (i : Fin 2) (x : Plane)
    (hg : DifferentiableAt ℝ g (x i)) :
    HasFDerivAt (𝕜 := ℝ) (fun y : Plane => g (y i))
      (deriv g (x i) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i)) x := by
  let P : Plane →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i
  have h := hg.hasDerivAt.hasFDerivAt.comp x P.hasFDerivAt
  convert! h using 1
  ext v
  simp [P,ContinuousLinearMap.comp_apply,smul_eq_mul] <;> ring

/-- The derivative of the actual transverse scalar model, with arbitrary
smooth residual axis and the genuine signed quadratic coefficient. -/
theorem transverse_axis_model_hasFDerivAt (g : ℝ → ℝ) (quad : ℝ) (x : Plane)
    (hg : DifferentiableAt ℝ g (x 0)) :
    HasFDerivAt (𝕜 := ℝ) (fun y : Plane => g (y 0)+quad*(y 1)^2)
      (deriv g (x 0) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2))+
        (2*quad*x 1) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2))) x := by
  let P1 : Plane →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)
  have hQuad : HasFDerivAt (𝕜 := ℝ) (fun y : Plane => quad*(y 1)^2) ((2*quad*x 1) • P1) x := by
    convert! (P1.hasFDerivAt.pow 2).const_mul quad using 1
    ext v
    simp [P1,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] <;> ring
  exact (scalar_coordinate_comp_hasFDerivAt g 0 x hg).add hQuad

/-- On a genuine open smooth interval, the horizontal Hessian of the whole
quadratic model is the actual second scalar derivative times the coordinate
covector. The argument uses all-point smoothness on the interval. -/
theorem transverse_axis_model_hessian_horizontal (g : ℝ → ℝ) (quad center : ℝ)
    (I : Set ℝ) (hI : IsOpen I) (hCenter : center ∈ I) (hg : ContDiffOn ℝ ∞ g I) :
    fderiv ℝ (fderiv ℝ (fun y : Plane => g (y 0)+quad*(y 1)^2))
      (EuclideanSpace.single 0 center) (EuclideanSpace.single 0 1) =
      deriv (deriv g) center • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)) := by
  let P0 : Plane →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  let P1 : Plane →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)
  let p : Plane := EuclideanSpace.single 0 center
  have hp : P0 p ∈ I := by simpa [P0,p] using hCenter
  have hU : IsOpen (P0 ⁻¹' I) := hI.preimage P0.continuous
  have hGerm : fderiv ℝ (fun y : Plane => g (y 0)+quad*(y 1)^2) =ᶠ[𝓝 p]
      (fun y : Plane => deriv g (y 0) • P0+(2*quad*y 1) • P1) := by
    filter_upwards [hU.mem_nhds hp] with y hy
    exact (transverse_axis_model_hasFDerivAt g quad y
      ((hg.contDiffAt (hI.mem_nhds hy)).differentiableAt (by simp))).fderiv
  have hDerivativeSmooth : ContDiffOn ℝ ∞ (deriv g) I :=
    hg.deriv_of_isOpen hI (by simp)
  have hDerivativeDiff : DifferentiableAt ℝ (deriv g) (p 0) := by
    simpa [p] using (hDerivativeSmooth.contDiffAt (hI.mem_nhds hCenter)).differentiableAt (by simp)
  have hCoef0 := scalar_coordinate_comp_hasFDerivAt (deriv g) 0 p hDerivativeDiff
  have hCoef1 : HasFDerivAt (𝕜 := ℝ) (fun y : Plane => 2*quad*y 1) ((2*quad) • P1) p := by
    change HasFDerivAt (𝕜 := ℝ) ((2*quad) • P1) ((2*quad) • P1) p
    exact ((2*quad) • P1).hasFDerivAt
  have hGradient := (hCoef0.smul_const P0).add (hCoef1.smul_const P1)
  change HasFDerivAt (𝕜 := ℝ) (fun y : Plane =>
    deriv g (y 0) • P0+(2*quad*y 1) • P1) _ p at hGradient
  have hSecond := hGerm.fderiv_eq (𝕜 := ℝ)
  rw [hGradient.fderiv] at hSecond
  have hHorizontal := congr_arg (fun A : Plane →L[ℝ] Plane →L[ℝ] ℝ =>
    A (EuclideanSpace.single 0 1)) hSecond
  simpa [P0,P1,p,ContinuousLinearMap.comp_apply,smul_eq_mul] using hHorizontal

/-- Actual injectivity of the two-dimensional quadratic-model Hessian forces
the residual one-dimensional axis to have nonzero second derivative. -/
theorem transverse_axis_model_second_deriv_ne_zero (g : ℝ → ℝ) (quad center : ℝ)
    (I : Set ℝ) (hI : IsOpen I) (hCenter : center ∈ I) (hg : ContDiffOn ℝ ∞ g I)
    (hHessian : Function.Injective (fderiv ℝ (fderiv ℝ
      (fun y : Plane => g (y 0)+quad*(y 1)^2)) (EuclideanSpace.single 0 center))) :
    deriv (deriv g) center ≠ 0 := by
  intro hZero
  have hHorizontal := transverse_axis_model_hessian_horizontal g quad center I hI hCenter hg
  have hImageEqual : fderiv ℝ (fderiv ℝ (fun y : Plane => g (y 0)+quad*(y 1)^2))
      (EuclideanSpace.single 0 center) (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ (fun y : Plane => g (y 0)+quad*(y 1)^2))
        (EuclideanSpace.single 0 center) 0 := by
    simpa [hZero] using hHorizontal
  have hAxisZero := hHessian hImageEqual
  have hContradiction := congr_arg (fun y : Plane => y 0) hAxisZero
  norm_num at hContradiction



/-- The actual native criticality and Morse Hessian, together with the genuine
whole quadratic identity, prove criticality and nondegeneracy of its actual
residual scalar axis. All open-interval smoothness is supplied from original hf. -/
theorem native_transverse_axis_critical_nondegenerate (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) (e : OpenPartialHomeomorph Plane Plane)
    (quad center radius : ℝ) (hRadius : 0 < radius) (hp : interiorChart p p ∈ e.source)
    (hSource : e.source ⊆ (interiorChart p).target)
    (hPoint : e (interiorChart p p) = EuclideanSpace.single 0 center)
    (hTarget : e.target = {y : Plane | |y 0-center| < radius ∧ |y 1| < radius})
    (he : ContDiffOn ℝ ∞ e e.source) (heInverse : ContDiffOn ℝ ∞ e.symm e.target)
    (hModel : ∀ y ∈ e.target, coordinateFunction f p (e.symm y) =
      coordinateFunction f p (e.symm (EuclideanSpace.single 0 (y 0)))+quad*(y 1)^2) :
    let g : ℝ → ℝ := fun t => coordinateFunction f p (e.symm (EuclideanSpace.single 0 t))
    ContDiffOn ℝ ∞ g (Ioo (center-radius) (center+radius)) ∧
      deriv g center = 0 ∧ deriv (deriv g) center ≠ 0 := by
  let g : ℝ → ℝ := fun t => coordinateFunction f p (e.symm (EuclideanSpace.single 0 t))
  let F : Plane → ℝ := coordinateFunction f p ∘ e.symm
  let I := Ioo (center-radius) (center+radius)
  have hCenter : center ∈ I := ⟨by linarith,by linarith⟩
  have hAxis : ContDiffOn ℝ ∞ g I :=
    native_transverse_axis_contDiffOn S f hf p e center radius hRadius hSource hTarget heInverse
  have hFderiv := native_coordinate_partialHomeomorph_symm_fderiv_eq_zero
    S f hf p hCritical e heInverse hp
  have hFHessian := native_coordinate_partialHomeomorph_symm_hessian_injective
    S f hf hm p hCritical e he heInverse hp
  rw [hPoint] at hFderiv hFHessian
  have hCenterTarget : EuclideanSpace.single 0 center ∈ e.target := by
    rw [← hPoint]
    exact e.map_source hp
  have hGerm : F =ᶠ[𝓝 (EuclideanSpace.single 0 center)]
      (fun y : Plane => g (y 0)+quad*(y 1)^2) := by
    filter_upwards [e.open_target.mem_nhds hCenterTarget] with y hy
    exact hModel y hy
  have hFirst := hGerm.fderiv_eq (𝕜 := ℝ)
  have hSecond := (hGerm.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ F (EuclideanSpace.single 0 center) = 0 at hFderiv
  change Function.Injective (fderiv ℝ (fderiv ℝ F) (EuclideanSpace.single 0 center)) at hFHessian
  rw [hFirst] at hFderiv
  rw [hSecond] at hFHessian
  refine ⟨hAxis,?_,transverse_axis_model_second_deriv_ne_zero g quad center I isOpen_Ioo
    hCenter hAxis hFHessian⟩
  have hScalarDiff : DifferentiableAt ℝ g ((EuclideanSpace.single (0 : Fin 2) center : Plane) 0) := by
    simpa using (hAxis.contDiffAt (isOpen_Ioo.mem_nhds hCenter)).differentiableAt (by simp)
  have hGradient := (transverse_axis_model_hasFDerivAt g quad
    (EuclideanSpace.single 0 center) hScalarDiff).fderiv
  rw [hFderiv] at hGradient
  have hHorizontal := congr_arg (fun A : Plane →L[ℝ] ℝ => A (EuclideanSpace.single 0 1)) hGradient
  simpa using hHorizontal.symm

/-- Every actual original-native Morse critical point generates a whole
quadratic transverse model and an actual nondegenerate critical residual axis.
No chosen-normal, residual nondegeneracy or inverse certificate is input. -/
theorem exists_native_morse_point_model_with_nondegenerate_axis (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    ∃ (L : Plane ≃L[ℝ] Plane) (quad radius : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      |quad| = 1 ∧ 0 < radius ∧ interiorChart p p ∈ e.source ∧
      e.source ⊆ (interiorChart p).target ∧
      e (interiorChart p p) = EuclideanSpace.single 0 ((L.symm (interiorChart p p)) 0) ∧
      e.target = {y : Plane | |y 0-(L.symm (interiorChart p p)) 0| < radius ∧ |y 1| < radius} ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (let center := (L.symm (interiorChart p p)) 0
       let g : ℝ → ℝ := fun t => coordinateFunction f p (e.symm (EuclideanSpace.single 0 t))
       ContDiffOn ℝ ∞ g (Ioo (center-radius) (center+radius)) ∧
         deriv g center = 0 ∧ deriv (deriv g) center ≠ 0) ∧
      (∀ y ∈ e.target, coordinateFunction f p (e.symm y) =
        coordinateFunction f p (e.symm (EuclideanSpace.single 0 (y 0)))+quad*(y 1)^2) := by
  obtain ⟨L,quad,radius,e,hQuad,hRadius,hp,hSource,hPoint,hTarget,he,heInverse,hAxis,hModel⟩ :=
    exists_native_morse_point_transverse_normal_form S f hf hm p hCritical
  refine ⟨L,quad,radius,e,hQuad,hRadius,hp,hSource,hPoint,hTarget,he,heInverse,?_,hModel⟩
  exact native_transverse_axis_critical_nondegenerate S f hf hm p hCritical e quad
    ((L.symm (interiorChart p p)) 0) radius hRadius hp hSource hPoint hTarget he heInverse hModel


/-- A scalar function smooth on a genuine open set has a constructed global
smooth germ. The existing Plane cutoff supplier is pulled back along the
actual zero-axis embedding; no singleton-at-infinity promotion is used. -/
theorem exists_scalar_global_smooth_germ_on_open (g : ℝ → ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hg : ContDiffOn ℝ ∞ g I) (c : ℝ) (hc : c ∈ I) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 c] g := by
  let V : Set Plane := (fun y : Plane => y 0) ⁻¹' I
  have hV : IsOpen V := hI.preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).continuous
  have hPlane : ContDiffOn ℝ ∞ (fun y : Plane => g (y 0)) V :=
    hg.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff.contDiffOn
      (fun y hy => hy)
  have hBase : (EuclideanSpace.single 0 c : Plane) ∈ V := by simpa [V] using hc
  obtain ⟨H,hH,hEq⟩ := SurfaceMorseCharts.exists_global_smooth_germ_on_open hV hPlane hBase
  refine ⟨fun t => H (EuclideanSpace.single 0 t),hH.comp contDiff_planar_zero_axis,?_⟩
  have hT : Tendsto (fun t : ℝ => (EuclideanSpace.single 0 t : Plane)) (𝓝 c)
      (𝓝 (EuclideanSpace.single 0 c)) := contDiff_planar_zero_axis.continuous.continuousAt
  simpa [Function.comp_def] using hEq.comp_tendsto hT

/-- The actual scalar second derivative is the coefficient of the whole
real Hessian bilinear map. Its regularity comes from global smoothness. -/
theorem scalar_hessian_apply (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (c v w : ℝ) :
    fderiv ℝ (fderiv ℝ g) c v w = v*w*deriv (deriv g) c := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (m := ∞) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) c := hdf.contDiffAt.differentiableAt (by simp)
  have hEval := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℝ) c)).fderiv
  have hOne := congr_arg (fun A : ℝ →L[ℝ] ℝ => A 1) hEval
  have hHOne : fderiv ℝ (fderiv ℝ g) c 1 1 = deriv (deriv g) c := by
    change deriv (deriv g) c =
      (fderiv ℝ g c ∘SL (0 : ℝ →L[ℝ] ℝ)+(fderiv ℝ (fderiv ℝ g) c).flip 1) 1 at hOne
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply] using hOne.symm
  calc
    fderiv ℝ (fderiv ℝ g) c v w = v*w*(fderiv ℝ (fderiv ℝ g) c 1 1) := by
      have hv : fderiv ℝ (fderiv ℝ g) c v = v • fderiv ℝ (fderiv ℝ g) c 1 := by
        simpa only [smul_eq_mul,mul_one] using (fderiv ℝ (fderiv ℝ g) c).map_smul v (1 : ℝ)
      have hw : fderiv ℝ (fderiv ℝ g) c 1 w = w*(fderiv ℝ (fderiv ℝ g) c 1 1) := by
        simpa only [smul_eq_mul,mul_one] using (fderiv ℝ (fderiv ℝ g) c 1).map_smul w (1 : ℝ)
      rw [hv]
      simp only [smul_apply,smul_eq_mul,hw]
      ring
    _ = v*w*deriv (deriv g) c := by rw [hHOne]


/-- A genuine nonzero scalar second derivative supplies the actual real-to-dual
Hessian equivalence. Its bijectivity is proved, not provided as a certificate. -/
theorem scalar_hessian_isInvertible (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (c : ℝ)
    (hNonzero : deriv (deriv g) c ≠ 0) : (fderiv ℝ (fderiv ℝ g) c).IsInvertible := by
  let H : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ g) c
  have hi : Function.Injective H := by
    intro a d had
    have h := congr_arg (fun A : ℝ →L[ℝ] ℝ => A 1) had
    change fderiv ℝ (fderiv ℝ g) c a 1 = fderiv ℝ (fderiv ℝ g) c d 1 at h
    rw [scalar_hessian_apply g hg,scalar_hessian_apply g hg] at h
    simp only [mul_one] at h
    exact mul_right_cancel₀ hNonzero h
  have hs : Function.Surjective H := by
    intro A
    refine ⟨A 1/deriv (deriv g) c,?_⟩
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ (fderiv ℝ g) c (A 1/deriv (deriv g) c) w = A w
    rw [scalar_hessian_apply g hg]
    have hA : A w = w*A 1 := by
      simpa only [smul_eq_mul,mul_one] using A.map_smul w (1 : ℝ)
    rw [hA]
    field_simp [hNonzero]
    <;> ring
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (LinearEquiv.ofBijective H.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  refine ⟨L,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- Whole-open-interval smoothness and genuine scalar nondegeneracy generate
an actual Morse OPH in the original scalar domain, smooth in both directions.
Only the existing cutoff and generic Morse suppliers are consumed. -/
theorem exists_scalar_morse_chart_on_open (g : ℝ → ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hg : ContDiffOn ℝ ∞ g I) (c : ℝ) (hc : c ∈ I)
    (hCritical : deriv g c = 0) (hNonzero : deriv (deriv g) c ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, c ∈ e.source ∧ e.source ⊆ I ∧ e c = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, g y = g c+(2 : ℝ)⁻¹*deriv (deriv g) c*(e y)^2 := by
  obtain ⟨G,hG,hEq⟩ := exists_scalar_global_smooth_germ_on_open g I hI hg c hc
  have hGFirst : deriv G c = 0 := hEq.deriv_eq.trans hCritical
  have hGSecond : deriv (deriv G) c ≠ 0 := by
    rw [hEq.deriv.deriv_eq]
    exact hNonzero
  have hGDerivative : fderiv ℝ G c = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp [fderiv_eq_smul_deriv,hGFirst]
  have hM : TauCeti.IsNondegenerateCriticalPoint G c :=
    ⟨hG.contDiffAt.of_le (by norm_num),hGDerivative,scalar_hessian_isInvertible G hG c hGSecond⟩
  obtain ⟨ψ,hcψ,hψBase,hψ,hψInverse,hModel⟩ := hM.exists_morse_chart hG
  obtain ⟨V,hVsub,hV,hcV⟩ := mem_nhds_iff.mp (show {x | G x = g x} ∈ 𝓝 c from hEq)
  let e := ψ.restrOpen (I ∩ V) (hI.inter hV)
  have hSource : e.source = ψ.source ∩ (I ∩ V) := rfl
  have hTarget : e.target ⊆ ψ.target := fun _ hx => hx.1
  have he : ContDiffOn ℝ ∞ e e.source := hψ.mono (fun _ hx => hx.1)
  have heInv : ContDiffOn ℝ ∞ e.symm e.target := hψInverse.mono hTarget
  refine ⟨e,⟨hcψ,hc,hcV⟩,(fun _ hy => hy.2.1),hψBase,he,heInv,?_⟩
  intro y hy
  have hyG : G y = g y := hVsub hy.2.2
  have hcG : G c = g c := hEq.eq_of_nhds
  have h := hModel y hy.1
  rw [hyG,hcG,scalar_hessian_apply G hG,hEq.deriv.deriv_eq] at h
  change g y = g c+(2 : ℝ)⁻¹*deriv (deriv g) c*(ψ y)^2
  convert h using 1 <;> ring


/-- A nonzero actual quadratic coefficient determines a unit sign and a
strictly positive real scale by its signed square root. -/
theorem exists_signed_unit_scale (coefficient : ℝ) (hNonzero : coefficient ≠ 0) :
    ∃ quad scale : ℝ, |quad| = 1 ∧ 0 < scale ∧ coefficient = quad*scale^2 := by
  rcases lt_or_gt_of_ne hNonzero with hNegative | hPositive
  · refine ⟨-1,Real.sqrt (-coefficient),by norm_num,Real.sqrt_pos.mpr (by linarith),?_⟩
    rw [Real.sq_sqrt (by linarith)]
    ring
  · refine ⟨1,Real.sqrt coefficient,by norm_num,Real.sqrt_pos.mpr hPositive,?_⟩
    rw [Real.sq_sqrt (le_of_lt hPositive)]
    ring

/-- The generated scalar Morse chart is normalized to a literal unit sign.
The coordinate scale and its inverse are actual continuous linear equivalences,
so both directions remain smooth on their whole open domains. -/
theorem exists_scalar_signed_morse_chart_on_open (g : ℝ → ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hg : ContDiffOn ℝ ∞ g I) (c : ℝ) (hc : c ∈ I)
    (hCritical : deriv g c = 0) (hNonzero : deriv (deriv g) c ≠ 0) :
    ∃ (quad : ℝ) (e : OpenPartialHomeomorph ℝ ℝ), |quad| = 1 ∧
      c ∈ e.source ∧ e.source ⊆ I ∧ e c = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, g y = g c+quad*(e y)^2 := by
  obtain ⟨ψ,hcψ,hψSource,hψBase,hψ,hψInverse,hModel⟩ :=
    exists_scalar_morse_chart_on_open g I hI hg c hc hCritical hNonzero
  let coefficient := (2 : ℝ)⁻¹*deriv (deriv g) c
  have hCoefficient : coefficient ≠ 0 := mul_ne_zero (by norm_num) hNonzero
  obtain ⟨quad,scale,hQuad,hScale,hScaleSquare⟩ := exists_signed_unit_scale coefficient hCoefficient
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 scale (ne_of_gt hScale))
  let e := ψ.trans L.toHomeomorph.toOpenPartialHomeomorph
  have he : ContDiffOn ℝ ∞ e e.source :=
    L.contDiff.comp_contDiffOn (hψ.mono (fun _ hy => hy.1))
  have heInverse : ContDiffOn ℝ ∞ e.symm e.target :=
    hψInverse.comp L.symm.contDiff.contDiffOn (fun _ hy => hy.2)
  refine ⟨quad,e,hQuad,⟨hcψ,mem_univ _⟩,(fun _ hy => hψSource hy.1),?_,he,heInverse,?_⟩
  · change L (ψ c) = 0
    rw [hψBase]
    exact L.map_zero
  · intro y hy
    have h := hModel y hy.1
    change g y = g c+coefficient*(ψ y)^2 at h
    change g y = g c+quad*(L (ψ y))^2
    have hL : L (ψ y) = (ψ y)*scale := by simp [L,ContinuousLinearEquiv.unitsEquivAut_apply]
    rw [hL,h,hScaleSquare]
    ring


/-- The actual scalar coordinate change lifted to the first Plane coordinate,
with the second coordinate fixed, using the existing literal product OPH. -/
def scalarAxisProduct (d : OpenPartialHomeomorph ℝ ℝ) : OpenPartialHomeomorph Plane Plane :=
  (planeCoordinateEquiv.toHomeomorph.toOpenPartialHomeomorph.trans
    (d.prod (OpenPartialHomeomorph.refl ℝ))).trans
      planeCoordinateEquiv.symm.toHomeomorph.toOpenPartialHomeomorph

theorem scalarAxisProduct_apply (d : OpenPartialHomeomorph ℝ ℝ) (x : Plane) :
    scalarAxisProduct d x = planeCoordinateEquiv.symm (d (planeCoordinateEquiv x).1,
      (planeCoordinateEquiv x).2) := rfl

theorem scalarAxisProduct_symm_apply (d : OpenPartialHomeomorph ℝ ℝ) (y : Plane) :
    (scalarAxisProduct d).symm y = planeCoordinateEquiv.symm (d.symm (planeCoordinateEquiv y).1,
      (planeCoordinateEquiv y).2) := rfl

theorem scalarAxisProduct_source (d : OpenPartialHomeomorph ℝ ℝ) :
    (scalarAxisProduct d).source = {x : Plane | x 0 ∈ d.source} := by
  ext x
  simp [scalarAxisProduct,OpenPartialHomeomorph.trans_source,planeCoordinateEquiv_apply]

theorem scalarAxisProduct_target (d : OpenPartialHomeomorph ℝ ℝ) :
    (scalarAxisProduct d).target = {y : Plane | y 0 ∈ d.target} := by
  ext y
  simp [scalarAxisProduct,OpenPartialHomeomorph.trans_target,planeCoordinateEquiv_apply]

/-- Product smoothness on all actual source/target points supplies both Plane
coordinate directions, without introducing a native atlas or inverse certificate. -/
theorem scalarAxisProduct_contDiffOn (d : OpenPartialHomeomorph ℝ ℝ)
    (hd : ContDiffOn ℝ ∞ d d.source) :
    ContDiffOn ℝ ∞ (scalarAxisProduct d) (scalarAxisProduct d).source := by
  have hProduct : ContDiffOn ℝ ∞ (Prod.map d id) (d.source ×ˢ (univ : Set ℝ)) :=
    hd.prodMap contDiffOn_id
  have hCoordinates : ContDiffOn ℝ ∞ (fun x : Plane =>
      Prod.map d id (planeCoordinateEquiv x)) (scalarAxisProduct d).source :=
    hProduct.comp planeCoordinateEquiv.contDiff.contDiffOn (by
      intro x hx
      rw [scalarAxisProduct_source] at hx
      exact ⟨by simpa only [planeCoordinateEquiv_apply,Set.mem_setOf_eq] using hx,mem_univ _⟩)
  exact planeCoordinateEquiv.symm.contDiff.comp_contDiffOn hCoordinates

theorem scalarAxisProduct_symm_contDiffOn (d : OpenPartialHomeomorph ℝ ℝ)
    (hd : ContDiffOn ℝ ∞ d.symm d.target) :
    ContDiffOn ℝ ∞ (scalarAxisProduct d).symm (scalarAxisProduct d).target := by
  have hProduct : ContDiffOn ℝ ∞ (Prod.map d.symm id) (d.target ×ˢ (univ : Set ℝ)) :=
    hd.prodMap contDiffOn_id
  have hCoordinates : ContDiffOn ℝ ∞ (fun x : Plane =>
      Prod.map d.symm id (planeCoordinateEquiv x)) (scalarAxisProduct d).target :=
    hProduct.comp planeCoordinateEquiv.contDiff.contDiffOn (by
      intro x hx
      rw [scalarAxisProduct_target] at hx
      exact ⟨by simpa only [planeCoordinateEquiv_apply,Set.mem_setOf_eq] using hx,mem_univ _⟩)
  exact planeCoordinateEquiv.symm.contDiff.comp_contDiffOn hCoordinates


/-- Both actual nondegenerate scalar directions are normalized in the original
coordinate domain. The resulting whole-target signed quadratic identity has
no chosen Hessian, index, inverse or chart certificate as an input. -/
theorem exists_native_morse_point_signed_quadratic_model (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    ∃ (axisQuad normalQuad : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      |axisQuad| = 1 ∧ |normalQuad| = 1 ∧ interiorChart p p ∈ e.source ∧
      e.source ⊆ (interiorChart p).target ∧ e (interiorChart p p) = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.target, coordinateFunction f p (e.symm z) =
        f (p : S.carrier)+axisQuad*(z 0)^2+normalQuad*(z 1)^2 := by
  obtain ⟨L,normalQuad,radius,E,hNormalQuad,hRadius,hp,hSource,hPoint,hTarget,
      hE,hEInverse,hResidual,hModel⟩ :=
    exists_native_morse_point_model_with_nondegenerate_axis S f hf hm p hCritical
  let center := (L.symm (interiorChart p p)) 0
  let g : ℝ → ℝ := fun t => coordinateFunction f p (E.symm (EuclideanSpace.single 0 t))
  let I := Ioo (center-radius) (center+radius)
  have hCenter : center ∈ I := ⟨by linarith,by linarith⟩
  obtain ⟨axisQuad,d,hAxisQuad,hCenterD,hDSource,hDPoint,hd,hdInverse,hScalarModel⟩ :=
    exists_scalar_signed_morse_chart_on_open g I isOpen_Ioo hResidual.1 center hCenter
      hResidual.2.1 hResidual.2.2
  let P := scalarAxisProduct d
  let e := E.trans P
  have hPointP : E (interiorChart p p) ∈ P.source := by
    rw [hPoint,scalarAxisProduct_source]
    change center ∈ d.source
    exact hCenterD
  have he : ContDiffOn ℝ ∞ e e.source :=
    (scalarAxisProduct_contDiffOn d hd).comp (hE.mono (fun _ hx => hx.1))
      (fun _ hx => hx.2)
  have heInverse : ContDiffOn ℝ ∞ e.symm e.target :=
    hEInverse.comp ((scalarAxisProduct_symm_contDiffOn d hdInverse).mono
      (fun _ hy => hy.1)) (fun _ hy => hy.2)
  have hBase : e (interiorChart p p) = 0 := by
    change scalarAxisProduct d (E (interiorChart p p)) = 0
    rw [hPoint,scalarAxisProduct_apply,planeCoordinateEquiv_apply]
    change planeCoordinateEquiv.symm (d center,0) = 0
    rw [hDPoint]
    exact planeCoordinateEquiv.symm.map_zero
  have hCenterValue : g center = f (p : S.carrier) := by
    change coordinateFunction f p (E.symm (EuclideanSpace.single 0 center)) = f (p : S.carrier)
    rw [← hPoint,E.left_inv hp]
    simp only [coordinateFunction,(interiorChart p).left_inv (mem_chart_source Plane p)]
  refine ⟨axisQuad,normalQuad,e,hAxisQuad,hNormalQuad,⟨hp,hPointP⟩,
    (fun _ hx => hSource hx.1),hBase,he,heInverse,?_⟩
  intro z hz
  let y := P.symm z
  have hyTarget : y ∈ E.target := hz.2
  have hyP : y ∈ P.source := P.map_target hz.1
  have hyD : y 0 ∈ d.source := by
    rw [scalarAxisProduct_source] at hyP
    exact hyP
  have hCoordinates : (d (y 0),y 1) = (z 0,z 1) := by
    have h := congr_arg planeCoordinateEquiv (P.right_inv hz.1)
    change planeCoordinateEquiv (scalarAxisProduct d y) = planeCoordinateEquiv z at h
    simpa only [scalarAxisProduct_apply,ContinuousLinearEquiv.apply_symm_apply,
      planeCoordinateEquiv_apply] using h
  have hFirst : d (y 0) = z 0 := congr_arg Prod.fst hCoordinates
  have hSecond : y 1 = z 1 := congr_arg Prod.snd hCoordinates
  change coordinateFunction f p (E.symm y) =
    f (p : S.carrier)+axisQuad*(z 0)^2+normalQuad*(z 1)^2
  rw [hModel y hyTarget]
  change g (y 0)+normalQuad*(y 1)^2 =
    f (p : S.carrier)+axisQuad*(z 0)^2+normalQuad*(z 1)^2
  rw [hScalarModel (y 0) hyD,hFirst,hSecond,hCenterValue]


/-- Every genuine open Plane neighbourhood of zero contains a whole centered
literal coordinate square. The radius is obtained from the actual metric ball. -/
theorem exists_centered_plane_box_subset_of_isOpen (U : Set Plane) (hU : IsOpen U)
    (hZero : (0 : Plane) ∈ U) :
    ∃ radius : ℝ, 0 < radius ∧ {z : Plane | |z 0| < radius ∧ |z 1| < radius} ⊆ U := by
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hU 0 hZero
  let radius := δ/2
  have hRadius : 0 < radius := by dsimp [radius];positivity
  refine ⟨radius,hRadius,?_⟩
  intro z hz
  have hNormSq : ‖z‖^2 = (z 0)^2+(z 1)^2 := by
    simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq z
  have hFirst : (z 0)^2 < radius^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg (z 0)) (le_of_lt hRadius)).mpr hz.1
  have hSecond : (z 1)^2 < radius^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg (z 1)) (le_of_lt hRadius)).mpr hz.2
  have hBound : ‖z‖^2 < δ^2 := by
    dsimp [radius] at hFirst hSecond
    nlinarith [sq_nonneg δ]
  have hNorm : ‖z‖ < δ := (sq_lt_sq₀ (norm_nonneg z) (le_of_lt hδ)).mp hBound
  exact hBall (by simpa only [Metric.mem_ball,dist_zero_right] using hNorm)

/-- The generated original-native signed model is restricted to an actual
whole literal centered box. Both smooth inverse directions and the whole
actual function identity are preserved; no target rectangle is an input. -/
theorem exists_native_morse_point_signed_box (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    ∃ (axisQuad normalQuad radius : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      |axisQuad| = 1 ∧ |normalQuad| = 1 ∧ 0 < radius ∧ interiorChart p p ∈ e.source ∧
      e.source ⊆ (interiorChart p).target ∧ e (interiorChart p p) = 0 ∧
      e.target = {z : Plane | |z 0| < radius ∧ |z 1| < radius} ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.target, coordinateFunction f p (e.symm z) =
        f (p : S.carrier)+axisQuad*(z 0)^2+normalQuad*(z 1)^2 := by
  obtain ⟨axisQuad,normalQuad,E,hAxis,hNormal,hp,hSource,hPoint,hE,hEInverse,hModel⟩ :=
    exists_native_morse_point_signed_quadratic_model S f hf hm p hCritical
  have hZeroTarget : (0 : Plane) ∈ E.target := hPoint ▸ E.map_source hp
  obtain ⟨radius,hRadius,hBox⟩ :=
    exists_centered_plane_box_subset_of_isOpen E.target E.open_target hZeroTarget
  let B : Set Plane := {z | |z 0| < radius ∧ |z 1| < radius}
  have hB : IsOpen B :=
    (isOpen_Iio.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).continuous.abs).inter
      (isOpen_Iio.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).continuous.abs)
  let V := E.source ∩ E ⁻¹' B
  have hV : IsOpen V := E.continuousOn.isOpen_inter_preimage E.open_source hB
  let e := E.restrOpen V hV
  have hTarget : e.target = B := by
    ext z
    constructor
    · intro hz
      have h : E (E.symm z) ∈ B := hz.2.2
      rwa [E.right_inv hz.1] at h
    · intro hz
      have hzTarget : z ∈ E.target := hBox hz
      exact ⟨hzTarget,E.map_target hzTarget,by change E (E.symm z) ∈ B; rwa [E.right_inv hzTarget]⟩
  have he : ContDiffOn ℝ ∞ e e.source := hE.mono (fun _ hx => hx.1)
  have heInv : ContDiffOn ℝ ∞ e.symm e.target := hEInverse.mono (fun _ hz => hz.1)
  have hpV : interiorChart p p ∈ V :=
    ⟨hp,by change E (interiorChart p p) ∈ B; rw [hPoint];simpa [B] using And.intro hRadius hRadius⟩
  refine ⟨axisQuad,normalQuad,radius,e,hAxis,hNormal,hRadius,⟨hp,hpV⟩,
    (fun _ hx => hSource hx.1),hPoint,hTarget,he,heInv,?_⟩
  intro z hz
  exact hModel z hz.1


/-- The signed box is an actual native interior chart, with an inverse that is
C∞ as a map into the unchanged original boundary-model surface. -/
theorem exists_native_interior_morse_point_signed_box (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    ∃ (axisQuad normalQuad radius : ℝ)
      (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane),
      |axisQuad| = 1 ∧ |normalQuad| = 1 ∧ 0 < radius ∧ p ∈ ψ.source ∧ ψ p = 0 ∧
      IsOpen ((Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source) ∧
      ψ.target = {z : Plane | |z 0| < radius ∧ |z 1| < radius} ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
      ContMDiffOn ordinaryModel boundaryModel ∞
        (fun z : Plane => (ψ.symm z : S.carrier)) ψ.target ∧
      (∀ z ∈ ψ.target, f (ψ.symm z : S.carrier) =
        f (p : S.carrier)+axisQuad*(z 0)^2+normalQuad*(z 1)^2) ∧
      (∀ q ∈ ψ.source, f (q : S.carrier) =
        f (p : S.carrier)+axisQuad*(ψ q 0)^2+normalQuad*(ψ q 1)^2) := by
  obtain ⟨axisQuad,normalQuad,radius,e,hAxis,hNormal,hRadius,hp,hSource,hPoint,
      hTarget,he,heInverse,hModel⟩ :=
    exists_native_morse_point_signed_box S f hf hm p hCritical
  let c := interiorChart p
  let ψ := c.trans e
  have hpChart : p ∈ c.source := mem_chart_source HalfPlane (p : S.carrier)
  have hpψ : p ∈ ψ.source := ⟨hpChart,hp⟩
  have hψTarget : ψ.target = e.target := by
    change e.target ∩ e.symm ⁻¹' c.target = e.target
    ext z
    constructor
    · exact fun hz => hz.1
    · intro hz
      exact ⟨hz,hSource (e.symm.map_source hz)⟩
  have hc : ContMDiffOn ordinaryModel ordinaryModel ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
      (I := ordinaryModel) (n := ∞) p)
  have hcInverse : ContMDiffOn ordinaryModel ordinaryModel ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
      (I := ordinaryModel) (n := ∞) p)
  have hψ : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source := by
    change ContMDiffOn ordinaryModel ordinaryModel ∞ (e ∘ c) ψ.source
    exact he.contMDiffOn.comp (hc.mono (fun _ h => h.1)) (fun _ h => h.2)
  have hψInverse : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target := by
    change ContMDiffOn ordinaryModel ordinaryModel ∞ (c.symm ∘ e.symm) ψ.target
    exact hcInverse.comp (heInverse.contMDiffOn.mono (fun _ h => h.1))
      (fun _ h => h.2)
  have hOriginalInverse : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun z : Plane => (ψ.symm z : S.carrier)) ψ.target :=
    interior_inclusion_contMDiff.comp_contMDiffOn hψInverse
  have hWhole : ∀ z ∈ ψ.target, f (ψ.symm z : S.carrier) =
      f (p : S.carrier)+axisQuad*(z 0)^2+normalQuad*(z 1)^2 := by
    intro z hz
    change coordinateFunction f p (e.symm z) = _
    exact hModel z (hψTarget ▸ hz)
  refine ⟨axisQuad,normalQuad,radius,ψ,hAxis,hNormal,hRadius,hpψ,?_,?_,
    hψTarget.trans hTarget,hψ,hψInverse,hOriginalInverse,hWhole,?_⟩
  · exact hPoint
  · exact interior_inclusion_isOpenEmbedding.isOpenMap _ ψ.open_source
  · intro q hq
    have h := hWhole (ψ q) (ψ.map_source hq)
    rw [ψ.left_inv hq] at h
    exact h


/-- Positive signed coordinates give a genuine local minimum in the original
surface topology, rather than merely in a replacement coordinate space. -/
theorem native_signed_box_isLocalMin (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (p : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (hp : p ∈ ψ.source)
    (hOpen : IsOpen ((Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source))
    (hModel : ∀ q ∈ ψ.source, f (q : S.carrier) =
      f (p : S.carrier)+(ψ q 0)^2+(ψ q 1)^2) :
    IsLocalMin f (p : S.carrier) := by
  change ∀ᶠ q in 𝓝 (p : S.carrier), f (p : S.carrier) ≤ f q
  filter_upwards [hOpen.mem_nhds (show (p : S.carrier) ∈
      (Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source from ⟨p,hp,rfl⟩)]
    with q hq
  obtain ⟨qI,hqI,rfl⟩ := hq
  rw [hModel qI hqI]
  nlinarith [sq_nonneg (ψ qI 0),sq_nonneg (ψ qI 1)]

/-- Negative signed coordinates similarly give an actual local maximum. -/
theorem native_signed_box_isLocalMax (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (p : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (hp : p ∈ ψ.source)
    (hOpen : IsOpen ((Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source))
    (hModel : ∀ q ∈ ψ.source, f (q : S.carrier) =
      f (p : S.carrier)-(ψ q 0)^2-(ψ q 1)^2) :
    IsLocalMax f (p : S.carrier) := by
  change ∀ᶠ q in 𝓝 (p : S.carrier), f q ≤ f (p : S.carrier)
  filter_upwards [hOpen.mem_nhds (show (p : S.carrier) ∈
      (Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source from ⟨p,hp,rfl⟩)]
    with q hq
  obtain ⟨qI,hqI,rfl⟩ := hq
  rw [hModel qI hqI]
  nlinarith [sq_nonneg (ψ qI 0),sq_nonneg (ψ qI 1)]

/-- Both actual coordinate axes meet every original-surface neighborhood,
and their scalar values are exactly the two signed square values. -/
theorem native_signed_box_axis_points_in_nhds (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (p : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (axisQuad normalQuad : ℝ) (hp : p ∈ ψ.source) (hPoint : ψ p = 0)
    (hModel : ∀ z ∈ ψ.target, f (ψ.symm z : S.carrier) =
      f (p : S.carrier)+axisQuad*(z 0)^2+normalQuad*(z 1)^2)
    (U : Set S.carrier) (hU : U ∈ 𝓝 (p : S.carrier)) :
    ∃ (a : ℝ) (q0 q1 : S.carrier), 0 < a ∧ q0 ∈ U ∧ q1 ∈ U ∧
      f q0 = f (p : S.carrier)+axisQuad*a^2 ∧
      f q1 = f (p : S.carrier)+normalQuad*a^2 := by
  have hZero : (0 : Plane) ∈ ψ.target := hPoint ▸ ψ.map_source hp
  have hInverseZero : (ψ.symm (0 : Plane) : S.carrier) = p := by
    rw [← hPoint,ψ.left_inv hp]
  have hG : ContinuousAt (fun z : Plane => (ψ.symm z : S.carrier)) 0 :=
    continuous_subtype_val.continuousAt.comp (ψ.continuousAt_symm hZero)
  have hPre : (fun z : Plane => (ψ.symm z : S.carrier)) ⁻¹' U ∈ 𝓝 0 :=
    hG.preimage_mem_nhds (by simpa only [hInverseZero] using hU)
  have hV : ψ.target ∩ (fun z : Plane => (ψ.symm z : S.carrier)) ⁻¹' U ∈ 𝓝 0 :=
    inter_mem (ψ.open_target.mem_nhds hZero) hPre
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hV
  let a := δ/2
  have ha : 0 < a := by dsimp [a]; linarith
  let z0 : Plane := EuclideanSpace.single 0 a
  let z1 : Plane := EuclideanSpace.single 1 a
  have hz0Ball : z0 ∈ Metric.ball (0 : Plane) δ := by
    rw [Metric.mem_ball,dist_zero_right]
    change ‖PiLp.single (β := fun _ : Fin 2 => ℝ) 2 (0 : Fin 2) a‖ < δ
    rw [PiLp.norm_single,Real.norm_eq_abs,abs_of_pos ha]
    dsimp [a]; linarith
  have hz1Ball : z1 ∈ Metric.ball (0 : Plane) δ := by
    rw [Metric.mem_ball,dist_zero_right]
    change ‖PiLp.single (β := fun _ : Fin 2 => ℝ) 2 (1 : Fin 2) a‖ < δ
    rw [PiLp.norm_single,Real.norm_eq_abs,abs_of_pos ha]
    dsimp [a]; linarith
  have hz0 := hBall hz0Ball
  have hz1 := hBall hz1Ball
  refine ⟨a,(ψ.symm z0 : S.carrier),(ψ.symm z1 : S.carrier),ha,hz0.2,hz1.2,?_,?_⟩
  · simpa [z0,EuclideanSpace.single,PiLp.single_apply] using hModel z0 hz0.1
  · simpa [z1,EuclideanSpace.single,PiLp.single_apply] using hModel z1 hz1.1

/-- Every actual Morse critical point in the unchanged original surface is a
local minimum, a local maximum, or has both strict scalar sides in every
original-surface neighborhood. This is a genuine local-type conclusion. -/
theorem native_morse_critical_point_local_trichotomy (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    IsLocalMin f (p : S.carrier) ∨ IsLocalMax f (p : S.carrier) ∨
      ∀ U : Set S.carrier, U ∈ 𝓝 (p : S.carrier) →
        ∃ qLow qHigh : S.carrier, qLow ∈ U ∧ qHigh ∈ U ∧
          f qLow < f (p : S.carrier) ∧ f (p : S.carrier) < f qHigh := by
  obtain ⟨qa,qt,radius,ψ,hA,hT,hRadius,hp,hPoint,hOpen,hTarget,hψ,hψI,hOriginalI,
      hModel,hSourceModel⟩ :=
    exists_native_interior_morse_point_signed_box S f hf hm p hCritical
  have hQa : qa = 1 ∨ qa = -1 := by
    rcases le_total 0 qa with hn | hn
    · left; simpa only [abs_of_nonneg hn] using hA
    · right; rw [abs_of_nonpos hn] at hA; linarith
  have hQt : qt = 1 ∨ qt = -1 := by
    rcases le_total 0 qt with hn | hn
    · left; simpa only [abs_of_nonneg hn] using hT
    · right; rw [abs_of_nonpos hn] at hT; linarith
  rcases hQa with hQa | hQa <;> rcases hQt with hQt | hQt
  · left
    apply native_signed_box_isLocalMin S f p ψ hp hOpen
    intro q hq
    simpa only [hQa,hQt,one_mul] using hSourceModel q hq
  · right; right
    intro U hU
    obtain ⟨a,q0,q1,ha,hq0,hq1,hf0,hf1⟩ :=
      native_signed_box_axis_points_in_nhds S f p ψ qa qt hp hPoint hModel U hU
    rw [hQa] at hf0; rw [hQt] at hf1
    refine ⟨q1,q0,hq1,hq0,?_,?_⟩ <;> nlinarith [sq_pos_of_pos ha]
  · right; right
    intro U hU
    obtain ⟨a,q0,q1,ha,hq0,hq1,hf0,hf1⟩ :=
      native_signed_box_axis_points_in_nhds S f p ψ qa qt hp hPoint hModel U hU
    rw [hQa] at hf0; rw [hQt] at hf1
    refine ⟨q0,q1,hq0,hq1,?_,?_⟩ <;> nlinarith [sq_pos_of_pos ha]
  · right; left
    apply native_signed_box_isLocalMax S f p ψ hp hOpen
    intro q hq
    simpa only [hQa,hQt,neg_one_mul,sub_eq_add_neg] using hSourceModel q hq


/-- The two actual coordinate-axis maps of a native signed box are C∞ into
the original surface and injective on the entire open parameter intervals. -/
theorem native_signed_box_axes_contMDiffOn_and_injOn (S : CompactSurfaceCore.{u})
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (radius : ℝ) (hRadius : 0 < radius)
    (hTarget : ψ.target = {z : Plane | |z 0| < radius ∧ |z 1| < radius})
    (hOriginalInverse : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun z : Plane => (ψ.symm z : S.carrier)) ψ.target) :
    ∀ i : Fin 2,
      ContMDiffOn 𝓘(ℝ, ℝ) boundaryModel ∞
        (fun a : ℝ => (ψ.symm (EuclideanSpace.single i a) : S.carrier))
        (Ioo (-radius) radius) ∧
      Set.InjOn (fun a : ℝ => (ψ.symm (EuclideanSpace.single i a) : S.carrier))
        (Ioo (-radius) radius) := by
  intro i
  have hLine : ContDiff ℝ ∞ (fun a : ℝ => EuclideanSpace.single i a) := by
    have h := contDiff_id.smul
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => EuclideanSpace.single i (1 : ℝ)))
    convert h using 1
    ext a j
    simp [EuclideanSpace.single,PiLp.single_apply]
  have hInto : Set.MapsTo (fun a : ℝ => EuclideanSpace.single i a)
      (Ioo (-radius) radius) ψ.target := by
    intro a ha
    rw [hTarget]
    have hAbs : |a| < radius := abs_lt.mpr ha
    fin_cases i
    · simpa [EuclideanSpace.single,PiLp.single_apply] using And.intro hAbs hRadius
    · simpa [EuclideanSpace.single,PiLp.single_apply] using And.intro hRadius hAbs
  constructor
  · exact hOriginalInverse.comp hLine.contMDiff.contMDiffOn hInto
  · intro a ha b hb h
    have hI : ψ.symm (EuclideanSpace.single i a) =
        ψ.symm (EuclideanSpace.single i b) := Subtype.ext h
    have hCoordinates := ψ.symm.injOn (hInto ha) (hInto hb) hI
    have hScalar := congrArg (fun z : Plane => z i) hCoordinates
    simpa [EuclideanSpace.single,PiLp.single_apply] using hScalar

/-- Within one genuine native box, the two original-surface axes meet at
exactly their common zero parameter. This is local, not a whole-pair arc. -/
theorem native_signed_box_axes_one_intersection (S : CompactSurfaceCore.{u})
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (radius : ℝ) (hRadius : 0 < radius)
    (hTarget : ψ.target = {z : Plane | |z 0| < radius ∧ |z 1| < radius})
    {a b : ℝ} (ha : a ∈ Ioo (-radius) radius) (hb : b ∈ Ioo (-radius) radius) :
    (ψ.symm (EuclideanSpace.single 0 a) : S.carrier) =
        (ψ.symm (EuclideanSpace.single 1 b) : S.carrier) ↔ a = 0 ∧ b = 0 := by
  have hA : EuclideanSpace.single (0 : Fin 2) a ∈ ψ.target := by
    rw [hTarget]
    simpa [EuclideanSpace.single,PiLp.single_apply] using And.intro (abs_lt.mpr ha) hRadius
  have hB : EuclideanSpace.single (1 : Fin 2) b ∈ ψ.target := by
    rw [hTarget]
    simpa [EuclideanSpace.single,PiLp.single_apply] using And.intro hRadius (abs_lt.mpr hb)
  constructor
  · intro h
    have hI : ψ.symm (EuclideanSpace.single 0 a) =
        ψ.symm (EuclideanSpace.single 1 b) := Subtype.ext h
    have hCoordinates := ψ.symm.injOn hA hB hI
    have h0 := congrArg (fun z : Plane => z 0) hCoordinates
    have h1 := congrArg (fun z : Plane => z 1) hCoordinates
    constructor
    · simpa [EuclideanSpace.single,PiLp.single_apply] using h0
    · simpa [EuclideanSpace.single,PiLp.single_apply] using h1.symm
  · rintro ⟨rfl,rfl⟩
    have h0 : EuclideanSpace.single (0 : Fin 2) (0 : ℝ) = (0 : Plane) := by
      ext j; simp [EuclideanSpace.single,PiLp.single_apply]
    have h1 : EuclideanSpace.single (1 : Fin 2) (0 : ℝ) = (0 : Plane) := by
      ext j; simp [EuclideanSpace.single,PiLp.single_apply]
    rw [h0,h1]

/-- Actual native Morse geometry supplies the signed box and both smooth,
injective coordinate axes itself, with their local unique intersection. -/
theorem exists_native_morse_point_signed_axes (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (hf : ContMDiff boundaryModel 𝓘(ℝ, ℝ) ∞ f)
    (hm : IsInteriorMorse f) (p : SurfaceInterior S.carrier)
    (hCritical : IsCritical f (p : S.carrier)) :
    ∃ (qa qt radius : ℝ)
      (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane),
      |qa| = 1 ∧ |qt| = 1 ∧ 0 < radius ∧ p ∈ ψ.source ∧ ψ p = 0 ∧
      ψ.target = {z : Plane | |z 0| < radius ∧ |z 1| < radius} ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
      ContMDiffOn ordinaryModel boundaryModel ∞
        (fun z : Plane => (ψ.symm z : S.carrier)) ψ.target ∧
      (∀ z ∈ ψ.target, f (ψ.symm z : S.carrier) =
        f (p : S.carrier)+qa*(z 0)^2+qt*(z 1)^2) ∧
      (∀ i : Fin 2,
        ContMDiffOn 𝓘(ℝ, ℝ) boundaryModel ∞
          (fun a : ℝ => (ψ.symm (EuclideanSpace.single i a) : S.carrier))
          (Ioo (-radius) radius) ∧
        Set.InjOn (fun a : ℝ => (ψ.symm (EuclideanSpace.single i a) : S.carrier))
          (Ioo (-radius) radius)) ∧
      (∀ a ∈ Ioo (-radius) radius, ∀ b ∈ Ioo (-radius) radius,
        (ψ.symm (EuclideanSpace.single 0 a) : S.carrier) =
          (ψ.symm (EuclideanSpace.single 1 b) : S.carrier) ↔ a = 0 ∧ b = 0) := by
  obtain ⟨qa,qt,radius,ψ,hA,hT,hRadius,hp,hPoint,hOpen,hTarget,hψ,hψI,hOriginalI,
      hModel,hSourceModel⟩ :=
    exists_native_interior_morse_point_signed_box S f hf hm p hCritical
  exact ⟨qa,qt,radius,ψ,hA,hT,hRadius,hp,hPoint,hTarget,hψ,hψI,hOriginalI,hModel,
    native_signed_box_axes_contMDiffOn_and_injOn S ψ radius hRadius hTarget hOriginalI,
    fun _ ha _ hb => native_signed_box_axes_one_intersection S ψ radius hRadius hTarget ha hb⟩


/-- A local minimum in the original topology is equivalent to both actual
signed coefficients being positive. This removes coordinate-choice ambiguity. -/
theorem native_signed_box_localMin_iff (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (p : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (qa qt : ℝ) (hA : |qa| = 1) (hT : |qt| = 1)
    (hp : p ∈ ψ.source) (hPoint : ψ p = 0)
    (hOpen : IsOpen ((Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source))
    (hModel : ∀ z ∈ ψ.target, f (ψ.symm z : S.carrier) =
      f (p : S.carrier)+qa*(z 0)^2+qt*(z 1)^2) :
    IsLocalMin f (p : S.carrier) ↔ qa = 1 ∧ qt = 1 := by
  constructor
  · intro hMin
    obtain ⟨a,q0,q1,ha,hq0,hq1,hf0,hf1⟩ :=
      native_signed_box_axis_points_in_nhds S f p ψ qa qt hp hPoint hModel
        {q : S.carrier | f (p : S.carrier) ≤ f q} hMin
    have hSq : 0 < a^2 := sq_pos_of_pos ha
    have hQa : 0 ≤ qa := by
      by_contra hNeg
      have hProduct := mul_neg_of_neg_of_pos (lt_of_not_ge hNeg) hSq
      change f (p : S.carrier) ≤ f q0 at hq0
      linarith [hf0]
    have hQt : 0 ≤ qt := by
      by_contra hNeg
      have hProduct := mul_neg_of_neg_of_pos (lt_of_not_ge hNeg) hSq
      change f (p : S.carrier) ≤ f q1 at hq1
      linarith [hf1]
    exact ⟨by simpa only [abs_of_nonneg hQa] using hA,
      by simpa only [abs_of_nonneg hQt] using hT⟩
  · rintro ⟨rfl,rfl⟩
    apply native_signed_box_isLocalMin S f p ψ hp hOpen
    intro q hq
    have h := hModel (ψ q) (ψ.map_source hq)
    rw [ψ.left_inv hq] at h
    simpa only [one_mul] using h

/-- The corresponding maximum criterion is also intrinsic to the original
surface topology, so all genuine native signed boxes have the same local type. -/
theorem native_signed_box_localMax_iff (S : CompactSurfaceCore.{u})
    (f : S.carrier → ℝ) (p : SurfaceInterior S.carrier)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (qa qt : ℝ) (hA : |qa| = 1) (hT : |qt| = 1)
    (hp : p ∈ ψ.source) (hPoint : ψ p = 0)
    (hOpen : IsOpen ((Subtype.val : SurfaceInterior S.carrier → S.carrier) '' ψ.source))
    (hModel : ∀ z ∈ ψ.target, f (ψ.symm z : S.carrier) =
      f (p : S.carrier)+qa*(z 0)^2+qt*(z 1)^2) :
    IsLocalMax f (p : S.carrier) ↔ qa = -1 ∧ qt = -1 := by
  constructor
  · intro hMax
    obtain ⟨a,q0,q1,ha,hq0,hq1,hf0,hf1⟩ :=
      native_signed_box_axis_points_in_nhds S f p ψ qa qt hp hPoint hModel
        {q : S.carrier | f q ≤ f (p : S.carrier)} hMax
    have hSq : 0 < a^2 := sq_pos_of_pos ha
    have hQa : qa ≤ 0 := by
      by_contra hPos
      have hProduct := mul_pos (lt_of_not_ge hPos) hSq
      change f q0 ≤ f (p : S.carrier) at hq0
      linarith [hf0]
    have hQt : qt ≤ 0 := by
      by_contra hPos
      have hProduct := mul_pos (lt_of_not_ge hPos) hSq
      change f q1 ≤ f (p : S.carrier) at hq1
      linarith [hf1]
    rw [abs_of_nonpos hQa] at hA
    rw [abs_of_nonpos hQt] at hT
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    apply native_signed_box_isLocalMax S f p ψ hp hOpen
    intro q hq
    have h := hModel (ψ q) (ψ.map_source hq)
    rw [ψ.left_inv hq] at h
    simpa only [neg_one_mul,sub_eq_add_neg] using h


/-- Each ordinary Euclidean coordinate line has an injective actual manifold
differential, for either coordinate rather than only the zero-axis. -/
theorem planar_coordinate_axis_mfderiv_injective (i : Fin 2) (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ) ordinaryModel
      (fun a : ℝ => (EuclideanSpace.single i a : Plane)) t) := by
  let A : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single i (1 : ℝ))
  have hFun : (fun a : ℝ => (EuclideanSpace.single i a : Plane)) = A := by
    ext a j
    simp [A,EuclideanSpace.single,PiLp.single_apply]
  have hA : Function.Injective A := by
    intro a b h
    have hScalar := congrArg (fun z : Plane => z i) h
    simpa [A,EuclideanSpace.single,PiLp.single_apply] using hScalar
  rw [hFun]
  change Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) A t)
  rw [mfderiv_eq_fderiv,A.hasFDerivAt.fderiv]
  intro a b h
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective
  apply hA
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A t)).symm.injective
  exact h

/-- Actual native box inverses transport both coordinate-axis immersions to
the original surface. The inclusion differential is the existing literal id. -/
theorem native_signed_box_axes_mfderiv_injective (S : CompactSurfaceCore.{u})
    (ψ : OpenPartialHomeomorph (SurfaceInterior S.carrier) Plane)
    (radius : ℝ) (hRadius : 0 < radius)
    (hTarget : ψ.target = {z : Plane | |z 0| < radius ∧ |z 1| < radius})
    (hForward : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source)
    (hInverse : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target) :
    ∀ (i : Fin 2) (t : ℝ), t ∈ Ioo (-radius) radius →
      Function.Injective (mfderiv 𝓘(ℝ) boundaryModel
        (fun a : ℝ => (ψ.symm (EuclideanSpace.single i a) : S.carrier)) t) := by
  intro i t ht
  let axis : ℝ → Plane := fun a => EuclideanSpace.single i a
  let lift : ℝ → SurfaceInterior S.carrier := ψ.symm ∘ axis
  have hAxis : ContDiff ℝ ∞ axis := by
    have h := contDiff_id.smul
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => EuclideanSpace.single i (1 : ℝ)))
    convert h using 1
    ext a j
    simp [axis,EuclideanSpace.single,PiLp.single_apply]
  have hAxisDiff : MDifferentiableAt 𝓘(ℝ) ordinaryModel axis t :=
    hAxis.contMDiff.mdifferentiableAt (by simp)
  have htAxis : axis t ∈ ψ.target := by
    rw [hTarget]
    have hAbs : |t| < radius := abs_lt.mpr ht
    fin_cases i
    · simpa [axis,EuclideanSpace.single,PiLp.single_apply] using And.intro hAbs hRadius
    · simpa [axis,EuclideanSpace.single,PiLp.single_apply] using And.intro hRadius hAbs
  have hψ : ψ.MDifferentiable ordinaryModel ordinaryModel :=
    ⟨hForward.mdifferentiableOn (by simp),hInverse.mdifferentiableOn (by simp)⟩
  have hInverseDiff := hψ.mdifferentiableAt_symm htAxis
  have hLiftDiff : MDifferentiableAt 𝓘(ℝ) ordinaryModel lift t :=
    hInverseDiff.comp t hAxisDiff
  have hInclusionDiff : MDifferentiableAt ordinaryModel boundaryModel
      (Subtype.val : SurfaceInterior S.carrier → S.carrier) (lift t) :=
    interior_inclusion_contMDiff.mdifferentiableAt (by simp)
  change Function.Injective (mfderiv 𝓘(ℝ) boundaryModel
    ((Subtype.val : SurfaceInterior S.carrier → S.carrier) ∘ lift) t)
  rw [mfderiv_comp t hInclusionDiff hLiftDiff,
    native_original_interior_inclusion_mfderiv_eq_id S (lift t)]
  have hLiftInjective : Function.Injective (mfderiv 𝓘(ℝ) ordinaryModel lift t) := by
    change Function.Injective (mfderiv 𝓘(ℝ) ordinaryModel (ψ.symm ∘ axis) t)
    rw [mfderiv_comp t hInverseDiff hAxisDiff]
    exact (hψ.symm.mfderiv_injective htAxis).comp (planar_coordinate_axis_mfderiv_injective i t)
  intro a b h
  apply hLiftInjective
  change (mfderiv 𝓘(ℝ) ordinaryModel lift t) a = (mfderiv 𝓘(ℝ) ordinaryModel lift t) b at h
  exact h


/-- The actual middle derivative sign orders the two critical scalar values.
Whole∞ on the original open interval is sufficient for this step. -/
theorem scalar_two_critical_value_order_on_open (g : ℝ → ℝ)
    (L p q R : ℝ) (hg : ContDiffOn ℝ ∞ g (Ioo L R))
    (hLp : L < p) (hpq : p < q) (hqR : q < R)
    (hMiddle : ∀ t ∈ Ioo p q, deriv g t < 0) : g q < g p := by
  have hCont : ContinuousOn g (Icc p q) := hg.continuousOn.mono (by
    intro t ht
    exact ⟨lt_of_lt_of_le hLp ht.1,lt_of_le_of_lt ht.2 hqR⟩)
  have hAnti : StrictAntiOn g (Icc p q) :=
    strictAntiOn_of_deriv_neg (convex_Icc p q) hCont (by
      intro t ht
      rw [interior_Icc] at ht
      exact hMiddle t ht)
  exact hAnti ⟨le_refl p,hpq.le⟩ ⟨hpq.le,le_refl q⟩ hpq

/-- The required cubic constants are determined by the genuine critical
values, with positive scale and exactly matching left/right critical values. -/
theorem scalar_two_critical_cubic_value_calibration (leftValue rightValue : ℝ)
    (hOrder : rightValue < leftValue) :
    let a := (leftValue+rightValue)/2
    let scale := 3*(leftValue-rightValue)/4
    0 < scale ∧
      a+scale*(((-1 : ℝ)^3)/3-(-1)) = leftValue ∧
      a+scale*(((1 : ℝ)^3)/3-1) = rightValue := by
  dsimp
  refine ⟨by linarith,?_,?_⟩ <;> ring

theorem unit_cancellation_cubic_contDiff :
    ContDiff ℝ ∞ (fun t : ℝ => t^3/3-t) := by fun_prop

theorem unit_cancellation_cubic_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ => x^3/3-x) (t^2-1) t := by
  convert (((hasDerivAt_id t).pow 3).div_const 3).sub (hasDerivAt_id t) using 1
  · ext x; simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
  · simp only [id_eq]; ring

theorem unit_cancellation_cubic_deriv (t : ℝ) :
    deriv (fun x : ℝ => x^3/3-x) t = t^2-1 :=
  (unit_cancellation_cubic_hasDerivAt t).deriv

/-- The left polynomial branch is genuinely strictly increasing, including
the critical endpoint. No inverse/homeomorphism certificate is assumed. -/
theorem unit_cancellation_cubic_strictMonoOn_left :
    StrictMonoOn (fun t : ℝ => t^3/3-t) (Iic (-1)) := by
  intro x hx y hy hxy
  have hGap : 0 < y-x := sub_pos.mpr hxy
  have hProduct : 0 < (x-y)*(x+2*y) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hxy) (by change y ≤ -1 at hy; linarith)
  have hSquare : 1 ≤ y^2 := by
    change y ≤ -1 at hy
    nlinarith [sq_nonneg (y+1)]
  have hFactor : 0 < x^2+x*y+y^2-3 := by nlinarith
  have hPositive := mul_pos hGap hFactor
  nlinarith

/-- The middle polynomial branch is genuinely strictly decreasing on the
whole closed critical-point interval. -/
theorem unit_cancellation_cubic_strictAntiOn_middle :
    StrictAntiOn (fun t : ℝ => t^3/3-t) (Icc (-1) 1) := by
  intro x hx y hy hxy
  have hX : x^2 ≤ 1 := by
    have h := mul_nonneg (show 0 ≤ 1-x by linarith [hx.2])
      (show 0 ≤ 1+x by linarith [hx.1])
    nlinarith
  have hY : y^2 ≤ 1 := by
    have h := mul_nonneg (show 0 ≤ 1-y by linarith [hy.2])
      (show 0 ≤ 1+y by linarith [hy.1])
    nlinarith
  have hGap : 0 < y-x := sub_pos.mpr hxy
  have hSquaredGap : 0 < (y-x)^2 := sq_pos_of_pos hGap
  have hFactor : 0 < 3-(x^2+x*y+y^2) := by nlinarith
  have hPositive := mul_pos hGap hFactor
  nlinarith

/-- The right branch is likewise strictly increasing with its actual
critical endpoint. -/
theorem unit_cancellation_cubic_strictMonoOn_right :
    StrictMonoOn (fun t : ℝ => t^3/3-t) (Ici 1) := by
  intro x hx y hy hxy
  have hGap : 0 < y-x := sub_pos.mpr hxy
  have hProduct : 0 < (y-x)*(y+2*x) :=
    mul_pos hGap (by change 1 ≤ x at hx; linarith)
  have hSquare : 1 ≤ x^2 := by
    change 1 ≤ x at hx
    nlinarith [sq_nonneg (x-1)]
  have hFactor : 0 < x^2+x*y+y^2-3 := by nlinarith
  have hPositive := mul_pos hGap hFactor
  nlinarith


/-- Genuine continuous strictly increasing interval maps have actual inverse
homeomorphisms. The inverse is built by IVT and compactness, not an input. -/
theorem exists_strictMono_closed_interval_homeomorph (g : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hMono : StrictMonoOn g (Icc a b)) :
    ∃ e : Icc a b ≃ₜ Icc (g a) (g b), ∀ t, (e t : ℝ) = g t := by
  let F : Icc a b → Icc (g a) (g b) := fun t => ⟨g t,
    ⟨hMono.monotoneOn ⟨le_rfl,hab⟩ t.property t.property.1,
     hMono.monotoneOn t.property ⟨hab,le_rfl⟩ t.property.2⟩⟩
  have hF : Bijective F := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact hMono.injOn x.property y.property (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx,hgx⟩ := intermediate_value_Icc hab hg y.property
      exact ⟨⟨x,hx⟩,Subtype.ext hgx⟩
  have hFc : Continuous F := by
    apply Continuous.subtype_mk
    exact hg.domRestrict
  let e := (Equiv.ofBijective F hF).toHomeomorphOfContinuousClosed hFc hFc.isClosedMap
  exact ⟨e,fun _ => rfl⟩

/-- The decreasing version uses its true reversed value interval and also
constructs, rather than assumes, the continuous inverse. -/
theorem exists_strictAnti_closed_interval_homeomorph (g : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hAnti : StrictAntiOn g (Icc a b)) :
    ∃ e : Icc a b ≃ₜ Icc (g b) (g a), ∀ t, (e t : ℝ) = g t := by
  let F : Icc a b → Icc (g b) (g a) := fun t => ⟨g t,
    ⟨hAnti.antitoneOn t.property ⟨hab,le_rfl⟩ t.property.2,
     hAnti.antitoneOn ⟨le_rfl,hab⟩ t.property t.property.1⟩⟩
  have hF : Bijective F := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact hAnti.injOn x.property y.property (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx,hgx⟩ := intermediate_value_Icc' hab hg y.property
      exact ⟨⟨x,hx⟩,Subtype.ext hgx⟩
  have hFc : Continuous F := by
    apply Continuous.subtype_mk
    exact hg.domRestrict
  let e := (Equiv.ofBijective F hF).toHomeomorphOfContinuousClosed hFc hFc.isClosedMap
  exact ⟨e,fun _ => rfl⟩

/-- An explicit finite polynomial bound supplies endpoint room for IVT. -/
theorem unit_cancellation_cubic_large_bound (v : ℝ) :
    let K := 3+|v|
    1 < K ∧ v < K^3/3-K ∧ (-K)^3/3-(-K) < v := by
  dsimp
  let K := 3+|v|
  have hK : 3 ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (abs_nonneg v)
  have hKv : |v| < K := by dsimp [K]; linarith
  have hKpos : 0 < K := by linarith
  have hSq : 9 ≤ K^2 := by nlinarith [sq_nonneg (K-3)]
  have hProd : 0 ≤ K*(K^2-9) := mul_nonneg hKpos.le (by linarith)
  change 1 < K ∧ v < K^3/3-K ∧ (-K)^3/3-(-K) < v
  refine ⟨by linarith,?_,?_⟩
  · nlinarith [le_abs_self v]
  · nlinarith [neg_abs_le v]

/-- Actual left and right cubic inverse endpoints are obtained from finite
IVT. No inverse map or chart is assumed. -/
theorem unit_cancellation_cubic_exists_left_endpoint (v : ℝ) (hv : v < 2/3) :
    ∃ u : ℝ, u < -1 ∧ u^3/3-u = v := by
  obtain ⟨hK,hUpper,hLower⟩ := unit_cancellation_cubic_large_bound v
  let K := 3+|v|
  have hc : ContinuousOn (fun x : ℝ => x^3/3-x) (Icc (-K) (-1)) :=
    unit_cancellation_cubic_contDiff.continuous.continuousOn
  have hvals : v ∈ Icc ((-K)^3/3-(-K)) (((-1 : ℝ)^3)/3-(-1)) := by
    constructor
    · exact hLower.le
    · norm_num; exact hv.le
  obtain ⟨u,hu,hvalue⟩ := intermediate_value_Icc (by dsimp [K]; linarith [hK]) hc hvals
  refine ⟨u,lt_of_le_of_ne hu.2 ?_,hvalue⟩
  intro hEq
  have hbad := hvalue
  rw [hEq] at hbad
  norm_num at hbad
  linarith

theorem unit_cancellation_cubic_exists_right_endpoint (v : ℝ) (hv : -2/3 < v) :
    ∃ u : ℝ, 1 < u ∧ u^3/3-u = v := by
  obtain ⟨hK,hUpper,hLower⟩ := unit_cancellation_cubic_large_bound v
  let K := 3+|v|
  have hc : ContinuousOn (fun x : ℝ => x^3/3-x) (Icc 1 K) :=
    unit_cancellation_cubic_contDiff.continuous.continuousOn
  have hvals : v ∈ Icc (((1 : ℝ)^3)/3-1) (K^3/3-K) := by
    constructor
    · norm_num; linarith [hv.le]
    · exact hUpper.le
  obtain ⟨u,hu,hvalue⟩ := intermediate_value_Icc hK.le hc hvals
  refine ⟨u,lt_of_le_of_ne hu.1 ?_,hvalue⟩
  intro hEq
  have hbad := hvalue
  rw [← hEq] at hbad
  norm_num at hbad
  linarith

/-- Genuine endpoint values beyond the other critical value force stronger
room than merely lying outside the critical points. -/
theorem unit_cancellation_cubic_outer_endpoint_room (uL uR vL vR : ℝ)
    (hL : uL < -1) (hR : 1 < uR)
    (hLv : uL^3/3-uL = vL) (hRv : uR^3/3-uR = vR)
    (hvL : vL < -2/3) (hvR : 2/3 < vR) : uL < -2 ∧ 2 < uR := by
  constructor
  · by_contra hn
    have hle : -2 ≤ uL := le_of_not_gt hn
    have hm := unit_cancellation_cubic_strictMonoOn_left.monotoneOn
      (show (-2 : ℝ) ∈ Iic (-1) by norm_num) (show uL ∈ Iic (-1) from hL.le) hle
    change ((-2 : ℝ)^3)/3-(-2) ≤ uL^3/3-uL at hm
    rw [hLv] at hm
    norm_num at hm
    linarith
  · by_contra hn
    have hle : uR ≤ 2 := le_of_not_gt hn
    have hm := unit_cancellation_cubic_strictMonoOn_right.monotoneOn
      (show uR ∈ Ici (1 : ℝ) from hR.le) (show (2 : ℝ) ∈ Ici 1 by norm_num) hle
    change uR^3/3-uR ≤ ((2 : ℝ)^3)/3-2 at hm
    rw [hRv] at hm
    norm_num at hm
    linarith


/-- Two increasing actual branches with matching endpoint values supply a
unique value-conjugating increasing homeomorphism, including both endpoints. -/
theorem exists_strictMono_interval_conjugacy (g h : ℝ → ℝ) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc c d))
    (hgm : StrictMonoOn g (Icc a b)) (hhm : StrictMonoOn h (Icc c d))
    (hleft : g a = h c) (hright : g b = h d) :
    ∃ e : Icc a b ≃ₜ Icc c d,
      (∀ t, h (e t) = g t) ∧ StrictMono e ∧
      (e ⟨a,⟨le_rfl,hab⟩⟩ : ℝ) = c ∧ (e ⟨b,⟨hab,le_rfl⟩⟩ : ℝ) = d := by
  obtain ⟨eg,heg⟩ := exists_strictMono_closed_interval_homeomorph g a b hab hg hgm
  obtain ⟨eh,heh⟩ := exists_strictMono_closed_interval_homeomorph h c d hcd hh hhm
  let v : Icc (g a) (g b) ≃ₜ Icc (h c) (h d) :=
    Homeomorph.setCongr (by rw [hleft,hright])
  let e := eg.trans (v.trans eh.symm)
  have hid : ∀ t, h (e t) = g t := by
    intro t
    rw [← heh (e t)]
    change (eh (eh.symm (v (eg t))) : ℝ) = g t
    rw [eh.apply_symm_apply]
    exact heg t
  refine ⟨e,hid,?_,?_,?_⟩
  · intro x y hxy
    change (e x : ℝ) < (e y : ℝ)
    apply (hhm.lt_iff_lt (e x).property (e y).property).mp
    rw [hid x,hid y]
    exact hgm x.property y.property hxy
  · apply hhm.injOn (e ⟨a,⟨le_rfl,hab⟩⟩).property ⟨le_rfl,hcd⟩
    rw [hid,hleft]
  · apply hhm.injOn (e ⟨b,⟨hab,le_rfl⟩⟩).property ⟨hcd,le_rfl⟩
    rw [hid,hright]

/-- Both decreasing branches still yield an increasing coordinate change.
The middle critical endpoints are matched by actual value injectivity. -/
theorem exists_strictAnti_interval_conjugacy (g h : ℝ → ℝ) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc c d))
    (hga : StrictAntiOn g (Icc a b)) (hha : StrictAntiOn h (Icc c d))
    (hleft : g a = h c) (hright : g b = h d) :
    ∃ e : Icc a b ≃ₜ Icc c d,
      (∀ t, h (e t) = g t) ∧ StrictMono e ∧
      (e ⟨a,⟨le_rfl,hab⟩⟩ : ℝ) = c ∧ (e ⟨b,⟨hab,le_rfl⟩⟩ : ℝ) = d := by
  obtain ⟨eg,heg⟩ := exists_strictAnti_closed_interval_homeomorph g a b hab hg hga
  obtain ⟨eh,heh⟩ := exists_strictAnti_closed_interval_homeomorph h c d hcd hh hha
  let v : Icc (g b) (g a) ≃ₜ Icc (h d) (h c) :=
    Homeomorph.setCongr (by rw [hleft,hright])
  let e := eg.trans (v.trans eh.symm)
  have hid : ∀ t, h (e t) = g t := by
    intro t
    rw [← heh (e t)]
    change (eh (eh.symm (v (eg t))) : ℝ) = g t
    rw [eh.apply_symm_apply]
    exact heg t
  refine ⟨e,hid,?_,?_,?_⟩
  · intro x y hxy
    change (e x : ℝ) < (e y : ℝ)
    apply (hha.lt_iff_gt (e y).property (e x).property).mp
    rw [hid y,hid x]
    exact hga x.property y.property hxy
  · apply hha.injOn (e ⟨a,⟨le_rfl,hab⟩⟩).property ⟨le_rfl,hcd⟩
    rw [hid,hleft]
  · apply hha.injOn (e ⟨b,⟨hab,le_rfl⟩⟩).property ⟨hcd,le_rfl⟩
    rw [hid,hright]


/-- Adjacent genuine increasing inverse branches glue continuously and
strictly increasingly. The seam is checked by their actual endpoint values. -/
theorem exists_two_interval_branch_glue (a b c A B C : ℝ)
    (hab : a < b) (hbc : b < c)
    (eL : Icc a b ≃ₜ Icc A B) (eR : Icc b c ≃ₜ Icc B C)
    (hmL : StrictMono eL) (hmR : StrictMono eR)
    (heL : (eL ⟨b,⟨hab.le,le_rfl⟩⟩ : ℝ) = B)
    (heR : (eR ⟨b,⟨le_rfl,hbc.le⟩⟩ : ℝ) = B) :
    ∃ F : ℝ → ℝ, Continuous F ∧ StrictMonoOn F (Icc a c) ∧
      (∀ t (ht : t ∈ Icc a b), F t = (eL ⟨t,ht⟩ : ℝ)) ∧
      (∀ t (ht : t ∈ Icc b c), F t = (eR ⟨t,ht⟩ : ℝ)) := by
  let fL := IccExtend hab.le (fun t => (eL t : ℝ))
  let fR := IccExtend hbc.le (fun t => (eR t : ℝ))
  have hL : ∀ t (ht : t ∈ Icc a b), fL t = (eL ⟨t,ht⟩ : ℝ) := by
    intro t ht; exact IccExtend_of_mem hab.le _ ht
  have hR : ∀ t (ht : t ∈ Icc b c), fR t = (eR ⟨t,ht⟩ : ℝ) := by
    intro t ht; exact IccExtend_of_mem hbc.le _ ht
  have hLc : Continuous fL := (continuous_subtype_val.comp eL.continuous).Icc_extend'
  have hRc : Continuous fR := (continuous_subtype_val.comp eR.continuous).Icc_extend'
  let F := fun t : ℝ => if t ≤ b then fL t else fR t
  have hFc : Continuous F := hLc.if_le hRc continuous_id continuous_const (by
    intro x hx
    change x = b at hx
    subst x
    change IccExtend hab.le (fun t => (eL t : ℝ)) b =
      IccExtend hbc.le (fun t => (eR t : ℝ)) b
    rw [IccExtend_right,IccExtend_left,heL,heR])
  have hFL : ∀ t (ht : t ∈ Icc a b), F t = (eL ⟨t,ht⟩ : ℝ) := by
    intro t ht
    change (if t ≤ b then fL t else fR t) = _
    rw [if_pos ht.2,hL t ht]
  have hFR : ∀ t (ht : t ∈ Icc b c), F t = (eR ⟨t,ht⟩ : ℝ) := by
    intro t ht
    by_cases htb : t ≤ b
    · have heq : t = b := le_antisymm htb ht.1
      subst t
      rw [hFL b ⟨hab.le,le_rfl⟩,heL,heR]
    · change (if t ≤ b then fL t else fR t) = _
      rw [if_neg htb,hR t ht]
  have hFm : StrictMonoOn F (Icc a c) := by
    intro x hx y hy hxy
    by_cases hxL : x ≤ b
    · by_cases hyL : y ≤ b
      · rw [hFL x ⟨hx.1,hxL⟩,hFL y ⟨hy.1,hyL⟩]
        exact hmL hxy
      · have hby : b < y := lt_of_not_ge hyL
        rw [hFL x ⟨hx.1,hxL⟩,hFR y ⟨hby.le,hy.2⟩]
        have hstrict := hmR (a := ⟨b,⟨le_rfl,hbc.le⟩⟩)
          (b := ⟨y,⟨hby.le,hy.2⟩⟩) hby
        change (eR ⟨b,⟨le_rfl,hbc.le⟩⟩ : ℝ) < (eR ⟨y,⟨hby.le,hy.2⟩⟩ : ℝ) at hstrict
        rw [heR] at hstrict
        exact lt_of_le_of_lt (eL ⟨x,⟨hx.1,hxL⟩⟩).property.2 hstrict
    · have hbx : b < x := lt_of_not_ge hxL
      have hby : b < y := hbx.trans hxy
      rw [hFR x ⟨hbx.le,hx.2⟩,hFR y ⟨hby.le,hy.2⟩]
      exact hmR hxy
  exact ⟨F,hFc,hFm,hFL,hFR⟩


/-- A genuine continuous increasing map on a compact interval yields its
whole open-interval partial homeomorphism, with inverse constructed by IVT.
This statement makes no smoothness assertion. -/
theorem exists_strictMono_interval_openPartialHomeomorph
    (F : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hFc : Continuous F) (hFm : StrictMonoOn F (Icc a b)) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, e.source = Ioo a b ∧
      e.target = Ioo (F a) (F b) ∧ (e : ℝ → ℝ) = F ∧
      StrictMonoOn e e.source := by
  obtain ⟨E,hE⟩ := exists_strictMono_closed_interval_homeomorph F a b hab.le
    hFc.continuousOn hFm
  have hFab : F a < F b := hFm ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  let G := IccExtend hFab.le (fun y => (E.symm y : ℝ))
  have hGc : Continuous G := (continuous_subtype_val.comp E.symm.continuous).Icc_extend'
  have hG : ∀ y (hy : y ∈ Icc (F a) (F b)), G y = (E.symm ⟨y,hy⟩ : ℝ) := by
    intro y hy
    exact IccExtend_of_mem hFab.le _ hy
  have hFG : ∀ y ∈ Icc (F a) (F b), F (G y) = y := by
    intro y hy
    rw [hG y hy,← hE (E.symm ⟨y,hy⟩),E.apply_symm_apply]
  have hGF : ∀ x ∈ Icc a b, G (F x) = x := by
    intro x hx
    have hFx : F x ∈ Icc (F a) (F b) :=
      ⟨hFm.monotoneOn ⟨le_rfl,hab.le⟩ hx hx.1,
       hFm.monotoneOn hx ⟨hab.le,le_rfl⟩ hx.2⟩
    rw [hG (F x) hFx]
    have hEq : (⟨F x,hFx⟩ : Icc (F a) (F b)) = E ⟨x,hx⟩ :=
      Subtype.ext (hE ⟨x,hx⟩).symm
    rw [hEq,E.symm_apply_apply]
  have hGtarget : ∀ y ∈ Ioo (F a) (F b), G y ∈ Ioo a b := by
    intro y hy
    have hxcc := (E.symm ⟨y,⟨hy.1.le,hy.2.le⟩⟩).property
    rw [← hG y ⟨hy.1.le,hy.2.le⟩] at hxcc
    have hxy := hFG y ⟨hy.1.le,hy.2.le⟩
    constructor
    · apply lt_of_le_of_ne hxcc.1
      intro hEq
      rw [← hEq] at hxy
      exact (ne_of_lt hy.1) hxy
    · apply lt_of_le_of_ne hxcc.2
      intro hEq
      rw [hEq] at hxy
      exact (ne_of_gt hy.2) hxy
  let e : OpenPartialHomeomorph ℝ ℝ := {
    toFun := F, invFun := G, source := Ioo a b, target := Ioo (F a) (F b)
    map_source' := by
      intro x hx
      exact ⟨hFm ⟨le_rfl,hab.le⟩ ⟨hx.1.le,hx.2.le⟩ hx.1,
        hFm ⟨hx.1.le,hx.2.le⟩ ⟨hab.le,le_rfl⟩ hx.2⟩
    map_target' := hGtarget
    left_inv' := fun x hx => hGF x ⟨hx.1.le,hx.2.le⟩
    right_inv' := fun y hy => hFG y ⟨hy.1.le,hy.2.le⟩
    continuousOn_toFun := hFc.continuousOn
    continuousOn_invFun := hGc.continuousOn
    open_source := isOpen_Ioo
    open_target := isOpen_Ioo }
  exact ⟨e,rfl,rfl,rfl,hFm.mono Ioo_subset_Icc_self⟩

/-- Three actual interval conjugacies glue to one continuous increasing
coordinate. Their two critical seams are genuine endpoint identities. -/
theorem exists_three_interval_branch_glue (a b c d A B C D : ℝ)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (eL : Icc a b ≃ₜ Icc A B) (eM : Icc b c ≃ₜ Icc B C)
    (eR : Icc c d ≃ₜ Icc C D)
    (hmL : StrictMono eL) (hmM : StrictMono eM) (hmR : StrictMono eR)
    (heLa : (eL ⟨a,⟨le_rfl,hab.le⟩⟩ : ℝ) = A)
    (heLb : (eL ⟨b,⟨hab.le,le_rfl⟩⟩ : ℝ) = B)
    (heMb : (eM ⟨b,⟨le_rfl,hbc.le⟩⟩ : ℝ) = B)
    (heMc : (eM ⟨c,⟨hbc.le,le_rfl⟩⟩ : ℝ) = C)
    (heRc : (eR ⟨c,⟨le_rfl,hcd.le⟩⟩ : ℝ) = C)
    (heRd : (eR ⟨d,⟨hcd.le,le_rfl⟩⟩ : ℝ) = D) :
    ∃ F : ℝ → ℝ, Continuous F ∧ StrictMonoOn F (Icc a d) ∧
      (∀ t (ht : t ∈ Icc a b), F t = (eL ⟨t,ht⟩ : ℝ)) ∧
      (∀ t (ht : t ∈ Icc b c), F t = (eM ⟨t,ht⟩ : ℝ)) ∧
      (∀ t (ht : t ∈ Icc c d), F t = (eR ⟨t,ht⟩ : ℝ)) ∧
      F a = A ∧ F b = B ∧ F c = C ∧ F d = D := by
  obtain ⟨F12,h12c,h12m,h12L,h12M⟩ :=
    exists_two_interval_branch_glue a b c A B C hab hbc eL eM hmL hmM heLb heMb
  have h12a : F12 a = A := (h12L a ⟨le_rfl,hab.le⟩).trans heLa
  have h12cval : F12 c = C := (h12M c ⟨hbc.le,le_rfl⟩).trans heMc
  obtain ⟨E12,hE12⟩ := exists_strictMono_closed_interval_homeomorph F12 a c
    (hab.trans hbc).le h12c.continuousOn h12m
  let v : Icc (F12 a) (F12 c) ≃ₜ Icc A C :=
    Homeomorph.setCongr (by rw [h12a,h12cval])
  let e12 := E12.trans v
  have he12 : ∀ t, (e12 t : ℝ) = F12 t := by
    intro t
    exact hE12 t
  have hm12 : StrictMono e12 := by
    intro x y hxy
    change (e12 x : ℝ) < (e12 y : ℝ)
    rw [he12 x,he12 y]
    exact h12m x.property y.property hxy
  have he12c : (e12 ⟨c,⟨(hab.trans hbc).le,le_rfl⟩⟩ : ℝ) = C :=
    (he12 _).trans h12cval
  obtain ⟨F,hFc,hFm,hF12,hFR⟩ := exists_two_interval_branch_glue a c d A C D
    (hab.trans hbc) hcd e12 eR hm12 hmR he12c heRc
  have hFL : ∀ t (ht : t ∈ Icc a b), F t = (eL ⟨t,ht⟩ : ℝ) := by
    intro t ht
    rw [hF12 t ⟨ht.1,ht.2.trans hbc.le⟩,he12,h12L t ht]
  have hFM : ∀ t (ht : t ∈ Icc b c), F t = (eM ⟨t,ht⟩ : ℝ) := by
    intro t ht
    rw [hF12 t ⟨hab.le.trans ht.1,ht.2⟩,he12,h12M t ht]
  exact ⟨F,hFc,hFm,hFL,hFM,hFR,
    (hFL a ⟨le_rfl,hab.le⟩).trans heLa,
    (hFL b ⟨hab.le,le_rfl⟩).trans heLb,
    (hFM c ⟨hbc.le,le_rfl⟩).trans heMc,
    (hFR d ⟨hcd.le,le_rfl⟩).trans heRd⟩

/-- Actual scalar derivative signs and endpoint value room supply the whole
increasing cubic topological conjugacy, including both critical points and
stronger outer cubic room. Smoothness is a separate analytic step. -/
theorem exists_whole_scalar_two_critical_cubic_topological_chart
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (L p q R : ℝ) (hLp : L < p) (hpq : p < q) (hqR : q < R)
    (hLeft : ∀ t ∈ Ioo L p, 0 < deriv g t)
    (hMiddle : ∀ t ∈ Ioo p q, deriv g t < 0)
    (hRight : ∀ t ∈ Ioo q R, 0 < deriv g t)
    (hLeftValue : g L < g q) (hRightValue : g p < g R) :
    ∃ (a scale uL uR : ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
      a = (g p+g q)/2 ∧ scale = 3*(g p-g q)/4 ∧ 0 < scale ∧
      uL < -2 ∧ 2 < uR ∧ e.source = Ioo L R ∧ e.target = Ioo uL uR ∧
      e p = -1 ∧ e q = 1 ∧ StrictMonoOn e e.source ∧
      ∀ t ∈ e.source, g t = a+scale*((e t)^3/3-e t) := by
  have hOrder := scalar_two_critical_value_order_on_open g L p q R hg.contDiffOn
    hLp hpq hqR hMiddle
  let a := (g p+g q)/2
  let scale := 3*(g p-g q)/4
  have hScale : 0 < scale := by dsimp [scale]; linarith
  have hScaleNe : scale ≠ 0 := ne_of_gt hScale
  let N := fun t : ℝ => (g t-a)/scale
  let C := fun t : ℝ => t^3/3-t
  have hNc : Continuous N := (hg.continuous.sub continuous_const).div_const scale
  have hCc : Continuous C := unit_cancellation_cubic_contDiff.continuous
  have hNp : N p = 2/3 := by
    dsimp [N]
    apply (div_eq_iff hScaleNe).mpr
    dsimp [a,scale]
    ring
  have hNq : N q = -2/3 := by
    dsimp [N]
    apply (div_eq_iff hScaleNe).mpr
    dsimp [a,scale]
    ring
  have hNL : N L < -2/3 := by
    rw [← hNq]
    exact (div_lt_div_iff_of_pos_right hScale).mpr (sub_lt_sub_right hLeftValue a)
  have hNR : 2/3 < N R := by
    rw [← hNp]
    exact (div_lt_div_iff_of_pos_right hScale).mpr (sub_lt_sub_right hRightValue a)
  obtain ⟨uL,huL,hCL⟩ := unit_cancellation_cubic_exists_left_endpoint (N L) (by linarith)
  obtain ⟨uR,huR,hCR⟩ := unit_cancellation_cubic_exists_right_endpoint (N R) (by linarith)
  obtain ⟨hRoomL,hRoomR⟩ := unit_cancellation_cubic_outer_endpoint_room
    uL uR (N L) (N R) huL huR hCL hCR hNL hNR
  have hgmL : StrictMonoOn g (Icc L p) :=
    strictMonoOn_of_deriv_pos (convex_Icc L p) hg.continuous.continuousOn (by
      intro t ht
      rw [interior_Icc] at ht
      exact hLeft t ht)
  have hgaM : StrictAntiOn g (Icc p q) :=
    strictAntiOn_of_deriv_neg (convex_Icc p q) hg.continuous.continuousOn (by
      intro t ht
      rw [interior_Icc] at ht
      exact hMiddle t ht)
  have hgmR : StrictMonoOn g (Icc q R) :=
    strictMonoOn_of_deriv_pos (convex_Icc q R) hg.continuous.continuousOn (by
      intro t ht
      rw [interior_Icc] at ht
      exact hRight t ht)
  have hmL : StrictMonoOn N (Icc L p) := by
    intro x hx y hy hxy
    exact (div_lt_div_iff_of_pos_right hScale).mpr
      (sub_lt_sub_right (hgmL hx hy hxy) a)
  have haM : StrictAntiOn N (Icc p q) := by
    intro x hx y hy hxy
    exact (div_lt_div_iff_of_pos_right hScale).mpr
      (sub_lt_sub_right (hgaM hx hy hxy) a)
  have hmR : StrictMonoOn N (Icc q R) := by
    intro x hx y hy hxy
    exact (div_lt_div_iff_of_pos_right hScale).mpr
      (sub_lt_sub_right (hgmR hx hy hxy) a)
  have hCmL : StrictMonoOn C (Icc uL (-1)) :=
    unit_cancellation_cubic_strictMonoOn_left.mono (by intro t ht; exact ht.2)
  have hCaM : StrictAntiOn C (Icc (-1) 1) := unit_cancellation_cubic_strictAntiOn_middle
  have hCmR : StrictMonoOn C (Icc 1 uR) :=
    unit_cancellation_cubic_strictMonoOn_right.mono (by intro t ht; exact ht.1)
  have hCp : N p = C (-1) := by rw [hNp]; norm_num [C]
  have hCq : N q = C 1 := by rw [hNq]; norm_num [C]
  obtain ⟨eL,hiL,heLm,heLL,heLp⟩ := exists_strictMono_interval_conjugacy
    N C L p uL (-1) hLp.le huL.le hNc.continuousOn hCc.continuousOn
    hmL hCmL hCL.symm hCp
  obtain ⟨eM,hiM,heMm,heMp,heMq⟩ := exists_strictAnti_interval_conjugacy
    N C p q (-1) 1 hpq.le (by norm_num) hNc.continuousOn hCc.continuousOn
    haM hCaM hCp hCq
  obtain ⟨eR,hiR,heRm,heRq,heRR⟩ := exists_strictMono_interval_conjugacy
    N C q R 1 uR hqR.le huR.le hNc.continuousOn hCc.continuousOn
    hmR hCmR hCq hCR.symm
  obtain ⟨F,hFc,hFm,hFL,hFM,hFR,hFLv,hFpv,hFqv,hFRv⟩ :=
    exists_three_interval_branch_glue L p q R uL (-1) 1 uR hLp hpq hqR
      eL eM eR heLm heMm heRm heLL heLp heMp heMq heRq heRR
  obtain ⟨e,heS,heT,heF,hem⟩ := exists_strictMono_interval_openPartialHomeomorph
    F L R (hLp.trans (hpq.trans hqR)) hFc hFm
  have hTopTarget : e.target = Ioo uL uR := by rw [heT,hFLv,hFRv]
  refine ⟨a,scale,uL,uR,e,rfl,rfl,hScale,hRoomL,hRoomR,heS,hTopTarget,?_,?_,hem,?_⟩
  · rw [heF,hFpv]
  · rw [heF,hFqv]
  · intro t ht
    rw [heS] at ht
    have hNF : N t = C (F t) := by
      by_cases htp : t ≤ p
      · rw [hFL t ⟨ht.1.le,htp⟩]
        exact (hiL ⟨t,⟨ht.1.le,htp⟩⟩).symm
      · have hpt : p < t := lt_of_not_ge htp
        by_cases htq : t ≤ q
        · rw [hFM t ⟨hpt.le,htq⟩]
          exact (hiM ⟨t,⟨hpt.le,htq⟩⟩).symm
        · have hqt : q < t := lt_of_not_ge htq
          rw [hFR t ⟨hqt.le,ht.2.le⟩]
          exact (hiR ⟨t,⟨hqt.le,ht.2.le⟩⟩).symm
    rw [heF]
    dsimp [N,C] at hNF
    have hEq := (div_eq_iff hScaleNe).mp hNF
    linarith


/-- A regular target value makes a genuine scalar conjugacy smooth at the
original point, through the actual inverse-function theorem. -/
theorem scalar_conjugacy_contDiffAt_of_regular
    (g H : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hH : ContDiff ℝ ∞ H)
    (e : OpenPartialHomeomorph ℝ ℝ) (x : ℝ) (hx : x ∈ e.source)
    (hEq : ∀ t ∈ e.source, g t = H (e t))
    (hRegular : deriv H (e x) ≠ 0) : ContDiffAt ℝ ∞ e x := by
  have hD : HasDerivAt H (deriv H (e x)) (e x) :=
    (hH.differentiable (by simp)).differentiableAt.hasDerivAt
  let φ := hH.contDiffAt.toOpenPartialHomeomorph H
    (hD.hasFDerivAt_equiv hRegular) (by simp)
  have hu : e x ∈ φ.source := hH.contDiffAt.mem_toOpenPartialHomeomorph_source
    (hD.hasFDerivAt_equiv hRegular) (by simp)
  have hφH : (φ : ℝ → ℝ) = H := rfl
  have hInv : ContDiffAt ℝ ∞ φ.symm (H (e x)) := by
    have hAt : ContDiffAt ℝ ∞ φ (φ.symm (H (e x))) := by
      rw [← hφH,φ.left_inv hu]
      rw [hφH]
      exact hH.contDiffAt
    have hDeriv : HasDerivAt φ (deriv H (e x)) (φ.symm (H (e x))) := by
      rw [← hφH,φ.left_inv hu]
      rw [hφH]
      exact hD
    exact φ.contDiffAt_symm_deriv hRegular (by rw [← hφH]; exact φ.map_source hu)
      hDeriv hAt
  have hComp : ContDiffAt ℝ ∞ (φ.symm ∘ g) x := by
    apply ContDiffAt.comp x _ hg.contDiffAt
    rw [hEq x hx]
    exact hInv
  apply hComp.congr_of_eventuallyEq
  have hNearSource : ∀ᶠ t in 𝓝 x, t ∈ e.source := e.open_source.mem_nhds hx
  have hNearPhi : ∀ᶠ t in 𝓝 x, e t ∈ φ.source :=
    (e.continuousAt hx).preimage_mem_nhds (φ.open_source.mem_nhds hu)
  filter_upwards [hNearSource,hNearPhi] with t ht htφ
  change e t = φ.symm (g t)
  rw [hEq t ht,← hφH,φ.left_inv htφ]

/-- A continuous injective square-preserving germ has one fixed linear
sign on its whole interval. The choice follows from actual interval
monotonicity; it is not an assumed smooth inverse certificate. -/
theorem continuous_injective_square_identity_on_interval
    (F : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hFc : ContinuousOn F (Ioo (-r) r)) (hFi : InjOn F (Ioo (-r) r))
    (hF0 : F 0 = 0) (hSquare : ∀ y ∈ Ioo (-r) r, (F y)^2 = y^2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ y ∈ Ioo (-r) r, F y = σ*y := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  rcases hFc.strictMonoOn_of_injOn_Ioo (by linarith) hFi with hm | ha
  · refine ⟨1,Or.inl rfl,?_⟩
    intro y hy
    rw [one_mul]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (hSquare y hy)) with hEq | hEq
    · exact hEq
    · rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
      · have hNeg := hm hy h0 hy0
        rw [hF0,hEq] at hNeg
        linarith
      · subst y; exact hF0
      · have hPos := hm h0 hy hy0
        rw [hF0,hEq] at hPos
        linarith
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro y hy
    rw [neg_one_mul]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (hSquare y hy)) with hEq | hEq
    · rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
      · have hPos := ha hy h0 hy0
        rw [hF0,hEq] at hPos
        linarith
      · subst y; simpa using hF0
      · have hNeg := ha h0 hy hy0
        rw [hF0,hEq] at hNeg
        linarith
    · exact hEq

/-- Two actual BOTH-infinity scalar Morse charts force a continuous
conjugacy to agree locally with a smooth chart composition. The positive
coefficient ratio is a second-jet condition, not a requested chart field. -/
theorem scalar_conjugacy_contDiffAt_of_morse_charts
    (g H : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ) (c d kg kh : ℝ)
    (hc : c ∈ e.source) (hec : e c = d)
    (hEq : ∀ t ∈ e.source, g t = H (e t))
    (hValues : g c = H d) (hkh : kh ≠ 0) (hRatio : 0 < kg/kh)
    (eg eH : OpenPartialHomeomorph ℝ ℝ)
    (hcg : c ∈ eg.source) (hegc : eg c = 0)
    (hegSmooth : ContDiffOn ℝ ∞ eg eg.source)
    (hdH : d ∈ eH.source) (heHd : eH d = 0)
    (heHInvSmooth : ContDiffOn ℝ ∞ eH.symm eH.target)
    (hgM : ∀ t ∈ eg.source, g t = g c+kg*(eg t)^2)
    (hHM : ∀ t ∈ eH.source, H t = H d+kh*(eH t)^2) :
    ContDiffAt ℝ ∞ e c := by
  let κ := Real.sqrt (kg/kh)
  have hκpos : 0 < κ := Real.sqrt_pos.mpr hRatio
  have hκne : κ ≠ 0 := ne_of_gt hκpos
  have hκsq : kh*κ^2 = kg := by
    rw [show κ^2 = kg/kh from Real.sq_sqrt hRatio.le]
    exact mul_div_cancel₀ kg hkh
  let E := eg.symm.trans (e.trans eH)
  have heg0 : eg.symm 0 = c := by rw [← hegc,eg.left_inv hcg]
  have h0E : (0 : ℝ) ∈ E.source := by
    simp only [E,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
      mem_inter_iff,mem_preimage]
    refine ⟨?_,?_⟩
    · rw [← hegc]; exact eg.map_source hcg
    · rw [heg0]
      exact ⟨hc,by rw [hec]; exact hdH⟩
  have hE0 : E 0 = 0 := by
    change eH (e (eg.symm 0)) = 0
    rw [heg0,hec,heHd]
  have hESquare : ∀ y ∈ E.source, (E y)^2 = (κ*y)^2 := by
    intro y hy
    simp only [E,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
      mem_inter_iff,mem_preimage] at hy
    have hgm := hgM (eg.symm y) (eg.map_target hy.1)
    rw [eg.right_inv hy.1] at hgm
    have hhm := hHM (e (eg.symm y)) hy.2.2
    have heq := hEq (eg.symm y) hy.2.1
    have hScalar : kh*(E y)^2 = kg*y^2 := by
      change kh*(eH (e (eg.symm y)))^2 = kg*y^2
      rw [hValues] at hgm
      linarith
    apply (mul_left_cancel₀ hkh)
    calc
      kh*(E y)^2 = kg*y^2 := hScalar
      _ = kh*(κ*y)^2 := by rw [mul_pow,← hκsq]; ring
  let F := fun y : ℝ => E y/κ
  have hFc : ContinuousOn F E.source := E.continuousOn.div_const κ
  have hFi : InjOn F E.source := by
    intro x hx y hy hxy
    apply E.injOn hx hy
    exact (div_left_inj' hκne).mp hxy
  have hF0 : F 0 = 0 := by dsimp [F]; rw [hE0,zero_div]
  have hFSquare : ∀ y ∈ E.source, (F y)^2 = y^2 := by
    intro y hy
    dsimp [F]
    rw [div_pow,hESquare y hy,mul_pow]
    exact mul_div_cancel_left₀ (y^2) (pow_ne_zero 2 hκne)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (E.open_source.mem_nhds h0E)
  have hI : Ioo (-r) r ⊆ E.source := by
    intro y hy
    apply hBall
    simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hy
  obtain ⟨σ,hσ,hFlinear⟩ := continuous_injective_square_identity_on_interval
    F r hr (hFc.mono hI) (hFi.mono hI) hF0 (fun y hy => hFSquare y (hI hy))
  have hEgAt : ContDiffAt ℝ ∞ eg c := hegSmooth.contDiffAt (eg.open_source.mem_nhds hcg)
  have hH0 : (0 : ℝ) ∈ eH.target := by rw [← heHd]; exact eH.map_source hdH
  have hHAt : ContDiffAt ℝ ∞ eH.symm 0 :=
    heHInvSmooth.contDiffAt (eH.open_target.mem_nhds hH0)
  have hScaled : ContDiffAt ℝ ∞ (fun x : ℝ => κ*(σ*eg x)) c :=
    contDiffAt_const.mul (contDiffAt_const.mul hEgAt)
  have hHScaled : ContDiffAt ℝ ∞ eH.symm (κ*(σ*eg c)) := by
    simpa [hegc] using hHAt
  have hPsi : ContDiffAt ℝ ∞ (fun x : ℝ => eH.symm (κ*(σ*eg x))) c :=
    hHScaled.comp c hScaled
  apply hPsi.congr_of_eventuallyEq
  have hNearG : ∀ᶠ x in 𝓝 c, x ∈ eg.source := eg.open_source.mem_nhds hcg
  have hNearI : ∀ᶠ x in 𝓝 c, eg x ∈ Ioo (-r) r := by
    apply (eg.continuousAt hcg).preimage_mem_nhds
    rw [hegc]
    exact isOpen_Ioo.mem_nhds ⟨by linarith,hr⟩
  filter_upwards [hNearG,hNearI] with x hxg hxi
  have hxE := hI hxi
  have hxH : e x ∈ eH.source := by
    simp only [E,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
      mem_inter_iff,mem_preimage] at hxE
    simpa only [eg.left_inv hxg] using hxE.2.2
  have hLinear := hFlinear (eg x) hxi
  change E (eg x)/κ = σ*eg x at hLinear
  have hEeval : E (eg x) = eH (e x) := by
    change eH (e (eg.symm (eg x))) = eH (e x)
    rw [eg.left_inv hxg]
  have hVal : eH (e x) = κ*(σ*eg x) := by
    rw [hEeval] at hLinear
    exact (div_eq_iff hκne).mp hLinear |>.trans (by ring)
  rw [← hVal,eH.left_inv hxH]


/-- A genuine scalar conjugacy is BOTH-infinity at matching nondegenerate
critical points of the same Morse index. The Morse charts are constructed
from the actual functions and their second jets. -/
theorem scalar_conjugacy_both_contDiffAt_of_morse
    (g H : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hH : ContDiff ℝ ∞ H)
    (e : OpenPartialHomeomorph ℝ ℝ) (c d : ℝ)
    (hc : c ∈ e.source) (hec : e c = d)
    (hEq : ∀ t ∈ e.source, g t = H (e t))
    (hgCritical : deriv g c = 0) (hHCritical : deriv H d = 0)
    (hgNonzero : deriv (deriv g) c ≠ 0) (hHNonzero : deriv (deriv H) d ≠ 0)
    (hRatio : 0 < deriv (deriv g) c / deriv (deriv H) d) :
    ContDiffAt ℝ ∞ e c ∧ ContDiffAt ℝ ∞ e.symm d := by
  have hd : d ∈ e.target := by rw [← hec]; exact e.map_source hc
  obtain ⟨eg,hcg,hegSource,hegc,hegSmooth,hegInvSmooth,hgM⟩ :=
    exists_scalar_morse_chart_on_open g e.source e.open_source hg.contDiffOn c hc
      hgCritical hgNonzero
  obtain ⟨eH,hdH,heHSource,heHd,heHSmooth,heHInvSmooth,hHM⟩ :=
    exists_scalar_morse_chart_on_open H e.target e.open_target hH.contDiffOn d hd
      hHCritical hHNonzero
  let kg := (2 : ℝ)⁻¹*deriv (deriv g) c
  let kh := (2 : ℝ)⁻¹*deriv (deriv H) d
  have hkg : kg ≠ 0 := mul_ne_zero (by norm_num) hgNonzero
  have hkh : kh ≠ 0 := mul_ne_zero (by norm_num) hHNonzero
  have hCoefficientRatio : 0 < kg/kh := by
    have hRatEq : kg/kh = deriv (deriv g) c / deriv (deriv H) d := by
      dsimp [kg,kh]
      field_simp
    rw [hRatEq]
    exact hRatio
  have hValues : g c = H d := by rw [← hec]; exact hEq c hc
  have heInv : e.symm d = c := by rw [← hec,e.left_inv hc]
  have hInvEq : ∀ y ∈ e.symm.source, H y = g (e.symm y) := by
    intro y hy
    have h := hEq (e.symm y) (e.map_target hy)
    rw [e.right_inv hy] at h
    exact h.symm
  constructor
  · exact scalar_conjugacy_contDiffAt_of_morse_charts g H e c d kg kh hc hec hEq
      hValues hkh hCoefficientRatio eg eH hcg hegc hegSmooth hdH heHd heHInvSmooth hgM hHM
  · have hReverseRatio : 0 < kh/kg := by
      rw [← inv_div]
      exact inv_pos.mpr hCoefficientRatio
    exact scalar_conjugacy_contDiffAt_of_morse_charts H g e.symm d c kh kg hd heInv
      hInvEq hValues.symm hkg hReverseRatio eH eg hdH heHd heHSmooth hcg hegc hegInvSmooth hHM hgM

/-- The calibrated cubic has its literal first and second derivatives on
the entire real line. -/
theorem calibrated_cancellation_cubic_jets (a scale : ℝ) :
    let H := fun t : ℝ => a+scale*(t^3/3-t)
    ContDiff ℝ ∞ H ∧
      (∀ t, deriv H t = scale*(t^2-1)) ∧
      ∀ t, deriv (deriv H) t = 2*scale*t := by
  dsimp only
  let H := fun t : ℝ => a+scale*(t^3/3-t)
  have hDFun : deriv H = fun t => scale*(t^2-1) := by
    ext t
    dsimp [H]
    rw [deriv_const_add,deriv_const_mul_field,unit_cancellation_cubic_deriv]
  refine ⟨by fun_prop,fun t => congrFun hDFun t,?_⟩
  intro t
  change deriv (deriv H) t = 2*scale*t
  rw [hDFun,deriv_const_mul_field,deriv_sub_const,deriv_pow_field]
  norm_num
  ring

/-- Actual smooth scalar data with two nondegenerate critical points give
a genuine BOTH-infinity whole cubic chart. The whole OPH is generated from
three IVT branches; its critical smoothness comes from genuine Morse germs.
This supplies no native connecting arc or two-dimensional support room. -/
theorem exists_whole_scalar_two_critical_cubic_chart
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (L p q R : ℝ) (hLp : L < p) (hpq : p < q) (hqR : q < R)
    (hp : deriv g p = 0) (hq : deriv g q = 0)
    (hpp : deriv (deriv g) p < 0) (hqq : 0 < deriv (deriv g) q)
    (hLeft : ∀ t ∈ Ioo L p, 0 < deriv g t)
    (hMiddle : ∀ t ∈ Ioo p q, deriv g t < 0)
    (hRight : ∀ t ∈ Ioo q R, 0 < deriv g t)
    (hLeftValue : g L < g q) (hRightValue : g p < g R) :
    ∃ (a scale uL uR : ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
      a = (g p+g q)/2 ∧ scale = 3*(g p-g q)/4 ∧ 0 < scale ∧
      uL < -2 ∧ 2 < uR ∧ e.source = Ioo L R ∧ e.target = Ioo uL uR ∧
      e p = -1 ∧ e q = 1 ∧ StrictMonoOn e e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ t ∈ e.source, g t = a+scale*((e t)^3/3-e t) := by
  obtain ⟨a,scale,uL,uR,e,ha,hScale,hScalePos,huL,huR,heS,heT,heP,heQ,heMono,hEq⟩ :=
    exists_whole_scalar_two_critical_cubic_topological_chart g hg L p q R hLp hpq hqR
      hLeft hMiddle hRight hLeftValue hRightValue
  let H := fun t : ℝ => a+scale*(t^3/3-t)
  obtain ⟨hH,hHD,hHDD⟩ := calibrated_cancellation_cubic_jets a scale
  have hpS : p ∈ e.source := by rw [heS]; exact ⟨hLp,hpq.trans hqR⟩
  have hqS : q ∈ e.source := by rw [heS]; exact ⟨hLp.trans hpq,hqR⟩
  have hHNeg : deriv (deriv H) (-1) < 0 := by rw [hHDD]; linarith
  have hHPos : 0 < deriv (deriv H) 1 := by rw [hHDD]; linarith
  have hSmoothP := scalar_conjugacy_both_contDiffAt_of_morse g H hg hH e p (-1)
    hpS heP hEq hp (by rw [hHD]; norm_num) (ne_of_lt hpp) (ne_of_lt hHNeg)
    (div_pos_of_neg_of_neg hpp hHNeg)
  have hSmoothQ := scalar_conjugacy_both_contDiffAt_of_morse g H hg hH e q 1
    hqS heQ hEq hq (by rw [hHD]; norm_num) (ne_of_gt hqq) (ne_of_gt hHPos)
    (div_pos hqq hHPos)
  have hGRegular : ∀ x ∈ e.source, x ≠ p → x ≠ q → deriv g x ≠ 0 := by
    intro x hx hxp hxq
    rw [heS] at hx
    by_cases hxpLt : x < p
    · exact ne_of_gt (hLeft x ⟨hx.1,hxpLt⟩)
    · have hpx : p < x := lt_of_le_of_ne (le_of_not_gt hxpLt) hxp.symm
      by_cases hxqLt : x < q
      · exact ne_of_lt (hMiddle x ⟨hpx,hxqLt⟩)
      · have hqx : q < x := lt_of_le_of_ne (le_of_not_gt hxqLt) hxq.symm
        exact ne_of_gt (hRight x ⟨hqx,hx.2⟩)
  have hHRegular : ∀ x ∈ e.source, x ≠ p → x ≠ q → deriv H (e x) ≠ 0 := by
    intro x hx hxp hxq
    have hxP : e x ≠ -1 := by
      intro h
      exact hxp (e.injOn hx hpS (h.trans heP.symm))
    have hxQ : e x ≠ 1 := by
      intro h
      exact hxq (e.injOn hx hqS (h.trans heQ.symm))
    rw [hHD]
    apply mul_ne_zero (ne_of_gt hScalePos)
    intro h
    have hSquare : (e x)^2 = (1 : ℝ)^2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with h | h
    · exact hxQ h
    · exact hxP h
  have hForward : ContDiffOn ℝ ∞ e e.source := by
    intro x hx
    by_cases hxp : x = p
    · subst x; exact hSmoothP.1.contDiffWithinAt
    · by_cases hxq : x = q
      · subst x; exact hSmoothQ.1.contDiffWithinAt
      · exact (scalar_conjugacy_contDiffAt_of_regular g H hg hH e x hx hEq
          (hHRegular x hx hxp hxq)).contDiffWithinAt
  have hInvEq : ∀ y ∈ e.symm.source, H y = g (e.symm y) := by
    intro y hy
    have h := hEq (e.symm y) (e.map_target hy)
    rw [e.right_inv hy] at h
    exact h.symm
  have hInverse : ContDiffOn ℝ ∞ e.symm e.target := by
    intro y hy
    by_cases hyp : e.symm y = p
    · have hY : y = -1 := by rw [← heP,← hyp,e.right_inv hy]
      subst y; exact hSmoothP.2.contDiffWithinAt
    · by_cases hyq : e.symm y = q
      · have hY : y = 1 := by rw [← heQ,← hyq,e.right_inv hy]
        subst y; exact hSmoothQ.2.contDiffWithinAt
      · exact (scalar_conjugacy_contDiffAt_of_regular H g hH hg e.symm y hy hInvEq
          (hGRegular (e.symm y) (e.map_target hy) hyp hyq)).contDiffWithinAt
  exact ⟨a,scale,uL,uR,e,ha,hScale,hScalePos,huL,huR,heS,heT,heP,heQ,heMono,
    hForward,hInverse,hEq⟩


end KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
