import KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapHasItsActualInverseAndPasting

noncomputable section

open Set Filter Function Matrix
open scoped _root_.Topology ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmallCapPartition

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary
  (normalizedCollar actualPullbackMetric actualPullbackVolume actualConormalMatrix)
open OriginalNormalizedBallCapHasItsActualInverseAndPasting (chartDomain)

structure BoundaryPatch where
  cap : Cap
  center : E3
  tangent : E3 ≃L[ℝ] E3
  radius : ℝ

def coord (p : BoundaryPatch) : E → E4 :=
  normalizedCollar p.cap p.center p.tangent

def chartOpen (p : BoundaryPatch) : Set E4 :=
  coord p '' Metric.ball (0 : E) p.radius

def boundaryPatchBounds (p : BoundaryPatch) (ε : ℝ) : Prop :=
  0 < p.radius ∧ ‖p.center‖ ^ 2 < (15 / 16 : ℝ) ∧
  actualPullbackMetric (coord p) 0 = 1 ∧
  Metric.closedBall (0 : E) p.radius ⊆ chartDomain p.center p.tangent ∧
  ∃ B : ℝ, 0 < B ∧ ∀ q ∈ Metric.closedBall (0 : E) p.radius,
    (actualPullbackMetric (coord p) q).PosDef ∧
    (1 / 2 : ℝ) ≤ actualPullbackVolume (coord p) q ∧ actualPullbackVolume (coord p) q ≤ 2 ∧
    (∀ i j : Fin 4, |(actualConormalMatrix (coord p) q) i j -
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ ε) ∧
    ∀ i j k : Fin 4,
      |fderiv ℝ (fun x => actualConormalMatrix (coord p) x i j) q (flatBasis k)| ≤ B

def interiorOrBoundary {m : ℕ} (p : Fin m → BoundaryPatch) : Option (Fin m) → Set E4
  | none => Metric.ball (0 : E4) 1
  | some i => chartOpen (p i)

def partitionOnUnitBall {m : ℕ} (U : Option (Fin m) → Set E4)
    (χ : Option (Fin m) → E4 → ℝ) (W : Set E4) : Prop :=
  IsOpen W ∧ Metric.closedBall (0 : E4) 1 ⊆ W ∧
  (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ U i ∧
    ∀ x, 0 ≤ χ i x) ∧
  ∀ x ∈ W, (∑ i : Option (Fin m), χ i x) = 1 ∧
    (∑ i : Option (Fin m), fderiv ℝ (χ i) x) = 0

def ExpectedActualFiniteSmallBoundaryCover : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (p : Fin m → BoundaryPatch),
      (∀ i, boundaryPatchBounds (p i) ε) ∧
      (∀ i, IsOpen (interiorOrBoundary p i)) ∧
      ∀ x ∈ Metric.closedBall (0 : E4) 1, ∃ i : Option (Fin m), x ∈ interiorOrBoundary p i

def ExpectedActualSmoothSubordinateUnitBallPartition : Prop :=
  ∀ (m : ℕ) (U : Option (Fin m) → Set E4),
    (∀ i, IsOpen (U i)) →
    (∀ x ∈ Metric.closedBall (0 : E4) 1, ∃ i : Option (Fin m), x ∈ U i) →
    ∃ (χ : Option (Fin m) → E4 → ℝ) (W : Set E4), partitionOnUnitBall U χ W

def ExpectedActualUnitBallUsesItsSmallPhysicalPartition : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (p : Fin m → BoundaryPatch) (χ : Option (Fin m) → E4 → ℝ) (W : Set E4),
      (∀ i, boundaryPatchBounds (p i) ε) ∧
      (∀ i, IsOpen (interiorOrBoundary p i)) ∧
      partitionOnUnitBall (interiorOrBoundary p) χ W


open scoped InnerProductSpace Manifold
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (boundaryCap)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary
  (the_same_actual_ball_cap_has_its_tangent_normalization
   the_same_normalized_ball_cap_has_its_actual_small_principal_matrix)
open OriginalNormalizedBallCapHasItsActualInverseAndPasting
  (ExpectedActualRestrictedChartImageAndCompactReturn
   the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return)

private abbrev sphere4 := ↥(Metric.sphere (0 : E4) 1)

private abbrev capCoordinates :=
  OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps.the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps

private theorem sphere_point_has_boundaryPatch
    (hImage : ExpectedActualRestrictedChartImageAndCompactReturn)
    {ε : ℝ} (hε : 0 < ε) (x : sphere4) :
    ∃ p : BoundaryPatch, boundaryPatchBounds p ε ∧ IsOpen (chartOpen p) ∧
      (x : E4) ∈ chartOpen p := by
  have hx : ‖(x : E4)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  have hNear : Real.arccos (inner ℝ (x : E4) (x : E4)) < 1 / 4 := by
    rw [real_inner_self_eq_norm_sq, hx, one_pow, Real.arccos_one]
    norm_num
  obtain ⟨axis, side, _, hxCap, _⟩ := capCoordinates.2.2.2.2.2 x x hNear
  let z : E3 := WithLp.toLp 2 (fun j : Fin 3 => (x : E4) (axis.succAbove j))
  let cap : Cap := (axis, side)
  obtain ⟨hz, hCap⟩ : ‖z‖ ^ 2 < (15 / 16 : ℝ) ∧ boundaryCap axis side z = x :=
    capCoordinates.2.2.1 axis side x hxCap
  obtain ⟨A, _, _, hCenter, _, _, _, _, hGram⟩ :=
    the_same_actual_ball_cap_has_its_tangent_normalization cap z hz
  obtain ⟨B, hB, hSmall⟩ :=
    the_same_normalized_ball_cap_has_its_actual_small_principal_matrix cap z A hz hGram
  obtain ⟨r, hr, hDomain, hBounds⟩ := hSmall ε hε
  let p : BoundaryPatch := ⟨cap, z, A, r⟩
  have hSource : Metric.ball (0 : E) r ⊆ chartDomain z A :=
    Metric.ball_subset_closedBall.trans hDomain
  have hOpen : IsOpen (chartOpen p) :=
    (hImage cap z A (Metric.ball (0 : E) r) Metric.isOpen_ball hSource).2.1
  exact ⟨p, ⟨hr, hz, hGram, hDomain, B, hB, hBounds⟩, hOpen,
    ⟨0, Metric.mem_ball_self hr, hCenter.trans hCap⟩⟩

private theorem finite_cover_from_restricted_image
    (hImage : ExpectedActualRestrictedChartImageAndCompactReturn) :
    ExpectedActualFiniteSmallBoundaryCover := by
  intro ε hε
  classical
  choose patch hBounds hOpen hMem using sphere_point_has_boundaryPatch hImage hε
  have hCover : Metric.sphere (0 : E4) 1 ⊆ ⋃ x : sphere4, chartOpen (patch x) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : E4) 1).elim_finite_subcover
    (fun x : sphere4 => chartOpen (patch x)) hOpen hCover
  let m := Fintype.card ↥s
  let e : Fin m ≃ ↥s := (Fintype.equivFin ↥s).symm
  let p (i : Fin m) : BoundaryPatch := patch (e i).1
  refine ⟨m, p, fun i => hBounds (e i).1, ?_, ?_⟩
  · intro i
    cases i with
    | none => exact Metric.isOpen_ball
    | some j => exact hOpen (e j).1
  · intro x hx
    by_cases hxBall : x ∈ Metric.ball (0 : E4) 1
    · exact ⟨none, hxBall⟩
    · have hxSphere : x ∈ Metric.sphere (0 : E4) 1 :=
        Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hx)
          (le_of_not_gt fun h => hxBall (Metric.mem_ball.mpr h)))
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hxSphere)
      obtain ⟨hys, hyx⟩ := Set.mem_iUnion.mp hy
      refine ⟨some (e.symm ⟨y, hys⟩), ?_⟩
      change x ∈ chartOpen (patch (e (e.symm ⟨y, hys⟩)).1)
      rwa [Equiv.apply_symm_apply]

theorem the_actual_unit_ball_has_its_finite_small_boundary_cover :
    ExpectedActualFiniteSmallBoundaryCover :=
  finite_cover_from_restricted_image
    the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return

theorem the_actual_finite_unit_ball_cover_has_its_smooth_subordinate_partition :
    ExpectedActualSmoothSubordinateUnitBallPartition := by
  intro m U hU hCover
  let V (i : Option (Fin m)) : Set E4 := U i ∩ Metric.ball (0 : E4) 2
  have hV (i : Option (Fin m)) : IsOpen (V i) := (hU i).inter Metric.isOpen_ball
  have hKV : Metric.closedBall (0 : E4) 1 ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := hCover x hx
    have hx₂ : x ∈ Metric.ball (0 : E4) 2 :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num))
    exact Set.mem_iUnion.mpr ⟨i, hi, hx₂⟩
  obtain ⟨W, hW, hKW, hWV⟩ :=
    normal_exists_closure_subset Metric.isClosed_closedBall (isOpen_iUnion hV) hKV
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E4))
    isClosed_closure V hV hWV
  let χ (i : Option (Fin m)) (x : E4) : ℝ := ρ i x
  have hSmooth (i : Option (Fin m)) : ContDiff ℝ ∞ (χ i) := (ρ i).contMDiff.contDiff
  have hOne (x : E4) (hx : x ∈ W) : (∑ i : Option (Fin m), χ i x) = 1 := by
    simpa only [χ, finsum_eq_sum_of_fintype] using ρ.sum_eq_one (subset_closure hx)
  refine ⟨χ, W, hW, hKW, ?_, ?_⟩
  · intro i
    have hSupport : tsupport (χ i) ⊆ V i := hρ i
    have hCompact : HasCompactSupport (χ i) :=
      (isCompact_closedBall (0 : E4) 2).of_isClosed_subset (isClosed_tsupport _)
        (hSupport.trans (inter_subset_right.trans Metric.ball_subset_closedBall))
    exact ⟨hSmooth i, hCompact, hSupport.trans inter_subset_left, ρ.nonneg i⟩
  · intro x hx
    refine ⟨hOne x hx, ?_⟩
    have hGerm : (fun y : E4 => ∑ i : Option (Fin m), χ i y) =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact hOne y hy
    have hSum :
        HasFDerivAt (fun y : E4 => ∑ i : Option (Fin m), χ i y)
          (∑ i : Option (Fin m), fderiv ℝ (χ i) x) x :=
      HasFDerivAt.fun_sum fun i _ => ((hSmooth i).differentiable (by simp) x).hasFDerivAt
    have hZero :
        HasFDerivAt (fun y : E4 => ∑ i : Option (Fin m), χ i y) (0 : E4 →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hGerm
    exact hSum.unique hZero

theorem the_same_unit_ball_uses_its_actual_small_physical_partition :
    ExpectedActualUnitBallUsesItsSmallPhysicalPartition := by
  intro ε hε
  obtain ⟨m, p, hBounds, hOpen, hCover⟩ :=
    the_actual_unit_ball_has_its_finite_small_boundary_cover ε hε
  obtain ⟨χ, W, hPartition⟩ :=
    the_actual_finite_unit_ball_cover_has_its_smooth_subordinate_partition m
      (interiorOrBoundary p) hOpen hCover
  exact ⟨m, p, χ, W, hBounds, hOpen, hPartition⟩

#print axioms the_actual_unit_ball_has_its_finite_small_boundary_cover
#print axioms the_actual_finite_unit_ball_cover_has_its_smooth_subordinate_partition
#print axioms the_same_unit_ball_uses_its_actual_small_physical_partition


end KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmallCapPartition
