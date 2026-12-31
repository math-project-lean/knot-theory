import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasAFiniteInteriorAndNormalCollarCover

#eval IO.eprintln "B973:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev N := S4StereographicMetric.basis (3 : Fin 4)
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev t (z : X) := inner ℝ z N
private abbrev tang (z : X) := z - t z • N
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev B := Metric.ball (0 : X) 1
private abbrev S := Metric.sphere (0 : X) 1
private abbrev V (O : OMap) : Set X := {x | 0 < inner ℝ x (O N)}
private abbrev F (O : OMap) (z : X) :=
  (1 - t z) • O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • N)
private abbrev J (O : OMap) (x : X) :=
  tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • N

private theorem collar_images (O : OMap) {Q : Set X} (hQ : IsOpen Q) (hQU : Q ⊆ U) :
    IsOpen (F O '' Q) ∧ F O '' (Q ∩ {z | 0 < t z}) = B ∩ (F O '' Q) := by
  obtain ⟨hV, _, hJ, hMap, _, hLeft, hRight, hRad, _⟩ :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.2.2.1 O
  have hFJ : F O '' Q = V O ∩ (J O) ⁻¹' Q := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hLeftZ : J O (F O z) = z := hLeft z (hQU hz)
      exact ⟨hMap (hQU hz), show J O (F O z) ∈ Q from hLeftZ.symm ▸ hz⟩
    · rintro ⟨hx, hxQ⟩
      exact ⟨J O x, hxQ, hRight x hx⟩
  refine ⟨hFJ ▸ hJ.continuousOn.isOpen_inter_preimage hV hQ, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(hRad z (hQU hz.1)).2.2.1.mpr hz.2, ⟨z, hz.1, rfl⟩⟩
  · rintro ⟨hx, z, hz, rfl⟩
    exact ⟨z, ⟨hz, (hRad z (hQU hz)).2.2.1.mp hx⟩, rfl⟩

private theorem boundary_collar (x : X) (hx : x ∈ S) : ∃ O : OMap, F O 0 = x := by
  have hb : (EuclideanSpace.basisFun (Fin 4) ℝ) (3 : Fin 4) = N := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hn : ‖N‖ = 1 := by
    rw [← hb]
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one _
  have hnx : ‖N‖ = ‖x‖ := hn.trans (by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using hx.symm)
  let O : OMap := Submodule.reflection (ℝ ∙ (N - x))ᗮ
  refine ⟨O, ?_⟩
  have h0 : F O 0 = O N := by simp [F, tang, t]
  exact h0.trans (Submodule.reflection_sub hnx)

#eval IO.eprintln "B973:ACTUAL_COLLAR_AND_SPHERE_COVER:NOT_PASS"

private theorem finite_interior_balls {C : Set X} (hC : IsCompact C) (hCB : C ⊆ B) :
    ∃ δ : ℝ, ∃ centers : Finset X, 0 < δ ∧
      (∀ y ∈ centers, Metric.ball y δ ⊆ B) ∧
      C ⊆ ⋃ y ∈ centers, Metric.ball y (δ / 4) := by
  classical
  by_cases hNonempty : C.Nonempty
  · obtain ⟨x, hx, hMax⟩ := hC.exists_isMaxOn hNonempty (continuous_norm.continuousOn :
      ContinuousOn (fun z : X => ‖z‖) C)
    let δ : ℝ := 1 - ‖x‖
    have hxNorm : ‖x‖ < 1 := by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hCB hx
    have hδ : 0 < δ := sub_pos.mpr hxNorm
    have hCover : C ⊆ ⋃ y ∈ C, Metric.ball y (δ / 4) := by
      intro y hy
      exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, Metric.mem_ball_self (by positivity)⟩⟩
    obtain ⟨centers, hCent, hFin, hSmall⟩ :=
      hC.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hCover
    refine ⟨δ, hFin.toFinset, hδ, ?_, ?_⟩
    · intro y hy z hz
      have hyC : y ∈ C := hCent (hFin.mem_toFinset.mp hy)
      have hyNorm : ‖y‖ ≤ ‖x‖ := hMax hyC
      have hzDist := Metric.mem_ball.mp hz
      apply Metric.mem_ball.mpr
      calc
        dist z 0 ≤ dist z y + dist y 0 := dist_triangle z y 0
        _ < δ + ‖x‖ := by
          rw [dist_zero_right]
          exact add_lt_add_of_lt_of_le hzDist hyNorm
        _ = 1 := sub_add_cancel 1 ‖x‖
    · simpa only [hFin.mem_toFinset] using hSmall
  · refine ⟨1, ∅, zero_lt_one, by simp, ?_⟩
    intro x hx
    exact (hNonempty ⟨x, hx⟩).elim

#eval IO.eprintln "B973:COMPACT_RESIDUAL_AND_COMMON_INTERIOR_RADIUS:NOT_PASS"

theorem the_original_ball_is_covered_by_the_actual_quarter_radius_collars_and_interior_balls :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let B := Metric.ball (0 : E4) 1;
  let S := Metric.sphere (0 : E4) 1;
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  ∀ r : ℝ, 0 < r → Metric.closedBall (0 : E4) r ⊆ U →
    let Q := Metric.ball (0 : E4) (r / 4);
    let P := Q ∩ {z | 0 < t z};
    ∃ (δ : ℝ) (rotations : Finset (E4 ≃ₗᵢ[ℝ] E4)) (centers : Finset E4),
      0 < δ ∧
      (∀ O ∈ rotations, IsOpen (F O '' Q) ∧
        F O '' P = B ∩ (F O '' Q)) ∧
      (∀ y ∈ centers, Metric.ball y δ ⊆ B) ∧
      S ⊆ (⋃ O ∈ rotations, F O '' Q) ∧
      B = (⋃ O ∈ rotations, F O '' P) ∪
        (⋃ y ∈ centers, Metric.ball y (δ/4))
:= by
  intro E4 b₀ n₀ t₀ tang₀ U₀ B₀ S₀ θ₀ F₀ r hr hK Q₀ P₀
  classical
  let Q := Metric.ball (0 : X) (r / 4)
  let P := Q ∩ {z : X | 0 < t z}
  have hQ : Q ⊆ U := (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith))).trans hK
  have hPatch (O : OMap) : IsOpen (F O '' Q) ∧ F O '' P = B ∩ (F O '' Q) :=
    collar_images O Metric.isOpen_ball hQ
  have hSphereAll : S ⊆ ⋃ O : OMap, F O '' Q := by
    intro x hx
    obtain ⟨O, hO⟩ := boundary_collar x hx
    exact mem_iUnion.mpr ⟨O, ⟨0, Metric.mem_ball_self (by positivity), hO⟩⟩
  obtain ⟨rotations, hSphere⟩ := (isCompact_sphere (0 : X) 1).elim_finite_subcover
    (fun O : OMap => F O '' Q) (fun O => (hPatch O).1) hSphereAll
  let C := Metric.closedBall (0 : X) 1 \ (⋃ O ∈ rotations, F O '' Q)
  have hOpen : IsOpen (⋃ O ∈ rotations, F O '' Q) :=
    isOpen_iUnion (fun O => isOpen_iUnion (fun _ => (hPatch O).1))
  have hC : IsCompact C := (isCompact_closedBall (0 : X) 1).diff hOpen
  have hCB : C ⊆ B := by
    intro x hx
    have hxle : dist x 0 ≤ (1 : ℝ) := Metric.mem_closedBall.mp hx.1
    refine Metric.mem_ball.mpr (lt_of_le_of_ne hxle ?_)
    intro hDist
    exact hx.2 (hSphere (Metric.mem_sphere.mpr hDist))
  obtain ⟨δ, centers, hδ, hBig, hSmall⟩ := finite_interior_balls hC hCB
  refine ⟨δ, rotations, centers, hδ, fun O _ => hPatch O, hBig, hSphere, ?_⟩
  change B = (⋃ O ∈ rotations, F O '' P) ∪ (⋃ y ∈ centers, Metric.ball y (δ/4))
  apply Subset.antisymm
  · intro x hx
    by_cases hc : x ∈ ⋃ O ∈ rotations, F O '' Q
    · obtain ⟨O, ho, hox⟩ := mem_iUnion₂.mp hc
      have hxP : x ∈ F O '' P := (hPatch O).2.symm ▸ And.intro hx hox
      exact Or.inl (mem_iUnion₂.mpr ⟨O, ho, hxP⟩)
    · exact Or.inr (hSmall ⟨Metric.ball_subset_closedBall hx, hc⟩)
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨O, _, hox⟩ := mem_iUnion₂.mp hx
      exact (show x ∈ B ∩ (F O '' Q) from (hPatch O).2 ▸ hox).1
    · obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp hx
      exact hBig y hy ((Metric.ball_subset_ball (by linarith)) hyx)

#eval IO.eprintln "B973:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasAFiniteInteriorAndNormalCollarCover
