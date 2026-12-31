import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixPicard
import Mathlib.Analysis.Convex.Topology

/-!
# Actual uniformly small radial matrix ODEs on a genuine chart ball

Continuity of the actual local form supplies a positive ball on which every
radial coefficient has the proved Picard bound on all of [0,1]. Matrix solutions
and full SU2 invariants are then constructed. Endpoint-parameter differentiability
and the flatness cancellation are subsequent obligations, not conclusions here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Metric Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual straight radial chart path. -/
def radialPoint (a x : E) (t : ℝ) : E := a + t • (x - a)

/-- Its actual matrix coefficient for the fixed parallel-transport sign convention. -/
def radialCoefficient (A : E → E →L[ℝ] Matrix2) (a x : E) (t : ℝ) : Matrix2 :=
  A (radialPoint a x t) (x - a)

theorem radialPoint_continuous (a x : E) : Continuous (radialPoint a x) := by
  unfold radialPoint
  fun_prop

theorem radialPoint_hasDerivAt (a x : E) (t : ℝ) : HasDerivAt (radialPoint a x) (x - a) t := by
  change HasDerivAt (fun s : ℝ => a + s • (x - a)) (x - a) t
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (x - a)).const_add a

theorem radialPoint_mem_ball {a x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ ball a r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : radialPoint a x t ∈ ball a r :=
  (convex_ball a r).add_smul_sub_mem (mem_ball_self hr) hx ht

/-- The actual radial coefficient is continuous throughout the legitimate time interval. -/
theorem radialCoefficient_continuousOn (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hA : ContinuousOn A W) (a x : E)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, radialPoint a x t ∈ W) :
    ContinuousOn (radialCoefficient A a x) (Icc (0 : ℝ) 1) := by
  exact (hA.comp (radialPoint_continuous a x).continuousOn hpath).clm_apply continuousOn_const

/-- A positive actual ball gives the SAME proved operator bound for every radial
endpoint and every time in [0,1]. No radius or operator-bound certificate is assumed. -/
theorem exists_uniformlySmall_radialBall (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hW : IsOpen W) (hA : ContinuousOn A W) {a : E} (ha : a ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ W ∧
      ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ 1 / 2 := by
  let M : ℝ := ‖A a‖ + 1
  let C : ℝ := ‖matrixLeftMultiplication‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by exact norm_nonneg matrixLeftMultiplication
  have hcont : ContinuousAt (fun x => ‖A x‖) a :=
    ((hA a ha).continuousAt (hW.mem_nhds ha)).norm
  have hMa : ‖A a‖ < M := by dsimp [M]; linarith
  have hnear : ∀ᶠ x in 𝓝 a, x ∈ W ∧ ‖A x‖ < M := by
    filter_upwards [hW.mem_nhds ha, hcont.eventually_lt (continuousAt_const (y := M)) hMa] with x hx hn
    exact ⟨hx, hn⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hden : 0 < 2 * (C + 1) * M := by positivity
  let r := min r₀ (1 / (2 * (C + 1) * M))
  have hr : 0 < r := lt_min hr₀ (one_div_pos.mpr hden)
  have hr₀' : r ≤ r₀ := min_le_left _ _
  have hrs : r ≤ 1 / (2 * (C + 1) * M) := min_le_right _ _
  refine ⟨r, hr, ?_, ?_⟩
  · intro x hx
    exact (hball x (ball_subset_ball hr₀' hx)).1
  · intro x hx t ht
    have hrad := radialPoint_mem_ball hr hx ht
    have hAn : ‖A (radialPoint a x t)‖ ≤ M :=
      (hball _ (ball_subset_ball hr₀' hrad)).2.le
    have hxn : ‖x - a‖ ≤ r := by
      have hx' : ‖x - a‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
      exact hx'.le
    have hbn : ‖radialCoefficient A a x t‖ ≤ M * r := by
      exact ((A (radialPoint a x t)).le_opNorm (x - a)).trans
        (mul_le_mul hAn hxn (norm_nonneg _) hM.le)
    have hl := matrixLeftMultiplication.le_opNorm (radialCoefficient A a x t)
    change ‖matrixLeftMultiplication (radialCoefficient A a x t)‖ ≤ C * ‖radialCoefficient A a x t‖ at hl
    have hb := mul_le_mul_of_nonneg_left hbn hC
    have hsmall := (le_div_iff₀ hden).mp hrs
    have hpos : 0 ≤ M * r := mul_nonneg hM.le hr.le
    nlinarith

/-- Actual full matrix/SU2 radial solutions are constructed uniformly on a positive
chart ball and the whole unit interval. No parameter regularity is silently added. -/
theorem exists_uniform_radialSU2_solutions (A : E → E →L[ℝ] Matrix2) {W : Set E}
    (hW : IsOpen W) (hA : ContinuousOn A W)
    (hsu : ∀ y ∈ W, ∀ v : E, A y v ∈ su2) {a : E} (ha : a ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ W ∧
      ∀ x ∈ ball a r, ∃ U : ℝ → Matrix2, U 0 = 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U
          (-(radialCoefficient A a x t * U t)) (Icc (0 : ℝ) 1) t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, U t ∈ SU2 := by
  obtain ⟨r, hr, hrW, hsmall⟩ := exists_uniformlySmall_radialBall A hW hA ha
  refine ⟨r, hr, hrW, ?_⟩
  intro x hx
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, radialPoint a x t ∈ W :=
    fun t ht => hrW (radialPoint_mem_ball hr hx ht)
  exact exists_matrixParallel_unitInterval (radialCoefficient A a x)
    (radialCoefficient_continuousOn A hA a x hpath) (hsmall x hx)
    (fun t ht => hsu _ (hpath t ht) (x - a))

end KnotHolonomy.Dots.Development.FlatCorrespondence
