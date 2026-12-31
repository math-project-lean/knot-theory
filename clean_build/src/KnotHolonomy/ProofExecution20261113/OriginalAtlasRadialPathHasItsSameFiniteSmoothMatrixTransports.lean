import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialVolterraSolution
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixODEUniqueness

import KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixTransportHasItsActualParametricTimePath
import KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialPathHasItsSameFiniteSmoothTransportCharts

noncomputable section
open Set Metric _root_.Topology unitInterval
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialPathHasItsSameFiniteSmoothMatrixTransports

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u v

def ExpectedActualAtlasRadialPathHasItsSameFiniteSmoothMatrixTransports : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type v) (U : ι → Set E) (A : ι → E → E →L[ℝ] Matrix2) (x₀ : E),
    (∀ i, IsOpen (U i)) → (∀ x : E, ∃ i, x ∈ U i) →
    (∀ i, ContDiffOn ℝ ∞ (A i) (U i)) →
    (∀ i x, x ∈ U i → ∀ v : E, A i x v ∈ su2) →
    ∃ (N : ℕ) (i : Fin N → ι) (ε : ℝ) (W : Fin N → Set (E × ℝ))
      (P : Fin N → E → MatrixCoefficientPath),
      let step := (N : ℝ)⁻¹
      let start := fun (j : Fin N) => (j.val : ℝ) * step
      let segment := fun (j : Fin N) (x : E) (t : ℝ) => (start j + step * t) • x
      let coef := fun (j : Fin N) (p : E × ℝ) =>
        matrixLeftMultiplication (A (i j) (segment j p.1 p.2) (step • p.1))
      let B := fun (j : Fin N) (x : E) (t : ℝ) =>
        A (i j) (segment j x t) (step • x)
      let sol := fun (j : Fin N) (x : E) => matrixVolterraSolution (P j x)
      let solR := fun j x => matrixTimeExtend (sol j x)
      0 < N ∧ 0 < ε ∧
      (∀ j, IsOpen (W j) ∧ ball x₀ ε ×ˢ Icc (0 : ℝ) 1 ⊆ W j) ∧
      (∀ j (p : E × ℝ), p ∈ W j → segment j p.1 p.2 ∈ U (i j)) ∧
      (∀ j, ContDiffOn ℝ ∞ (coef j) (W j)) ∧
      (∀ j x, x ∈ ball x₀ ε → ∀ t ∈ Icc (0 : ℝ) 1, ‖coef j (x,t)‖ ≤ 1 / 2 ∧
        A (i j) (segment j x t) (step • x) ∈ su2) ∧
      (∀ j k, j.val + 1 = k.val → ∀ x, segment j x 1 = segment k x 0) ∧
      (∀ (j : Fin N) x, j.val = 0 → segment j x 0 = 0) ∧
      (∀ (j : Fin N) x, j.val + 1 = N → segment j x 1 = x) ∧
      (∀ j x, x ∈ ball x₀ ε → ∀ t : I, P j x t = coef j (x,t)) ∧
      (∀ j x, x ∈ ball x₀ ε → ‖P j x‖ ≤ 1 / 2) ∧
      (∀ j, ContDiffOn ℝ ∞ (P j) (ball x₀ ε) ∧
        ContDiffOn ℝ ∞ (sol j) (ball x₀ ε) ∧
        ContDiffOn ℝ ∞ (fun x => sol j x (1 : I)) (ball x₀ ε)) ∧
      (∀ j x, x ∈ ball x₀ ε → solR j x 0 = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          solR j x t ∈ SU2 ∧
          HasDerivWithinAt (solR j x) (-(B j x t * solR j x t)) (Icc (0 : ℝ) 1) t) ∧
      (∀ j x, x ∈ ball x₀ ε → ∀ (V : ℝ → Matrix2),
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V (-(B j x t * V t)) (Icc (0 : ℝ) 1) t) →
        ∀ t ∈ Icc (0 : ℝ) 1, V t = solR j x t * V 0)

def ExpectedActualIntervalMatrixTransportsKeepTheirSameGaugeChange : Prop :=
  ∀ (S : Set ℝ) (A B U V G : ℝ → Matrix2),
    Convex ℝ S → ∀ a ∈ S,
    (∀ t ∈ S, A t ∈ su2 ∧ B t ∈ su2) →
    (∀ t ∈ S, U t ∈ SU2 ∧ V t ∈ SU2 ∧ G t ∈ SU2) →
    (∀ t ∈ S, HasDerivWithinAt U (-(A t * U t)) S t) →
    (∀ t ∈ S, HasDerivWithinAt V (-(B t * V t)) S t) →
    (∀ t ∈ S, HasDerivWithinAt G (G t * A t - B t * G t) S t) →
    U a = 1 → V a = 1 →
    ∀ t ∈ S, G t * U t = V t * G a

open OriginalAtlasRadialPathHasItsSameFiniteSmoothTransportCharts (the_actual_atlas_radial_path_has_its_same_finite_small_segments)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open OriginalSmoothMatrixTransportHasItsActualParametricTimePath
  (the_actual_compact_time_family_has_its_same_smooth_parameter
    the_actual_small_volterra_solution_has_its_same_smooth_coefficient_path)

theorem the_actual_atlas_radial_path_has_its_same_finite_smooth_matrix_transports :
    ExpectedActualAtlasRadialPathHasItsSameFiniteSmoothMatrixTransports.{u, v} := by
  intro E _ _ ι U A x₀ hOpen hCover hA hLie
  obtain ⟨N, i, ε, W, hN, hε, hWindow, hSegment, hSmooth, hBound, hAdjacent, hStart, hEnd⟩ :=
    the_actual_atlas_radial_path_has_its_same_finite_small_segments E ι U A x₀ hOpen hCover hA hLie
  classical
  let step := (N : ℝ)⁻¹
  let start := fun (j : Fin N) => (j.val : ℝ) * step
  let segment := fun (j : Fin N) (x : E) (t : ℝ) => (start j + step * t) • x
  let B (j : Fin N) (x : E) (t : ℝ) := A (i j) (segment j x t) (step • x)
  let coef (j : Fin N) (p : E × ℝ) := matrixLeftMultiplication (B j p.1 p.2)
  let P (j : Fin N) (x : E) : MatrixCoefficientPath :=
    if hx : x ∈ ball x₀ ε then
      ⟨fun t => coef j (x, t),
        (hSmooth j).continuousOn.comp_continuous
          (continuous_const.prodMk continuous_subtype_val)
          (fun t => (hWindow j).2 ⟨hx, t.property⟩)⟩
    else 0
  let sol (j : Fin N) (x : E) := matrixVolterraSolution (P j x)
  let solR (j : Fin N) (x : E) := matrixTimeExtend (sol j x)
  have hPath (j : Fin N) (x : E) (hx : x ∈ ball x₀ ε) (t : I) :
      P j x t = coef j (x, t) := by
    simp only [P, dite_eq_left hx]
    rfl
  have hNorm (j : Fin N) (x : E) (hx : x ∈ ball x₀ ε) : ‖P j x‖ ≤ 1 / 2 := by
    apply (ContinuousMap.norm_le (P j x) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro t
    rw [hPath j x hx t]
    exact (hBound j x hx t t.property).1
  have hSmall (j : Fin N) (x : E) (hx : x ∈ ball x₀ ε) : ‖P j x‖ < 1 :=
    (hNorm j x hx).trans_lt (by norm_num)
  have hCoefficientSmooth (j : Fin N) : ContDiffOn ℝ ∞ (P j) (ball x₀ ε) :=
    the_actual_compact_time_family_has_its_same_smooth_parameter E
      (Matrix2 →L[ℝ] Matrix2) (ball x₀ ε) (W j) (coef j) (P j)
      isOpen_ball (hWindow j).1 (hWindow j).2 (hSmooth j) (hPath j)
  have hSolutionSmooth (j : Fin N) : ContDiffOn ℝ ∞ (sol j) (ball x₀ ε) :=
    the_actual_small_volterra_solution_has_its_same_smooth_coefficient_path.comp
      (hCoefficientSmooth j) (hSmall j)
  have hEval : ContDiff ℝ ∞ (fun u : MatrixTimePath => u (1 : I)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := MatrixTimePath) (F := Matrix2)
      (ContinuousMap.evalCLM ℝ (1 : I))
  have hInitial (j : Fin N) (x : E) (hx : x ∈ ball x₀ ε) : solR j x 0 = 1 := by
    change matrixTimeExtend (sol j x) 0 = 1
    rw [show (0 : ℝ) = ((0 : I) : ℝ) from rfl, matrixTimeExtend_coe]
    exact matrixVolterraSolution_initial (P j x) (hSmall j x hx)
  have hODE (j : Fin N) (x : E) (hx : x ∈ ball x₀ ε) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (solR j x) (-(B j x t * solR j x t)) (Icc (0 : ℝ) 1) t := by
    have hActual := matrixVolterraSolution_hasDerivWithinAt (P j x) (hSmall j x hx) ht
    simpa only [sol, solR, projIcc_of_mem zero_le_one ht, hPath j x hx, coef,
      matrixLeftMultiplication_apply] using hActual
  have hZero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hSU (j : Fin N) (x : E) (hx : x ∈ ball x₀ ε) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) : solR j x t ∈ SU2 :=
    matrix_parallelODE_mem_SU2 (convex_Icc (0 : ℝ) 1) (B j x) (solR j x)
      (fun s hs => (hBound j x hx s hs).2) (hODE j x hx) hZero (hInitial j x hx) ht
  refine ⟨N, i, ε, W, P, hN, hε, hWindow, hSegment, hSmooth, hBound, hAdjacent, hStart, hEnd,
    hPath, hNorm, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hCoefficientSmooth j, hSolutionSmooth j, hEval.comp_contDiffOn (hSolutionSmooth j)⟩
  · exact fun j x hx => ⟨hInitial j x hx, fun t ht => ⟨hSU j x hx t ht, hODE j x hx t ht⟩⟩
  · intro j x hx V hV t ht
    have hConstant := matrixODE_constant_of_zero_derivative (convex_Icc (0 : ℝ) 1)
      (fun s => (solR j x s)ᴴ * V s)
      (fun s hs => matrixODE_integratingFactor_hasDerivWithinAt_zero
        (hBound j x hx s hs).2.1 (hODE j x hx s hs) (hV s hs)) hZero ht
    have hFactor : (solR j x t)ᴴ * V t = V 0 := by
      simpa only [hInitial j x hx, Matrix.conjTranspose_one, one_mul] using hConstant
    have hUnit : solR j x t * (solR j x t)ᴴ = 1 := (hSU j x hx t ht).1.2
    have hProduct := congrArg (fun M : Matrix2 => solR j x t * M) hFactor
    simpa only [← mul_assoc, hUnit, one_mul] using hProduct

theorem the_actual_interval_matrix_transports_keep_their_same_gauge_change :
    ExpectedActualIntervalMatrixTransportsKeepTheirSameGaugeChange := by
  intro S A B U V G hS a ha hCoefficients hFrames hU hV hG hInitU hInitV t ht
  let left (s : ℝ) := G s * U s
  let right (s : ℝ) := V s * G a
  have hProducts (s : ℝ) (hs : s ∈ S) : left s ∈ SU2 ∧ right s ∈ SU2 :=
    ⟨SU2.mul_mem (hFrames s hs).2.2 (hFrames s hs).1,
      SU2.mul_mem (hFrames s hs).2.1 (hFrames a ha).2.2⟩
  have hLeftDiff (s : ℝ) (hs : s ∈ S) : HasDerivWithinAt left (-(B s * left s)) S s := by
    apply (matrix_hasDerivWithinAt_mul (hG s hs) (hU s hs)).congr_deriv
    dsimp only [left]
    noncomm_ring
  have hRightDiff (s : ℝ) (hs : s ∈ S) : HasDerivWithinAt right (-(B s * right s)) S s := by
    apply (matrix_hasDerivWithinAt_mul (hV s hs)
      ((hasDerivAt_const s (G a)).hasDerivWithinAt (s := S))).congr_deriv
    dsimp only [right]
    noncomm_ring
  have hInit : left a = right a := by
    simp only [left, right, hInitU, hInitV, mul_one, one_mul]
  exact matrixODE_solution_unique hS B right left (fun s hs => (hCoefficients s hs).2)
    hRightDiff (fun s hs => (hProducts s hs).2) hLeftDiff ha hInit ht


end KnotHolonomy.ProofExecution20261113.OriginalAtlasRadialPathHasItsSameFiniteSmoothMatrixTransports
