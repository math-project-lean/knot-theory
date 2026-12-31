import KnotHolonomy.Dots.Development.HolonomyPerturbation.GaugeTransport
import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformlyCloseTransformedCoefficientsGiveTheSameCauchyTransportInTheFullUnitaryFrame

universe u

/-- The actual corrected transport keeps both unitary identities. Its
differential equation uses the supplied intertwining derivative directly. -/
private theorem corrected_path
    (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    (G : ℝ → SU2) (C : ℝ → Matrix2)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (G s : Matrix2))
        ((G t : Matrix2) * matrixTimeExtend B t - C t * (G t : Matrix2))
        (Icc (0 : ℝ) 1) t) :
    let W := fun t => (G t : Matrix2) * nonflatMatrixTransport B hB t *
      ((G 0)⁻¹ : SU2)
    W 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, W t ∈ SU2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt W (-(C t * W t)) (Icc (0 : ℝ) 1) t) := by
  intro W
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [W]
    rw [nonflatMatrixTransport_initial, mul_one]
    change ((G 0 * (G 0)⁻¹ : SU2) : Matrix2) = 1
    simp
  · intro t ht
    let U : SU2 := ⟨nonflatMatrixTransport B hB t,
      nonflatMatrixTransport_mem_SU2 B hB ht⟩
    exact (G t * U * (G 0)⁻¹).property
  · intro t ht
    have hU := nonflatMatrixTransport_hasDerivWithinAt B hB ht
    have hR := hasDerivWithinAt_const t (Icc (0 : ℝ) 1)
      (((G 0)⁻¹ : SU2) : Matrix2)
    have hGU := matrix_hasDerivWithinAt_mul (hG t ht) hU
    apply (matrix_hasDerivWithinAt_mul hGU hR).congr_deriv
    dsimp only [W]
    simp only [sub_mul, mul_neg, mul_zero, add_zero, mul_assoc]
    noncomm_ring

/-- The adjoint solves a right multiplication equation on the closed
interval. Uniqueness of the derivative also applies at the two endpoints. -/
private theorem adjoint_derivative
    (U A : ℝ → Matrix2)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, U s ∈ SU2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : HasDerivWithinAt U (-(A t * U t)) (Icc (0 : ℝ) 1) t) :
    HasDerivWithinAt (fun s => (U s)ᴴ) ((U t)ᴴ * A t)
      (Icc (0 : ℝ) 1) t := by
  have hstar := matrix_hasDerivWithinAt_conjTranspose hd
  have hprod := matrix_hasDerivWithinAt_mul hstar hd
  have hconst : HasDerivWithinAt (fun s => (U s)ᴴ * U s)
      0 (Icc (0 : ℝ) 1) t := by
    apply (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : Matrix2)).congr
    · intro s hs
      exact (hu s hs).1.1
    · exact (hu t ht).1.1
  have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t :=
    uniqueDiffOn_Icc zero_lt_one t ht
  have heq := (hprod.derivWithin huniq).symm.trans (hconst.derivWithin huniq)
  have hright : U t * (U t)ᴴ = 1 := (hu t ht).1.2
  have hcancel := congrArg (fun X : Matrix2 => X * (U t)ᴴ) heq
  simp only [sub_mul, mul_neg, mul_assoc, hright, mul_one,
    zero_mul, ← sub_eq_add_neg] at hcancel
  exact hstar.congr_deriv (sub_eq_zero.mp hcancel)

/-- The only coefficient factor that survives is the difference. -/
private theorem relative_derivative
    (U V A D : ℝ → Matrix2)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, U s ∈ SU2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hU : HasDerivWithinAt U (-(A t * U t)) (Icc (0 : ℝ) 1) t)
    (hV : HasDerivWithinAt V (-(D t * V t)) (Icc (0 : ℝ) 1) t) :
    HasDerivWithinAt (fun s => (U s)ᴴ * V s)
      ((U t)ᴴ * (A t - D t) * V t) (Icc (0 : ℝ) 1) t := by
  have hstar := adjoint_derivative U A hu ht hU
  apply (matrix_hasDerivWithinAt_mul hstar hV).congr_deriv
  calc
    (U t)ᴴ * A t * V t + (U t)ᴴ * (-(D t * V t)) =
        (U t)ᴴ * A t * V t - (U t)ᴴ * (D t * V t) := by
      rw [mul_neg, sub_eq_add_neg]
    _ = (U t)ᴴ * A t * V t - (U t)ᴴ * D t * V t := by
      rw [mul_assoc (U t)ᴴ (D t) (V t)]
    _ = ((U t)ᴴ * A t - (U t)ᴴ * D t) * V t := by
      rw [sub_mul]
    _ = (U t)ᴴ * (A t - D t) * V t := by
      rw [mul_sub]

/-- Use the entrywise norm and the fixed bounded bilinear multiplication
map. No submultiplicativity constant of one is assumed. -/
private theorem matrix_bounds :
    (∀ U : Matrix2, U ∈ SU2 → ‖U‖ ≤ 1) ∧
    (∀ U V : Matrix2,
      ‖U * V‖ ≤ (‖matrixLeftMultiplication‖ + 1) * ‖U‖ * ‖V‖) := by
  constructor
  · intro U hu
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    have hrow : U * Uᴴ = 1 := hu.1.2
    have h := congrArg (fun P : Matrix2 => (P i i).re) hrow
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re] at h
    have hs : Complex.normSq (U i 0) + Complex.normSq (U i 1) = 1 := by
      simpa [Complex.normSq_apply] using h
    have hentry : Complex.normSq (U i j) ≤ 1 := by
      fin_cases j
      · exact (le_add_of_nonneg_right (Complex.normSq_nonneg (U i 1))).trans hs.le
      · exact (le_add_of_nonneg_left (Complex.normSq_nonneg (U i 0))).trans hs.le
    rw [Complex.normSq_eq_norm_sq] at hentry
    nlinarith
  · intro U V
    have hL : ‖matrixLeftMultiplication‖ ≤ ‖matrixLeftMultiplication‖ + 1 :=
      le_add_of_nonneg_right zero_le_one
    calc
      ‖U * V‖ = ‖matrixLeftMultiplication U V‖ := by
        rw [matrixLeftMultiplication_apply]
      _ ≤ ‖matrixLeftMultiplication U‖ * ‖V‖ :=
        (matrixLeftMultiplication U).le_opNorm V
      _ ≤ (‖matrixLeftMultiplication‖ + 1) * ‖U‖ * ‖V‖ :=
        mul_le_mul_of_nonneg_right ((matrixLeftMultiplication.le_opNorm U).trans
          (mul_le_mul_of_nonneg_right hL (norm_nonneg U))) (norm_nonneg V)

/-- Compare relative transport to the identity first, then return to the
original frame at the very same time. -/
private theorem interval_estimate
    (U V A D : ℝ → Matrix2)
    (hu0 : U 0 = 1) (hv0 : V 0 = 1)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, U t ∈ SU2)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, V t ∈ SU2)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (-(A t * U t)) (Icc (0 : ℝ) 1) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt V (-(D t * V t)) (Icc (0 : ℝ) 1) t)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hAD : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t - D t‖ ≤ δ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖U t - V t‖ ≤ (‖matrixLeftMultiplication‖ + 1) ^ 3 * δ := by
  let L := ‖matrixLeftMultiplication‖ + 1
  have hL : 0 ≤ L := by unfold L; positivity
  let F := fun s => (U s)ᴴ * V s
  let dF := fun s => (U s)ᴴ * (A s - D s) * V s
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt F (dF s) (Icc (0 : ℝ) 1) s := by
    intro s hs
    exact relative_derivative U V A D hu hs (hU s hs) (hV s hs)
  have hnorm := matrix_bounds.1
  have hmul : ∀ X Y : Matrix2, ‖X * Y‖ ≤ L * ‖X‖ * ‖Y‖ := matrix_bounds.2
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖dF s‖ ≤ L * (L * δ) := by
    intro s hs
    have hleft : ‖(U s)ᴴ‖ ≤ 1 := by
      rw [Matrix.norm_conjTranspose]
      exact hnorm _ (hu s hs)
    have hinner : ‖(U s)ᴴ * (A s - D s)‖ ≤ L * δ := by
      calc
        _ ≤ L * ‖(U s)ᴴ‖ * ‖A s - D s‖ := hmul _ _
        _ ≤ L * 1 * δ := mul_le_mul
          (mul_le_mul_of_nonneg_left hleft hL) (hAD s hs)
          (norm_nonneg _) (by positivity)
        _ = L * δ := by rw [mul_one]
    calc
      ‖dF s‖ ≤ L * ‖(U s)ᴴ * (A s - D s)‖ * ‖V s‖ := hmul _ _
      _ ≤ L * (L * δ) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hinner hL) (hnorm _ (hv s hs))
        (norm_nonneg _) (by positivity)
      _ = L * (L * δ) := mul_one _
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdiff : ‖F t - F 0‖ ≤ L * (L * δ) * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb hzero ht
  have htime : ‖t - 0‖ ≤ 1 := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hrel : ‖F t - F 0‖ ≤ L * (L * δ) :=
    hdiff.trans (mul_le_of_le_one_right (by positivity) htime)
  have hstart : F 0 = 1 := by
    dsimp only [F]
    rw [hu0, hv0, Matrix.conjTranspose_one, one_mul]
  have hunit : U t * (U t)ᴴ = 1 := (hu t ht).1.2
  have hframe : V t - U t = U t * (F t - F 0) := by
    rw [hstart, mul_sub, mul_one]
    dsimp only [F]
    rw [← mul_assoc, hunit, one_mul]
  calc
    ‖U t - V t‖ = ‖V t - U t‖ := norm_sub_rev _ _
    _ = ‖U t * (F t - F 0)‖ := by rw [hframe]
    _ ≤ L * ‖U t‖ * ‖F t - F 0‖ := hmul _ _
    _ ≤ L * 1 * (L * (L * δ)) := mul_le_mul
      (mul_le_mul_of_nonneg_left (hnorm _ (hu t ht)) hL) hrel
      (norm_nonneg _) (by positivity)
    _ = L ^ 3 * δ := by ring

theorem the_actual_gauge_corrected_transports_are_uniformly_cauchy_along_the_whole_interval_with_the_same_endpoints :
  ∀ (Y : Type u) (B : ℕ → Y → MatrixTimePath)
    (hB : ∀ n y t, B n y t ∈ su2)
    (G : ℕ → Y → ℝ → SU2) (C : ℕ → Y → ℝ → Matrix2),
    let I₀ := Icc (0 : ℝ) 1
    let W := fun n y t => (G n y t : Matrix2) * nonflatMatrixTransport (B n y) (hB n y) t *
      ((G n y 0)⁻¹ : SU2)
    let H := fun n y => G n y 1 * nonflatMatrixHolonomy (B n y) (hB n y) * (G n y 0)⁻¹
    (∀ n y t, t ∈ I₀ →
      HasDerivWithinAt (fun s => (G n y s : Matrix2))
        ((G n y t : Matrix2) * matrixTimeExtend (B n y) t - C n y t * (G n y t : Matrix2)) I₀ t) →
    ∃ K : ℝ, 0 < K ∧
      (∀ m n y (δ : ℝ), 0 ≤ δ → (∀ t ∈ I₀, ‖C m y t - C n y t‖ ≤ δ) →
        ∀ t ∈ I₀, ‖W m y t - W n y t‖ ≤ K * δ) ∧
  ((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y t, t ∈ I₀ →
      ‖C m y t - C n y t‖ < ε) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
        ‖(H m y : Matrix2) - (H n y : Matrix2)‖ < ε) ∧
      ∀ y, CauchySeq (fun n => (H n y : Matrix2))) := by
  intro Y B hB G C I₀ W H hG
  let K := (‖matrixLeftMultiplication‖ + 1) ^ 3
  have hK : 0 < K := by unfold K; positivity
  have hpath (n : ℕ) (y : Y) :
      W n y 0 = 1 ∧
      (∀ t ∈ I₀, W n y t ∈ SU2) ∧
      (∀ t ∈ I₀, HasDerivWithinAt (W n y) (-(C n y t * W n y t)) I₀ t) :=
    corrected_path (B n y) (hB n y) (G n y) (C n y) (hG n y)
  have hcompare : ∀ m n y (δ : ℝ), 0 ≤ δ →
      (∀ t ∈ I₀, ‖C m y t - C n y t‖ ≤ δ) →
      ∀ t ∈ I₀, ‖W m y t - W n y t‖ ≤ K * δ := by
    intro m n y δ hδ hclose
    obtain ⟨hm0, hmu, hmd⟩ := hpath m y
    obtain ⟨hn0, hnu, hnd⟩ := hpath n y
    exact interval_estimate (W m y) (W n y) (C m y) (C n y)
      hm0 hn0 hmu hnu hmd hnd δ hδ hclose
  refine ⟨K, hK, hcompare, ?_⟩
  intro hC
  have hfinal (n : ℕ) (y : Y) : (H n y : Matrix2) = W n y 1 := rfl
  have hone : (1 : ℝ) ∈ I₀ := ⟨zero_le_one, le_rfl⟩
  have hend : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
      ‖(H m y : Matrix2) - (H n y : Matrix2)‖ < ε := by
    intro ε hε
    let δ := (ε / 2) / K
    have hδ : 0 < δ := div_pos (half_pos hε) hK
    obtain ⟨N, hN⟩ := hC δ hδ
    refine ⟨N, ?_⟩
    intro m hm n hn y
    have hclose : ∀ t ∈ I₀, ‖C m y t - C n y t‖ ≤ δ :=
      fun t ht => (hN m hm n hn y t ht).le
    rw [hfinal, hfinal]
    calc
      _ ≤ K * δ := hcompare m n y δ hδ.le hclose 1 hone
      _ = ε / 2 := mul_div_cancel₀ _ hK.ne'
      _ < ε := half_lt_self hε
  refine ⟨hend, ?_⟩
  intro y
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hend ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  rw [dist_eq_norm]
  exact hN m hm n hn y

end KnotHolonomy.ProofExecution20261113.OriginalUniformlyCloseTransformedCoefficientsGiveTheSameCauchyTransportInTheFullUnitaryFrame
