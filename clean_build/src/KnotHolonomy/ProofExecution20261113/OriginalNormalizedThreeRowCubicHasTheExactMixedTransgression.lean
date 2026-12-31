import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression

private abbrev Rows := Fin 3 → Matrix2

private def pair (a b : Rows) : ℝ :=
  ∑ i, (-(1/2 : ℝ)) * (Matrix.trace (a i * b i)).re

private def quad (a : Rows) (i : Fin 3) : Matrix2 :=
  a (coneHodgeFirst i) * a (coneHodgeSecond i) -
    a (coneHodgeSecond i) * a (coneHodgeFirst i)

private theorem scaled_entry (A B : Matrix2) (h : Aᴴ = -A) (i j : Fin 2) :
    inner ℝ ((Real.sqrt 2)⁻¹ • A i j) ((Real.sqrt 2)⁻¹ • B i j) =
      -(1/2 : ℝ) * (B i j * A j i).re := by
  have hs : star (A i j) = -A j i := by
    change Aᴴ j i = _
    rw [h, Matrix.neg_apply]
  have he : inner ℝ (A i j) (B i j) = (B i j * star (A i j)).re := by
    exact real_inner_eq_re_inner ℂ (A i j) (B i j)
  rw [real_inner_smul_left, real_inner_smul_right, he, hs, mul_neg, Complex.neg_re,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem trace_rows_pair (a : Rows) (ha : ∀ i, a i ∈ su2) (b : Rows) :
    inner ℝ (traceRows a) (traceRows b) = pair a b := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold pair
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.trace_mul_comm, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact scaled_entry (a l) (b l) (ha l).1 i j

private def tri (X Y Z : Matrix2) : ℝ :=
  -(1/2 : ℝ) * (Matrix.trace (X * (Y * Z - Z * Y))).re

private theorem cycle (X Y Z : Matrix2) : tri X Y Z = tri Z X Y := by
  unfold tri
  simp only [mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle' X Y Z, Matrix.trace_mul_cycle' Z Y X]

private theorem tri_diff (A B C X Y Z : Matrix2) :
    tri (A-X) (B-Y) (C-Z) =
      tri A B C - tri X B C - tri A Y C - tri A B Z +
      tri A Y Z + tri X B Z + tri X Y C - tri X Y Z := by
  simp only [tri, mul_sub, sub_mul, Matrix.trace_sub, Complex.sub_re]
  ring

private theorem mixed (a b : Rows) :
    pair a (quad b) =
      tri (a 0) (b 1) (b 2) + tri (a 1) (b 2) (b 0) + tri (a 2) (b 0) (b 1) := by
  unfold pair
  rw [Fin.sum_univ_three]
  rfl

private theorem diagonal (a : Rows) : pair a (quad a) = 3 * tri (a 0) (a 1) (a 2) := by
  rw [mixed, cycle (a 2) (a 0) (a 1), cycle (a 1) (a 2) (a 0)]
  ring

private theorem cubic (a b : Rows) :
    pair (a - b) (quad (a - b)) = pair a (quad a) - 3 * pair b (quad a) +
      3 * pair a (quad b) - pair b (quad b) := by
  rw [diagonal, diagonal a, diagonal b, mixed b a, mixed a b]
  simp only [Pi.sub_apply]
  rw [tri_diff]
  rw [cycle (a 0) (b 1) (a 2), cycle (a 2) (a 0) (b 1),
      cycle (a 0) (a 1) (b 2), cycle (b 0) (a 1) (b 2),
      cycle (b 2) (b 0) (a 1), cycle (b 0) (b 1) (a 2)]
  ring

private theorem pair_sub_left (a b f : Rows) :
    pair (a - b) f = pair a f - pair b f := by
  simp only [pair, Pi.sub_apply, sub_mul, Matrix.trace_sub, Complex.sub_re, mul_sub,
    Finset.sum_sub_distrib]

private theorem pair_sub_right (a b f : Rows) :
    pair a (b - f) = pair a b - pair a f := by
  simp only [pair, Pi.sub_apply, mul_sub, Matrix.trace_sub, Complex.sub_re,
    Finset.sum_sub_distrib]

theorem the_original_three_row_inner_product_and_the_flat_triangle_have_the_exact_trace_coefficients :
  ∀ (α β F : Fin 3 → Matrix2),
    (∀ i, α i ∈ su2) → (∀ i, β i ∈ su2) →
    let q := fun (a : Fin 3 → Matrix2) (i : Fin 3) =>
      a (coneHodgeFirst i) * a (coneHodgeSecond i) -
      a (coneHodgeSecond i) * a (coneHodgeFirst i)
    let T := fun (a b : Fin 3 → Matrix2) =>
      ∑ i, (-(1/2 : ℝ)) * (Matrix.trace (a i * b i)).re
    let L := fun (a b : Fin 3 → Matrix2) =>
      inner ℝ (traceRows a) (traceRows b - (1/3 : ℝ) • traceRows (q a))
    (∀ V, inner ℝ (traceRows α) (traceRows V) = T α V) ∧
    (∀ V, inner ℝ (traceRows β) (traceRows V) = T β V) ∧
    L α F - L (α - β) F = L β 0 + (T β (F - q α) + T α (q β)) := by
  intro α β F hα hβ q T L
  have hsub (i : Fin 3) : (α - β) i ∈ su2 := su2.sub_mem (hα i) (hβ i)
  have hL (a b : Rows) (ha : ∀ i, a i ∈ su2) :
      L a b = pair a b - (1/3 : ℝ) * pair a (quad a) := by
    change inner ℝ (traceRows a) (traceRows b - (1/3 : ℝ) • traceRows (quad a)) = _
    rw [inner_sub_right, real_inner_smul_right, trace_rows_pair a ha, trace_rows_pair a ha]
  refine ⟨trace_rows_pair α hα, trace_rows_pair β hβ, ?_⟩
  have hz : pair β 0 = 0 := by simp [pair]
  change L α F - L (α - β) F = L β 0 + (pair β (F - quad α) + pair α (quad β))
  rw [hL α F hα, hL (α - β) F hsub, hL β 0 hβ, hz, pair_sub_left, cubic, pair_sub_right]
  ring

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
