import KnotHolonomy.Dots.Development.HolonomyPerturbation.SubdivisionCoefficient

/-!
# The fixed chronological formula is the actual nonflat transport

Interval uniqueness identifies every finite segment product with the path
constructed by actual gluing. Thus the coefficient derivative of that product
is a genuine derivative of original matrix connection holonomy.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The affinely rescaled segment has exactly the existing Volterra endpoint. -/
theorem matrixSegmentTransport_final (B : C(ℝ, Matrix2)) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    matrixSegmentTransport B a h (a + h) = matrixVolterraSolution (matrixSegmentCoefficient B a h) 1 := by
  unfold matrixSegmentTransport
  have he : (a + h - a) / h = 1 := by field_simp; ring
  rw [he]
  exact matrixTimeExtend_coe _ (1 : I)

/-- One actual segment of the global construction equals its Volterra endpoint
multiplied on the left of the preceding transport. -/
theorem nonflatMatrixTransport_segment (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hend : a + h ≤ 1)
    (hsmall : |h| * ‖matrixMultiplicationPath B‖ < 1) :
    nonflatMatrixTransport B hB (a + h) =
      operatorSegmentEndpoint a h (matrixMultiplicationPath B) * nonflatMatrixTransport B hB a := by
  have hs : ‖matrixSegmentCoefficient (matrixTimeExtend B) a h‖ < 1 := by
    rw [← operatorSegment_matrixMultiplicationPath]
    exact operatorSegment_norm_lt_one a h _ hsmall
  have hsub : Icc a (a + h) ⊆ Icc (0 : ℝ) 1 := by
    intro s hs
    exact ⟨ha.trans hs.1, hs.2.trans hend⟩
  let V : ℝ → Matrix2 := fun t => matrixSegmentTransport (matrixTimeExtend B) a h t * nonflatMatrixTransport B hB a
  have hV : ∀ t ∈ Icc a (a + h),
      HasDerivWithinAt V (-(matrixTimeExtend B t * V t)) (Icc a (a + h)) t := by
    intro t ht
    exact matrixODE_right_mul (matrixTimeExtend B) (matrixSegmentTransport (matrixTimeExtend B) a h)
      (nonflatMatrixTransport B hB a) (matrixSegmentTransport_hasDerivWithinAt _ a hh hs ht)
  have hv0 : V a = nonflatMatrixTransport B hB a := by
    dsimp [V]
    rw [matrixSegmentTransport_initial _ a h hs, one_mul]
  have he := matrixODE_solution_unique (a := a) (convex_Icc a (a + h))
    (matrixTimeExtend B) (nonflatMatrixTransport B hB) V
    (fun s _ => hB (projIcc 0 1 zero_le_one s))
    (fun s ht => (nonflatMatrixTransport_hasDerivWithinAt B hB (hsub ht)).mono hsub)
    (fun s ht => nonflatMatrixTransport_mem_SU2 B hB (hsub ht)) hV
    ⟨le_rfl, le_add_of_nonneg_right hh.le⟩ hv0
    (show a + h ∈ Icc a (a + h) from ⟨le_add_of_nonneg_right hh.le, le_rfl⟩)
  rw [← he]
  dsimp [V, operatorSegmentEndpoint]
  rw [matrixSegmentTransport_final _ a hh.ne', operatorSegment_matrixMultiplicationPath]

/-- Every initial finite product agrees with actual global nonflat transport. -/
theorem subdivisionEndpoint_eq_transport (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    {h : ℝ} (hh : 0 < h) (hsmall : |h| * ‖matrixMultiplicationPath B‖ < 1)
    (n : ℕ) (hend : (n : ℝ) * h ≤ 1) :
    subdivisionEndpoint h (matrixMultiplicationPath B) n = nonflatMatrixTransport B hB (n * h) := by
  induction n with
  | zero => simp only [subdivisionEndpoint, Nat.cast_zero, zero_mul, nonflatMatrixTransport_initial]
  | succ n ih =>
      have hn : (↑(n + 1) : ℝ) * h = n * h + h := by push_cast; ring
      have hprev : (n : ℝ) * h ≤ 1 := by rw [hn] at hend; linarith
      rw [subdivisionEndpoint, ih hprev, hn]
      exact (nonflatMatrixTransport_segment B hB (mul_nonneg (Nat.cast_nonneg n) hh.le)
        hh (by simpa only [hn] using hend) hsmall).symm

/-- On genuine matrix coefficient paths, the smooth fixed-subdivision formula
is the actual full-SU2 endpoint in its original faithful matrix representation. -/
theorem subdivisionEndpoint_eq_holonomy (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    {h : ℝ} (hh : 0 < h) (hsmall : |h| * ‖matrixMultiplicationPath B‖ < 1)
    (n : ℕ) (hend : (n : ℝ) * h = 1) :
    subdivisionEndpoint h (matrixMultiplicationPath B) n = (nonflatMatrixHolonomy B hB : Matrix2) := by
  simpa only [hend, nonflatMatrixHolonomy] using subdivisionEndpoint_eq_transport B hB hh hsmall n hend.le

end KnotHolonomy.Dots.Development.HolonomyPerturbation
