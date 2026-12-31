import KnotHolonomy.Dots.Development.HolonomyPerturbation.SegmentTransport

/-!
# Actual global nonflat SU2 transport by finite time subdivision

The compact coefficient bound determines a finite number of small intervals.
Each path is constructed by the already proved Volterra inverse and actual
closed-interval gluing. No flatness or globally supplied solution is used.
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

/-- Genuine multiplication-operator path associated with the raw matrix path. -/
def matrixMultiplicationPath (B : MatrixTimePath) : MatrixCoefficientPath :=
  ⟨fun t => matrixLeftMultiplication (B t), matrixLeftMultiplication.continuous.comp B.continuous⟩

@[simp] theorem matrixMultiplicationPath_apply (B : MatrixTimePath) (t : I) (U : Matrix2) :
    matrixMultiplicationPath B t U = B t * U := rfl

/-- Finite gluing constructs actual transport on every initial string of
small intervals. Multiplication by prior endpoint values is chronological. -/
theorem exists_matrixTransport_subdivision (B : C(ℝ, Matrix2)) {h C : ℝ}
    (hh : 0 < h) (hC : 0 ≤ C) (hsmall : h * C < 1)
    (hbound : ∀ t, ‖matrixLeftMultiplication (B t)‖ ≤ C)
    (hB : ∀ t, B t ∈ su2) (n : ℕ) :
    ∃ U : ℝ → Matrix2, U 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) (n * h),
        HasDerivWithinAt U (-(B t * U t)) (Icc (0 : ℝ) (n * h)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) (n * h), U t ∈ SU2 := by
  induction n with
  | zero =>
      refine ⟨fun _ => 1, rfl, ?_, ?_⟩
      · intro t ht
        simp only [Nat.cast_zero, zero_mul, Icc_self]
        exact HasFDerivWithinAt.singleton
      · intro t ht
        exact SU2.one_mem
  | succ n ih =>
      obtain ⟨U, hinit, hU, hunit⟩ := ih
      let a : ℝ := n * h
      have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hh.le
      have hs : ‖matrixSegmentCoefficient B a h‖ < 1 :=
        (matrixSegmentCoefficient_norm_le B a hh.le hC (fun t _ => hbound t)).trans_lt hsmall
      let V : ℝ → Matrix2 := fun t => matrixSegmentTransport B a h t * U a
      have hm : U a = V a := by
        dsimp [V]
        rw [matrixSegmentTransport_initial B a h hs, one_mul]
      have hV : ∀ t ∈ Icc a (a + h),
          HasDerivWithinAt V (-(B t * V t)) (Icc a (a + h)) t := by
        intro t ht
        exact matrixODE_right_mul B (matrixSegmentTransport B a h) (U a)
          (matrixSegmentTransport_hasDerivWithinAt B a hh hs ht)
      have hn : (↑(n + 1) : ℝ) * h = a + h := by dsimp [a]; push_cast; ring
      refine ⟨matrixIntervalGlue a U V, ?_, ?_, ?_⟩
      · rw [matrixIntervalGlue_left a U V ha, hinit]
      · intro t ht
        rw [hn] at ht ⊢
        exact matrixIntervalGlue_hasDerivWithinAt B U V ha (by linarith) hU hV hm ht
      · intro t ht
        rw [hn] at ht
        by_cases hta : t ≤ a
        · rw [matrixIntervalGlue_left a U V hta]
          exact hunit t ⟨ht.1, hta⟩
        · rw [matrixIntervalGlue_right a U V hm (le_of_lt (lt_of_not_ge hta))]
          exact SU2.mul_mem
            (matrixSegmentTransport_mem_SU2 B a hh hs (fun s _ => hB s)
              ⟨le_of_lt (lt_of_not_ge hta), ht.2⟩)
            (hunit a ⟨ha, le_rfl⟩)

/-- Every continuous su2 matrix path has actual full-SU2 identity-initial
transport throughout [0,1], with no coefficient-size or flatness hypothesis. -/
theorem exists_matrixTransport_unitInterval (B : MatrixTimePath)
    (hB : ∀ t, B t ∈ su2) :
    ∃ U : ℝ → Matrix2, U 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt U (-(matrixTimeExtend B t * U t)) (Icc (0 : ℝ) 1) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, U t ∈ SU2 := by
  let C : ℝ := ‖matrixMultiplicationPath B‖
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 1)
  have hC : 0 ≤ C := norm_nonneg (matrixMultiplicationPath B)
  have hnpos : (0 : ℝ) < n := by linarith
  have hh : 0 < (1 / (n : ℝ)) := one_div_pos.mpr hnpos
  have hsmall : (1 / (n : ℝ)) * C < 1 := by
    rw [one_div, ← div_eq_inv_mul]
    exact (div_lt_one hnpos).mpr (by linarith)
  have hbound : ∀ t, ‖matrixLeftMultiplication (matrixTimeExtend B t)‖ ≤ C := by
    intro t
    exact (matrixMultiplicationPath B).norm_coe_le_norm (projIcc 0 1 zero_le_one t)
  obtain ⟨U, hinit, hU, hunit⟩ := exists_matrixTransport_subdivision (matrixTimeExtend B)
    hh hC hsmall hbound (fun t => hB (projIcc 0 1 zero_le_one t)) n
  have he : (n : ℝ) * (1 / n) = 1 := by field_simp
  exact ⟨U, hinit, he ▸ hU, he ▸ hunit⟩

/-- The constructed actual nonflat transport, chosen only after existence
has been proved by finite subdivision. -/
def nonflatMatrixTransport (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) : ℝ → Matrix2 :=
  (exists_matrixTransport_unitInterval B hB).choose

@[simp] theorem nonflatMatrixTransport_initial (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) :
    nonflatMatrixTransport B hB 0 = 1 :=
  (exists_matrixTransport_unitInterval B hB).choose_spec.1

theorem nonflatMatrixTransport_hasDerivWithinAt (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (nonflatMatrixTransport B hB)
      (-(matrixTimeExtend B t * nonflatMatrixTransport B hB t)) (Icc (0 : ℝ) 1) t :=
  (exists_matrixTransport_unitInterval B hB).choose_spec.2.1 t ht

theorem nonflatMatrixTransport_mem_SU2 (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : nonflatMatrixTransport B hB t ∈ SU2 :=
  (exists_matrixTransport_unitInterval B hB).choose_spec.2.2 t ht

/-- Actual uniqueness removes all dependence on how the finite subdivision
was selected, and compares against any actual identity-initial solution. -/
theorem nonflatMatrixTransport_unique (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    (V : ℝ → Matrix2) (hinit : V 0 = 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt V (-(matrixTimeExtend B t * V t)) (Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : V t = nonflatMatrixTransport B hB t := by
  exact matrixODE_solution_unique (a := 0) (convex_Icc (0 : ℝ) 1) (matrixTimeExtend B)
    (nonflatMatrixTransport B hB) V
    (fun s _ => hB (projIcc 0 1 zero_le_one s))
    (fun _ hs => nonflatMatrixTransport_hasDerivWithinAt B hB hs)
    (fun _ hs => nonflatMatrixTransport_mem_SU2 B hB hs) hV
    (by norm_num) (by rw [hinit, nonflatMatrixTransport_initial]) ht

/-- Endpoint in the original faithful full SU2 carrier. -/
def nonflatMatrixHolonomy (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) : SU2 :=
  ⟨nonflatMatrixTransport B hB 1, nonflatMatrixTransport_mem_SU2 B hB (by norm_num)⟩

end KnotHolonomy.Dots.Development.HolonomyPerturbation
