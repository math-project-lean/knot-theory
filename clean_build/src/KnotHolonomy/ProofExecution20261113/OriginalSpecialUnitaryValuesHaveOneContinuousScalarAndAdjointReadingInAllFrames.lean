import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.EndFrameCutStabilizerPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
open ASDSectors (SU2Model)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (skewTracePart skewPart the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open private matrixOperator_read from KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
set_option maxHeartbeats 44000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSpecialUnitaryValuesHaveOneContinuousScalarAndAdjointReadingInAllFrames

universe u

/-- Subtracting the real part of the upper left entry simultaneously
kills the trace and leaves a skew-adjoint matrix. -/
private theorem remove_real_diagonal (u : SU2) :
    let c := ((u : Matrix2) 0 0).re
    let J := (u : Matrix2) - c • (1 : Matrix2)
    star J = -J ∧ Matrix.trace J = 0 := by
  let z : ℂ := (u : Matrix2) 0 0
  let w : ℂ := (u : Matrix2) 0 1
  let c : ℝ := z.re
  let J : Matrix2 := (u : Matrix2) - c • (1 : Matrix2)
  have hshape : (u : Matrix2) = !![z, w; -star w, star z] :=
    KnotHolonomy.Family.SU2NormalForm.matrix_shape u
  have h00 : J 0 0 = z - (c : ℂ) := by
    change ((u : Matrix2) - c • (1 : Matrix2)) 0 0 = _
    rw [hshape]
    simp [Complex.real_smul]
  have h01 : J 0 1 = w := by
    change ((u : Matrix2) - c • (1 : Matrix2)) 0 1 = _
    rw [hshape]
    simp
  have h10 : J 1 0 = -star w := by
    change ((u : Matrix2) - c • (1 : Matrix2)) 1 0 = _
    rw [hshape]
    simp
  have h11 : J 1 1 = star z - (c : ℂ) := by
    change ((u : Matrix2) - c • (1 : Matrix2)) 1 1 = _
    rw [hshape]
    simp [Complex.real_smul]
  have hdiag : star z - (c : ℂ) = -(z - (c : ℂ)) := by
    apply Complex.ext <;> simp [c]
  have hskew : Jᴴ = -J := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · change star (J 0 0) = -J 0 0
      rw [h00, star_sub]
      simpa [Complex.star_def] using hdiag
    · change star (J 1 0) = -J 0 1
      rw [h10, h01, star_neg, star_star]
    · change star (J 0 1) = -J 1 0
      rw [h01, h10, neg_neg]
    · change star (J 1 1) = -J 1 1
      rw [h11, star_sub, star_star, hdiag, neg_neg]
      simp
  have htrace : Matrix.trace J = 0 := by
    change (∑ i : Fin 2, J i i) = 0
    rw [Fin.sum_univ_two, h00, h11, hdiag, add_neg_cancel]
  exact ⟨hskew, htrace⟩

/-- The skew-trace projection applied to the original matrix already
returns the remainder. In particular, no choice of a preimage depending
on the special unitary value is needed. -/
private theorem identify_remainder
    (M : Matrix2) (c : ℝ)
    (h : star (M - c • (1 : Matrix2)) = -(M - c • (1 : Matrix2)) ∧
      Matrix.trace (M - c • (1 : Matrix2)) = 0) :
    M = c • (1 : Matrix2) + skewTracePart M ∧
    star M = c • (1 : Matrix2) - skewTracePart M := by
  let R : Matrix2 := c • (1 : Matrix2)
  let J : Matrix2 := M - R
  have hR : star R = R := by
    dsimp [R]
    rw [star_smul, star_trivial, star_one]
  have hJ : star J = -J := h.1
  have htr : Matrix.trace J = 0 := h.2
  have hsum : M = R + J := by
    change M = R + (M - R)
    rw [add_comm, sub_add_cancel]
  have hdiff : star M = R - J := by
    calc
      star M = star (R + J) := congrArg star hsum
      _ = star R + star J := star_add _ _
      _ = R - J := by rw [hR, hJ, sub_eq_add_neg]
  have hdouble : M - star M = J + J := by
    calc
      M - star M = (R + J) - (R - J) := congrArg₂ (· - ·) hsum hdiff
      _ = J + J := by abel
  have hpart : skewPart M = J := by
    rw [skewPart, hdouble, ← two_smul ℂ J, smul_smul]
    norm_num
  have hproject : skewTracePart M = J := by
    rw [skewTracePart, hpart, htr, zero_div, zero_smul, sub_zero]
  rw [hproject]
  exact ⟨hsum, hdiff⟩

/-- Both maps are defined on the ambient real vector space of matrices.
Only the reconstruction identities require special unitarity. -/
private theorem fixed_reads :
    ∃ (s : Matrix2 →L[ℝ] ℝ) (b : Matrix2 →L[ℝ] V),
      ∀ M : Matrix2, M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
        M = s M • (1 : Matrix2) + matrixRead (b M) ∧
        star M = s M • (1 : Matrix2) - matrixRead (b M) := by
  let entry : Matrix2 →ₗ[ℝ] ℝ :=
    { toFun := fun M => (M 0 0).re
      map_add' := by
        intro M N
        change ((M + N) 0 0).re = (M 0 0).re + (N 0 0).re
        rw [Matrix.add_apply, Complex.add_re]
      map_smul' := by
        intro r M
        change ((r • M) 0 0).re = r * (M 0 0).re
        rw [Matrix.smul_apply, Complex.real_smul]
        simp [Complex.mul_re] }
  let s : Matrix2 →L[ℝ] ℝ := entry.toContinuousLinearMap
  have hs (M : Matrix2) : s M = (M 0 0).re := by
    change entry M = (M 0 0).re
    rfl
  obtain ⟨read, project, hread, hproj, _, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hvalue (M : Matrix2) : matrixRead (project M) = skewTracePart M := by
    calc
      matrixRead (project M) = read (project M) := (hread _).symm
      _ = skewTracePart M := hproj M
  refine ⟨s, project, ?_⟩
  intro M hM
  let U : SU2 := ⟨M, hM⟩
  have hrem :
      star (M - s M • (1 : Matrix2)) = -(M - s M • (1 : Matrix2)) ∧
      Matrix.trace (M - s M • (1 : Matrix2)) = 0 := by
    rw [hs M]
    exact remove_real_diagonal U
  obtain ⟨hpos, hneg⟩ := identify_remainder M (s M) hrem
  constructor
  · rw [hvalue M]
    exact hpos
  · rw [hvalue M]
    exact hneg

/-- Compute the model actions after applying the frame. The scalar
multiplication on the source fiber is the specified real one, via the
scalar tower, and the other term uses the actual adjoint inclusion. -/
private theorem frame_actions
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model) (D : V → (W →L[ℂ] W))
    (hD : ∀ a x, ASDAdjoint.AdjointFiber.toEnd SU2Model a (A x) = A (D a x))
    (c : ℝ) (a : V) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ x, op (c • (1 : Matrix2) + matrixRead a) (A x) = A (c • x + D a x)) ∧
    (∀ x, op (c • (1 : Matrix2) - matrixRead a) (A x) = A (c • x - D a x)) := by
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  have hscalar :
      op (c • (1 : Matrix2)) =
        (algebraMap ℝ ℂ c) • (1 : SU2Model →L[ℂ] SU2Model) := by
    rw [← IsScalarTower.algebraMap_smul ℂ c (1 : Matrix2), map_smul, map_one]
  have hscalar_apply (x : W) :
      op (c • (1 : Matrix2)) (A x) = A (c • x) := by
    calc
      op (c • (1 : Matrix2)) (A x) =
          (algebraMap ℝ ℂ c) • A x := by
            rw [hscalar]
            rfl
      _ = A ((algebraMap ℝ ℂ c) • x) := (map_smul A _ x).symm
      _ = A (c • x) := congrArg A (IsScalarTower.algebraMap_smul ℂ c x)
  have hmatrix :
      op (matrixRead a) = ASDAdjoint.AdjointFiber.toEnd SU2Model a :=
    matrixOperator_read a
  have hadj_apply (x : W) :
      op (matrixRead a) (A x) = A (D a x) := by
    rw [hmatrix]
    exact hD a x
  constructor
  · intro x
    calc
      op (c • (1 : Matrix2) + matrixRead a) (A x) =
          (op (c • (1 : Matrix2)) + op (matrixRead a)) (A x) := by
            rw [map_add]
      _ = op (c • (1 : Matrix2)) (A x) + op (matrixRead a) (A x) := rfl
      _ = A (c • x) + A (D a x) := by rw [hscalar_apply, hadj_apply]
      _ = A (c • x + D a x) := (map_add A _ _).symm
  · intro x
    calc
      op (c • (1 : Matrix2) - matrixRead a) (A x) =
          (op (c • (1 : Matrix2)) - op (matrixRead a)) (A x) := by
            rw [map_sub]
      _ = op (c • (1 : Matrix2)) (A x) - op (matrixRead a) (A x) := rfl
      _ = A (c • x) - A (D a x) := by rw [hscalar_apply, hadj_apply]
      _ = A (c • x - D a x) := (map_sub A _ _).symm

/-- Only the forward intertwining is part of the input. Evaluate it on
the inverse image and cancel with the left inverse in the model. -/
private theorem inverse_intertwining
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model)
    (M : Matrix2) (T : W ≃L[ℂ] W)
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ x, op M (A x) = A (T x)) →
    ∀ x, op (star M) (A x) = A (T.symm x) := by
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  have hu : M ∈ unitary Matrix2 := hM.1
  have hleft : op (star M) * op M = 1 := by
    calc
      op (star M) * op M = op (star M * M) := (map_mul op _ _).symm
      _ = op 1 := congrArg op (Unitary.star_mul_self_of_mem hu)
      _ = 1 := map_one op
  have hcancel (y : SU2Model) : op (star M) (op M y) = y := by
    calc
      op (star M) (op M y) = (op (star M) * op M) y := rfl
      _ = (1 : SU2Model →L[ℂ] SU2Model) y := by
        exact congrArg (fun F : SU2Model →L[ℂ] SU2Model => F y) hleft
      _ = y := rfl
  intro _op hT x
  have hpre : op M (A (T.symm x)) = A x := by
    calc
      op M (A (T.symm x)) = A (T (T.symm x)) := hT _
      _ = A x := congrArg A (T.apply_symm_apply x)
  calc
    op (star M) (A x) =
        op (star M) (op M (A (T.symm x))) := congrArg (op (star M)) hpre.symm
    _ = A (T.symm x) := hcancel (A (T.symm x))

theorem two_fixed_real_linear_reads_recover_the_action_and_inverse_of_every_unitary_gauge_in_any_compatible_frame :
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  ∃ (s : Matrix2 →L[ℝ] ℝ) (b : Matrix2 →L[ℝ] V),
    (∀ M : Matrix2, M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      M = s M • (1 : Matrix2) + matrixRead (b M) ∧
      star M = s M • (1 : Matrix2) - matrixRead (b M)) ∧
    ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
      [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
      (A : W ≃ₗᵢ[ℂ] SU2Model) (D : V → (W →L[ℂ] W)),
      (∀ a x, ASDAdjoint.AdjointFiber.toEnd SU2Model a (A x) = A (D a x)) →
      ∀ (M : Matrix2) (T : W ≃L[ℂ] W), M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
        (∀ x, op M (A x) = A (T x)) →
        (∀ x, T x = s M • x + D (b M) x) ∧
        (∀ x, T.symm x = s M • x - D (b M) x) := by
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  obtain ⟨s, b, hsplit⟩ := fixed_reads
  refine ⟨s, b, hsplit, ?_⟩
  intro W _ _ _ _ A D hD M T hM hT
  obtain ⟨hplus, hminus⟩ := hsplit M hM
  obtain ⟨hforward, hbackward⟩ := frame_actions A D hD (s M) (b M)
  have hinv : ∀ x, op (star M) (A x) = A (T.symm x) :=
    inverse_intertwining A M T hM hT
  constructor
  · intro x
    apply A.injective
    calc
      A (T x) = op M (A x) := (hT x).symm
      _ = op (s M • (1 : Matrix2) + matrixRead (b M)) (A x) :=
        congrArg (fun N => op N (A x)) hplus
      _ = A (s M • x + D (b M) x) := hforward x
  · intro x
    apply A.injective
    calc
      A (T.symm x) = op (star M) (A x) := (hinv x).symm
      _ = op (s M • (1 : Matrix2) - matrixRead (b M)) (A x) :=
        congrArg (fun N => op N (A x)) hminus
      _ = A (s M • x - D (b M) x) := hbackward x

end KnotHolonomy.ProofExecution20261113.OriginalSpecialUnitaryValuesHaveOneContinuousScalarAndAdjointReadingInAllFrames
