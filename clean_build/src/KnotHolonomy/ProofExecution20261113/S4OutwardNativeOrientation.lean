import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import Mathlib.LinearAlgebra.Orientation

/-!
Unelaborated partial draft. This file does not establish an outward orientation.
The chart basis, chart coverage and overlap transport, determinant sign, and
comparison with arbitrary native bases remain open. No output here is a PASS.
-/
noncomputable section
open scoped BigOperators InnerProductSpace Manifold ContDiff
open Module
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation

abbrev E4 := S4StereographicMetric.E4
abbrev E5 := S4StereographicMetric.E5
abbrev S4 := S4StereographicMetric.S4

#eval IO.eprintln "NOT_PASS S4OutwardNativeOrientation BEGIN"

/-- The native sphere-inclusion derivative, converted back to the actual
ambient Euclidean space. -/
def ambientColumn (p : S4) (v : TangentSpace (𝓡 4) p) : E5 :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)
    (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p v)

/-- First column is the outward unit normal; the other four columns are
the actual inclusion derivatives, in the ambient coordinate order 0,…,4. -/
def outwardMatrix (p : S4) (v : Fin 4 → TangentSpace (𝓡 4) p) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => Fin.cases ((p : E5) i) (fun k => ambientColumn p (v k) i) j

theorem ambientColumn_full_value : ambientColumn =
    (fun (p : S4) (v : TangentSpace (𝓡 4) p) =>
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)
        (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p v)) := by
  rfl

theorem outwardMatrix_full_value : outwardMatrix =
    (fun (p : S4) (v : Fin 4 → TangentSpace (𝓡 4) p) (i j : Fin 5) =>
      Fin.cases ((p : E5) i) (fun k => ambientColumn p (v k) i) j) := by
  rfl

theorem outwardMatrix_first_column (p : S4)
    (v : Fin 4 → TangentSpace (𝓡 4) p) (i : Fin 5) :
    outwardMatrix p v i 0 = (p : E5) i := by
  rfl

theorem outwardMatrix_tangent_column (p : S4)
    (v : Fin 4 → TangentSpace (𝓡 4) p) (i : Fin 5) (j : Fin 4) :
    outwardMatrix p v i j.succ = ambientColumn p (v j) i := by
  rfl

/-- This is a draft application of the actual native metric bridge, not an
assumption about a different tangent model. -/
theorem actual_chart_column (c : Bool) (x : E4) (i : Fin 4) :
    ambientColumn (S4StereographicMetric.sphereMap c x) (S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)) =
      S4StereographicMetric.ambientDerivative c x (S4StereographicMetric.basis i) := by
  have h := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    ((S4StereographicMetric.sphereMap c x : S4) : E5))
    (S4StereographicMetric.native_metric c x (S4StereographicMetric.basis i)
      (S4StereographicMetric.basis i)).1
  change ambientColumn (S4StereographicMetric.sphereMap c x)
    (S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)) =
    S4StereographicMetric.ambientDerivative c x (S4StereographicMetric.basis i) at h
  exact h

theorem actual_chart_matrix_value (c : Bool) (x : E4) :
    outwardMatrix (S4StereographicMetric.sphereMap c x) (fun i => S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)) =
      (fun i j => Fin.cases (S4StereographicMetric.sigma c x i)
        (fun k => S4StereographicMetric.ambientDerivative c x (S4StereographicMetric.basis k) i) j) := by
  ext i j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro k
    exact congrArg (fun v : E5 => v i) (actual_chart_column c x k)

/-- The literal chart values and derivative vectors at the two chart origins.
This proof is a draft; neither its simplification steps nor its type have
been checked by Lean. -/
theorem chart_origin_values :
    S4StereographicMetric.sigma false 0 = EuclideanSpace.single 0 (1 : ℝ) ∧
    S4StereographicMetric.sigma true 0 = -EuclideanSpace.single 0 (1 : ℝ) ∧
    (∀ i : Fin 4, S4StereographicMetric.ambientDerivative false 0
        (S4StereographicMetric.basis i) = 2 • EuclideanSpace.single i.succ (1 : ℝ)) ∧
    (∀ i : Fin 4, S4StereographicMetric.ambientDerivative true 0
        (S4StereographicMetric.basis i) =
        (if i = 0 then (-2 : ℝ) else 2) • EuclideanSpace.single i.succ (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j
    fin_cases j <;> simp [S4StereographicMetric.sigma, S4StereographicMetric.sigmaZero,
      S4StereographicMetric.denominator, EuclideanSpace.single_apply, Fin.cases] <;>
      norm_num [Fin.induction, Fin.induction.go]
  · ext j
    fin_cases j <;> simp [S4StereographicMetric.sigma, S4StereographicMetric.sigmaInfinity,
      S4StereographicMetric.denominator, S4StereographicMetric.reflection,
      EuclideanSpace.single_apply, Fin.cases] <;> norm_num [Fin.induction, Fin.induction.go]
  · intro i
    rw [(S4StereographicMetric.ambient_derivative false 0).2]
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [S4StereographicMetric.derivativeCandidate,
        S4StereographicMetric.derivativeZeroCandidate, S4StereographicMetric.denominator,
        S4StereographicMetric.basis, EuclideanSpace.single_apply, Fin.cases] <;>
      norm_num [Fin.induction, Fin.induction.go]
  · intro i
    rw [(S4StereographicMetric.ambient_derivative true 0).2]
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [S4StereographicMetric.derivativeCandidate,
        S4StereographicMetric.derivativeInfinityCandidate, S4StereographicMetric.reflection,
        S4StereographicMetric.denominator, S4StereographicMetric.basis,
        EuclideanSpace.single_apply, Fin.cases] <;> norm_num [Fin.induction, Fin.induction.go]

/-- Both literal 5×5 matrices at the origins, and their two determinants.
The finite-coordinate simplification is unelaborated. -/
theorem chart_origin_matrices :
    outwardMatrix (S4StereographicMetric.sphereMap false 0)
        (fun i => S4StereographicMetric.nativeTangent false 0 (S4StereographicMetric.basis i)) =
      Matrix.diagonal (![1, 2, 2, 2, 2] : Fin 5 → ℝ) ∧
    outwardMatrix (S4StereographicMetric.sphereMap true 0)
        (fun i => S4StereographicMetric.nativeTangent true 0 (S4StereographicMetric.basis i)) =
      Matrix.diagonal (![-1, -2, 2, 2, 2] : Fin 5 → ℝ) ∧
    Matrix.det (outwardMatrix (S4StereographicMetric.sphereMap false 0)
        (fun i => S4StereographicMetric.nativeTangent false 0 (S4StereographicMetric.basis i))) = 16 ∧
    Matrix.det (outwardMatrix (S4StereographicMetric.sphereMap true 0)
        (fun i => S4StereographicMetric.nativeTangent true 0 (S4StereographicMetric.basis i))) = 16 := by
  have hfalse : outwardMatrix (S4StereographicMetric.sphereMap false 0)
      (fun i => S4StereographicMetric.nativeTangent false 0 (S4StereographicMetric.basis i)) =
      Matrix.diagonal (![1, 2, 2, 2, 2] : Fin 5 → ℝ) := by
    rw [actual_chart_matrix_value]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chart_origin_values.1, chart_origin_values.2.2.1,
        Matrix.diagonal_apply, EuclideanSpace.single_apply, Fin.cases] <;>
      norm_num [Fin.induction, Fin.induction.go]
  have htrue : outwardMatrix (S4StereographicMetric.sphereMap true 0)
      (fun i => S4StereographicMetric.nativeTangent true 0 (S4StereographicMetric.basis i)) =
      Matrix.diagonal (![-1, -2, 2, 2, 2] : Fin 5 → ℝ) := by
    rw [actual_chart_matrix_value]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chart_origin_values.2.1, chart_origin_values.2.2.2,
        Matrix.diagonal_apply, EuclideanSpace.single_apply, Fin.cases] <;>
      norm_num [Fin.induction, Fin.induction.go]
  refine ⟨hfalse, htrue, ?_, ?_⟩
  · rw [hfalse, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ]
  · rw [htrue, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_succ]

/- Signed determinant of the literal chart frame. The rank-one reflection
factor fixes its sign directly, without taking an absolute Gram determinant. -/
set_option backward.isDefEq.respectTransparency false in
theorem chart_frame_determinant (c : Bool) (x : E4) :
    Matrix.det (outwardMatrix (S4StereographicMetric.sphereMap c x)
        (fun i => S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i))) =
      S4StereographicMetric.conformalFactor x ^ 4 ∧
    0 < Matrix.det (outwardMatrix (S4StereographicMetric.sphereMap c x)
        (fun i => S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i))) := by
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] <;> ring
  have hden : S4StereographicMetric.denominator x ≠ 0 :=
    ne_of_gt (S4StereographicMetric.denominator_positive x)
  have hdet : Matrix.det (outwardMatrix (S4StereographicMetric.sphereMap c x)
      (fun i => S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i))) =
      S4StereographicMetric.conformalFactor x ^ 4 := by
    let w : Fin 5 → ℝ := Fin.cases 1 (fun i =>
      if c then S4StereographicMetric.reflection x i else x i)
    let u : Fin 5 → ℝ := fun i => (-2 / S4StereographicMetric.denominator x) * w i
    let Q : Matrix (Fin 5) (Fin 5) ℝ :=
      1 + Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) w
    let da : Fin 5 → ℝ := fun i => if c then (if i = 0 then -1 else 1) else 1
    let db : Fin 5 → ℝ := fun i => if c then (if i = 1 then -1 else 1) else 1
    let dd : Fin 5 → ℝ := fun i => if i = 0 then -1 else S4StereographicMetric.conformalFactor x
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal da
    let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal db
    let D : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal dd
    have hQ : Matrix.det Q = -1 := by
      change Matrix.det (1 + Matrix.replicateCol (Fin 1) u *
        Matrix.replicateRow (Fin 1) w) = -1
      calc
        _ = 1 + w ⬝ᵥ u := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) u w
        _ = -1 := by
          cases c <;>
            simp [dotProduct, u, w, S4StereographicMetric.reflection,
              S4StereographicMetric.denominator, Fin.sum_univ_succ, Fin.cases,
              Fin.induction, Fin.induction.go, hnorm] <;>
            field_simp <;> ring
    have hA : Matrix.det A = if c then -1 else 1 := by
      cases c <;> simp [A, da, Matrix.det_diagonal, Fin.prod_univ_succ]
    have hB : Matrix.det B = if c then -1 else 1 := by
      cases c <;> simp [B, db, Matrix.det_diagonal, Fin.prod_univ_succ]
    have hD : Matrix.det D = -(S4StereographicMetric.conformalFactor x ^ 4) := by
      simp [D, dd, Matrix.det_diagonal, Fin.prod_univ_succ] <;> ring
    have hW : outwardMatrix (S4StereographicMetric.sphereMap c x)
        (fun i => S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)) =
        A * Q * D * B := by
      rw [actual_chart_matrix_value]
      simp_rw [(S4StereographicMetric.ambient_derivative c x).2]
      ext i j
      fin_cases i <;> fin_cases j <;> cases c <;>
        simp [A, B, D, da, db, dd, Q, u, w, Matrix.mul_diagonal,
          Matrix.diagonal_mul, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.one_apply, Fin.sum_univ_succ, S4StereographicMetric.sigma,
          S4StereographicMetric.sigmaZero, S4StereographicMetric.sigmaInfinity,
          S4StereographicMetric.derivativeCandidate,
          S4StereographicMetric.derivativeZeroCandidate,
          S4StereographicMetric.derivativeInfinityCandidate,
          S4StereographicMetric.reflection, S4StereographicMetric.basis,
          S4StereographicMetric.conformalFactor, S4StereographicMetric.denominator,
          EuclideanSpace.single_apply, PiLp.inner_apply, Fin.cases, Fin.induction,
          Fin.induction.go, hnorm] <;> field_simp <;> ring
    rw [hW, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hA, hQ, hD, hB]
    cases c <;> simp
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact pow_pos (S4StereographicMetric.conformalFactor_positive x) 4

/-- The columns after the normal are independent: use the actual 5×5
determinant and then pull independence back along the native inclusion
derivative. The explicit Lean coercions remain unelaborated. -/
private theorem chart_native_linearIndependent (c : Bool) (x : E4) :
    LinearIndependent ℝ (fun i : Fin 4 =>
      S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)) := by
  let W := outwardMatrix (S4StereographicMetric.sphereMap c x)
    (fun i => S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i))
  have hW : LinearIndependent ℝ W.col :=
    Matrix.linearIndependent_cols_of_det_ne_zero
      (ne_of_gt (chart_frame_determinant c x).2)
  have htail : LinearIndependent ℝ (W.col ∘ Fin.succ) :=
    hW.comp Fin.succ (Fin.succ_injective 4)
  let F : TangentSpace (𝓡 4) (S4StereographicMetric.sphereMap c x) →ₗ[ℝ] (Fin 5 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).toLinearMap.comp
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((S4StereographicMetric.sphereMap c x : S4) : E5)).toLinearMap.comp
        (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5)
          (S4StereographicMetric.sphereMap c x)).toLinearMap)
  apply LinearIndependent.of_comp F
  convert htail using 1
  funext i j
  rfl

private theorem native_tangent_finrank (p : S4) :
    Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace (𝓡 4) p) := by
  change Fintype.card (Fin 4) = Module.finrank ℝ E4
  simpa [E4, S4StereographicMetric.E4] using
    (@finrank_euclideanSpace_fin ℝ _ 4).symm

/-- Basis of the actual native tangent space induced by the chart derivative. -/
def chartTangentBasis (c : Bool) (x : E4) :
    Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (S4StereographicMetric.sphereMap c x)) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun i => S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i))
    (chart_native_linearIndependent c x)
    (native_tangent_finrank (S4StereographicMetric.sphereMap c x))

theorem chartTangentBasis_full_value : chartTangentBasis =
    (fun c x => basisOfLinearIndependentOfCardEqFinrank'
      (fun i => S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i))
      (chart_native_linearIndependent c x)
      (native_tangent_finrank (S4StereographicMetric.sphereMap c x))) := by
  rfl

theorem chartTangentBasis_apply (c : Bool) (x : E4) (i : Fin 4) :
    chartTangentBasis c x i =
      S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i) := by
  simp [chartTangentBasis]

private theorem chartTangentBasis_coe (c : Bool) (x : E4) :
    ⇑(chartTangentBasis c x) =
      (fun i => S4StereographicMetric.nativeTangent c x (S4StereographicMetric.basis i)) := by
  funext i
  exact chartTangentBasis_apply c x i

/-- The literal 4×4 change-of-basis matrix and its normal-preserving 5×5
extension, in the original normal-first coordinate order. -/
private def tangentChange {p : S4}
    (a b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => a.repr (b j) i

private def normalFirstChange {p : S4}
    (a b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => Fin.cases (if i = 0 then 1 else 0)
    (fun k => Fin.cases 0 (fun l => tangentChange a b l k) i) j

/-- An actual native change of basis acts on the four tangent columns while
leaving the normal fixed. This is an unelaborated finite-matrix proof. -/
private theorem outwardMatrix_change {p : S4}
    (a b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)) :
    outwardMatrix p b = outwardMatrix p a * normalFirstChange a b := by
  ext i j
  refine Fin.cases ?_ ?_ j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, normalFirstChange,
      outwardMatrix_first_column]
  · intro k
    have hcol : ambientColumn p (b k) i =
        ∑ l : Fin 4, a.repr (b k) l * ambientColumn p (a l) i := by
      let F : TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ :=
        (LinearMap.proj i).comp
          ((WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).toLinearMap.comp
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)).toLinearMap.comp
              (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p).toLinearMap))
      calc
        ambientColumn p (b k) i = F (b k) := rfl
        _ = F (∑ l : Fin 4, a.repr (b k) l • a l) :=
          congrArg F (a.sum_repr (b k)).symm
        _ = ∑ l : Fin 4, a.repr (b k) l * ambientColumn p (a l) i := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro l hl
          rw [map_smul]
          rfl
    simp [Matrix.mul_apply, Fin.sum_univ_succ, normalFirstChange,
      tangentChange, outwardMatrix_tangent_column, hcol, mul_comm]

private theorem normalFirstChange_det {p : S4}
    (a b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)) :
    Matrix.det (normalFirstChange a b) = a.det b := by
  rw [Matrix.det_succ_column_zero, Basis.det_apply]
  simp [normalFirstChange, tangentChange, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Basis.toMatrix_apply]
  congr 1

private theorem outwardMatrix_det_change {p : S4}
    (a b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)) :
    Matrix.det (outwardMatrix p b) = Matrix.det (outwardMatrix p a) * a.det b := by
  rw [outwardMatrix_change a b, Matrix.det_mul, normalFirstChange_det]

/-- The two actual stereographic charts cover the same unit sphere. -/
private theorem actual_chart_cover (p : S4) :
    ∃ (c : Bool) (x : E4), S4StereographicMetric.sphereMap c x = p := by
  by_cases hp : (p : E5) ≠ -RoundS4CyclicGeometry.north
  · refine ⟨false, RoundS4CyclicGeometry.chartZeroOPH p, ?_⟩
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1]
    exact RoundS4CyclicGeometry.chartZero_leftInverse p hp
  · have hn : (p : E5) ≠ RoundS4CyclicGeometry.north := by
      intro heq
      have hnorth : -RoundS4CyclicGeometry.north ≠ RoundS4CyclicGeometry.north := by
        intro he
        have hz := congrArg (fun v : E5 => v 0) he
        norm_num [RoundS4CyclicGeometry.north, EuclideanSpace.single_apply] at hz
      exact hnorth ((not_ne_iff.mp hp).symm.trans heq)
    refine ⟨true, RoundS4CyclicGeometry.chartInfinityOPH p, ?_⟩
    rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_leftInverse p hn

private def selectedChart (p : S4) : Bool := Classical.choose (actual_chart_cover p)

private def selectedCoordinates (p : S4) : E4 :=
  Classical.choose (Classical.choose_spec (actual_chart_cover p))

private theorem selectedPoint_eq (p : S4) :
    S4StereographicMetric.sphereMap (selectedChart p) (selectedCoordinates p) = p :=
  Classical.choose_spec (Classical.choose_spec (actual_chart_cover p))

private def selectedBasis (p : S4) : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p) :=
  (selectedPoint_eq p) ▸ chartTangentBasis (selectedChart p) (selectedCoordinates p)

/-- This is a pointwise orientation only; no continuous atlas is asserted. -/
def nativeOutwardOrientation (p : S4) : Orientation ℝ (TangentSpace (𝓡 4) p) (Fin 4) :=
  (selectedBasis p).orientation

theorem nativeOutwardOrientation_full_value : nativeOutwardOrientation =
    (fun p => ((selectedPoint_eq p) ▸
      chartTangentBasis (selectedChart p) (selectedCoordinates p)).orientation) := by
  rfl

private theorem transported_chart_determinant_positive (c : Bool) (x : E4)
    (p : S4) (h : S4StereographicMetric.sphereMap c x = p) :
    0 < Matrix.det (outwardMatrix p (⇑(h ▸ chartTangentBasis c x :
      Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)))) := by
  cases h
  rw [chartTangentBasis_coe]
  exact (chart_frame_determinant c x).2

private theorem selectedBasis_det_pos (p : S4) :
    0 < Matrix.det (outwardMatrix p (selectedBasis p)) := by
  simpa only [selectedBasis] using transported_chart_determinant_positive
    (selectedChart p) (selectedCoordinates p)
    p (selectedPoint_eq p)

/-- Full original outward-first criterion, quantified over every native basis. -/
theorem orientation_iff_outward_det_positive (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)) :
    b.orientation = nativeOutwardOrientation p ↔ 0 < Matrix.det (outwardMatrix p b) := by
  have hpos := selectedBasis_det_pos p
  have horient : b.orientation = nativeOutwardOrientation p ↔
      0 < (selectedBasis p).det b := by
    simpa only [nativeOutwardOrientation, eq_comm] using
      (selectedBasis p).orientation_eq_iff_det_pos b
  rw [horient, outwardMatrix_det_change (selectedBasis p) b]
  exact (mul_pos_iff_of_pos_left hpos).symm

theorem chart_orientation (c : Bool) (x : E4) :
    (chartTangentBasis c x).orientation =
      nativeOutwardOrientation (S4StereographicMetric.sphereMap c x) := by
  apply (orientation_iff_outward_det_positive _ _).2
  rw [chartTangentBasis_coe]
  exact (chart_frame_determinant c x).2

private theorem orientation_transport {p q : S4} (h : p = q)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : b.orientation = nativeOutwardOrientation p) :
    (h ▸ b).orientation = nativeOutwardOrientation q := by
  cases h
  exact hb

/-- Explicit dependent transport on the actual chart overlap, accompanied by
the actual B85 Jacobian positivity. Equality follows from both frames having
the same strictly positive literal outward-first determinant. -/
theorem actual_overlap_orientation (x : E4) (hx : x ≠ 0) :
    ∃ h : S4StereographicMetric.sphereMap true
        (S4StereographicTransitionPositive.transition x) =
        S4StereographicMetric.sphereMap false x,
      (h ▸ chartTangentBasis true (S4StereographicTransitionPositive.transition x)).orientation =
        (chartTangentBasis false x).orientation ∧
      0 < Matrix.det (S4StereographicTransitionPositive.jacobian x) := by
  have h : S4StereographicMetric.sphereMap true
      (S4StereographicTransitionPositive.transition x) =
      S4StereographicMetric.sphereMap false x := by
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1,
      ← S4StereographicTransitionPositive.actual_chart_transition.2.1]
    exact RoundS4CyclicGeometry.chart_overlap x hx
  refine ⟨h, ?_, (S4StereographicTransitionPositive.transition_derivative_positive x hx).2.2.2.2⟩
  exact (orientation_transport h _
      (chart_orientation true (S4StereographicTransitionPositive.transition x))).trans
    (chart_orientation false x).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_OUTWARD:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
