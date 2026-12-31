import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (unitaryFrame)
open scoped InnerProductSpace
set_option maxHeartbeats 48000000
set_option maxRecDepth 20000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedGaugeNormalizesByTheActualDeterminantOnItsOwnFiber

universe u

private theorem active_sum_in_frame
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model) {ι : Type} [Fintype ι]
    (w : ι → ℝ) (D : ι → W →L[ℂ] W) (P : ι → SU2 → Prop) (Q : Matrix2)
    (hex : ∀ i, w i ≠ 0 → ∃! g, P i g)
    (hsum : ∀ U : ι → SU2, (∀ i, w i ≠ 0 → P i (U i)) →
      Q = ∑ i, w i • (U i : Matrix2))
    (hread : ∀ i, w i ≠ 0 → ∀ g, P i g → ∀ x,
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (g : Matrix2) (A x) = A (D i x)) :
    ∀ x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Q (A x) =
      A ((∑ i, (w i : ℂ) • D i) x) := by
  classical
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  have hchoice : ∀ i, ∃ g : SU2, w i ≠ 0 → P i g := by
    intro i
    by_cases hi : w i = 0
    · exact ⟨1, fun h => (h hi).elim⟩
    · obtain ⟨g, hg, _⟩ := hex i hi
      exact ⟨g, fun _ => hg⟩
  choose U hU using hchoice
  have hQ : Q = ∑ i, w i • (U i : Matrix2) := hsum U hU
  intro x
  have hterm (i : ι) :
      op (w i • (U i : Matrix2)) (A x) =
        A (((w i : ℂ) • D i) x) := by
    by_cases hi : w i = 0
    · rw [hi, zero_smul, map_zero, Complex.ofReal_zero, zero_smul]
      change (0 : SU2Model) = A 0
      exact (map_zero A).symm
    · have hg : op (U i : Matrix2) (A x) = A (D i x) :=
        hread i hi (U i) (hU i hi) x
      have hcast : w i • (U i : Matrix2) = (w i : ℂ) • (U i : Matrix2) :=
        RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
      calc
        op (w i • (U i : Matrix2)) (A x) =
            op ((w i : ℂ) • (U i : Matrix2)) (A x) := by rw [hcast]
        _ = (w i : ℂ) • op (U i : Matrix2) (A x) := by
          rw [map_smul]
          rfl
        _ = (w i : ℂ) • A (D i x) := by rw [hg]
        _ = A (((w i : ℂ) • D i) x) := by
          change _ = A ((w i : ℂ) • D i x)
          rw [map_smul]
  have hpartial (s : Finset ι) :
      op (∑ i ∈ s, w i • (U i : Matrix2)) (A x) =
        A ((∑ i ∈ s, (w i : ℂ) • D i) x) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, map_zero]
      change (0 : SU2Model) = A 0
      exact (map_zero A).symm
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add,
        _root_.add_apply, _root_.add_apply,
        map_add, hterm i, ih]
  rw [hQ]
  exact hpartial Finset.univ

private theorem determinant_in_frame
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model)
    (B : W →L[ℂ] W) (Q : Matrix2)
    (hread : ∀ x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Q (A x) = A (B x)) :
    LinearMap.det B.toLinearMap = Q.det := by
  let a : W ≃ₗ[ℂ] SU2Model := A.toLinearEquiv
  let b : Module.Basis (Fin 2) ℂ SU2Model :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let C : SU2Model →ₗ[ℂ] SU2Model :=
    (a : W →ₗ[ℂ] SU2Model) ∘ₗ B.toLinearMap ∘ₗ
      (a.symm : SU2Model →ₗ[ℂ] W)
  have hconj : LinearMap.det C = LinearMap.det B.toLinearMap :=
    LinearMap.det_conj B.toLinearMap a
  have hC (z : SU2Model) : C z = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Q z := by
    change A (B (A.symm z)) = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Q z
    calc
      A (B (A.symm z)) = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Q (A (A.symm z)) :=
        (hread (A.symm z)).symm
      _ = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Q z := by rw [A.apply_symm_apply]
  have hcol (j : Fin 2) :
      (C (b j)).ofLp = (fun i => Q i j) := by
    rw [hC]
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Q
      ((EuclideanSpace.basisFun (Fin 2) ℂ) j)).ofLp = (fun i => Q i j)
    rw [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, Matrix.mulVec_single_one]
    <;> rfl
  have hmatrix : LinearMap.toMatrix b b C = Q := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (C (b j)).ofLp i = Q i j
    exact congrFun (hcol j) i
  calc
    LinearMap.det B.toLinearMap = LinearMap.det C := hconj.symm
    _ = (LinearMap.toMatrix b b C).det := (LinearMap.det_toMatrix b C).symm
    _ = Q.det := congrArg Matrix.det hmatrix

private theorem scale_by_the_fiber_determinant
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model) (B : W →L[ℂ] W) (Q : Matrix2)
    (hread : ∀ x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Q (A x) = A (B x))
    (hd : LinearMap.det B.toLinearMap = Q.det) :
    let d := LinearMap.det B.toLinearMap
    let T : W →L[ℂ] W := (((Real.sqrt d.re)⁻¹ : ℝ) : ℂ) • B
    let M := (Real.sqrt Q.det.re)⁻¹ • Q
    ∀ x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M (A x) = A (T x) := by
  intro d T M x
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  let r : ℝ := (Real.sqrt d.re)⁻¹
  have hr : r = (Real.sqrt Q.det.re)⁻¹ := by
    show (Real.sqrt (LinearMap.det B.toLinearMap).re)⁻¹ = _
    rw [hd]
  have hM : M = (r : ℂ) • Q := by
    calc
      M = r • Q := by rw [hr]
      _ = (r : ℂ) • Q := RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hop : op M = (r : ℂ) • op Q := by
    rw [hM, map_smul]
  have hT : T x = (r : ℂ) • B x := rfl
  calc
    op M (A x) = ((r : ℂ) • op Q) (A x) := by rw [hop]
    _ = (r : ℂ) • op Q (A x) := rfl
    _ = (r : ℂ) • A (B x) :=
      congrArg (fun z : SU2Model => (r : ℂ) • z) (hread x)
    _ = A ((r : ℂ) • B x) := (map_smul A (r : ℂ) (B x)).symm
    _ = A (T x) := by rw [hT]

private theorem transport_special_unitary_action
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model) (T : W →L[ℂ] W) (M : Matrix2)
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hread : ∀ x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M (A x) = A (T x)) :
    LinearMap.det T.toLinearMap = 1 ∧
    (∃ e : W ≃ₗᵢ[ℂ] W, ∀ x, e x = T x) ∧
    (∀ x y, inner ℂ (T x) (T y) = inner ℂ x y) := by
  let U : SU2 := ⟨M, hM⟩
  let R : SU2Model ≃ₗᵢ[ℂ] SU2Model := unitaryFrame U
  let e : W ≃ₗᵢ[ℂ] W := (A.trans R).trans A.symm
  have hR (z : SU2Model) : R z = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M z := rfl
  have he (x : W) : e x = T x := by
    calc
      e x = A.symm (R (A x)) := rfl
      _ = A.symm (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M (A x)) := by rw [hR]
      _ = A.symm (A (T x)) := by rw [hread]
      _ = T x := A.symm_apply_apply _
  have hdet : LinearMap.det T.toLinearMap = 1 := by
    calc
      LinearMap.det T.toLinearMap = M.det := determinant_in_frame A T M hread
      _ = 1 := hM.2
  refine ⟨hdet, ⟨e, he⟩, ?_⟩
  intro x y
  calc
    inner ℂ (T x) (T y) = inner ℂ (e x) (e y) := by rw [he x, he y]
    _ = inner ℂ x y := e.inner_map_map x y

private theorem top_forms_in_the_original_fiber
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model) (T : W →L[ℂ] W)
    (hd : LinearMap.det T.toLinearMap = 1)
    (F : W [⋀^Fin 2]→ₗ[ℂ] ℂ) (x y : W) :
    F ![T x, T y] = F ![x, y] := by
  let b : Module.Basis (Fin 2) ℂ W :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map A.toLinearEquiv.symm
  let v : Fin 2 → W := ![x, y]
  have hpair : ![T x, T y] = T.toLinearMap ∘ v := by
    funext i
    fin_cases i <;> rfl
  have hdet : b.det (T.toLinearMap ∘ v) = b.det v := by
    calc
      b.det (T.toLinearMap ∘ v) =
          LinearMap.det T.toLinearMap * b.det v :=
        b.det_comp T.toLinearMap v
      _ = b.det v := by rw [hd, one_mul]
  have hform : F = F b • b.det := F.eq_smul_basis_det b
  have heval (z : Fin 2 → W) : F z = F b • b.det z := by
    exact congrArg (fun G : W [⋀^Fin 2]→ₗ[ℂ] ℂ => G z) hform
  calc
    F ![T x, T y] = F (T.toLinearMap ∘ v) := by rw [hpair]
    _ = F b • b.det (T.toLinearMap ∘ v) := heval _
    _ = F b • b.det v := by rw [hdet]
    _ = F ![x, y] := (heval v).symm


theorem the_same_normalized_sum_is_a_complex_linear_isometry_preserving_every_top_form_in_the_original_fiber :
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model) {ι : Type} [Fintype ι]
    (w : ι → ℝ) (D : ι → W →L[ℂ] W) (P : ι → SU2 → Prop) (Q : Matrix2),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
    let B : W →L[ℂ] W := ∑ i, (w i : ℂ) • D i
    let d := LinearMap.det B.toLinearMap
    let T : W →L[ℂ] W := (((Real.sqrt d.re)⁻¹ : ℝ) : ℂ) • B
    (∀ i, w i ≠ 0 → ∃! g, P i g) →
    (∀ U : ι → SU2, (∀ i, w i ≠ 0 → P i (U i)) → Q = ∑ i, w i • (U i : Matrix2)) →
    (∀ i, w i ≠ 0 → ∀ g, P i g → ∀ x, op (g : Matrix2) (A x) = A (D i x)) →
    0 < Q.det.re → N Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
    (∀ x, op Q (A x) = A (B x)) ∧ d = Q.det ∧ 0 < d.re ∧
    (∀ x, op (N Q) (A x) = A (T x)) ∧
    LinearMap.det T.toLinearMap = 1 ∧
    (∃ e : W ≃ₗᵢ[ℂ] W, ∀ x, e x = T x) ∧
    (∀ x y, inner ℂ (T x) (T y) = inner ℂ x y) ∧
    ∀ (F : W [⋀^Fin 2]→ₗ[ℂ] ℂ) (x y : W), F ![T x, T y] = F ![x, y] := by
  intro W _ _ A ι _ w D P Q op N B d T hex hsum hread hpos hspecial
  have hB : ∀ x, op Q (A x) = A (B x) :=
    active_sum_in_frame A w D P Q hex hsum hread
  have hd : d = Q.det :=
    determinant_in_frame A B Q hB
  have hdpos : 0 < d.re := by
    rw [hd]
    exact hpos
  have hT : ∀ x, op (N Q) (A x) = A (T x) :=
    scale_by_the_fiber_determinant A B Q hB hd
  obtain ⟨hdet, he, hinner⟩ :=
    transport_special_unitary_action A T (N Q) hspecial hT
  refine ⟨hB, hd, hdpos, hT, hdet, he, hinner, ?_⟩
  exact top_forms_in_the_original_fiber A T hdet

end KnotHolonomy.ProofExecution20261113.OriginalWeightedGaugeNormalizesByTheActualDeterminantOnItsOwnFiber
