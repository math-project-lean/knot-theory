import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 21000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck

universe u

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev mInv (A : Mat4) : Mat4 := @Inv.inv Mat4 Matrix.inv A
private def dir (i : Fin 4) : E4 := EuclideanSpace.single i 1
private def bin (A : Mat4) (v w : E4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, v.ofLp i * A i j * w.ofLp j

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1162:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem sum_basis (v : E4) : (∑ i, v.ofLp i • dir i) = v := by
  simpa only [dir, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem inner_basis (i j : Fin 4) :
    inner ℝ (dir i) (dir j) = if i = j then 1 else 0 := by
  simpa only [dir, EuclideanSpace.basisFun_apply] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal) i j

private theorem bin_of_inner_product (A : Mat4) (hA : A.PosDef) (v w : E4) :
    @inner ℝ (Fin 4 → ℝ) (A.toInnerProductSpace hA.posSemidef).toInner v.ofLp w.ofLp = bin A v w := by
  change dotProduct (A.mulVec w.ofLp) (star v.ofLp) = _
  simp only [bin, Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

set_option linter.style.haveILetI false in
private theorem normalize_center (A : Mat4) (hA : A.PosDef) :
    ∃ L : E4 ≃L[ℝ] E4, ∀ v w, bin A (L v) (L w) = inner ℝ v w := by
  letI n : NormedAddCommGroup (Fin 4 → ℝ) := A.toNormedAddCommGroup hA
  letI : SeminormedAddCommGroup (Fin 4 → ℝ) := n.toSeminormedAddCommGroup
  letI : InnerProductSpace ℝ (Fin 4 → ℝ) := A.toInnerProductSpace hA.posSemidef
  let e : OrthonormalBasis (Fin 4) ℝ (Fin 4 → ℝ) :=
    (stdOrthonormalBasis ℝ (Fin 4 → ℝ)).reindex
      (finCongr (by simp : Module.finrank ℝ (Fin 4 → ℝ) = 4))
  let q : E4 ≃ₗ[ℝ] (Fin 4 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
  let L : E4 ≃L[ℝ] E4 := (e.repr.symm.toLinearEquiv.trans q.symm).toContinuousLinearEquiv
  refine ⟨L, fun v w => ?_⟩
  rw [← bin_of_inner_product A hA]
  change inner ℝ (e.repr.symm v) (e.repr.symm w) = _
  exact e.repr.symm.inner_map_map v w

private def coord (L : E4 →ₗ[ℝ] E4) : Mat4 :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L

private theorem coord_apply (L : E4 →ₗ[ℝ] E4) (i j : Fin 4) :
    coord L i j = (L (dir j)).ofLp i := by
  simp only [coord, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, dir]
  rfl

private theorem coord_comp (L M : E4 →ₗ[ℝ] E4) :
    coord (L.comp M) = coord L * coord M := by
  exact LinearMap.toMatrix_comp _ _ _ _ _

private theorem coord_id : coord (LinearMap.id : E4 →ₗ[ℝ] E4) = 1 := by
  exact LinearMap.toMatrix_id _

private theorem coord_symm_mul (L : E4 ≃L[ℝ] E4) :
    coord L.symm.toLinearEquiv.toLinearMap * coord L.toLinearEquiv.toLinearMap = 1 := by
  have h : L.symm.toLinearEquiv.toLinearMap.comp L.toLinearEquiv.toLinearMap =
      (LinearMap.id : E4 →ₗ[ℝ] E4) := LinearMap.ext fun x => L.symm_apply_apply x
  rw [← coord_comp, h, coord_id]

private theorem coord_mul_symm (L : E4 ≃L[ℝ] E4) :
    coord L.toLinearEquiv.toLinearMap * coord L.symm.toLinearEquiv.toLinearMap = 1 := by
  simpa only [ContinuousLinearEquiv.symm_symm] using coord_symm_mul L.symm

private theorem gram_matrix (A : Mat4) (L : E4 ≃L[ℝ] E4) :
    (fun i j => bin A (L (dir i)) (L (dir j)) : Mat4) =
      (Matrix.transpose (coord L.toLinearEquiv.toLinearMap)) * A * coord L.toLinearEquiv.toLinearMap := by
  ext i j
  simp only [bin, Matrix.mul_apply, Matrix.transpose_apply, coord_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

private theorem congruence_positive (A : Mat4) (hA : A.PosDef) (L : E4 ≃L[ℝ] E4) :
    Matrix.PosDef (fun i j => bin A (L (dir i)) (L (dir j)) : Mat4) := by
  rw [gram_matrix]
  let M := coord L.toLinearEquiv.toLinearMap
  have hinv : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr <|
    isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_left_inverse (coord_symm_mul L))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same (B := M) (Matrix.mulVec_injective_of_isUnit hinv)

private theorem inverse_congruence (A : Mat4) (L : E4 ≃L[ℝ] E4) :
    coord L.toLinearEquiv.toLinearMap *
        mInv (fun i j => bin A (L (dir i)) (L (dir j))) *
        (Matrix.transpose (coord L.toLinearEquiv.toLinearMap)) = mInv A := by
  rw [gram_matrix]
  let M := coord L.toLinearEquiv.toLinearMap
  let N := coord L.symm.toLinearEquiv.toLinearMap
  have hN : mInv M = N := Matrix.inv_eq_left_inv (coord_symm_mul L)
  have hNt : mInv (Matrix.transpose M) = Matrix.transpose N :=
    (Matrix.transpose_nonsing_inv M).symm.trans (congrArg Matrix.transpose hN)
  have hMN : M * N = 1 := coord_mul_symm L
  have hNtMt : (Matrix.transpose N) * (Matrix.transpose M) = 1 := by rw [← Matrix.transpose_mul, hMN, Matrix.transpose_one]
  change M * mInv ((Matrix.transpose M) * A * M) * (Matrix.transpose M) = mInv A
  have hFactor : mInv (Matrix.transpose M * A * M) =
      mInv M * (mInv A * mInv (Matrix.transpose M)) := calc
    _ = mInv M * mInv (Matrix.transpose M * A) := Matrix.mul_inv_rev _ _
    _ = _ := congrArg (fun R : Mat4 => mInv M * R) (Matrix.mul_inv_rev _ _)
  rw [hFactor, hN, hNt]
  calc
    M * (N * (mInv A * (Matrix.transpose N))) * (Matrix.transpose M) = (M * N) * mInv A * ((Matrix.transpose N) * (Matrix.transpose M)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hMN, hNtMt, one_mul, mul_one]

run_cmd recordBoundary "SAME_GRAM_AND_EXACT_MATRIX_INVERSE"

private def affine (x0 : E4) (L : E4 ≃L[ℝ] E4) (x : E4) : E4 := x0 + L x

private theorem affine_contDiff (x0 : E4) (L : E4 ≃L[ℝ] E4) :
    ContDiff ℝ ∞ (affine x0 L) := contDiff_const.add L.toContinuousLinearMap.contDiff

private theorem affine_volume (x0 : E4) (L : E4 ≃L[ℝ] E4) :
    0 < |LinearMap.det L.toLinearEquiv.toLinearMap| ∧
    Measure.map (affine x0 L) (volume : Measure E4) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|)⁻¹ • volume := by
  let A := L.toLinearEquiv.toLinearMap
  have hA : LinearMap.det A ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨abs_pos.mpr hA, ?_⟩
  have hmap : Measure.map (L : E4 → E4) (volume : Measure E4) =
      ENNReal.ofReal |(LinearMap.det A)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hA
  have ht : Measurable (x0 + ·) := measurable_const.add measurable_id
  change Measure.map ((x0 + ·) ∘ L) _ = ENNReal.ofReal (|LinearMap.det A|)⁻¹ • volume
  rw [← Measure.map_map ht L.continuous.measurable, hmap, Measure.map_smul _ ht.aemeasurable,
    (measurePreserving_add_left (volume : Measure E4) x0).map_eq, abs_inv]

private theorem conjugate_deck (x0 : E4) (A : Mat4) (L : E4 ≃L[ℝ] E4)
    (hL : ∀ v w, bin A (L v) (L w) = inner ℝ v w) (D : E4 ≃ₗᵢ[ℝ] E4)
    (hDx : D x0 = x0) (hD : ∀ v w, bin A (D v) (D w) = bin A v w) :
    ∃! Dh : E4 ≃ₗᵢ[ℝ] E4, ∀ x, affine x0 L (Dh x) = D (affine x0 L x) := by
  let e := (L.toLinearEquiv.trans D.toLinearEquiv).trans L.symm.toLinearEquiv
  have he (x : E4) : L (e x) = D (L x) := L.apply_symm_apply _
  have hnorm (x : E4) : ‖e x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hL, ← hL, he, hD]
  let Dh : E4 ≃ₗᵢ[ℝ] E4 := ⟨e, hnorm⟩
  have hDh (x : E4) : affine x0 L (Dh x) = D (affine x0 L x) := by
    change x0 + L (e x) = D (x0 + L x)
    rw [map_add, hDx, he]
  refine ⟨Dh, hDh, fun Dh' hDh' => ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  apply L.injective
  apply add_left_cancel (a := x0)
  exact (hDh' x).trans (hDh x).symm

section Differential

variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]

private theorem derivative_affine (x0 : E4) (L : E4 ≃L[ℝ] E4) (x : E4) :
    HasFDerivAt (affine x0 L) L.toContinuousLinearMap x :=
  L.toContinuousLinearMap.hasFDerivAt.const_add x0

private theorem read_first (x0 : E4) (L : E4 ≃L[ℝ] E4) {f : E4 → C}
    (hf : Differentiable ℝ f) (x v : E4) :
    fderiv ℝ (f ∘ affine x0 L) x v = fderiv ℝ f (affine x0 L x) (L v) := by
  rw [((hf (affine x0 L x)).hasFDerivAt.comp x (derivative_affine x0 L x)).fderiv]
  rfl

private theorem read_direction {f : E4 → C} (hf : Differentiable ℝ (fderiv ℝ f))
    (x u v : E4) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ C v) ∘ (fderiv ℝ f)) x u = _
  rw [((ContinuousLinearMap.apply ℝ C v).hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv]
  rfl

private theorem read_second (x0 : E4) (L : E4 ≃L[ℝ] E4) {f : E4 → C}
    (hf : ContDiff ℝ ∞ f) (x u v : E4) :
    fderiv ℝ (fun y => fderiv ℝ (f ∘ affine x0 L) y v) x u =
      fderiv ℝ (fderiv ℝ f) (affine x0 L x) (L u) (L v) := by
  have hDf : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hfun : (fun y => fderiv ℝ (f ∘ affine x0 L) y v) =
      (fun y => fderiv ℝ f y (L v)) ∘ affine x0 L :=
    funext fun y => read_first x0 L (hf.differentiable (by simp)) y v
  have harg : Differentiable ℝ (fun y => fderiv ℝ f y (L v)) :=
    (ContinuousLinearMap.apply ℝ C (L v)).differentiable.comp hDf
  rw [hfun, read_first x0 L harg, read_direction hDf]

end Differential

run_cmd recordBoundary "SAME_AFFINE_VOLUME_DERIVATIVES_AND_DECK"

section Algebra

variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]

private theorem bilinear_coordinates (H : E4 →L[ℝ] E4 →L[ℝ] C) (u v : E4) :
    H u v = ∑ i, ∑ j, (u.ofLp i * v.ofLp j) • H (dir i) (dir j) := by
  conv_lhs => rw [← sum_basis u, ← sum_basis v]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (v.ofLp j) (u.ofLp i)]

private theorem contract_left (M A : Mat4) (F : Fin 4 → Fin 4 → C) :
    (∑ i, ∑ j, (M * A) i j • F i j) = ∑ k, ∑ j, A k j • (∑ i, M i k • F i j) := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  calc
    (∑ i, ∑ j, ∑ k, (M i k * A k j) • F i j) =
        ∑ i, ∑ k, ∑ j, (M i k * A k j) • F i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, (M i k * A k j) • F i j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (M i k) (A k j)]

private theorem contract_right (A N : Mat4) (F : Fin 4 → Fin 4 → C) :
    (∑ i, ∑ j, (A * N) i j • F i j) = ∑ i, ∑ k, A i k • (∑ j, N k j • F i j) := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem same_principal (L : E4 ≃L[ℝ] E4) (A : Mat4) (H : E4 →L[ℝ] E4 →L[ℝ] C) :
    (∑ i, ∑ j, mInv (fun a b => bin A (L (dir a)) (L (dir b))) i j • H (L (dir i)) (L (dir j))) =
      ∑ i, ∑ j, mInv A i j • H (dir i) (dir j) := by
  let M := coord L.toLinearEquiv.toLinearMap
  let N : Mat4 := mInv (fun a b => bin A (L (dir a)) (L (dir b)))
  have hM : M * N * Matrix.transpose M = mInv A := inverse_congruence A L
  rw [← hM]
  rw [contract_right, contract_left]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun w : C => N i j • w)
  rw [bilinear_coordinates]
  have hc (a b : Fin 4) : M a b = (L (dir b)).ofLp a :=
    coord_apply L.toLinearEquiv.toLinearMap a b
  simp only [Matrix.transpose_apply, hc, Finset.smul_sum, smul_smul]

private theorem same_lower (L : E4 ≃L[ℝ] E4) (b : Fin 4 → C →L[ℝ] C) (df : E4 →L[ℝ] C) :
    (∑ i, (∑ j, (L.symm (dir j)).ofLp i • b j) (df (L (dir i)))) =
      ∑ j, b j (df (dir j)) := by
  simp only [sum_apply, smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hsum := sum_basis (L.symm (dir j))
  have happly := congrArg (fun v => b j (df (L v))) hsum
  simpa only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply] using happly

end Algebra

run_cmd recordBoundary "SAME_PRINCIPAL_AND_ALL_LOWER_CONTRACTIONS"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem the_same_physical_scalar_operator_normalizes_its_actual_gram_and_deck :
∀ (C : Type u) [NormedAddCommGroup C] [NormedSpace ℝ C],
  let E := EuclideanSpace ℝ (Fin 4);
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let mi := fun (M : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv M;
  let mOne : Mat := fun i j => if i = j then 1 else 0;
  let EndC := C →L[ℝ] C;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let bin := fun (M : Mat) (u v : E) => ∑ i : Fin 4, ∑ j : Fin 4, u.ofLp i * M i j * v.ofLp j;
  let op := fun (G : E → Mat) (b : Fin 4 → E → EndC) (c : E → EndC)
      (f : E → C) (x : E) =>
    -(∑ i : Fin 4, ∑ j : Fin 4, mi (G x) i j • fderiv ℝ (fun z => fderiv ℝ f z (d j)) x (d i)) +
     (∑ i : Fin 4, b i x (fderiv ℝ f x (d i))) + c x (f x);
  ∀ (U : Set E) (x0 : E), IsOpen U → x0 ∈ U →
  ∀ (G : E → Mat) (b : Fin 4 → E → EndC) (c : E → EndC),
    ContDiffOn ℝ ∞ G U → (∀ x ∈ U, Matrix.PosDef (G x)) →
    (∀ i, ContDiffOn ℝ ∞ (b i) U) → ContDiffOn ℝ ∞ c U →
    ∃ L : E ≃L[ℝ] E,
      let chart := fun x : E => x0 + L x;
      let Uhat := chart ⁻¹' U;
      let Ghat := fun x => (fun i j => bin (G (chart x)) (L (d i)) (L (d j)) : Mat);
      let bhat := fun i x => ∑ j : Fin 4, (L.symm (d j)).ofLp i • b j (chart x);
      let chat := c ∘ chart;
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
      IsOpen Uhat ∧ 0 ∈ Uhat ∧ Ghat 0 = mOne ∧
      ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) ∧
      (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
      0 < jac ∧ Measure.map chart (volume : Measure E) = ENNReal.ofReal jac⁻¹ • volume ∧
      (∀ (f : E → C), ContDiff ℝ ∞ f →
        ∀ x ∈ Uhat, op Ghat bhat chat (f ∘ chart) x = op G b c f (chart x)) ∧
      ∀ D : E ≃ₗᵢ[ℝ] E, D x0 = x0 →
        (∀ v w : E, bin (G x0) (D v) (D w) = bin (G x0) v w) →
        ∃! Dhat : E ≃ₗᵢ[ℝ] E, ∀ x : E, chart (Dhat x) = D (chart x) := by
  classical
  intro C iC nC E Mat mi mOne EndC d binRead op U x0 hU hx0 G b c hG hPos hb hc
  obtain ⟨L, hL⟩ := normalize_center (G x0) (hPos x0 hx0)
  refine ⟨L, ?_⟩
  intro chart Uhat Ghat bhat chat jac
  have hchart : ContDiff ℝ ∞ chart := affine_contDiff x0 L
  have hmap : MapsTo chart Uhat U := fun _ hx => hx
  have hGhat_zero : Ghat 0 = mOne := by
    ext i j
    change bin (G (x0 + L 0)) (L (dir i)) (L (dir j)) = if i = j then 1 else 0
    rw [map_zero, add_zero, hL]
    exact inner_basis i j
  have hGchart : ContDiffOn ℝ ∞ (G ∘ chart) Uhat := hG.comp hchart.contDiffOn hmap
  have hGhat : ContDiffOn ℝ ∞ Ghat Uhat := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    change ContDiffOn ℝ ∞ (fun x => ∑ a : Fin 4, ∑ k : Fin 4,
      (L (dir i)).ofLp a * G (chart x) a k * (L (dir j)).ofLp k) Uhat
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro k _
    have hgak : ContDiffOn ℝ ∞ (fun x => G (chart x) a k) Uhat :=
      contDiffOn_pi.mp (contDiffOn_pi.mp hGchart a) k
    exact (contDiffOn_const.mul hgak).mul contDiffOn_const
  have hGhat_pos (x : E4) (hx : x ∈ Uhat) : Matrix.PosDef (Ghat x) :=
    congruence_positive (G (chart x)) (hPos _ (hmap hx)) L
  have hbhat (i : Fin 4) : ContDiffOn ℝ ∞ (bhat i) Uhat := by
    apply ContDiffOn.sum
    intro j _
    exact (contDiffOn_const (c := (L.symm (dir j)).ofLp i)).smul
      ((hb j).comp hchart.contDiffOn hmap)
  have hchat : ContDiffOn ℝ ∞ chat Uhat := hc.comp hchart.contDiffOn hmap
  obtain ⟨hjac, hvol⟩ := affine_volume x0 L
  refine ⟨hU.preimage hchart.continuous, ?_, hGhat_zero, hGhat, hGhat_pos, hbhat, hchat,
    hjac, hvol, ?_, ?_⟩
  · change x0 + L 0 ∈ U
    simpa only [map_zero, add_zero] using hx0
  · intro f hf x _
    have hDf : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    let H := fderiv ℝ (fderiv ℝ f) (chart x)
    have hP : (∑ i, ∑ j, mInv (Ghat x) i j •
          fderiv ℝ (fun z => fderiv ℝ (f ∘ chart) z (dir j)) x (dir i)) =
        ∑ i, ∑ j, mInv (G (chart x)) i j •
          fderiv ℝ (fun z => fderiv ℝ f z (dir j)) (chart x) (dir i) := calc
      _ = ∑ i, ∑ j, mInv (Ghat x) i j • H (L (dir i)) (L (dir j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          congrArg (fun t => mInv (Ghat x) i j • t) (read_second x0 L hf x (dir i) (dir j))
      _ = ∑ i, ∑ j, mInv (G (chart x)) i j • H (dir i) (dir j) :=
        same_principal L (G (chart x)) H
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg (fun t => mInv (G (chart x)) i j • t)
          (read_direction hDf (chart x) (dir i) (dir j)).symm
    have hB : (∑ i, bhat i x (fderiv ℝ (f ∘ chart) x (dir i))) =
        ∑ i, b i (chart x) (fderiv ℝ f (chart x) (dir i)) := calc
      _ = ∑ i, bhat i x (fderiv ℝ f (chart x) (L (dir i))) :=
        Finset.sum_congr rfl fun i _ => congrArg (bhat i x)
          (read_first x0 L (hf.differentiable (by simp)) x (dir i))
      _ = _ := same_lower L (fun i => b i (chart x)) (fderiv ℝ f (chart x))
    change -(∑ i, ∑ j, mInv (Ghat x) i j •
          fderiv ℝ (fun z => fderiv ℝ (f ∘ chart) z (dir j)) x (dir i)) +
        (∑ i, bhat i x (fderiv ℝ (f ∘ chart) x (dir i))) + c (chart x) (f (chart x)) =
      -(∑ i, ∑ j, mInv (G (chart x)) i j •
          fderiv ℝ (fun z => fderiv ℝ f z (dir j)) (chart x) (dir i)) +
        (∑ i, b i (chart x) (fderiv ℝ f (chart x) (dir i))) + c (chart x) (f (chart x))
    rw [hP, hB]
  · intro D hDx hD
    exact conjugate_deck x0 (G x0) L hL D hDx hD

run_cmd recordBoundary "SAME_PHYSICAL_SCALAR_OPERATOR_AND_UNIQUE_DECK"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck
