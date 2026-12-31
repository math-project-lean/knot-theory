import KnotHolonomy.ProofExecution20261113.OriginalNormalTransportMakesTheActualDeckMatrixConstant

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisFrameChangePreservesTheDeckConnectionLaw

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B869:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B866"

private abbrev E4 := S4StereographicMetric.E4
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev G := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev OneForm := Fin 4 → E4 → K
private def b (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private def readForm (A : OneForm) (x v : E4) : K := ∑ i : Fin 4, v i • A i x
private def gauge (h : E4 → K) (A : OneForm) (i : Fin 4) (x : E4) : K :=
  (h x).conjTranspose * A i x * h x + (h x).conjTranspose * fderiv ℝ h x (b i)

private theorem affine_derivative (x v : E4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

private def matrixProduct : K →L[ℝ] K →L[ℝ] K :=
  (LinearMap.mul ℝ K).toContinuousBilinearMap

private theorem basis_resolution (v : E4) : ∑ i : Fin 4, v i • b i = v := by
  simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply, b] using
    (PiLp.basisFun 2 ℝ (Fin 4)).sum_repr v

private theorem read_gauge (h : E4 → K) (A : OneForm) (x v : E4) :
    readForm (gauge h A) x v =
      (h x).conjTranspose * readForm A x v * h x +
        (h x).conjTranspose * fderiv ℝ h x v := by
  have hfirst (i : Fin 4) :
      v i • ((h x).conjTranspose * A i x * h x) = (h x).conjTranspose * (v i • A i x) * h x := by
    rw [mul_smul_comm, smul_mul_assoc]
  have hsecond (i : Fin 4) :
      v i • ((h x).conjTranspose * fderiv ℝ h x (b i)) =
        (h x).conjTranspose * fderiv ℝ h x (v i • b i) := by
    rw [map_smul, mul_smul_comm]
  unfold readForm
  simp only [gauge, smul_add, hfirst, hsecond, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, basis_resolution]

private abbrev rotate (θ : ℝ) := RoundS4CyclicGeometry.normalRotate θ

private def rotateCLM (θ : ℝ) : E4 →L[ℝ] E4 :=
  (show E4 →ₗ[ℝ] E4 from
    { toFun := rotate θ
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [rotate, RoundS4CyclicGeometry.normalRotate, PiLp.add_apply] <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [rotate, RoundS4CyclicGeometry.normalRotate, PiLp.smul_apply] <;> ring
    }).toContinuousLinearMap

private def adjointCLM : K →L[ℝ] K :=
  (show K →ₗ[ℝ] K from
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := by intro a M; simp }).toContinuousLinearMap

private theorem matrix_mul_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set V} {f g : V → K} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) D :=
  (show ContDiff ℝ ∞ (fun pair : K × K => pair.1 * pair.2) from
    matrixProduct.isBoundedBilinearMap.contDiff).comp₂_contDiffOn hf hg

private theorem product_derivative {U W : ℝ → K} {dU dW : K} {t : ℝ}
    (hU : HasDerivAt U dU t) (hW : HasDerivAt W dW t) :
    HasDerivAt (fun s => U s * W s) (U t * dW + dU * W t) t :=
  matrixProduct.hasDerivAt_of_bilinear (fun _ => hU) (fun _ => hW)

private theorem adjoint_derivative {U : ℝ → K} {dU : K} {t : ℝ}
    (hU : HasDerivAt U dU t) :
    HasDerivAt (fun s => (U s).conjTranspose) dU.conjTranspose t :=
  adjointCLM.hasFDerivAt.comp_hasDerivAt t hU

private theorem entry_derivative {U : ℝ → K} {dU : K} {t : ℝ}
    (hU : HasDerivAt U dU t) (i j : Fin 2) :
    HasDerivAt (fun s => U s i j) (dU i j) t :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hU

private theorem determinant_derivative {U : ℝ → K} {C : K} {t : ℝ}
    (hU : HasDerivAt U (C * U t) t) :
    HasDerivAt (fun s => Matrix.det (U s)) (Matrix.trace C * Matrix.det (U t)) t := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two]
  have h := ((entry_derivative hU 0 0).mul (entry_derivative hU 1 1)).sub
    ((entry_derivative hU 0 1).mul (entry_derivative hU 1 0))
  convert h using 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem left_unitary {M : K} (hm : M ∈ G) : M.conjTranspose * M = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hm).1

private theorem right_unitary {M : K} (hm : M ∈ G) : M * M.conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hm).1


private theorem adjoint_mem {M : K} (hm : M ∈ G) : M.conjTranspose ∈ G := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · change M.conjTranspose * M.conjTranspose.conjTranspose = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact left_unitary hm
  · rw [Matrix.det_conjTranspose, (Matrix.mem_specialUnitaryGroup_iff.mp hm).2, star_one]

private theorem maurer_su {O : Set E4} (hO : IsOpen O) {H : E4 → K}
    (hH : ContDiffOn ℝ ∞ H O) (hg : ∀ x ∈ O, H x ∈ G)
    (x : E4) (hx : x ∈ O) (v : E4) :
    let M := (H x).conjTranspose * fderiv ℝ H x v
    M.conjTranspose = -M ∧ Matrix.trace M = 0 := by
  let L := fun t : ℝ => H (x + t • v)
  let d := fderiv ℝ H x v
  have hDiff : DifferentiableAt ℝ H x :=
    (hH.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hDL : HasDerivAt L d 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (affine_derivative x v 0) (by simp)
  have hp : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (affine_derivative x v 0).continuousAt.tendsto
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ O := hp (hO.mem_nhds hx)
  have hL0 : L 0 = H x := by simp [L]
  have hpair : (fun t => (L t).conjTranspose * L t) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (1 : K)) := by
    filter_upwards [hn] with t ht
    exact left_unitary (hg _ ht)
  have hsum := (product_derivative (adjoint_derivative hDL) hDL).unique
    ((hasDerivAt_const 0 (1 : K)).congr_of_eventuallyEq hpair)
  rw [hL0] at hsum
  have hdet : (fun t => Matrix.det (L t)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (1 : ℂ)) := by
    filter_upwards [hn] with t ht
    exact (Matrix.mem_specialUnitaryGroup_iff.mp (hg _ ht)).2
  let C := d * (H x).conjTranspose
  have hC : C * L 0 = d := by
    rw [hL0]
    change d * (H x).conjTranspose * H x = d
    rw [mul_assoc, left_unitary (hg x hx), mul_one]
  have hzero := (determinant_derivative (hC.symm ▸ hDL)).unique
    ((hasDerivAt_const 0 (1 : ℂ)).congr_of_eventuallyEq hdet)
  have hTr : Matrix.trace C = 0 := by
    rwa [hL0, (Matrix.mem_specialUnitaryGroup_iff.mp (hg x hx)).2, mul_one] at hzero
  change ((H x).conjTranspose * d).conjTranspose = -((H x).conjTranspose * d) ∧
    Matrix.trace ((H x).conjTranspose * d) = 0
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact eq_neg_iff_add_eq_zero.mpr (by rwa [add_comm])
  · rw [Matrix.trace_mul_comm]
    exact hTr

private theorem conjugate_su {H M : K} (hH : H ∈ G)
    (hM : M.conjTranspose = -M ∧ Matrix.trace M = 0) :
    (H.conjTranspose * M * H).conjTranspose = -(H.conjTranspose * M * H) ∧
      Matrix.trace (H.conjTranspose * M * H) = 0 := by
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM.1,
      mul_neg, neg_mul, mul_assoc]
  · rw [Matrix.trace_mul_comm (H.conjTranspose * M) H, ← mul_assoc,
      right_unitary hH, one_mul, hM.2]

private theorem gauge_smooth {O : Set E4} (hO : IsOpen O) {H : E4 → K} {A : OneForm}
    (hH : ContDiffOn ℝ ∞ H O) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (i : Fin 4) :
    ContDiffOn ℝ ∞ (gauge H A i) O := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (H x).conjTranspose) O :=
    adjointCLM.contDiff.comp_contDiffOn hH
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ H x (b i)) O :=
    (hH.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  exact (matrix_mul_smooth (matrix_mul_smooth hAdj (hA i)) hH).add (matrix_mul_smooth hAdj hd)

private def deckInFrame (θ : ℝ) (H δ : E4 → K) (x : E4) : K :=
  (H (rotate θ x)).conjTranspose * δ x * H x

private theorem deck_smooth {O : Set E4} (θ : ℝ) (hRot : MapsTo (rotate θ) O O)
    {H δ : E4 → K} (hH : ContDiffOn ℝ ∞ H O) (hδ : ContDiffOn ℝ ∞ δ O) :
    ContDiffOn ℝ ∞ (deckInFrame θ H δ) O := by
  have hR : ContDiffOn ℝ ∞ (rotate θ) O := (rotateCLM θ).contDiff.contDiffOn
  have hComp : ContDiffOn ℝ ∞ (fun x => H (rotate θ x)) O := hH.comp hR hRot
  have hAdj : ContDiffOn ℝ ∞ (fun x => (H (rotate θ x)).conjTranspose) O :=
    adjointCLM.contDiff.comp_contDiffOn hComp
  exact matrix_mul_smooth (matrix_mul_smooth hAdj hδ) hH

run_cmd recordBoundary "ACTUAL_SU2_MAURER_CARTAN_AND_FRAME_COEFFICIENTS"

private theorem differentiate_frame
    {O : Set E4} (hO : IsOpen O) (θ : ℝ) (hRot : MapsTo (rotate θ) O O)
    {H δ J : E4 → K} (hH : ContDiffOn ℝ ∞ H O)
    (hδ : ContDiffOn ℝ ∞ δ O) (hJ : ContDiffOn ℝ ∞ J O)
    (he : ∀ x ∈ O, H (rotate θ x) * J x = δ x * H x)
    (x : E4) (hx : x ∈ O) (v : E4) :
    H (rotate θ x) * fderiv ℝ J x v + fderiv ℝ H (rotate θ x) (rotate θ v) * J x =
      δ x * fderiv ℝ H x v + fderiv ℝ δ x v * H x := by
  let R := rotateCLM θ
  have hDiff (y : E4) (hy : y ∈ O) : DifferentiableAt ℝ H y :=
    (hH.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have hδD : DifferentiableAt ℝ δ x := (hδ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hJD : DifferentiableAt ℝ J x := (hJ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hR : HasFDerivAt (fun y => H (R y)) ((fderiv ℝ H (R x)).comp R) x :=
    (hDiff (rotate θ x) (hRot hx)).hasFDerivAt.comp x R.hasFDerivAt
  have hLeft := matrixProduct.hasFDerivAt_of_bilinear hR hJD.hasFDerivAt
  have hRight := matrixProduct.hasFDerivAt_of_bilinear hδD.hasFDerivAt (hDiff x hx).hasFDerivAt
  have he' : (fun y => H (R y) * J y) =ᶠ[𝓝 x] (fun y => δ y * H y) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact he y hy
  exact congrArg (fun F : E4 →L[ℝ] K => F v) (hLeft.unique (hRight.congr_of_eventuallyEq he'))

private theorem frame_law_algebra (H Hr Δ J B Br D Dr dΔ dJ : K)
    (hH : H * H.conjTranspose = 1) (hHr : Hr.conjTranspose * Hr = 1)
    (hJ : J = Hr.conjTranspose * Δ * H) (hVal : Hr * J = Δ * H)
    (hDer : Hr * dJ + Dr * J = Δ * D + dΔ * H) (hLaw : Br * Δ + dΔ = Δ * B) :
    Hr.conjTranspose * (Br * Hr + Dr) * J + dJ =
      J * (H.conjTranspose * (B * H + D)) := by
  have hAdj : J * H.conjTranspose = Hr.conjTranspose * Δ := by
    rw [hJ]
    simp only [mul_assoc, hH, mul_one]
  have hcombine : Br * (Δ * H) + (Δ * D + dΔ * H) = (Br * Δ + dΔ) * H + Δ * D := by
    simp only [add_mul, mul_assoc]
    abel
  calc
    Hr.conjTranspose * (Br * Hr + Dr) * J + dJ =
        Hr.conjTranspose * ((Br * Hr + Dr) * J) + Hr.conjTranspose * (Hr * dJ) := by
      rw [← mul_assoc Hr.conjTranspose Hr, hHr, one_mul, mul_assoc]
    _ = Hr.conjTranspose * (Br * (Hr * J) + (Hr * dJ + Dr * J)) := by
      simp only [add_mul, mul_add, mul_assoc]
      abel
    _ = Hr.conjTranspose * (Δ * (B * H + D)) := by
      rw [hVal, hDer, hcombine, hLaw]
      simp only [mul_add, mul_assoc]
    _ = J * (H.conjTranspose * (B * H + D)) := by
      rw [← mul_assoc Hr.conjTranspose Δ, ← hAdj, mul_assoc]

run_cmd recordBoundary "EXACT_VARIABLE_DECK_DIFFERENTIAL_AND_FRAME_IDENTITY"

theorem the_original_axis_frame_change_preserves_the_deck_connection_law :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let read := fun (A : OneForm) (x v : E4) => ∑ i : Fin 4, v i • A i x;
∀ (O : Set E4), IsOpen O →
  ∀ θ : ℝ,
    let rotate := RoundS4CyclicGeometry.normalRotate θ;
    MapsTo rotate O O →
    ∀ (A : OneForm) (δ H : E4 → K),
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) O) →
      (∀ (x : E4), x ∈ O → ∀ i : Fin 4,
        (A i x).conjTranspose = -(A i x) ∧ Matrix.trace (A i x) = 0) →
      ContDiffOn ℝ ∞ δ O → ContDiffOn ℝ ∞ H O →
      (∀ x ∈ O, δ x ∈ G ∧ H x ∈ G) →
      (∀ x ∈ O, ∀ v : E4,
        read A (rotate x) (rotate v) * δ x + fderiv ℝ δ x v =
          δ x * read A x v) →
      let δH := fun x : E4 => (H (rotate x)).conjTranspose * δ x * H x;
      let AH : OneForm := fun i x =>
        (H x).conjTranspose * A i x * H x +
          (H x).conjTranspose * fderiv ℝ H x (b i);
      (∀ x ∈ O, ∀ v : E4,
        let M := (H x).conjTranspose * fderiv ℝ H x v;
        M.conjTranspose = -M ∧ Matrix.trace M = 0 ∧
        read AH x v = (H x).conjTranspose * (read A x v * H x + fderiv ℝ H x v)) ∧
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (AH i) O) ∧
      (∀ x ∈ O, ∀ i : Fin 4, (AH i x).conjTranspose = -(AH i x) ∧
        Matrix.trace (AH i x) = 0) ∧
      ContDiffOn ℝ ∞ δH O ∧ (∀ x ∈ O, δH x ∈ G) ∧
      (∀ x ∈ O, rotate x = x → δH x = (H x).conjTranspose * δ x * H x) ∧
      ∀ x ∈ O, ∀ v : E4,
        read AH (rotate x) (rotate v) * δH x + fderiv ℝ δH x v =
          δH x * read AH x v
:= by
  intro _ _ _ _ _ _ O hO θ _ hRot A δ H hA hLie hδ hH hG hConn J AH
  have hHG (x : E4) (hx : x ∈ O) : H x ∈ G := (hG x hx).2
  have hJ : ContDiffOn ℝ ∞ J O := deck_smooth θ hRot hH hδ
  have hRead (x v : E4) :
      readForm AH x v = (H x).conjTranspose * (readForm A x v * H x + fderiv ℝ H x v) := by
    change readForm (gauge H A) x v = _
    rw [read_gauge, mul_add, mul_assoc]
  refine ⟨?_, gauge_smooth hO hH hA, ?_, hJ, ?_, ?_, ?_⟩
  · intro x hx v
    have hm := maurer_su hO hH hHG x hx v
    exact ⟨hm.1, hm.2, hRead x v⟩
  · intro x hx i
    have h1 := conjugate_su (hHG x hx) (hLie x hx i)
    have h2 := maurer_su hO hH hHG x hx (b i)
    change ((H x).conjTranspose * A i x * H x + (H x).conjTranspose * fderiv ℝ H x (b i)).conjTranspose =
      -((H x).conjTranspose * A i x * H x + (H x).conjTranspose * fderiv ℝ H x (b i)) ∧
      Matrix.trace ((H x).conjTranspose * A i x * H x +
        (H x).conjTranspose * fderiv ℝ H x (b i)) = 0
    exact ⟨by rw [Matrix.conjTranspose_add, h1.1, h2.1, neg_add],
      by rw [Matrix.trace_add, h1.2, h2.2, add_zero]⟩
  · intro x hx
    exact G.mul_mem (G.mul_mem (adjoint_mem (hHG _ (hRot hx))) (hG x hx).1) (hHG x hx)
  · intro x _hx hfix
    change (H (rotate θ x)).conjTranspose * δ x * H x = (H x).conjTranspose * δ x * H x
    have hfix' : rotate θ x = x := hfix
    rw [hfix']
  · intro x hx v
    have he (y : E4) (hy : y ∈ O) : H (rotate θ y) * J y = δ y * H y := by
      change H (rotate θ y) * ((H (rotate θ y)).conjTranspose * δ y * H y) = δ y * H y
      rw [← mul_assoc, ← mul_assoc, right_unitary (hHG _ (hRot hy)), one_mul]
    have hDer := differentiate_frame hO θ hRot hH hδ hJ he x hx v
    change readForm AH (rotate θ x) (rotate θ v) * J x + fderiv ℝ J x v = J x * readForm AH x v
    rw [hRead, hRead]
    exact frame_law_algebra (H x) (H (rotate θ x)) (δ x) (J x)
      (readForm A x v) (readForm A (rotate θ x) (rotate θ v))
      (fderiv ℝ H x v) (fderiv ℝ H (rotate θ x) (rotate θ v)) (fderiv ℝ δ x v) (fderiv ℝ J x v)
      (right_unitary (hHG x hx)) (left_unitary (hHG _ (hRot hx))) rfl (he x hx) hDer (hConn x hx v)

run_cmd recordBoundary "SAME_ADAPTED_FRAME_AND_ORIGINAL_CONNECTION_LAW"
end KnotHolonomy.ProofExecution20261113.OriginalAxisFrameChangePreservesTheDeckConnectionLaw

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B869:SOURCE_EOF:NOT_PASS"
  out.flush
