import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch
import KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

namespace KnotHolonomy.ProofExecution20261113.OriginalTraceFreeTransportPreservesSU2AndConjugation

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B859:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B836_B845"

private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev G := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev openTime := Set.Ioo (0 : ℝ) 1
private abbrev closedTime := Set.Icc (0 : ℝ) 1

private def adjoint (M : K) : K := M.conjTranspose

private def adjointCLM : K →L[ℝ] K :=
  (show K →ₗ[ℝ] K from
    { toFun := adjoint
      map_add' := Matrix.conjTranspose_add
      map_smul' := by
        intro a M
        change (a • M).conjTranspose = a • M.conjTranspose
        simp }).toContinuousLinearMap

private def matrixProduct : K →L[ℝ] K →L[ℝ] K :=
  (LinearMap.mul ℝ K).toContinuousBilinearMap

private theorem product_continuous {U W : ℝ → K} (hU : Continuous U) (hW : Continuous W) :
    Continuous (fun s => U s * W s) :=
  matrixProduct.continuous₂.comp (hU.prodMk hW)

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

private theorem determinant_continuous {U : ℝ → K} (hU : Continuous U) :
    Continuous (fun s => Matrix.det (U s)) := by
  simp only [Matrix.det_fin_two]
  exact ((hU.matrix_elem 0 0).mul (hU.matrix_elem 1 1)).sub
    ((hU.matrix_elem 0 1).mul (hU.matrix_elem 1 0))

private theorem determinant_derivative {U : ℝ → K} {C : K} {t : ℝ}
    (hU : HasDerivAt U (C * U t) t) :
    HasDerivAt (fun s => Matrix.det (U s)) (Matrix.trace C * Matrix.det (U t)) t := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two]
  have h := ((entry_derivative hU 0 0).mul (entry_derivative hU 1 1)).sub
    ((entry_derivative hU 0 1).mul (entry_derivative hU 1 0))
  convert h using 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

run_cmd recordBoundary "EXACT_ADJOINT_PRODUCT_AND_DETERMINANT_DERIVATIVES"

private theorem zero_derivative_constant {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : Continuous f) (hd : ∀ t ∈ openTime, HasDerivAt f 0 t) :
    ∀ t ∈ closedTime, f t = f 0 := by
  obtain ⟨v, hv⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv)
  have hg : Set.EqOn f (fun _ : ℝ => v) openTime := hv
  have hclosed := hg.closure hf continuous_const
  rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hclosed
  intro t ht
  exact (hclosed ht).trans (hclosed (left_mem_Icc.mpr zero_le_one)).symm

private theorem pairing_derivative {U W : ℝ → K} {C : K} {t : ℝ}
    (hC : C.conjTranspose = -C)
    (hU : HasDerivAt U (C * U t) t) (hW : HasDerivAt W (C * W t) t) :
    HasDerivAt (fun s => (U s).conjTranspose * W s) (0 : K) t := by
  simpa only [Matrix.conjTranspose_mul, hC, mul_neg, neg_mul, mul_assoc, add_neg_cancel]
    using product_derivative (adjoint_derivative hU) hW

private theorem pairing_identity
    {C U W : ℝ → K} (hU : Continuous U) (hW : Continuous W)
    (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hC : ∀ t ∈ openTime, (C t).conjTranspose = -(C t))
    (hDU : ∀ t ∈ openTime, HasDerivAt U (C t * U t) t)
    (hDW : ∀ t ∈ openTime, HasDerivAt W (C t * W t) t) :
    ∀ t ∈ closedTime, (U t).conjTranspose * W t = 1 := by
  have hP := zero_derivative_constant (product_continuous hU.matrix_conjTranspose hW)
    (fun t ht => pairing_derivative (hC t ht) (hDU t ht) (hDW t ht))
  intro t ht
  simpa only [hU0, hW0, Matrix.conjTranspose_one, one_mul] using hP t ht

private theorem solution_unique
    {C U W : ℝ → K} (hU : Continuous U) (hW : Continuous W)
    (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hC : ∀ t ∈ openTime, (C t).conjTranspose = -(C t))
    (hDU : ∀ t ∈ openTime, HasDerivAt U (C t * U t) t)
    (hDW : ∀ t ∈ openTime, HasDerivAt W (C t * W t) t) :
    Set.EqOn W U closedTime := by
  intro t ht
  have hu := pairing_identity hU hU hU0 hU0 hC hDU hDU t ht
  have hu' : U t * (U t).conjTranspose = 1 := mul_eq_one_comm.mp hu
  have huw := pairing_identity hU hW hU0 hW0 hC hDU hDW t ht
  calc
    W t = (U t * (U t).conjTranspose) * W t := by rw [hu', one_mul]
    _ = U t * ((U t).conjTranspose * W t) := mul_assoc _ _ _
    _ = U t := by rw [huw, mul_one]

run_cmd recordBoundary "CLOSED_INTERVAL_CONSTANT_PAIRING_AND_UNIQUENESS"

theorem original_trace_free_transport_preserves_SU2_and_conjugation :
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let mid := Set.Ioo (0 : ℝ) 1;
let time := Set.Icc (0 : ℝ) 1;
∀ (C U : ℝ → K), Continuous U → U 0 = 1 →
  (∀ t ∈ mid, (C t).conjTranspose = -(C t) ∧ Matrix.trace (C t) = 0) →
  (∀ t ∈ mid, HasDerivAt U (C t * U t) t) →
  (∀ t ∈ mid,
    HasDerivAt (fun s => (U s).conjTranspose * U s) (0 : K) t ∧
    HasDerivAt (fun s => Matrix.det (U s)) (Matrix.trace (C t) * Matrix.det (U t)) t) ∧
  (∀ t ∈ time, U t ∈ G ∧
    (U t).conjTranspose * U t = 1 ∧ U t * (U t).conjTranspose = 1 ∧ Matrix.det (U t) = 1) ∧
  (∀ W : ℝ → K, Continuous W → W 0 = 1 →
    (∀ t ∈ mid, HasDerivAt W (C t * W t) t) → Set.EqOn W U time) ∧
  ∀ τ : K, τ ∈ G →
    let Cτ := fun t => τ * C t * τ.conjTranspose;
    let Uτ := fun t => τ * U t * τ.conjTranspose;
    Uτ 0 = 1 ∧
    (∀ t ∈ mid, (Cτ t).conjTranspose = -(Cτ t) ∧ Matrix.trace (Cτ t) = 0 ∧
      HasDerivAt Uτ (Cτ t * Uτ t) t) ∧
    ∀ W : ℝ → K, Continuous W → W 0 = 1 →
      (∀ t ∈ mid, HasDerivAt W (Cτ t * W t) t) → Set.EqOn W Uτ time
:= by
  intro _ _ _ _ C U hU hU0 hC hDU
  have hskew (t : ℝ) (ht : t ∈ openTime) : (C t).conjTranspose = -(C t) := (hC t ht).1
  have htrace (t : ℝ) (ht : t ∈ openTime) : Matrix.trace (C t) = 0 := (hC t ht).2
  have hdetD (t : ℝ) (ht : t ∈ openTime) :
      HasDerivAt (fun s => Matrix.det (U s)) (Matrix.trace (C t) * Matrix.det (U t)) t :=
    determinant_derivative (hDU t ht)
  have hdet (t : ℝ) (ht : t ∈ closedTime) : Matrix.det (U t) = 1 := by
    have he := zero_derivative_constant (determinant_continuous hU) (fun s hs => by
      simpa only [htrace s hs, zero_mul] using hdetD s hs) t ht
    simpa only [hU0, Matrix.det_one] using he
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun t ht => ⟨pairing_derivative (hskew t ht) (hDU t ht) (hDU t ht), hdetD t ht⟩
  · intro t ht
    have hu := pairing_identity hU hU hU0 hU0 hskew hDU hDU t ht
    have hu' : U t * (U t).conjTranspose = 1 := mul_eq_one_comm.mp hu
    have hg : U t ∈ G := Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨Matrix.mem_unitaryGroup_iff'.mpr hu, hdet t ht⟩
    exact ⟨hg, hu, hu', hdet t ht⟩
  · intro W hW hW0 hDW
    exact solution_unique hU hW hU0 hW0 hskew hDU hDW
  · intro τ hτ
    have hu : τ ∈ Matrix.unitaryGroup (Fin 2) ℂ := (Matrix.mem_specialUnitaryGroup_iff.mp hτ).1
    have hleft : τ.conjTranspose * τ = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
    have hright : τ * τ.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hu
    let Cτ := fun t : ℝ => τ * C t * τ.conjTranspose
    let Uτ := fun t : ℝ => τ * U t * τ.conjTranspose
    have hUτ : Continuous Uτ :=
      product_continuous (product_continuous continuous_const hU) continuous_const
    have h0 : Uτ 0 = 1 := by simp only [Uτ, hU0, mul_one, hright]
    have hskewτ (t : ℝ) (ht : t ∈ openTime) : (Cτ t).conjTranspose = -(Cτ t) := by
      simp only [Cτ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hskew t ht,
        mul_neg, neg_mul, mul_assoc]
    have htraceτ (t : ℝ) (ht : t ∈ openTime) : Matrix.trace (Cτ t) = 0 := by
      change Matrix.trace (τ * C t * τ.conjTranspose) = 0
      rw [Matrix.trace_mul_comm (τ * C t) τ.conjTranspose, ← mul_assoc, hleft, one_mul, htrace t ht]
    have hDUτ (t : ℝ) (ht : t ∈ openTime) : HasDerivAt Uτ (Cτ t * Uτ t) t := by
      have h1 : HasDerivAt (fun s => τ * U s) (τ * (C t * U t)) t := by
        simpa only [zero_mul, add_zero] using
          product_derivative (hasDerivAt_const t τ) (hDU t ht)
      have h2 : HasDerivAt Uτ ((τ * (C t * U t)) * τ.conjTranspose) t := by
        simpa only [Uτ, mul_zero, zero_add] using
          product_derivative h1 (hasDerivAt_const t τ.conjTranspose)
      have hvalue : Cτ t * Uτ t = (τ * (C t * U t)) * τ.conjTranspose := by
        calc
          Cτ t * Uτ t = τ * (C t * (τ.conjTranspose * τ) * U t) * τ.conjTranspose := by
            simp only [Cτ, Uτ, mul_assoc]
          _ = (τ * (C t * U t)) * τ.conjTranspose := by rw [hleft, mul_one]
      exact hvalue.symm ▸ h2
    refine ⟨h0, fun t ht => ⟨hskewτ t ht, htraceτ t ht, hDUτ t ht⟩, ?_⟩
    intro W hW hW0 hDW
    exact solution_unique hUτ hW h0 hW0 hskewτ hDUτ hDW

run_cmd recordBoundary "EXACT_SU2_DETERMINANT_AND_FIXED_CONJUGATION"
end KnotHolonomy.ProofExecution20261113.OriginalTraceFreeTransportPreservesSU2AndConjugation

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B859:SOURCE_EOF:NOT_PASS"
  out.flush
