import KnotHolonomy.ProofExecution20261113.OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedHessianDifferenceCancelsReciprocalCartanGrowth

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1447:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4691c5f150bb_B1447_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem weighted_fderiv_eval
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : V → ℝ} {f : V → F} {x : V}
    (hw : DifferentiableAt ℝ w x) (hf : DifferentiableAt ℝ f x) (v : V) :
    fderiv ℝ (fun y => w y • f y) x v =
      w x • fderiv ℝ f x v + fderiv ℝ w x v • f x := by
  rw [fderiv_fun_smul hw hf]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]

private theorem reciprocal_fderiv_eval
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : V → ℝ} {x : V} (hnz : w x ≠ 0)
    (hw : DifferentiableAt ℝ w x) (v : V) :
    w x * fderiv ℝ (fun y => (w y)⁻¹) x v =
      -((w x)⁻¹ * fderiv ℝ w x v) := by
  change w x * fderiv ℝ ((fun r : ℝ => r⁻¹) ∘ w) x v = _
  rw [((hasFDerivAt_inv hnz).comp x hw.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  field_simp [hnz]
  <;> ring

run_cmd recordBoundary "ACTUAL_PRODUCT_AND_RECIPROCAL_DERIVATIVES"

theorem the_cartan_hessian_difference_uses_the_same_normalized_connection_and_no_inverse_weight :
∀ d : ℕ,
  let V := Model 4;
  let A := EuclideanSpace ℝ (Fin d);
  let End := A →L[ℝ] A;
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (f : V → A) x => fderiv ℝ f x (dir i);
  ∀ (x : V) (w : V → ℝ) (a : Fin 4 → V → A) (u : V → A),
    w x ≠ 0 → DifferentiableAt ℝ w x → (∀ i, DifferentiableAt ℝ (a i) x) → DifferentiableAt ℝ u x →
    ∀ (H : A →L[ℝ] A →L[ℝ] A) (B : Fin 4 → End) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
      (gInv : Fin 4 → Fin 4 → ℝ),
      let drift := fun i : Fin 4 => (w x)⁻¹ * fderiv ℝ w x (dir i);
      let Bφ := fun i => B i + (drift i) • ContinuousLinearMap.id ℝ A;
      let α := fun i y => w y • a i y;
      let θ := fun y => (w y)⁻¹ • u y;
      let physical := fun i j =>
        H (α i x) (δ j θ x) + H (α j x) (δ i θ x) + H (δ i (α j) x) (θ x) +
        Bφ i (H (α j x) (θ x)) + H (α i x) (Bφ j (θ x)) +
        H (α i x) (H (α j x) (θ x)) - ∑ k : Fin 4, Γ i j k • H (α k x) (θ x);
      let normalized := fun i j =>
        H (a i x) (δ j u x) + H (a j x) (δ i u x) + H (δ i (a j) x) (u x) +
        (drift i) • H (a j x) (u x) + B i (H (a j x) (u x)) + H (a i x) (B j (u x)) +
        (w x) • H (a i x) (H (a j x) (u x)) - ∑ k : Fin 4, Γ i j k • H (a k x) (u x);
      (∀ i j : Fin 4, physical i j = normalized i j) ∧
      -(∑ i : Fin 4, ∑ j : Fin 4, gInv i j • physical i j) =
        -(∑ i : Fin 4, ∑ j : Fin 4, gInv i j • normalized i j) := by
  intro d V A End dir δ x w a u hnz hw ha hu H B Γ gInv drift Bφ α θ physical normalized
  have hA (i j : Fin 4) : (w x)⁻¹ • δ i (α j) x =
      δ i (a j) x + (drift i) • a j x := by
    change (w x)⁻¹ • fderiv ℝ (fun y => w y • a j y) x (dir i) = _
    rw [weighted_fderiv_eval hw (ha j)]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hnz, one_smul, drift, δ]
  have hU (i : Fin 4) : (w x) • δ i θ x =
      δ i u x - (drift i) • u x := by
    change w x • fderiv ℝ (fun y => (w y)⁻¹ • u y) x (dir i) = _
    have hi : DifferentiableAt ℝ (fun y => (w y)⁻¹) x := hw.inv hnz
    rw [weighted_fderiv_eval hi hu]
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hnz, one_smul,
      reciprocal_fderiv_eval hnz hw (dir i), neg_smul, sub_eq_add_neg, drift, δ]
  have move_smul (c : ℝ) (v z : A) : H (c • v) z = H v (c • z) := by
    rw [map_smul, smul_apply, map_smul]
  have pair (i : Fin 4) : H (α i x) (θ x) = H (a i x) (u x) := by
    change H (w x • a i x) ((w x)⁻¹ • u x) = _
    rw [move_smul, smul_smul, mul_inv_cancel₀ hnz, one_smul]
  have on_u (i j : Fin 4) : H (α i x) (δ j θ x) =
      H (a i x) (δ j u x) - (drift j) • H (a i x) (u x) := by
    change H (w x • a i x) (δ j θ x) = _
    rw [move_smul, hU, map_sub, map_smul]
  have on_a (i j : Fin 4) : H (δ i (α j) x) (θ x) =
      H (δ i (a j) x) (u x) + (drift i) • H (a j x) (u x) := by
    change H (δ i (α j) x) ((w x)⁻¹ • u x) = _
    rw [← move_smul, hA]
    simp only [map_add, map_smul, add_apply, smul_apply]
  have B_eval (i : Fin 4) (v : A) : Bφ i v = B i v + (drift i) • v := by
    simp only [Bφ, add_apply, smul_apply]
    rfl
  have left_B (i j : Fin 4) : Bφ i (H (α j x) (θ x)) =
      B i (H (a j x) (u x)) + (drift i) • H (a j x) (u x) := by
    rw [pair, B_eval]
  have right_B (i j : Fin 4) : H (α i x) (Bφ j (θ x)) =
      H (a i x) (B j (u x)) + (drift j) • H (a i x) (u x) := by
    change H (w x • a i x) (Bφ j ((w x)⁻¹ • u x)) = _
    rw [move_smul, map_smul (Bφ j), smul_smul, mul_inv_cancel₀ hnz, one_smul, B_eval,
      map_add, map_smul]
  have double (i j : Fin 4) : H (α i x) (H (α j x) (θ x)) =
      (w x) • H (a i x) (H (a j x) (u x)) := by
    rw [pair]
    change H (w x • a i x) (H (a j x) (u x)) = _
    rw [map_smul, smul_apply]
  have hTerm (i j : Fin 4) : physical i j = normalized i j := by
    unfold physical normalized
    rw [on_u i j, on_u j i, on_a i j, left_B i j, right_B i j, double i j]
    simp only [pair]
    abel
  exact ⟨hTerm, by simp only [hTerm]⟩

run_cmd recordBoundary "SAME_ORDERED_HESSIAN_AND_SIGNED_INVERSE_GRAM_CONTRACTION"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedHessianDifferenceCancelsReciprocalCartanGrowth
