import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullCoverH2ControlsTheActualPhysicalJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1150:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_17e2ea0e825a_B1150_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorFiniteDimensional

private abbrev M4 := Model 4
private abbrev V := OriginalCoverTensorSpace
private abbrev BField := M4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel
private abbrev GField := M4 →L[ℝ] M4 →L[ℝ] M4
private abbrev dir (i : Fin 4) : M4 := EuclideanSpace.single i (1 : ℝ)

section OperatorBounds
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 500000

private theorem clm_norm_le_coords {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : M4 →L[ℝ] F) :
    ‖L‖ ≤ ∑ i : Fin 4, ‖L (dir i)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  have hx : (∑ i : Fin 4, x i • dir i) = x := by
    simpa only [dir, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  calc
    ‖L x‖ = ‖∑ i : Fin 4, x i • L (dir i)‖ := by
      have he : L x = ∑ i : Fin 4, x i • L (dir i) :=
        (congrArg L hx.symm).trans (by simp only [map_sum, map_smul])
      exact congrArg norm he
    _ ≤ ∑ i : Fin 4, ‖x i • L (dir i)‖ := norm_sum_le _ _
    _ ≤ (∑ i : Fin 4, ‖L (dir i)‖) * ‖x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

run_cmd recordBoundary "FIRST_COORDINATE_NORM"

private theorem clm_second_norm_le_coords {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M4 → F) {x : M4} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤
      ∑ i : Fin 4, ∑ k : Fin 4, ‖fderiv ℝ (fun y => fderiv ℝ f y (dir k)) x (dir i)‖ := by
  apply (clm_norm_le_coords _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (clm_norm_le_coords _).trans
  apply Finset.sum_le_sum
  intro k _
  have h := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const (dir k) x)).fderiv
  have heval := congrArg (fun L : M4 →L[ℝ] F => L (dir i)) h
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at heval
  exact ge_of_eq (congrArg norm heval)

run_cmd recordBoundary "SECOND_COORDINATE_NORM"

private theorem clm_deriv_norm {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : E → F →L[ℝ] H) (f : E → F) {x : E}
    (hL : DifferentiableAt ℝ L x) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y => L y (f y)) x‖ ≤
      ‖L x‖ * ‖fderiv ℝ f x‖ + ‖fderiv ℝ L x‖ * ‖f x‖ := by
  apply (fderiv ℝ (fun y => L y (f y)) x).opNorm_le_bound (by positivity)
  intro v
  rw [fderiv_clm_apply hL hf, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add
    (((L x).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left ((fderiv ℝ f x).le_opNorm v) (norm_nonneg _)).trans_eq
        (by rw [mul_assoc])))
    ((((fderiv ℝ L x) v).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right ((fderiv ℝ L x).le_opNorm v) (norm_nonneg _)).trans_eq
        (mul_right_comm _ _ _)))

private theorem isometry_deriv_norm {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : F ≃ₗᵢ[ℝ] H) (f : E → F) {x : E} (h : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y => A (f y)) x‖ ≤ ‖fderiv ℝ f x‖ := by
  let L : F →L[ℝ] H := A.toContinuousLinearEquiv.toContinuousLinearMap
  have he := (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  change ‖fderiv ℝ ((L : F → H) ∘ f) x‖ ≤ _
  rw [he]
  apply (L.comp (fderiv ℝ f x)).opNorm_le_bound (norm_nonneg _)
  intro v
  change ‖A (fderiv ℝ f x v)‖ ≤ _
  rw [A.norm_map]
  exact (fderiv ℝ f x).le_opNorm v

run_cmd recordBoundary "BILINEAR_PRODUCT_AND_POSTCOMPOSITION_NORMS"

private theorem covariant_step_norm (p : ℕ) (F : M4 → V p)
    (B : M4 → BField) (Γ : M4 → GField) (z : M4) :
    ‖originalCoverCovariantTensorStep p F B Γ z‖ ≤
      ‖fderiv ℝ F z‖ + ‖originalCoverTensorLower p (B z) (Γ z)‖ * ‖F z‖ := by
  let L : V p →L[ℝ] M4 →L[ℝ] V p := originalCoverTensorLower p (B z) (Γ z)
  let D : M4 →L[ℝ] V p := fderiv ℝ F z
  let un : (M4 →L[ℝ] V p) ≃ₗᵢ[ℝ] V (p+1) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => M4) ASDAdjoint.AdjointModel).symm
  change ‖un (D + L (F z))‖ ≤ ‖D‖ + ‖L‖ * ‖F z‖
  rw [un.norm_map]
  have hL : ‖L (F z)‖ ≤ ‖L‖ * ‖F z‖ := L.le_opNorm (F z)
  calc
    _ ≤ ‖D‖ + ‖L (F z)‖ := norm_add_le D (L (F z))
    _ ≤ _ := add_le_add (le_refl ‖D‖) hL

run_cmd recordBoundary "COVARIANT_STEP_OPERATOR_NORM"

private theorem step_one_derivative_norm (F : M4 → V 0) (B : M4 → BField) (Γ : M4 → GField)
    {z : M4} (hF : DifferentiableAt ℝ F z) (hdF : DifferentiableAt ℝ (fderiv ℝ F) z)
    (hL : DifferentiableAt ℝ (fun x => originalCoverTensorLower 0 (B x) (Γ x)) z) :
    ‖fderiv ℝ (originalCoverCovariantTensorStep 0 F B Γ) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ F) z‖ + ‖originalCoverTensorLower 0 (B z) (Γ z)‖ * ‖fderiv ℝ F z‖
        + ‖fderiv ℝ (fun x => originalCoverTensorLower 0 (B x) (Γ x)) z‖ * ‖F z‖ := by
  let L : M4 → V 0 →L[ℝ] M4 →L[ℝ] V 0 := fun x => originalCoverTensorLower 0 (B x) (Γ x)
  let un : (M4 →L[ℝ] V 0) ≃ₗᵢ[ℝ] V 1 :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => M4) ASDAdjoint.AdjointModel).symm
  let P : M4 → M4 →L[ℝ] V 0 := fun x => L x (F x)
  have hP : DifferentiableAt ℝ P z := hL.clm_apply hF
  have hadd : DifferentiableAt ℝ (fun x => fderiv ℝ F x + P x) z := hdF.add hP
  have hd : fderiv ℝ (fun x => fderiv ℝ F x + P x) z =
      fderiv ℝ (fderiv ℝ F) z + fderiv ℝ P z :=
    (hdF.hasFDerivAt.add hP.hasFDerivAt).fderiv
  have hnorm : ‖fderiv ℝ P z‖ ≤ ‖L z‖ * ‖fderiv ℝ F z‖ + ‖fderiv ℝ L z‖ * ‖F z‖ :=
    clm_deriv_norm L F hL hF
  change ‖fderiv ℝ (fun x => un (fderiv ℝ F x + P x)) z‖ ≤
    ‖fderiv ℝ (fderiv ℝ F) z‖ + ‖L z‖ * ‖fderiv ℝ F z‖ + ‖fderiv ℝ L z‖ * ‖F z‖
  calc
    _ ≤ ‖fderiv ℝ (fun x => fderiv ℝ F x + P x) z‖ := isometry_deriv_norm un _ hadd
    _ ≤ ‖fderiv ℝ (fderiv ℝ F) z‖ + ‖fderiv ℝ P z‖ := by rw [hd]; exact norm_add_le _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ F) z‖ + (‖L z‖ * ‖fderiv ℝ F z‖ + ‖fderiv ℝ L z‖ * ‖F z‖) :=
      add_le_add (le_refl ‖fderiv ℝ (fderiv ℝ F) z‖) hnorm
    _ = _ := (add_assoc _ _ _).symm

end OperatorBounds
run_cmd recordBoundary "ORDINARY_DERIVATIVE_OPERATOR_NORMS"



private theorem compact_three_jet_bound (U Q : Set M4) (hU : IsOpen U)
    (hQ : IsCompact Q) (hQU : Q ⊆ U) (B : M4 → BField) (Γ : M4 → GField)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ∃ L : ℝ, 0 < L ∧ ∀ (F : M4 → V 0), ContDiffOn ℝ ∞ F U → ∀ z ∈ Q, ∀ j : Fin 3,
      ‖originalCoverCovariantTensorJetFamily 0 F B Γ j.val z‖ ≤ L *
        (‖F z‖ + (∑ i : Fin 4, ‖fderiv ℝ F z (dir i)‖) +
          ∑ i : Fin 4, ∑ k : Fin 4, ‖fderiv ℝ (fun x => fderiv ℝ F x (dir k)) z (dir i)‖) := by
  let L₀ := fun z => originalCoverTensorLower 0 (B z) (Γ z)
  let L₁ := fun z => originalCoverTensorLower 1 (B z) (Γ z)
  have hL₀ : ContDiffOn ℝ ∞ L₀ U := original_cover_tensor_lower_smooth 0 U B Γ hB hΓ
  have hL₁ : ContDiffOn ℝ ∞ L₁ U := original_cover_tensor_lower_smooth 1 U B Γ hB hΓ
  have hdL₀ : ContDiffOn ℝ ∞ (fderiv ℝ L₀) U := hL₀.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hcont : ContinuousOn (fun z => ‖L₀ z‖ + ‖L₁ z‖ + ‖fderiv ℝ L₀ z‖) Q :=
    ((hL₀.continuousOn.norm.add hL₁.continuousOn.norm).add hdL₀.continuousOn.norm).mono hQU
  obtain ⟨c,hc⟩ := hQ.bddAbove_image hcont
  let K := max c 0 + 1
  have hK : 0 ≤ K := by positivity
  have hsup (z : M4) (hz : z ∈ Q) :
      ‖L₀ z‖ ≤ K ∧ ‖L₁ z‖ ≤ K ∧ ‖fderiv ℝ L₀ z‖ ≤ K := by
    have hsum := hc ⟨z,hz,rfl⟩
    have hcz : c ≤ K := by dsimp [K]; linarith [le_max_left c 0]
    exact ⟨by linarith [norm_nonneg (L₁ z), norm_nonneg (fderiv ℝ L₀ z)],
      by linarith [norm_nonneg (L₀ z), norm_nonneg (fderiv ℝ L₀ z)],
      by linarith [norm_nonneg (L₀ z), norm_nonneg (L₁ z)]⟩
  let C := 2 + 2*K + K*(1+K)
  have hC : 0 < C := by positivity
  refine ⟨C,hC,?_⟩
  intro F hF z hz j
  have hu := hU.mem_nhds (hQU hz)
  have hf : DifferentiableAt ℝ F z :=
    ((hF z (hQU hz)).contDiffAt hu).differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (((hF.fderiv_of_isOpen (m := ∞) hU (by simp)) z (hQU hz)).contDiffAt hu).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ L₀ z :=
    ((hL₀ z (hQU hz)).contDiffAt hu).differentiableAt (by simp)
  obtain ⟨h0,h1,hd0⟩ := hsup z hz
  let W := ‖F z‖ + (∑ i : Fin 4, ‖fderiv ℝ F z (dir i)‖) +
    ∑ i : Fin 4, ∑ k : Fin 4, ‖fderiv ℝ (fun x => fderiv ℝ F x (dir k)) z (dir i)‖
  have hcoords1 : 0 ≤ ∑ i : Fin 4, ‖fderiv ℝ F z (dir i)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcoords2 : 0 ≤ ∑ i : Fin 4, ∑ k : Fin 4,
      ‖fderiv ℝ (fun x => fderiv ℝ F x (dir k)) z (dir i)‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hW0 : ‖F z‖ ≤ W := by dsimp [W]; linarith
  have hW1 : ‖fderiv ℝ F z‖ ≤ W :=
    (clm_norm_le_coords _).trans (by dsimp [W]; linarith [norm_nonneg (F z)])
  have hW2 : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ W :=
    (clm_second_norm_le_coords F hdf).trans (by dsimp [W]; linarith [norm_nonneg (F z)])
  have hW : 0 ≤ W := (norm_nonneg _).trans hW0
  let F₁ := originalCoverCovariantTensorStep 0 F B Γ
  have hF₁ : ‖F₁ z‖ ≤ (1+K)*W := by
    calc
      _ ≤ ‖fderiv ℝ F z‖ + ‖L₀ z‖ * ‖F z‖ := covariant_step_norm 0 F B Γ z
      _ ≤ W + K*W := add_le_add hW1
        (mul_le_mul h0 hW0 (norm_nonneg _) hK)
      _ = _ := by ring
  have hD₁ : ‖fderiv ℝ F₁ z‖ ≤ (1+2*K)*W := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ F) z‖ + ‖L₀ z‖ * ‖fderiv ℝ F z‖
          + ‖fderiv ℝ L₀ z‖ * ‖F z‖ := step_one_derivative_norm F B Γ hf hdf hl
      _ ≤ W + K*W + K*W := add_le_add
        (add_le_add hW2 (mul_le_mul h0 hW1 (norm_nonneg _) hK))
        (mul_le_mul hd0 hW0 (norm_nonneg _) hK)
      _ = _ := by ring
  have hF₂ : ‖originalCoverCovariantTensorStep 1 F₁ B Γ z‖ ≤ C * W := by
    calc
      _ ≤ ‖fderiv ℝ F₁ z‖ + ‖L₁ z‖*‖F₁ z‖ := covariant_step_norm 1 F₁ B Γ z
      _ ≤ (1+2*K)*W + K*((1+K)*W) :=
        add_le_add hD₁ (mul_le_mul h1 hF₁ (norm_nonneg _) hK)
      _ ≤ C*W := by dsimp [C]; nlinarith only [hW]
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hK (show 0 ≤ 1+K by positivity)]
  have hCK : 1+K ≤ C := by dsimp [C]; nlinarith [mul_nonneg hK (show 0 ≤ 1+K by positivity)]
  fin_cases j
  · change ‖F z‖ ≤ C*W
    exact hW0.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 hW)
  · change ‖F₁ z‖ ≤ C*W
    exact hF₁.trans (mul_le_mul_of_nonneg_right hCK hW)
  · exact hF₂

run_cmd recordBoundary "COMPACT_LOWER_AND_SECOND_JET_ESTIMATES"


open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent

private theorem actual_native_norm_from_cover
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    let P := ASDGeometry.Complement S.completion;
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    ∀ (s : Completion.Surface disk) (gc : SmoothMetric (n := 4) (Model 4)),
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (u v : Model 4),
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
          (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
          (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v)) →
    ∀ (p : ℕ) (Q : Set (Model 4)), IsCompact Q →
    ∃ M : ℝ, 0 < M ∧
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p) (F : Model 4 → OriginalCoverTensorSpace p),
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart, z.val ∈ Q →
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              ASDDomains.coefficientBasis (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))‖ ≤
            M * ‖F z.val‖ := by
  dsimp only
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro s gc hgc p Q hQ
  obtain ⟨A,hA,hAb⟩ := original_full_axis_metric_unit_coordinates_bounded_on_compact gc Q hQ
  have ht := same_original_normal_cover_tangent_equiv S.completion ν S.metricData hS.metric s
  rw [← hS.atlasReduction.1 s] at ht
  let d : ℝ := Fintype.card (Fin p → Fin 4)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  have hd1 : 1 ≤ d := by dsimp [d]; exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos (α := Fin p → Fin 4)))
  refine ⟨d*A^p,mul_pos hd (pow_pos hA p),?_⟩
  intro T F hF z hz
  obtain ⟨e,he⟩ := ht z
  let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z
  let bE := CFCMetricReadout.originalMetricONB S.metricData.metric q
  let u : Fin 4 → Model 4 := fun i => e.symm (toNative S.metricData.metric q (bE i))
  have huval (i : Fin 4) : ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (u i) =
      toNative S.metricData.metric q (bE i) := by
    rw [← he]
    exact e.apply_symm_apply _
  have hu (i : Fin 4) : ‖u i‖ ≤ A := by
    apply hAb z.val hz (u i)
    rw [hgc z (u i) (u i),huval i]
    change S.metricData.metric.tensor q (bE i).val (bE i).val ≤ 1
    rw [← PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g]
    simp only [bE.norm_eq_one,one_pow,le_refl]
  let Tp := physicalTensor S.metricData.metric q (T q)
  have hterm (a : Fin p → Fin 4) : ‖Tp (fun j => bE (a j))‖ ≤ ‖F z.val‖ * A^p := by
    have hread := congrArg (fun y => ‖y‖) (hF z (fun j => u (a j)))
    rw [(S.atlas.charts s).fiberIsometry z |>.norm_map] at hread
    simp_rw [huval] at hread
    have heq : ‖Tp (fun j => bE (a j))‖ = ‖F z.val (fun j => u (a j))‖ := by
      simpa only [Tp,physicalTensor_apply,toNative_apply] using hread.symm
    rw [heq]
    apply ((F z.val).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      (∏ j : Fin p, ‖u (a j)‖) ≤ ∏ _j : Fin p, A :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hu (a j))
      _ = A^p := by simp
  let R := ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)‖
  have hR : R^2 ≤ d * (‖F z.val‖ * A^p)^2 := by
    rw [CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis bE (T q)]
    calc
      (∑ a : Fin p → Fin 4, ‖Tp (fun j => bE (a j))‖^2) ≤
          ∑ _a : Fin p → Fin 4, (‖F z.val‖ * A^p)^2 := by
        apply Finset.sum_le_sum
        intro a _
        exact pow_le_pow_left₀ (norm_nonneg _) (hterm a) 2
      _ = d * (‖F z.val‖ * A^p)^2 := by simp [d]
  have hsq : R^2 ≤ ((d*A^p)*‖F z.val‖)^2 := by
    apply hR.trans
    calc
      d * (‖F z.val‖ * A^p)^2 ≤ d^2 * (‖F z.val‖ * A^p)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]) (sq_nonneg _)
      _ = ((d*A^p)*‖F z.val‖)^2 := by ring
  have hn : 0 ≤ (d*A^p)*‖F z.val‖ := mul_nonneg (mul_nonneg hd.le (pow_nonneg hA.le p)) (norm_nonneg _)
  change R ≤ (d*A^p)*‖F z.val‖
  nlinarith [norm_nonneg (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q))]

run_cmd recordBoundary "SAME_PHYSICAL_METRIC_FRAME_INVERSE_AND_CFC"


set_option linter.unusedVariables false in
theorem actual_full_axis_scalar_cover_controls_the_same_three_physical_jets_on_compacts :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U →
    ∃ A : ℝ, 0 < A ∧
      ∀ (T : ASDAdjoint.CovariantTensor E 0)
        (θ : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ASDAdjoint.AdjointModel),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
          θ z.val v = C.fiberIsometry z
            (T (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
        ∀ (j : Fin 3) (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ Q →
          ‖CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j.val
            (ASDAdjoint.coverPoint ν C.chart z)‖ ≤ A *
            (‖θ z.val‖ + (∑ i : Fin 4, ‖fderiv ℝ θ z.val (dir i)‖) +
              ∑ i : Fin 4, ∑ k : Fin 4,
                ‖fderiv ℝ (fun x => fderiv ℝ θ x (dir k)) z.val (dir i)‖)
 := by
  classical
  intro K disk ν omega S
  dsimp only
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro hS s Q hQ hQU
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource S.completion ν C.chart
  obtain ⟨B,gc,hB,hmetric,hfamily⟩ :=
    same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  let Γ := originalCoverChristoffelLinear gc
  obtain ⟨L,hL,hLbound⟩ := compact_three_jet_bound U Q C.uniformizing_open hQ hQU B Γ
    hB.1 (original_cover_christoffel_linear_smooth gc).contDiffOn
  have hex (j : Fin 3) := actual_native_norm_from_cover S hS s gc hmetric
    (CovariantSobolev.tensorRank 0 j.val) Q hQ
  choose M hM hMbound using hex
  let Mtot := ∑ j : Fin 3, M j
  have hle (j : Fin 3) : M j ≤ Mtot :=
    Finset.single_le_sum (fun i _ => (hM i).le) (Finset.mem_univ j)
  have hMtot : 0 < Mtot := (hM 0).trans_le (hle 0)
  refine ⟨Mtot*L, mul_pos hMtot hL, ?_⟩
  intro T θ hT hθ hread j z hz
  let q := ASDAdjoint.coverPoint ν C.chart z
  let Tj := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hT j.val
  let F := originalCoverCovariantTensorJetFamily 0 θ B Γ j.val
  have hreads := (hfamily 0 T hT θ hθ hread).2 j.val
  have hCFC := hMbound j Tj F hreads z hz
  have heq : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j.val q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (Tj q) := by
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    ext a
    simp only [CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
    have he := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)
      (fun i => CovariantSobolev.metricFrame S.metricData.metric q (a.1 i))
    rw [← he]
  rw [heq]
  have hLθ := hLbound θ hθ z.val hz j
  calc
    _ ≤ M j * ‖F z.val‖ := hCFC
    _ ≤ Mtot * ‖F z.val‖ := mul_le_mul_of_nonneg_right (hle j) (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLθ hMtot.le

run_cmd recordBoundary "ORIGINAL_PUBLIC_WEIGHTED_JET_BOUND"
#print axioms actual_full_axis_scalar_cover_controls_the_same_three_physical_jets_on_compacts
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullCoverH2ControlsTheActualPhysicalJets
