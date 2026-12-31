import KnotHolonomy.ProofExecution20261113.S4RadialParallelGaugeCurvatureJet
import KnotHolonomy.ProofExecution20261113.S4LiteralRadialCoefficientReduction

noncomputable section
open Set Function Filter MeasureTheory Module KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Interval BigOperators ContDiff Pointwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.S4ActualRadialNormalJetCoefficientAssembly


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B747:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5f356903dbe2_B747_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_AND_EXACT_RADIAL_ASSEMBLY_BEGIN"

set_option linter.unusedVariables false in
theorem assemble_the_same_actual_radial_normal_coefficients :
let Z := E4 × E4;
let F₈ := EuclideanSpace ℂ (Fin 8);
let M₈ := F₈ →L[ℂ] F₈;
∀ (r : ℝ) (Y : Set E4) (hr : 0 < r) (hY : IsOpen Y)
    (Γ : Fin 4 → Z → M₈) (Rpar : Z → M₈) (aN : Z → ℝ)
    (giN : Fin 4 → Fin 4 → Z → ℝ) (lcN : Fin 4 → Fin 4 → Fin 4 → Z → ℝ)
    (Vpot : Z → M₈) (Pnorm Psharp : (Z → M₈) → Z → M₈)
    (U : ℕ → Z → M₈),
    let Ω := Metric.ball (0 : E4) r ×ˢ Y
    let bN := S4StereographicMetric.basis
    let dR := fun (i : Fin 4) (f : Z → ℝ) (z : Z) => fderiv ℝ f z (bN i, (0 : E4))
    (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) →
    (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) →
    ContDiffOn ℝ ∞ Rpar Ω →
    (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧
      Rpar z * (Rpar z).adjoint = (1 : M₈) ∧
      fderiv ℝ Rpar z (z.1, (0 : E4)) = -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) →
    (∀ y ∈ Y, Rpar (0,y) = (1 : M₈)) →
    (∀ j, ContDiffOn ℝ ∞ (U j) Ω) →
    (∀ z : Z, U 0 z = aN z • Rpar z) →
    (∀ j (z : Z), U (j + 1) z = aN z • (Rpar z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
      ((Rpar (s • z.1,z.2)).adjoint *
        (((aN (s • z.1,z.2))⁻¹ : ℝ) • Pnorm (U j) (s • z.1,z.2)))))) →
    (∀ f g : Z → M₈, EqOn f g Ω → EqOn (Psharp f) (Psharp g) Ω) →
    (∀ j, Psharp (U j) = Pnorm (U j)) →
    ContDiffOn ℝ ∞ aN Ω → (∀ z ∈ Ω, aN z ≠ 0) →
    (∀ i j, ContDiffOn ℝ ∞ (giN i j) Ω) →
    (∀ k i j, ContDiffOn ℝ ∞ (lcN k i j) Ω) →
    (∀ y ∈ Y, aN (0,y) = 1 ∧ (∀ i, dR i aN (0,y) = 0) ∧
      (∑ i : Fin 4, dR i (dR i aN) (0,y)) = 2 ∧
      (∀ i j, giN i j (0,y) = if i = j then 1 else 0) ∧
      (∀ k i j, lcN k i j (0,y) = 0)) →
    let nabla := fun (i : Fin 4) (f : Z → M₈) (z : Z) =>
      fderiv ℝ f z (bN i, (0 : E4)) + Γ i z * f z
    (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ∀ z ∈ Ω,
      Psharp Q z = -(∑ i : Fin 4, ∑ j : Fin 4, giN i j z •
        (nabla i (nabla j Q) z - ∑ k : Fin 4, lcN k i j z • nabla k Q z)) + Vpot z * Q z) →

    let d := fun (i : Fin 4) (Q : Z → M₈) (z : Z) =>
      fderiv ℝ Q z (bN i, (0 : E4))
    let Ar := fun (i : Fin 4) (z : Z) =>
      (Rpar z).adjoint * (d i Rpar z + Γ i z * Rpar z)
    let Ωcurv := fun (Λ : Fin 4 → Z → M₈) (i j : Fin 4) (z : Z) =>
      d i (Λ j) z - d j (Λ i) z + Λ i z * Λ j z - Λ j z * Λ i z
    let Vr := fun (z : Z) => (Rpar z).adjoint * Vpot z * Rpar z
    let Wrad := fun (j : ℕ) (z : Z) => (Rpar z).adjoint * U j z
    let qrad := fun z : Z => (aN z)⁻¹ *
      (∑ i : Fin 4, ∑ j : Fin 4, giN i j z *
        (dR i (dR j aN) z - ∑ k : Fin 4, lcN k i j z * dR k aN z))
    let Lrad := fun z : Z =>
      ∑ i : Fin 4, ∑ j : Fin 4, giN i j z •
        (d i (Ar j) z + ((aN z)⁻¹ * dR i aN z) • Ar j z +
          ((aN z)⁻¹ * dR j aN z) • Ar i z -
          ∑ k : Fin 4, lcN k i j z • Ar k z)
    let Qrad := fun z : Z => ∑ i : Fin 4, ∑ j : Fin 4, giN i j z • (Ar i z * Ar j z)
    let frad := fun z : Z => qrad z • (1 : M₈) + Lrad z + Qrad z - Vr z
    ContDiffOn ℝ ∞ aN Ω ∧
    (∀ z ∈ Ω, aN z ≠ 0) ∧
    (∀ i j, ContDiffOn ℝ ∞ (giN i j) Ω) ∧
    (∀ k i j, ContDiffOn ℝ ∞ (lcN k i j) Ω) ∧
    (∀ i, ContDiffOn ℝ ∞ (Ar i) Ω) ∧
    (∀ i z, z ∈ Ω → (Ar i z).adjoint = -(Ar i z)) ∧
    (∀ z ∈ Ω, (∑ i : Fin 4, z.1 i • Ar i z) = (0 : M₈)) ∧
    (∀ i j z, z ∈ Ω → Ωcurv Ar i j z = (Rpar z).adjoint * Ωcurv Γ i j z * Rpar z) ∧
    (∀ y ∈ Y,
      aN (0,y) = 1 ∧ (∀ i, dR i aN (0,y) = 0) ∧
      (∑ i : Fin 4, dR i (dR i aN) (0,y)) = 2 ∧
      (∀ i j, giN i j (0,y) = if i = j then 1 else 0) ∧
      (∀ k i j, lcN k i j (0,y) = 0) ∧
      (∀ i, Ar i (0,y) = (0 : M₈)) ∧
      (∀ i j, d i (Ar j) (0,y) = (1 / 2 : ℝ) • Ωcurv Γ i j (0,y)) ∧
      (∑ i : Fin 4, d i (Ar i) (0,y)) = 0) ∧
    (∀ z ∈ Ω, Wrad 0 z = aN z • (1 : M₈) ∧
      Wrad 1 z = aN z • ∫ s in (0 : ℝ)..1, frad (s • z.1,z.2)) ∧
    (∀ y ∈ Y, qrad (0,y) = 2 ∧ Lrad (0,y) = (0 : M₈) ∧
      Wrad 1 (0,y) = (2 : ℝ) • (1 : M₈) - Vpot (0,y) ∧
      Wrad 2 (0,y) = (1/2 : ℝ) • (∑ i : Fin 4, d i (d i (Wrad 1)) (0,y)) -
        (1/2 : ℝ) • (Vpot (0,y) * Wrad 1 (0,y))) := by
  intro Z F₈ M₈ r Y hr hY Γ Rpar aN giN lcN Vpot Pnorm Psharp U Ω bN dR hΓ hSkew hR hRvalues hRcenter hU hUzero hUrec hLocal hSame
    hDensity hNonzero hInverse hChristoffel hCenter nabla hOperator d Ar Ωcurv Vr Wrad qrad Lrad Qrad frad
  obtain ⟨hAr, hArSkew, hArRadial, hCurvature, hArCenter, hConjugate⟩ :=
    S4RadialParallelGaugeCurvatureJet.the_actual_parallel_frame_conjugates_the_normal_connection_and_reads_its_curvature_jet
      r Y hr hY Γ Rpar hΓ hSkew hR hRvalues hRcenter
  have hRecurrence (j : ℕ) (z : Z) : U (j + 1) z = aN z • (Rpar z *
      (-∫ s in (0 : ℝ)..1, (s ^ j) • ((Rpar (s • z.1,z.2)).adjoint *
        (((aN (s • z.1,z.2))⁻¹ : ℝ) • Psharp (U j) (s • z.1,z.2))))) := by
    rw [hSame j]
    exact hUrec j z
  have hCenterRadial (y : E4) (hy : y ∈ Y) :
      aN (0,y) = 1 ∧ (∀ i, dR i aN (0,y) = 0) ∧
      (∑ i : Fin 4, dR i (dR i aN) (0,y)) = 2 ∧
      (∀ i j, giN i j (0,y) = if i = j then 1 else 0) ∧
      (∀ k i j, lcN k i j (0,y) = 0) ∧
      (∀ i, Ar i (0,y) = (0 : M₈)) ∧ (∑ i : Fin 4, d i (Ar i) (0,y)) = 0 := by
    obtain ⟨ha, hda, hd2a, hg, hLC⟩ := hCenter y hy
    obtain ⟨hAr0, _, hArTrace⟩ := hArCenter y hy
    exact ⟨ha, hda, hd2a, hg, hLC, hAr0, hArTrace⟩
  have hConjugateOperator (f : Z → M₈) (hf : ContDiffOn ℝ ∞ f Ω) :
      let nablaR := fun (i : Fin 4) (Q : Z → M₈) (z : Z) => d i Q z + Ar i z * Q z
      ∀ z ∈ Ω,
        (Rpar z).adjoint * Psharp (fun w => Rpar w * f w) z =
          -(∑ i : Fin 4, ∑ j : Fin 4, giN i j z •
            (nablaR i (nablaR j f) z - ∑ k : Fin 4, lcN k i j z • nablaR k f z)) + Vr z * f z := by
    intro nablaR z hz
    have hProduct : ContDiffOn ℝ ∞ (fun w => Rpar w * f w) Ω := hR.mul hf
    rw [hOperator _ hProduct z hz]
    exact (hConjugate f hf).2.2 giN lcN Vpot z hz
  obtain ⟨hIntegral, hValues⟩ :=
    S4LiteralRadialCoefficientReduction.the_actual_normal_operator_reduces_the_same_first_and_second_radial_coefficients
      r Y hr hY Rpar aN Ar giN lcN Vr Psharp U hR hDensity hAr
      (fun z hz => ⟨hNonzero z hz, (hRvalues z hz).1, (hRvalues z hz).2.1⟩)
      hCenterRadial hU hLocal hConjugateOperator hUzero hRecurrence
  refine ⟨hDensity, hNonzero, hInverse, hChristoffel, hAr, hArSkew, hArRadial, hCurvature,
    ?_, hIntegral, ?_⟩
  · intro y hy
    obtain ⟨ha, hda, hd2a, hg, hLC⟩ := hCenter y hy
    obtain ⟨hAr0, hArJet, hArTrace⟩ := hArCenter y hy
    exact ⟨ha, hda, hd2a, hg, hLC, hAr0, hArJet, hArTrace⟩
  · intro y hy
    have hVr : Vr (0,y) = Vpot (0,y) := by
      change (Rpar (0,y)).adjoint * Vpot (0,y) * Rpar (0,y) = Vpot (0,y)
      rw [hRcenter y hy, ContinuousLinearMap.adjoint_one, one_mul, mul_one]
    obtain ⟨hq, hL, hWone, hWtwo⟩ := hValues y hy
    exact ⟨hq, hL, hWone.trans (congrArg ((2 : ℝ) • (1 : M₈) - ·) hVr),
      hWtwo.trans (by rw [hVr])⟩

run_cmd recordBoundary "RADIAL_CONJUGATION_AND_ACTUAL_COEFFICIENTS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualRadialNormalJetCoefficientAssembly
