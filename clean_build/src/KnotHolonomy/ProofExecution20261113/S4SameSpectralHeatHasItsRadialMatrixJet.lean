import KnotHolonomy.ProofExecution20261113.S4SameSpectralHeatRadialCurvatureCoefficients
import KnotHolonomy.ProofExecution20261113.S4SameLocalRadialCoefficientMatrixJet

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Manifold ContDiff NNReal TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameSpectralHeatHasItsRadialMatrixJet

universe u v

private abbrev Z := E4 × E4
private abbrev F₈ := EuclideanSpace ℂ (Fin 8)
private abbrev M₈ := F₈ →L[ℂ] F₈

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B751:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1136fd7e4fae_B751_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

set_option linter.unusedTactic false in
private theorem attach_radial_matrix_jet
    (r : ℝ) (Y : Set E4) (hr : 0 < r) (hY : IsOpen Y)
    (Γ : Fin 4 → Z → M₈) (Rpar : Z → M₈) (U : ℕ → Z → M₈)
    (Vpot : Z → M₈) (aN : Z → ℝ)
    (giN : Fin 4 → Fin 4 → Z → ℝ) (lcN : Fin 4 → Fin 4 → Fin 4 → Z → ℝ)
    (hRpar : ContDiffOn ℝ ∞ Rpar (Metric.ball (0 : E4) r ×ˢ Y))
    (hRparDiagonal : ∀ y ∈ Y, Rpar (0,y) = (1 : M₈))
    (hU₁ : ContDiffOn ℝ ∞ (U 1) (Metric.ball (0 : E4) r ×ˢ Y))
    (hVpot : ContDiffOn ℝ ∞ Vpot (Metric.ball (0 : E4) r ×ˢ Y)) :
    let Ω := Metric.ball (0 : E4) r ×ˢ Y
    let bN := S4StereographicMetric.basis
    let dR := fun (i : Fin 4) (f : Z → ℝ) (z : Z) => fderiv ℝ f z (bN i, (0 : E4))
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
    (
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
          (1/2 : ℝ) • (Vpot (0,y) * Wrad 1 (0,y)))) →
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
        (1/2 : ℝ) • (Vpot (0,y) * Wrad 1 (0,y))) ∧
    let I := (Fin 2 ⊕ Fin 2) × Fin 2
    let MM := Matrix I I ℂ
    ∀ (bMat : Basis I ℂ F₈),
      let readMat := fun (T : M₈) => LinearMap.toMatrixAlgEquiv bMat T.toLinearMap
      let dLap := fun (T : Z → M₈) (z : Z) => ∑ i : Fin 4, d i (d i T) z
      let OmegaMat := fun (i j : Fin 4) (z : Z) => readMat (Ωcurv Γ i j z)
      let cScal := fun z : Z => 2 + (1/6 : ℝ) * (∑ i : Fin 4, dR i (dR i qrad) z)
      ContDiffOn ℝ ∞ qrad Ω ∧ ContDiffOn ℝ ∞ Lrad Ω ∧
      ∀ y ∈ Y,
        readMat (U 0 (0,y)) = (1 : MM) ∧
        readMat (U 1 (0,y)) = (2 : ℝ) • (1 : MM) - readMat (Vpot (0,y)) ∧
        readMat (dLap Qrad (0,y)) = (1/2 : ℝ) •
          (∑ i : Fin 4, ∑ j : Fin 4, OmegaMat i j (0,y) * OmegaMat i j (0,y)) ∧
        readMat (U 2 (0,y)) =
          (1/2 : ℝ) • (readMat (Vpot (0,y)) * readMat (Vpot (0,y))) -
          (2 : ℝ) • readMat (Vpot (0,y)) -
          (1/6 : ℝ) • readMat (dLap Vr (0,y)) +
          (1/12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, OmegaMat i j (0,y) * OmegaMat i j (0,y)) +
          cScal (0,y) • (1 : MM) + (1/6 : ℝ) • readMat (dLap Lrad (0,y)) := by
  intro Ω bN dR d Ar Ωcurv Vr Wrad qrad Lrad Qrad frad hJets
  rcases hJets with ⟨ha, haPos, hgi, hlc, hAr, hArSkew, hRad, hCov, hCentre, hTransport, hValues⟩
  refine ⟨ha, haPos, hgi, hlc, hAr, hArSkew, hRad, hCov, hCentre, hTransport, hValues, ?_⟩
  intro I MM bMat readMat dLap OmegaMat cScal
  let adjointR : M₈ →L[ℝ] M₈ := (starL' ℝ : M₈ ≃L[ℝ] M₈).toContinuousLinearMap
  have hAdjoint : ContDiffOn ℝ ∞ (fun z => (Rpar z).adjoint) (Metric.ball (0 : E4) r ×ˢ Y) :=
    adjointR.contDiff.comp_contDiffOn hRpar
  have hVr : ContDiffOn ℝ ∞ Vr (Metric.ball (0 : E4) r ×ˢ Y) :=
    (hAdjoint.mul hVpot).mul hRpar
  have hWrad : ContDiffOn ℝ ∞ (Wrad 1) (Metric.ball (0 : E4) r ×ˢ Y) :=
    hAdjoint.mul hU₁
  have hVrAtCentre (y : E4) (hy : y ∈ Y) : Vr (0,y) = Vpot (0,y) := by
    change (Rpar (0,y)).adjoint * Vpot (0,y) * Rpar (0,y) = _
    rw [hRparDiagonal y hy, ContinuousLinearMap.adjoint_one, one_mul, mul_one]
  have hWradAtCentre (j : ℕ) (y : E4) (hy : y ∈ Y) : Wrad j (0,y) = U j (0,y) := by
    change (Rpar (0,y)).adjoint * U j (0,y) = _
    rw [hRparDiagonal y hy, ContinuousLinearMap.adjoint_one, one_mul]
  run_tac do liftM (recordBoundary "ACTUAL_B717_LOCAL_ARGUMENTS_READY")
  have hMatrix :=
    S4SameLocalRadialCoefficientMatrixJet.the_local_actual_radial_second_coefficient_has_the_same_matrix_jet
      r Y hr hY bMat aN Ar giN lcN Vr Wrad ha hgi hlc hAr hVr hWrad haPos hTransport
      (fun y hy => by
        obtain ⟨hA0, hA1, hA2, hG0, _, hAr0, _, _⟩ := hCentre y hy
        obtain ⟨hq, hL, hW1, hW2⟩ := hValues y hy
        rw [← hVrAtCentre y hy] at hW1 hW2
        exact ⟨hA0, hA1, hA2, hG0, hAr0, hq, hL, hW1, hW2⟩)
  run_tac do liftM (recordBoundary "ACTUAL_B717_MATRIX_JET_LINKED")
  refine ⟨hMatrix.1, hMatrix.2.1, ?_⟩
  intro y hy
  have hTwice (i j : Fin 4) : (2 : ℝ) • d i (Ar j) (0,y) = Ωcurv Γ i j (0,y) := by
    rw [(hCentre y hy).2.2.2.2.2.2.1 i j, smul_smul]
    norm_num
  have hReadTwice (i j : Fin 4) :
      readMat ((2 : ℝ) • d i (Ar j) (0,y)) = OmegaMat i j (0,y) :=
    congrArg readMat (hTwice i j)
  obtain ⟨hZero, hOne, hQuadratic, hTwo⟩ := hMatrix.2.2 y hy
  change readMat (Wrad 0 (0,y)) = (1 : MM) at hZero
  change readMat (Wrad 1 (0,y)) = (2 : ℝ) • (1 : MM) - readMat (Vr (0,y)) at hOne
  change readMat (dLap Qrad (0,y)) = (1/2 : ℝ) •
    (∑ i : Fin 4, ∑ j : Fin 4,
      readMat ((2 : ℝ) • d i (Ar j) (0,y)) * readMat ((2 : ℝ) • d i (Ar j) (0,y))) at hQuadratic
  change readMat (Wrad 2 (0,y)) =
    (1/2 : ℝ) • (readMat (Vr (0,y)) * readMat (Vr (0,y))) -
    (2 : ℝ) • readMat (Vr (0,y)) - (1/6 : ℝ) • readMat (dLap Vr (0,y)) +
    (1/12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4,
      readMat ((2 : ℝ) • d i (Ar j) (0,y)) * readMat ((2 : ℝ) • d i (Ar j) (0,y))) +
    cScal (0,y) • (1 : MM) + (1/6 : ℝ) • readMat (dLap Lrad (0,y)) at hTwo
  rw [hWradAtCentre 0 y hy] at hZero
  rw [hWradAtCentre 1 y hy, hVrAtCentre y hy] at hOne
  rw [hWradAtCentre 2 y hy, hVrAtCentre y hy] at hTwo
  simp only [hReadTwice] at hQuadratic hTwo
  exact ⟨hZero, hOne, hQuadratic, hTwo⟩


private theorem retain_potential_with_radial_matrix_jet {X : Type*}
    {A B C D E : X → Prop}
    (source : ∃ x, A x ∧ B x ∧ C x ∧ D x)
    (extend : ∀ x, A x → D x → E x) :
    ∃ x, A x ∧ B x ∧ C x ∧ E x := by
  obtain ⟨x, hA, hB, hC, hD⟩ := source
  exact ⟨x, hA, hB, hC, extend x hA hD⟩

run_cmd recordBoundary "LOCAL_MATRIX_JET_KERNEL_CHECKED"

run_cmd recordBoundary "ORIGINAL_LITERAL_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_spectral_heat_has_its_exact_radial_matrix_jet :
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
  letI : BorelSpace S4 := S4RoundVolume.borelSpace;
  let μ := S4RoundVolume.roundVolume;
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  let RP := S4NativeRoundL2Quotient.RoundL2Raw VP;
  let RM := S4NativeRoundL2Quotient.RoundL2Raw VM;
  let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
  let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
  let qP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
  let qM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
  ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
    letI : NormedAddCommGroup SP := gSP;
    letI : NormedAddCommGroup SM := gSM;
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
      letI : InnerProductSpace ℂ SP := iSP;
      letI : InnerProductSpace ℂ SM := iSM;
      ∀ (completeSP : CompleteSpace SP) (completeSM : CompleteSpace SM),
      letI : CompleteSpace SP := completeSP;
      letI : CompleteSpace SM := completeSM;
      ∀ (n : ℕ),
      let C := EuclideanSpace ℂ (Fin n);
      let Famb := EuclideanSpace ℂ (Fin (n+n));
      let H := WithLp 2 (SP × SM);
      ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
        (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
        (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] Famb) (J : H →ₗᵢ[ℂ] Lp Famb 2 μ)
        (P : S4 → Famb →L[ℂ] Famb),
        (∀ p (z : VP p), JP p (IP p z) = z) →
        (∀ p (z : VM p), JM p (IM p z) = z) →
        (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) =
          Xi (WithLp.toLp 2 (IP p (JP p y), IM p (JM p z)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
          (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
          (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 × C => Bundle.TotalSpace.mk' TensorModel q.1 (JP q.1 q.2)) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 × C => Bundle.TotalSpace.mk' TensorModel q.1 (JM q.1 q.2)) →
        (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qP s,qM t) : H) p) =ᵐ[μ]
          fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p),IM p (t.1 p)))) →
        ∀ (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP) (D D₂ : H →ₗ.[ℂ] H),
          (∀ x y : H, (x,y) ∈ D.graph ↔
            ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
            ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) →
          (∀ x y : H, (x,y) ∈ D₂.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) →
          (∀ σ : (p : S4) → VP p,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            ∃ (r : RP) (t : RM), (∀ p : S4, r.1 p = σ p) ∧
              (qP r,qM t) ∈ TP.graph ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A σ p)) →
          (∀ σ : (p : S4) → VM p,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            ∃ (r : RM) (t : RP), (∀ p : S4, r.1 p = σ p) ∧
              (qM r,qP t) ∈ TM.graph ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A σ p)) →
        let readP := fun (f : S4 → Famb) (p : S4) => JP p (WithLp.ofLp (Xi.symm (f p))).1;
        let readM := fun (f : S4 → Famb) (p : S4) => JM p (WithLp.ofLp (Xi.symm (f p))).2;
        let Dnat := fun (f : S4 → Famb) (p : S4) =>
          Xi (WithLp.toLp 2
            (IP p (S4TwistedDirac.diracMinus E A (readM f) p),
             IM p (S4TwistedDirac.diracPlus E A (readP f) p)));
        let band := Ioc (0 : ℝ) 1;
        let M := Famb →L[ℂ] Famb;
        let Ker := ℝ → S4 × S4 → M;
        let joint := fun (K : Ker) =>
          ContinuousOn (fun q : ℝ × (S4 × S4) => K q.1 q.2) {q | q.1 ∈ band};
        let projected := fun (K : Ker) =>
          ∀ t ∈ band, ∀ x y : S4, (P x).comp (K t (x,y)) = K t (x,y) ∧
            (K t (x,y)).comp (P y) = K t (x,y);
        let angle := fun (w : S4 × S4) => InnerProductGeometry.angle (w.2 : E5) (w.1 : E5);
        let gauss := fun (t : ℝ) (w : S4 × S4) =>
          ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(angle w ^ 2) / (4 * t));
      ∀ (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP)
        (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (cM : Continuous PM)
        (bM : ∀ p y, ‖PM p y‖ ≤ ‖y‖),
      (∀ p z, PP p z = IP p (JP p z)) → (∀ p z, PM p z = IM p (JM p z)) →
      let QP := S4RoundL2Projection.roundL2FieldOperator n PP cP bP;
      let QM := S4RoundL2Projection.roundL2FieldOperator n PM cM bM;
      ∀ (eP : SP ≃ LinearMap.range QP.toLinearMap)
        (eM : SM ≃ LinearMap.range QM.toLinearMap)
        (LP : SP →ₗᵢ[ℂ] Lp C 2 μ) (LM : SM →ₗᵢ[ℂ] Lp C 2 μ),
      (∀ x, LP x = (eP x : Lp C 2 μ)) → (∀ x, LM x = (eM x : Lp C 2 μ)) →
      (∀ x : H, (fun p : S4 => J x p) =ᵐ[μ]
        fun p : S4 => Xi (WithLp.toLp 2 (LP (WithLp.ofLp x).1 p,LM (WithLp.ofLp x).2 p))) →
      (∀ x : S4, (P x).adjoint = P x ∧ (P x).comp (P x) = P x) →
      (∀ p : S4, Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)) →
      ∀ (ι : Type v) [Countable ι] (eig : HilbertBasis ι ℂ H) (ev : ι → ℝ)
        (e : ι → ContinuousMap S4 Famb) (T : ℝ≥0 → H →L[ℂ] H),
      (∀ i, (fun p : S4 => J (eig i) p) =ᵐ[μ] e i) →
      (∀ i x, P x (e i x) = e i x) →
      (∀ x y : H, (x,y) ∈ D₂.graph → ∀ i : ι,
        eig.repr y i = (ev i : ℂ) ^ 2 * eig.repr x i) →
      (∀ a : ℝ≥0, ‖T a‖ ≤ 1) →
      (∀ (a : ℝ≥0) (x : H) (i : ι), eig.repr (T a x) i =
        (Real.exp (-(a : ℝ) * (ev i) ^ 2) : ℂ) * eig.repr x i) →
      ∀ (Ccount Aeval : ℝ) (porder : ℕ), 0 ≤ Ccount → 0 ≤ Aeval →
      (∀ N : ℕ, Set.Finite {i : ι | |ev i| ≤ (N : ℝ)} ∧
        ((Set.ncard {i : ι | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ Ccount * ((N : ℝ) + 1) ^ 4) →
      (∀ i p, ‖e i p‖ ≤ Aeval * (1 + |ev i|) ^ porder) →
      let Heat : Ker := fun (t : ℝ) (w : S4 × S4) =>
        ∑' i, (Real.exp (-t * (ev i) ^ 2) : ℂ) • (innerSL ℂ (e i w.2)).smulRight (e i w.1);
      ∀ (m : ℕ), 0 < m →
        let Camb := C;
        let XiAmb := Xi;
        let jointPos := fun (Q : Ker) =>
          ContinuousOn (fun z : ℝ × (S4 × S4) => Q z.1 z.2) {z | 0 < z.1};
        ∃ (k : ℕ) (a : ℝ) (ρ : Fin k → S4 → ℝ)
          (Uloc : Fin k → ℕ → S4 × S4 → M) (R : Fin k → Ker) (C₀ C₁ : ℝ),
          (
          0 < a ∧ a < Real.pi / 2 ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
          (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
          (∀ i y, 0 ≤ ρ i y ∧ ρ i y ≤ 1) ∧ (∀ y : S4, ∑ i : Fin k, ρ i y = 1) ∧
          (∀ i j v, ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => Uloc i j w v)) ∧
          (∀ (i : Fin k) (y : S4), ρ i y ≠ 0 → Uloc i 0 (y,y) = P y) ∧
          (∀ i : Fin k,
            ∃ (q : S4) (c : Bool) (y₀ : E4) (r R : ℝ),
              0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
              let Uplus := S4LocalTwistedCharts.plusBase E q q
              let Uminus := S4LocalTwistedCharts.minusBase E q q
              let p := sphereMap c
              let O := p ⁻¹' (Uplus ∩ Uminus)
              p y₀ = q ∧ y₀ ∈ O ∧ IsOpen O ∧
              let B := Fin 2 × Fin 2
              let C := EuclideanSpace ℂ B
              let CM := C →L[ℂ] C
              let Pair := WithLp 2 (C × C)
              let Yvec := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
              let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
              let cp := fun (j : B) (y : S4) =>
                ((S4LocalTwistedCharts.plusChart q).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
                  (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q j.2 y)
              let cm := fun (j : B) (y : S4) =>
                ((S4LocalTwistedCharts.minusChart q).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
                  (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q j.2 y)
              let coordP := fun (q : S4) (z : TwistedPlus E q) =>
                (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
              let coordM := fun (q : S4) (z : TwistedMinus E q) =>
                (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
              let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
              let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
              let γP := fun (i : Fin 4) (j : B) (x : E4) =>
                coordP (p x) (DP (cp j) (p x) (Yvec i x))
              let γM := fun (i : Fin 4) (j : B) (x : E4) =>
                coordM (p x) (DM (cm j) (p x) (Yvec i x))
              let invP := fun (q : S4) (v : C) => ∑ j : B, v j • cp j q
              let invM := fun (q : S4) (v : C) => ∑ j : B, v j • cm j q
              ∃ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
                (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) ∧ (∀ s, ContDiffOn ℝ ∞ (Bc s) O) ∧
                (∀ (i : Fin 4) (x : E4) (v : C),
                  Ac false i x v = (∑ j : B, v j • coordM (p x)
                    (twistedCliffordPlus E (p x) (gInv x • Yvec i x) (cp j (p x)))) ∧
                  Ac true i x v = (∑ j : B, v j • coordP (p x)
                    (twistedCliffordMinus E (p x) (gInv x • Yvec i x) (cm j (p x))))) ∧
                (∀ (x : E4) (v : C),
                  Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
                  Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) ∧
                ∃ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
                ContDiffOn ℝ ∞ G O ∧ ContDiffOn ℝ ∞ H O ∧
                (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) ∧
                (∀ x ∈ O, (G x).comp (H x) = P (p x)) ∧
                (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
                  XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) ∧
                (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
                  WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) ∧
                let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
                  (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
                let Dloc := fun (f : E4 → Pair) (x : E4) =>
                  (WithLp.toLp 2
                    (act true (fun y => (WithLp.ofLp (f y)).2) x,
                     act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
                let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
                let F₈ := EuclideanSpace ℂ (Fin 8)
                let M₈ := F₈ →L[ℂ] F₈
                let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
                  (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)))
                let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
                  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
                    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
                let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
                let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
                let Z := E4 × E4
                let normRead := fun (y x : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y x
                let normalValue := fun (z : Z) =>
                  Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • normRead z.2 z.1
                let physicalRead := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
                  else RoundS4CyclicGeometry.chartZeroOPH q
                let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
                let aVol := fun x : E4 => (Real.sqrt (J x))⁻¹
                let δ := fun x : E4 => (2 * J x)⁻¹ * fderiv ℝ J x x
                let φ := fun (w : Z) => (InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)) ^ 2 / 4
                ∃ (N : Z → S4),
                  (∀ z : Z, (N z : E5) = normalValue z) ∧
                  let Ba := Metric.ball (0 : E4) r
                  let Y := Metric.ball y₀ R
                  let Ω := Ba ×ˢ Y
                  let F := fun z : Z => physicalRead (N z)
                  let S := fun z : Z => (F z, z.2)
                  let V := S '' Ω
                  IsOpen V ∧ V ⊆ O ×ˢ O ∧ ContDiffOn ℝ ∞ F Ω ∧
                  V = {w : Z | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} ∧
                  (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) ∧
                  (∀ y ∈ Y, S (0, y) = (y, y)) ∧
                  ∃ (Linv : Z → Z) (Γ : Fin 4 → Z → M₈) (Pnorm : (Z → M₈) → Z → M₈)
                    (Rpar : Z → M₈) (U : ℕ → Z → M₈),
                    ContDiffOn ℝ ∞ Linv V ∧
                    (∀ z ∈ Ω, Linv (S z) = z) ∧
                    (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
                    (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) ∧
                    (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) ∧
                    (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : Pair,
                      let v := WithLp.ofLp u
                      let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4))
                      Γ i z (Xi u) = Xi (WithLp.toLp 2
                        (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
                         ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) ∧
                    (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ (Pnorm Q) Ω) ∧
                    ContDiffOn ℝ ∞ Rpar Ω ∧
                    (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧
                      Rpar z * (Rpar z).adjoint = (1 : M₈) ∧
                      fderiv ℝ Rpar z (z.1, (0 : E4)) =
                        -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) ∧
                    (∀ y ∈ Y, Rpar (0, y) = (1 : M₈)) ∧
                    (∀ j, ContDiffOn ℝ ∞ (U j) Ω) ∧
                    (∀ z : Z, U 0 z = aVol z.1 • Rpar z) ∧
                    (∀ (j : ℕ) (z : Z),
                      U (j + 1) z = aVol z.1 • (Rpar z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
                        ((Rpar (s • z.1, z.2)).adjoint *
                          (((aVol (s • z.1))⁻¹ : ℝ) • Pnorm (U j) (s • z.1, z.2)))))) ∧
                    let T := fun (Q : Z → M₈) (z : Z) =>
                      fderiv ℝ Q z (z.1, (0 : E4)) +
                        (∑ i : Fin 4, z.1 i • Γ i z) * Q z + δ z.1 • Q z
                    (∀ z ∈ Ω, T (U 0) z = 0) ∧
                    (∀ (j : ℕ) z, z ∈ Ω →
                      T (U (j + 1)) z + ((j + 1 : ℕ) : ℝ) • U (j + 1) z = -Pnorm (U j) z) ∧
                    let kernel := fun (Q : Z → M₈) (w : Z) =>
                      (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
                    (∀ j, ContDiffOn ℝ ∞ (kernel (U j)) V ∧
                      ContDiffOn ℝ ∞ (kernel (Pnorm (U j))) V) ∧
                    (∀ y ∈ Y, kernel (U 0) (y, y) = P (p y)) ∧
                    (∀ (j : ℕ) (w : Z), w ∈ V → ∀ v : Famb,
                      P (p w.1) (kernel (U j) w v) = kernel (U j) w v ∧
                      kernel (U j) w (P (p w.2) v) = kernel (U j) w v) ∧
                    (∀ (Q : Z → M₈), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : Famb,
                      let column := fun x : E4 => kernel Q (x, w.2) v
                      Dp (Dp column) w.1 = kernel (Pnorm Q) w v) ∧
                    (∃ Psharp : (Z → M₈) → Z → M₈,
                      (∀ f g : Z → M₈, EqOn f g Ω → EqOn (Psharp f) (Psharp g) Ω) ∧
                      (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → EqOn (Psharp Q) (Pnorm Q) Ω) ∧
                      (∀ j : ℕ, Psharp (U j) = Pnorm (U j)) ∧
                      let bN := S4StereographicMetric.basis
                      let nD := fun (i : Fin 4) (z : Z) =>
                        fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (bN i)
                      let metricN := fun (z : Z) (i j : Fin 4) => inner ℝ (nD i z) (nD j z)
                      let gramN : Z → Matrix (Fin 4) (Fin 4) ℝ := metricN
                      let giN := fun (i j : Fin 4) (z : Z) =>
                        (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gramN z)) i j
                      let dR := fun (i : Fin 4) (f : Z → ℝ) (z : Z) =>
                        fderiv ℝ f z (bN i, (0 : E4))
                      let lcN := fun (k i j : Fin 4) (z : Z) => (1 / 2 : ℝ) * ∑ l : Fin 4,
                        giN k l z * (dR i (fun w => metricN w j l) z +
                          dR j (fun w => metricN w i l) z - dR l (fun w => metricN w i j) z)
                      let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (nD i z)
                      let eGauge := S4LocalTwistedCharts.fundamentalChart E q
                      let Mat2 := Matrix (Fin 2) (Fin 2) ℂ
                      let γG := fun (i : Fin 4) (z : Z) =>
                        S4FundamentalConnectionCoordinates.fundamentalGamma E A q (N z) (tN i z)
                      let dG := fun (i : Fin 4) (f : Z → Mat2) (z : Z) =>
                        fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 (bN i)
                      let FG := fun (i j : Fin 4) (z : Z) =>
                        dG i (γG j) z - dG j (γG i) z + γG i z * γG j z - γG j z * γG i z
                      let pullGauge := fun (z : Z) (M : Mat2) =>
                        (eGauge.symmL ℂ (N z)).toLinearMap.comp
                          ((S4NativeSpinBundles.matrixActionComplex M).toLinearMap.comp
                            (eGauge.continuousLinearMapAt ℂ (N z)).toLinearMap)
                      let curvP := fun (z : Z) (i k j l : Fin 4) (u : C) =>
                        coordP (N z) (S4TwistedClifford.twistedCliffordMinus E (N z) (tN i z)
                          (S4TwistedClifford.twistedCliffordPlus E (N z) (tN j z)
                            (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (invP (N z) u))))
                      let curvM := fun (z : Z) (i k j l : Fin 4) (u : C) =>
                        coordM (N z) (S4TwistedClifford.twistedCliffordPlus E (N z) (tN i z)
                          (S4TwistedClifford.twistedCliffordMinus E (N z) (tN j z)
                            (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (invM (N z) u))))
                      let nabla := fun (i : Fin 4) (f : Z → M₈) (z : Z) =>
                        fderiv ℝ f z (bN i, (0 : E4)) + Γ i z * f z
                      ∃ Vpot : Z → M₈,
                        ContDiffOn ℝ ∞ Vpot Ω ∧
                        (∀ z ∈ Ω, ∀ u : Pair,
                          let v := WithLp.ofLp u
                          Vpot z (Xi u) = Xi (WithLp.toLp 2
                            ((3 : ℂ) • v.1 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
                              (giN i k z * giN j l z) • curvP z i k j l v.1,
                             (3 : ℂ) • v.2 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
                              (giN i k z * giN j l z) • curvM z i k j l v.2))) ∧
                        (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ∀ z ∈ Ω,
                          Psharp Q z = -(∑ i : Fin 4, ∑ j : Fin 4, giN i j z •
                            (nabla i (nabla j Q) z - ∑ k : Fin 4, lcN k i j z • nabla k Q z)) + Vpot z * Q z) ∧
                        let d := fun (i : Fin 4) (Q : Z → M₈) (z : Z) =>
                          fderiv ℝ Q z (bN i, (0 : E4))
                        let aN := fun (z : Z) => aVol z.1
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
                            (1/2 : ℝ) • (Vpot (0,y) * Wrad 1 (0,y))) ∧
                        let I := (Fin 2 ⊕ Fin 2) × Fin 2
                        let MM := Matrix I I ℂ
                        ∀ (bMat : Basis I ℂ F₈),
                          let readMat := fun (T : M₈) => LinearMap.toMatrixAlgEquiv bMat T.toLinearMap
                          let dLap := fun (T : Z → M₈) (z : Z) => ∑ i : Fin 4, d i (d i T) z
                          let OmegaMat := fun (i j : Fin 4) (z : Z) => readMat (Ωcurv Γ i j z)
                          let cScal := fun z : Z => 2 + (1/6 : ℝ) * (∑ i : Fin 4, dR i (dR i qrad) z)
                          ContDiffOn ℝ ∞ qrad Ω ∧ ContDiffOn ℝ ∞ Lrad Ω ∧
                          ∀ y ∈ Y,
                            readMat (U 0 (0,y)) = (1 : MM) ∧
                            readMat (U 1 (0,y)) = (2 : ℝ) • (1 : MM) - readMat (Vpot (0,y)) ∧
                            readMat (dLap Qrad (0,y)) = (1/2 : ℝ) •
                              (∑ i : Fin 4, ∑ j : Fin 4, OmegaMat i j (0,y) * OmegaMat i j (0,y)) ∧
                            readMat (U 2 (0,y)) =
                              (1/2 : ℝ) • (readMat (Vpot (0,y)) * readMat (Vpot (0,y))) -
                              (2 : ℝ) • readMat (Vpot (0,y)) -
                              (1/6 : ℝ) • readMat (dLap Vr (0,y)) +
                              (1/12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, OmegaMat i j (0,y) * OmegaMat i j (0,y)) +
                              cScal (0,y) • (1 : MM) + (1/6 : ℝ) • readMat (dLap Lrad (0,y))) ∧
                    ∃ (χ : Z → ℝ),
                      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ V ∧
                      (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧
                      (∀ y : S4, ρ i y ≠ 0 →
                        ∃ b ∈ Y, p b = y ∧ χ (b, b) = 1) ∧
                      (∀ j w, Uloc i j (p w.1, p w.2) = χ w • kernel (U j) w) ∧
                      (∀ (j : ℕ) (w : S4 × S4), w ∉ (Set.range p ×ˢ Set.range p) → Uloc i j w = 0)) ∧
          let poly := fun (i : Fin k) (t : ℝ) (w : S4 × S4) =>
            ∑ j ∈ Finset.range (m + 2 + 1), t ^ j • Uloc i j w
          let L := fun (i : Fin k) (t : ℝ) (w : S4 × S4) => gauss t w • poly i t w
          let LD := fun (i : Fin k) (t : ℝ) (w : S4 × S4) =>
            gauss t w • (((-2) / t + angle w ^ 2 / (4 * t^2)) • poly i t w +
              ∑ j ∈ Finset.range (m + 2 + 1), ((j : ℝ) * t ^ (j-1)) • Uloc i j w)
          let K : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • L i t w
          let KD : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • LD i t w
          let Err : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • R i t w
          let U : S4 × S4 → M := fun w => ∑ i : Fin k, ρ i w.2 • Uloc i 0 w
          (∀ i, jointPos (L i) ∧ jointPos (LD i) ∧ jointPos (R i)) ∧
          (∀ (i : Fin k) (t : ℝ) (w : S4 × S4), 0 < t → a < angle w →
            L i t w = 0 ∧ LD i t w = 0 ∧ R i t w = 0) ∧
          (∀ v : Famb, ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => U w v)) ∧
          (∀ y : S4, U (y,y) = P y) ∧
          (∀ (t : ℝ), 0 < t → ∀ v : Famb,
            ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => K t w v) ∧
            ∀ y : S4, ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (fun x : S4 => K t (x,y) v)) ∧
          (∀ (t : ℝ), 0 < t → ∀ (w : S4 × S4) (v : Famb),
            P w.1 (K t w v) = K t w v ∧ K t w (P w.2 v) = K t w v ∧
            (a < angle w → K t w = 0 ∧ Err t w = 0) ∧
            HasDerivAt (fun s : ℝ => K s w v) (KD t w v) t ∧
            KD t w v + Dnat (Dnat (fun x : S4 => K t (x,w.2) v)) w.1 = Err t w v) ∧
          ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : S4 × S4) (v : Famb),
            ‖K t w v‖ ≤ C₀ * gauss t w * ‖v‖ ∧
            ‖K t w v - gauss t w • U w v‖ ≤ C₀ * t * gauss t w * ‖v‖ ∧
            ‖Err t w v‖ ≤ C₁ * (((4 * Real.pi * t) ^ 2)⁻¹ * t ^ (m+2)) *
              Real.exp (-(angle w ^ 2) / (32 * t)) * ‖v‖) ∧
        ∃ Bschur : ℝ, 0 ≤ Bschur ∧
          let poly := fun (i : Fin k) (t : ℝ) (w : S4 × S4) =>
            ∑ j ∈ Finset.range (m + 2 + 1), t ^ j • Uloc i j w;
          let K : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • (gauss t w • poly i t w);
          let Err : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • R i t w;
          let U : S4 × S4 → M := fun w => ∑ i : Fin k, ρ i w.2 • Uloc i 0 w;
          let mt := fun t : ℝ => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) t);
          let vol := max 1 (μ.real (Set.univ : Set S4));
          let r := C₁ * ((4 * Real.pi) ^ 2)⁻¹;
          let join := fun (K R : Ker) (t : ℝ) (w : S4 × S4) =>
            ∫ s, ∫ z : S4, (K (t-s) (w.1,z)).comp (R s (z,w.2)) ∂μ ∂(mt t);
          ∃ W : ℕ → Ker, W 0 = Err ∧
          (∀ q : ℕ, joint (W q) ∧ projected (W q)) ∧
          (∀ (q : ℕ) (t : ℝ), t ∈ band → ∀ w : S4 × S4,
            W (q+1) t w = join Err (W q) t w ∧
            ‖W q t w‖ ≤ (r ^ (q+1) * vol ^ q) * t ^ (m+q) / (q.factorial : ℝ)) ∧
          ContinuousOn (fun z : ℝ × (S4 × S4) => Heat z.1 z.2) {z | 0 < z.1} ∧
          (∀ (t : ℝ), 0 < t → ∀ x y : S4,
            (P x).comp (Heat t (x,y)) = Heat t (x,y) ∧ (Heat t (x,y)).comp (P y) = Heat t (x,y)) ∧
          (∀ t ∈ band, ∀ w : S4 × S4,
            Heat t w = K t w + ∑' q : ℕ, ((-1 : ℝ) ^ (q+1)) • join K (W q) t w ∧
            ‖Heat t w - K t w‖ ≤ (Bschur * r * Real.exp (r * vol)) * t ^ (m+1)) ∧
          (∀ (t : ℝ) (w : S4 × S4), 0 < t → a < angle w → K t w = 0 ∧ Err t w = 0) ∧
          (∀ w : S4, U (w,w) = P w) ∧
          (∀ t ∈ band, ∀ (w : S4 × S4) (v : Famb),
            ‖K t w v - gauss t w • U w v‖ ≤ C₀ * t * gauss t w * ‖v‖) ∧
          let α := fun (j : ℕ) (x : S4) => ∑ i : Fin k, ρ i x • Uloc i j (x,x);
          let remainder := fun (t : ℝ) (x : S4) =>
            (4 * Real.pi * t) ^ 2 • Heat t (x,x) - (α 0 x + t • α 1 x + t ^ 2 • α 2 x);
          (∀ x : S4, α 0 x = P x) ∧
          ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ), t ∈ band → ∀ x : S4,
            Heat t (x,x) = ((4 * Real.pi * t) ^ 2)⁻¹ •
              (α 0 x + t • α 1 x + t ^ 2 • α 2 x + remainder t x) ∧
            ‖remainder t x‖ ≤ B * t ^ 3
:= by
  run_tac do liftM (recordBoundary "ORIGINAL_LITERAL_PUBLIC_TYPE_ELABORATED_PROOF_ENTER")
  conv => whnf
  run_tac do liftM (recordBoundary "ORIGINAL_INPUT_HEAD_READY")
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeib hHerm μ VP VM RP RM SP SM qP qM gSP gSM
  letI : MeasurableSpace S4StereographicMetric.S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4StereographicMetric.S4 := S4RoundVolume.borelSpace
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro completeSP completeSM
  letI : CompleteSpace SP := completeSP
  letI : CompleteSpace SM := completeSM
  intro n C F H IP IM JP JM Xi J P hJP hJM hBlock hIPSmooth hIMSmooth hJPSmooth hJMSmooth hJRaw
    TP TM D D₂ hGraph hSquare hCoreP hCoreM readP readM Dnat
    band M Ker joint projected angle gauss
    PP PM cPP bPP cPM bPM hPP hPM QP QM eP eM LP LM hLP hLM hJ hP hTangent
    ι _ eig ev e T hEigRead hEigProj hDiag hNorm hMult Ccount Aeval porder
    hCount0 hEval0 hCount hEval Heat m hm Camb XiAmb jointPos
  run_tac do liftM (recordBoundary "ACTUAL_B716_HSUPPLY_INPUTS_READY")
  have hSupply :=
    S4SameSpectralHeatRadialCurvatureCoefficients.the_same_spectral_heat_has_its_exact_radial_curvature_coefficients.{u,v}
      E A hA hLeib hHerm gSP gSM iSP iSM completeSP completeSM n
      IP IM JP JM Xi J P hJP hJM hBlock hIPSmooth hIMSmooth hJPSmooth hJMSmooth hJRaw
      TP TM D D₂ hGraph hSquare hCoreP hCoreM
      PP PM cPP bPP cPM bPM hPP hPM eP eM LP LM hLP hLM hJ hP hTangent
      ι eig ev e T hEigRead hEigProj hDiag hNorm hMult
      Ccount Aeval porder hCount0 hEval0 hCount hEval m hm
  run_tac do liftM (recordBoundary "ACTUAL_B716_HSUPPLY_APPLIED")
  refine Exists.elim hSupply ?_
  intro k hChosen1
  refine Exists.elim hChosen1 ?_
  intro a hChosen2
  refine Exists.elim hChosen2 ?_
  intro ρ hChosen3
  refine Exists.elim hChosen3 ?_
  intro Uloc hChosen4
  refine Exists.elim hChosen4 ?_
  intro R hChosen5
  refine Exists.elim hChosen5 ?_
  intro C₀ hChosen6
  refine Exists.elim hChosen6 ?_
  intro C₁ hChosen7
  run_tac do liftM (recordBoundary "ACTUAL_B716_GLOBAL_EXISTENTIALS_OPENED")
  have hPhysical := hChosen7.1
  have hChosenAnd1 := hChosen7.2
  have hSpectral := hChosenAnd1
  have ha := hPhysical.1
  have hPatchFamilyAnd1 := hPhysical.2
  have haHalf := hPatchFamilyAnd1.1
  have hPatchFamilyAnd2 := hPatchFamilyAnd1.2
  have hC₀ := hPatchFamilyAnd2.1
  have hPatchFamilyAnd3 := hPatchFamilyAnd2.2
  have hC₁ := hPatchFamilyAnd3.1
  have hPatchFamilyAnd4 := hPatchFamilyAnd3.2
  have hρSmooth := hPatchFamilyAnd4.1
  have hPatchFamilyAnd5 := hPatchFamilyAnd4.2
  have hρBounds := hPatchFamilyAnd5.1
  have hPatchFamilyAnd6 := hPatchFamilyAnd5.2
  have hWeights := hPatchFamilyAnd6.1
  have hPatchFamilyAnd7 := hPatchFamilyAnd6.2
  have hCoefficients := hPatchFamilyAnd7.1
  have hPatchFamilyAnd8 := hPatchFamilyAnd7.2
  have hLeading := hPatchFamilyAnd8.1
  have hPatchFamilyAnd9 := hPatchFamilyAnd8.2
  have hGeometry := hPatchFamilyAnd9.1
  have hPatchFamilyAnd10 := hPatchFamilyAnd9.2
  have hAnalytic := hPatchFamilyAnd10
  run_tac do liftM (recordBoundary "PHYSICAL_AND_SPECTRAL_FIELDS_TYPED")
  refine ⟨k, a, ρ, Uloc, R, C₀, C₁, ?_, hSpectral⟩
  refine ⟨ha, haHalf, hC₀, hC₁, hρSmooth, hρBounds, hWeights, hCoefficients, hLeading, ?_, hAnalytic⟩
  run_tac do liftM (recordBoundary "GLOBAL_WITNESSES_REATTACHED")
  intro i
  refine Exists.elim (hGeometry i) ?_
  intro q hPatch1
  refine Exists.elim hPatch1 ?_
  intro c hPatch2
  refine Exists.elim hPatch2 ?_
  intro y₀ hPatch3
  refine Exists.elim hPatch3 ?_
  intro r hPatch4
  refine Exists.elim hPatch4 ?_
  intro R₀ hPatch5
  run_tac do liftM (recordBoundary "ACTUAL_PATCH_EXISTENTIALS_OPENED")
  have hr := hPatch5.1
  have hPatchAnd1 := hPatch5.2
  have hrHalf := hPatchAnd1.1
  have hPatchAnd2 := hPatchAnd1.2
  have hR := hPatchAnd2.1
  have hPatchAnd3 := hPatchAnd2.2
  have hCenter := hPatchAnd3.1
  have hPatchAnd4 := hPatchAnd3.2
  have hy₀ := hPatchAnd4.1
  have hPatchAnd5 := hPatchAnd4.2
  have hOopen := hPatchAnd5.1
  have hPatchAnd6 := hPatchAnd5.2
  have hCoord := hPatchAnd6
  refine ⟨q, c, y₀, r, R₀, hr, hrHalf, hR, hCenter, hy₀, hOopen, ?_⟩
  refine Exists.elim hCoord ?_
  intro Ac hChartCoeff1
  refine Exists.elim hChartCoeff1 ?_
  intro Bc hChartCoeff2
  have hAc := hChartCoeff2.1
  have hChartCoeffAnd1 := hChartCoeff2.2
  have hBc := hChartCoeffAnd1.1
  have hChartCoeffAnd2 := hChartCoeffAnd1.2
  have hAcValues := hChartCoeffAnd2.1
  have hChartCoeffAnd3 := hChartCoeffAnd2.2
  have hBcValues := hChartCoeffAnd3.1
  have hChartCoeffAnd4 := hChartCoeffAnd3.2
  have hFrames := hChartCoeffAnd4
  refine ⟨Ac, Bc, hAc, hBc, hAcValues, hBcValues, ?_⟩
  refine Exists.elim hFrames ?_
  intro G hChosenFrames1
  refine Exists.elim hChosenFrames1 ?_
  intro Hloc hChosenFrames2
  have hG := hChosenFrames2.1
  have hChosenFramesAnd1 := hChosenFrames2.2
  have hH := hChosenFramesAnd1.1
  have hChosenFramesAnd2 := hChosenFramesAnd1.2
  have hHG := hChosenFramesAnd2.1
  have hChosenFramesAnd3 := hChosenFramesAnd2.2
  have hGH := hChosenFramesAnd3.1
  have hChosenFramesAnd4 := hChosenFramesAnd3.2
  have hGValues := hChosenFramesAnd4.1
  have hChosenFramesAnd5 := hChosenFramesAnd4.2
  have hHValues := hChosenFramesAnd5.1
  have hChosenFramesAnd6 := hChosenFramesAnd5.2
  have hNormal := hChosenFramesAnd6
  refine ⟨G, Hloc, hG, hH, hHG, hGH, hGValues, hHValues, ?_⟩
  refine Exists.elim hNormal ?_
  intro N hNormalChart1
  run_tac do liftM (recordBoundary "ACTUAL_NORMAL_CHART_OPENED")
  have hN := hNormalChart1.1
  have hNormalChartAnd1 := hNormalChart1.2
  have hVOpen := hNormalChartAnd1.1
  have hNormalChartAnd2 := hNormalChartAnd1.2
  have hVSubset := hNormalChartAnd2.1
  have hNormalChartAnd3 := hNormalChartAnd2.2
  have hFSmooth := hNormalChartAnd3.1
  have hNormalChartAnd4 := hNormalChartAnd3.2
  have hV := hNormalChartAnd4.1
  have hNormalChartAnd5 := hNormalChartAnd4.2
  have hPhysicalChart := hNormalChartAnd5.1
  have hNormalChartAnd6 := hNormalChartAnd5.2
  have hDiagonal := hNormalChartAnd6.1
  have hNormalChartAnd7 := hNormalChartAnd6.2
  have hRadial := hNormalChartAnd7
  refine ⟨N, hN, hVOpen, hVSubset, hFSmooth, hV, hPhysicalChart, hDiagonal, ?_⟩
  refine Exists.elim hRadial ?_
  intro Linv hRadialFields1
  refine Exists.elim hRadialFields1 ?_
  intro Γ hRadialFields2
  refine Exists.elim hRadialFields2 ?_
  intro Pnorm hRadialFields3
  refine Exists.elim hRadialFields3 ?_
  intro Rpar hRadialFields4
  refine Exists.elim hRadialFields4 ?_
  intro U hRadialFields5
  run_tac do liftM (recordBoundary "ACTUAL_RADIAL_OPERATOR_VALUES_OPENED")
  have hLinv := hRadialFields5.1
  have hRadialFieldsAnd1 := hRadialFields5.2
  have hLinvForward := hRadialFieldsAnd1.1
  have hRadialFieldsAnd2 := hRadialFieldsAnd1.2
  have hLinvBackward := hRadialFieldsAnd2.1
  have hRadialFieldsAnd3 := hRadialFieldsAnd2.2
  have hΓ := hRadialFieldsAnd3.1
  have hRadialFieldsAnd4 := hRadialFieldsAnd3.2
  have hΓAdjoint := hRadialFieldsAnd4.1
  have hRadialFieldsAnd5 := hRadialFieldsAnd4.2
  have hΓValues := hRadialFieldsAnd5.1
  have hRadialFieldsAnd6 := hRadialFieldsAnd5.2
  have hPnorm := hRadialFieldsAnd6.1
  have hRadialFieldsAnd7 := hRadialFieldsAnd6.2
  have hRpar := hRadialFieldsAnd7.1
  have hRadialFieldsAnd8 := hRadialFieldsAnd7.2
  have hRparValues := hRadialFieldsAnd8.1
  have hRadialFieldsAnd9 := hRadialFieldsAnd8.2
  have hRparDiagonal := hRadialFieldsAnd9.1
  have hRadialFieldsAnd10 := hRadialFieldsAnd9.2
  have hUSmooth := hRadialFieldsAnd10.1
  have hRadialFieldsAnd11 := hRadialFieldsAnd10.2
  have hUZero := hRadialFieldsAnd11.1
  have hRadialFieldsAnd12 := hRadialFieldsAnd11.2
  have hURecurrence := hRadialFieldsAnd12.1
  have hRadialFieldsAnd13 := hRadialFieldsAnd12.2
  have hTZero := hRadialFieldsAnd13.1
  have hRadialFieldsAnd14 := hRadialFieldsAnd13.2
  have hTRecurrence := hRadialFieldsAnd14.1
  have hRadialFieldsAnd15 := hRadialFieldsAnd14.2
  have hKernelSmooth := hRadialFieldsAnd15.1
  have hRadialFieldsAnd16 := hRadialFieldsAnd15.2
  have hKernelDiagonal := hRadialFieldsAnd16.1
  have hRadialFieldsAnd17 := hRadialFieldsAnd16.2
  have hKernelProjection := hRadialFieldsAnd17.1
  have hRadialFieldsAnd18 := hRadialFieldsAnd17.2
  have hSquarePhysical := hRadialFieldsAnd18.1
  have hRadialFieldsAnd19 := hRadialFieldsAnd18.2
  have hPsharp := hRadialFieldsAnd19.1
  have hRadialFieldsAnd20 := hRadialFieldsAnd19.2
  have hCutoff := hRadialFieldsAnd20
  refine ⟨Linv, Γ, Pnorm, Rpar, U, hLinv, hLinvForward, hLinvBackward,
    hΓ, hΓAdjoint, hΓValues, hPnorm, hRpar, hRparValues, hRparDiagonal, hUSmooth,
    hUZero, hURecurrence, hTZero, hTRecurrence, hKernelSmooth, hKernelDiagonal,
    hKernelProjection, hSquarePhysical, ?_, hCutoff⟩
  run_tac do liftM (recordBoundary "SAME_RADIAL_WITNESSES_REATTACHED")
  refine Exists.elim hPsharp ?_
  intro Psharp hLocalOperator1
  have hLocal := hLocalOperator1.1
  have hLocalOperatorAnd1 := hLocalOperator1.2
  have hSmoothAgreement := hLocalOperatorAnd1.1
  have hLocalOperatorAnd2 := hLocalOperatorAnd1.2
  have hSame := hLocalOperatorAnd2.1
  have hLocalOperatorAnd3 := hLocalOperatorAnd2.2
  have hPotential := hLocalOperatorAnd3
  refine ⟨Psharp, hLocal, hSmoothAgreement, hSame, ?_⟩
  run_tac do liftM (recordBoundary "ACTUAL_B716_POTENTIAL_ATTACHMENT_BEGIN")
  run_tac do
    Lean.Elab.Tactic.withMainContext do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let witness := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName `hPotential).fvarId
      let actual ← Lean.Meta.withReducible <| Lean.Meta.whnf (← Lean.Meta.inferType witness)
      let expected ← Lean.Meta.withReducible <| Lean.Meta.whnf (← goal.getType)
      unless actual.isAppOfArity ``Exists 2 && expected.isAppOfArity ``Exists 2 do
        throwError "The source and target must retain the actual potential existential"
      let domain := expected.getArg! 0
      let predicates ← Lean.Meta.withReducible do
        Lean.Meta.withLocalDeclD `Vpot domain fun x => do
          let fields (pred : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
            let mut tail := pred.beta #[x]
            let mut heads := #[]
            for _ in [:3] do
              tail ← Lean.Meta.whnf tail
              unless tail.isAppOfArity ``And 2 do
                throwError "The actual potential must have its three original field proofs"
              heads := heads.push (tail.getArg! 0)
              tail := tail.getArg! 1
            return heads.push tail
          let old ← fields (actual.getArg! 1)
          let fresh ← fields (expected.getArg! 1)
          for i in [:3] do
            unless old[i]! == fresh[i]! || (← Lean.Meta.isDefEq old[i]! fresh[i]!) do
              throwError "An original B716 potential property differs before adding the jet"
          #[fresh[0]!, fresh[1]!, fresh[2]!, old[3]!, fresh[3]!].mapM (Lean.Meta.mkLambdaFVars #[x] ·)
      let liftJet := Lean.mkConst ``retain_potential_with_radial_matrix_jet [Lean.Level.zero]
      let applied := Lean.mkAppN liftJet (#[domain] ++ predicates ++ #[witness])
      let .forallE _ extensionType _ _ ← Lean.Meta.withReducible <| Lean.Meta.whnf (← Lean.Meta.inferType applied)
        | throwError "The original potential extension must have one remaining proof"
      let next ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar extensionType
      goal.assign (Lean.mkApp applied next)
      Lean.Elab.Tactic.replaceMainGoal [next.mvarId!]
      liftM (recordBoundary "ACTUAL_B716_POTENTIAL_RESULT_CHECKED")
  intro Vpot hVpot hRadialJets
  let Y := Metric.ball y₀ R₀
  let aN (z : Z) := (Real.sqrt (Real.sinc ‖z.1‖ ^ 3))⁻¹
  run_tac do liftM (recordBoundary "ACTUAL_LOCAL_MATRIX_JET_ARGUMENTS_READY")
  exact attach_radial_matrix_jet r Y hr Metric.isOpen_ball Γ Rpar U Vpot aN _ _
    hRpar hRparDiagonal (hUSmooth 1) hVpot hRadialJets

run_cmd recordBoundary "SAME_WITNESSES_AND_MATRIX_JET_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameSpectralHeatHasItsRadialMatrixJet
