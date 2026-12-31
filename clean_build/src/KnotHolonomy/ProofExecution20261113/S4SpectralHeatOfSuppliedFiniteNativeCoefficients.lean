import KnotHolonomy.ProofExecution20261113.S4ActualAssembledParametrixGraphResidualAndSchurData
import KnotHolonomy.ProofExecution20261113.S4SameOriginalSpectralHeatKernelReadout
import KnotHolonomy.ProofExecution20261113.S4ActualPointwiseSpectralVolterraHeatIdentification

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Manifold ContDiff NNReal TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option debug.skipKernelTC false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SpectralHeatOfSuppliedFiniteNativeCoefficients

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B696:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0e2fb5b64245_B696_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B696" then
    IO.FS.withFile "B696_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem uniform_norm_from_basis_evaluations
    {X F ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (b : OrthonormalBasis ι ℂ F) (L : X → F →L[ℂ] F)
    (hL : ∀ v : F, Continuous (fun x => L x v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖L x‖ ≤ C := by
  classical
  have hEach (i : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖L x (b i)‖ ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hL (b i)).continuousOn
    exact ⟨max 0 C, le_max_left _ _, fun x => (hC x (mem_univ _)).trans (le_max_right _ _)⟩
  choose C hC0 hC using hEach
  have hsum0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨∑ i, C i, hsum0, fun x => (L x).opNorm_le_bound hsum0 fun v => ?_⟩
  have hRead : L x v = ∑ i, (inner ℂ (b i) v) • L x (b i) := by
    calc
      _ = L x (∑ i, (inner ℂ (b i) v) • b i) := congrArg (L x) (b.sum_repr' v).symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hRead]
  calc
    _ ≤ ∑ i, ‖(inner ℂ (b i) v) • L x (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i * ‖v‖ := Finset.sum_le_sum fun i _ => by
      have hi := norm_inner_le_norm (𝕜 := ℂ) (b i) v
      rw [b.orthonormal.norm_eq_one, one_mul] at hi
      rw [norm_smul, mul_comm (C i) ‖v‖]
      exact mul_le_mul hi (hC i x) (norm_nonneg _) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem assembled_coefficients_bound
    {X F ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (b : OrthonormalBasis ι ℂ F) {k : ℕ} (ρ : Fin k → X → ℝ)
    (Uloc : Fin k → ℕ → X → F →L[ℂ] F)
    (hρ : ∀ i x, 0 ≤ ρ i x ∧ ρ i x ≤ 1)
    (hEval : ∀ i j v, Continuous (fun x => Uloc i j x v)) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ ∀ j x, ‖∑ i : Fin k, ρ i x • Uloc i j x‖ ≤ B j := by
  classical
  have hEach (i : Fin k) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖Uloc i j x‖ ≤ C :=
    uniform_norm_from_basis_evaluations b (Uloc i j) (hEval i j)
  choose C hC0 hC using hEach
  refine ⟨fun j => ∑ i, C i j, fun j => Finset.sum_nonneg (fun i _ => hC0 i j), fun j x => ?_⟩
  calc
    _ ≤ ∑ i : Fin k, ‖ρ i x • Uloc i j x‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ i x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hρ i x).2).trans (hC i j x)

private theorem normalize_weighted_polynomial {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {k : ℕ} (ρ : Fin k → ℝ) (U : Fin k → ℕ → M) (t fac : ℝ)
    (hfac : fac ≠ 0) (N : ℕ) :
    fac • (∑ i : Fin k, ρ i • (fac⁻¹ • ∑ j ∈ Finset.range N, t^j • U i j)) =
      ∑ j ∈ Finset.range N, t^j • (∑ i : Fin k, ρ i • U i j) := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  calc
    fac * (ρ i * (fac⁻¹ * t^j)) = (fac * fac⁻¹) * (t^j * ρ i) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hfac, one_mul]

run_cmd recordBoundary "NATIVE_EVALUATION_BOUNDS_AND_POLYNOMIAL_REORDERING"

private theorem unit_sphere_diagonal_gaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Metric.sphere (0 : E) 1) (t : ℝ) :
    ((4*Real.pi*t)^2)⁻¹ *
        Real.exp (-(InnerProductGeometry.angle (x : E) (x : E) ^ 2) / (4*t)) =
      ((4*Real.pi*t)^2)⁻¹ := by
  have hn : ‖(x : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  have hx : (x : E) ≠ 0 := by
    intro he
    rw [he,norm_zero] at hn
    exact zero_ne_one hn
  rw [InnerProductGeometry.angle_self hx]
  simp

private theorem normalized_diagonal_cubic_remainder
    {X M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (m : ℕ) (α : ℕ → X → M) (K Heat : ℝ → X → M)
    (C : ℕ → ℝ) (δ : ℝ) (hC : ∀ j, 0 ≤ C j) (hδ : 0 ≤ δ)
    (hα : ∀ j x, ‖α j x‖ ≤ C j)
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
      (4*Real.pi*t)^2 • K t x = ∑ j ∈ Finset.range (m+2+1), t^j • α j x)
    (hErr : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, ‖Heat t x - K t x‖ ≤ δ*t^(m+1)) :
    let rem := fun t x => (4*Real.pi*t)^2 • Heat t x - (α 0 x + t • α 1 x + t^2 • α 2 x);
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
      Heat t x = ((4*Real.pi*t)^2)⁻¹ • (α 0 x + t • α 1 x + t^2 • α 2 x + rem t x) ∧
        ‖rem t x‖ ≤ B*t^3 := by
  let Bs := ∑ j ∈ Finset.range m, C (3+j)
  let Be := (4*Real.pi)^2 * δ
  have hBs : 0 ≤ Bs := Finset.sum_nonneg fun j _ => hC (3+j)
  have hBe : 0 ≤ Be := mul_nonneg (sq_nonneg _) hδ
  refine ⟨Be+Bs, add_nonneg hBe hBs, ?_⟩
  intro t ht x
  let fac := (4*Real.pi*t)^2
  let low := α 0 x + t • α 1 x + t^2 • α 2 x
  let tail := ∑ j ∈ Finset.range m, t^(3+j) • α (3+j) x
  have hfac : fac ≠ 0 := by
    dsimp [fac]
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht.1.ne')
  have hpoly : (∑ j ∈ Finset.range (m+2+1), t^j • α j x) = low + tail := by
    rw [show m+2+1 = 3+m by omega, Finset.sum_range_add]
    simp [low, tail, Finset.sum_range_succ, pow_one]
  have hK' : fac • K t x = low + tail := (hK t ht x).trans hpoly
  have hRem : fac • Heat t x - low = fac • (Heat t x - K t x) + tail := by
    rw [smul_sub, hK']
    abel
  have hTail : ‖tail‖ ≤ Bs*t^3 := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, ‖t^(3+j) • α (3+j) x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, C (3+j) * t^3 := Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le _), pow_add]
        calc
          _ ≤ (t^3 * t^j) * C (3+j) :=
            mul_le_mul_of_nonneg_left (hα _ _) (mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg ht.1.le _))
          _ = (C (3+j) * t^3) * t^j := by ring
          _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hC _) (pow_nonneg ht.1.le _))
            (pow_le_one₀ ht.1.le ht.2)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hRescale : ‖fac • (Heat t x - K t x)‖ ≤ Be*t^3 := by
    have he : 0 ≤ fac := sq_nonneg _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he]
    calc
      _ ≤ fac * (δ*t^(m+1)) := mul_le_mul_of_nonneg_left (hErr t ht x) he
      _ = Be * t^(m+3) := by
        dsimp [fac, Be]
        rw [pow_add t m 3, pow_succ t m, mul_pow]
        ring
      _ = (Be*t^3)*t^m := by rw [pow_add t m 3]; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hBe (pow_nonneg ht.1.le _))
        (pow_le_one₀ ht.1.le ht.2)
  constructor
  · change Heat t x = fac⁻¹ • (low + (fac • Heat t x - low))
    rw [show low + (fac • Heat t x - low) = fac • Heat t x by abel,
      smul_smul, inv_mul_cancel₀ hfac, one_smul]
  · change ‖fac • Heat t x - low‖ ≤ (Be+Bs)*t^3
    rw [hRem]
    exact (norm_add_le _ _).trans ((add_le_add hRescale hTail).trans_eq (add_mul _ _ _).symm)

run_cmd recordBoundary "UNIFORM_CUBIC_DIAGONAL_ESTIMATE"

set_option linter.style.haveILetI false in
theorem the_original_spectral_heat_uses_the_fixed_finite_physical_coefficients :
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
        ∀ (k : ℕ) (a : ℝ) (ρ : Fin k → S4 → ℝ)
          (Uloc : Fin k → ℕ → S4 × S4 → M) (R : Fin k → Ker) (C₀ C₁ : ℝ),
        let jointPos := fun (Q : Ker) =>
          ContinuousOn (fun z : ℝ × (S4 × S4) => Q z.1 z.2) {z | 0 < z.1};
        (
            0 < a ∧ a < Real.pi / 2 ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
            (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
            (∀ i y, 0 ≤ ρ i y ∧ ρ i y ≤ 1) ∧ (∀ y : S4, ∑ i : Fin k, ρ i y = 1) ∧
            (∀ i j v, ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => Uloc i j w v)) ∧
            (∀ (i : Fin k) (y : S4), ρ i y ≠ 0 → Uloc i 0 (y,y) = P y) ∧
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
                Real.exp (-(angle w ^ 2) / (32 * t)) * ‖v‖) →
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
            ‖remainder t x‖ ≤ B * t ^ 3 := by
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeib hHerm μ VP VM RP RM SP SM qP qM gSP gSM
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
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
  run_tac do liftM (recordBoundary "SAME_NATIVE_QUOTIENT_AND_AMBIENT_TELESCOPES")
  intro PP PM cPP bPP cPM bPM hPP hPM QP QM eP eM LP LM hLP hLM hJ hP hTangent
    ι _ eig ev e T hEigRead hEigProj hDiag hNorm hMult Ccount Aeval porder
    hCount0 hEval0 hCount hEval Heat m hm k a ρ Uloc R C₀ C₁ jointPos hFamily
  obtain ⟨_, _, hC₀, hC₁, hρsm, hρb, _, hUloc, _, hLocalJoint, _, hUSmooth, hUdiag,
    hGlobalSmooth, hEvolution, hEstimates⟩ := hFamily
  run_tac do liftM (recordBoundary "SAME_SUPPLIED_FINITE_COEFFICIENTS")
  let poly := fun (i : Fin k) (t : ℝ) (w : S4 × S4) =>
    ∑ j ∈ Finset.range (m+2+1), t^j • Uloc i j w
  let L : Fin k → Ker := fun i t w => gauss t w • poly i t w
  let LD : Fin k → Ker := fun i t w =>
    gauss t w • (((-2) / t + angle w ^ 2 / (4*t^2)) • poly i t w +
      ∑ j ∈ Finset.range (m+2+1), ((j : ℝ) * t^(j-1)) • Uloc i j w)
  let K : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • L i t w
  let KD : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • LD i t w
  let Err : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • R i t w
  let U : S4 × S4 → M := fun w => ∑ i : Fin k, ρ i w.2 • Uloc i 0 w
  have hBandSubset :
      {q : ℝ × (S4 × S4) | q.1 ∈ band} ⊆ {q : ℝ × (S4 × S4) | 0 < q.1} :=
    fun _ hq => hq.1
  have hPatches : ∀ i, Continuous (ρ i) ∧ joint (L i) ∧ joint (LD i) ∧ joint (R i) := by
    intro i
    obtain ⟨hL, hLD, hR⟩ := hLocalJoint i
    exact ⟨(hρsm i).continuous, hL.mono hBandSubset, hLD.mono hBandSubset, hR.mono hBandSubset⟩
  have hGraphEvolution (t : ℝ) (ht : 0 < t) (w : S4 × S4) (v : F) :
      P w.1 (K t w v) = K t w v ∧ K t w (P w.2 v) = K t w v ∧
      HasDerivAt (fun s : ℝ => K s w v) (KD t w v) t ∧
      KD t w v + Dnat (Dnat (fun x : S4 => K t (x,w.2) v)) w.1 = Err t w v := by
    obtain ⟨hLeft, hRight, _, hTime, hSpatial⟩ := hEvolution t ht w v
    exact ⟨hLeft, hRight, hTime, hSpatial⟩
  have hSupport (t : ℝ) (w : S4 × S4) (ht : 0 < t) (hw : a < angle w) :
      K t w = 0 ∧ Err t w = 0 :=
    (hEvolution t ht w 0).2.2.1 hw
  have hGraphOfAssembly :=
    S4ActualAssembledParametrixGraphResidualAndSchurData.the_actual_finite_round_parametrix_supplies_the_exact_graph_residual_and_schur_inputs.{u}
      E A hA hLeib hHerm gSP gSM iSP iSM n IP IM JP JM Xi J P hJP hJM hBlock
      hIPSmooth hIMSmooth hJPSmooth hJMSmooth hJRaw TP TM D D₂ hGraph hSquare hCoreP hCoreM
  obtain ⟨hKjoint, hKDjoint, hErrJoint, hKProj, _, hErrProj, hUcont, _, hKCalc,
      hCols, hErrBound, Bschur, hBschur, hSchur⟩ :=
    hGraphOfAssembly k m hm ρ L LD R (fun i w => Uloc i 0 w) hPatches hUSmooth hUdiag
      (fun t ht y v => (hGlobalSmooth t ht v).2 y) hGraphEvolution C₀ C₁ hC₀ hC₁
      (fun t ht w v => ⟨(hEstimates t ht.1 ht.2 w v).1, (hEstimates t ht.1 ht.2 w v).2.1⟩)
      (fun t ht w v => (hEstimates t ht.1 ht.2 w v).2.2)
  run_tac do liftM (recordBoundary "ACTUAL_B682_SAME_GIVEN_FAMILY_GRAPH_AND_SCHUR")
  let vol := max 1 (μ.real (univ : Set S4))
  let r := C₁ * ((4*Real.pi)^2)⁻¹
  have hr : 0 ≤ r := mul_nonneg hC₁ (inv_nonneg.mpr (sq_nonneg _))
  obtain ⟨hEigLp,_,hStrong,_,hHeatCont,hHeatProj,hHeatRead⟩ :=
    S4SameOriginalSpectralHeatKernelReadout.the_same_actual_spectral_multiplier_has_the_literal_projected_heat_kernel_readout
      n H ι eig ev J e P T hEigRead hP hEigProj hNorm hMult
      Ccount Aeval porder hCount0 hEval0 hCount hEval
  run_tac do liftM (recordBoundary "ACTUAL_B683_SAME_SPECTRAL_READOUT")
  have hRead : ∀ t ∈ band, ∀ f : H, ∃ g : ContinuousMap S4 F,
      (∀ x : S4, Integrable (fun y : S4 => Heat t (x,y) (J f y)) μ ∧
        g x = ∫ y : S4, Heat t (x,y) (J f y) ∂μ) ∧
      ContinuousMap.toLp 2 μ ℂ g = J (T (Real.toNNReal t) f) := by
    intro t ht f
    obtain ⟨g,hg,hgLp⟩ := hHeatRead t ht.1 f
    exact ⟨g,fun x => ⟨(hg x).1,(hg x).2.1⟩,hgLp⟩
  have hBlock' (p : S4) (y z : C) :
      P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z)) := by
    rw [hPP p y,hPM p z]
    exact hBlock p y z
  have hIdem (p : S4) (z : F) : P p (P p z) = P p z :=
    congrArg (fun M₀ : M => M₀ z) (hP p).2
  have hHeatBand : ContinuousOn (fun w : ℝ × (S4 × S4) => Heat w.1 w.2)
      {w | w.1 ∈ band} :=
    hHeatCont.mono (fun _ h => h.1)
  obtain ⟨_,_,_,_,_,_,W,hW0,hW,hWstep,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hIdentify⟩ :=
    S4ActualPointwiseSpectralVolterraHeatIdentification.the_same_round_correction_is_the_actual_native_heat_and_equals_its_projected_kernel_pointwise
      SP SM n PP PM cPP bPP cPM bPM eP eM LP LM Xi J P hBlock' hIdem hLP hLM hJ
      ι eig ev e D₂ T hEigLp hDiag hNorm hStrong hMult (fun x => (hP x).1)
      m Bschur Bschur r C₀ hm hBschur hBschur hr hC₀ K Err KD Heat U
      hKjoint hErrJoint hKDjoint hHeatBand hKProj hErrProj (fun t ht => hHeatProj t ht.1)
      (fun t ht x => (hSchur t ht x).2.2.1) (fun t ht y => (hSchur t ht y).2.2.2)
      hErrBound hTangent hUcont hUdiag (fun t ht w v => (hKCalc t ht w v).2)
      (fun t ht ht₁ x y v => (hKCalc t ⟨ht,ht₁.le⟩ (x,y) v).1) hCols hRead
  run_tac do liftM (recordBoundary "ACTUAL_B681_SAME_CORRECTION_AND_W")
  let join := fun (K R : Ker) (t : ℝ) (w : S4 × S4) =>
    ∫ s, ∫ z : S4, (K (t-s) (w.1,z)).comp (R s (z,w.2)) ∂μ
      ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) t))
  have hCorrected (t : ℝ) (ht : t ∈ band) (w : S4 × S4) :
      Heat t w = K t w + ∑' q : ℕ, ((-1 : ℝ)^(q+1)) • join K (W q) t w ∧
      ‖Heat t w - K t w‖ ≤ (Bschur*r*Real.exp (r*vol))*t^(m+1) := by
    obtain ⟨_,hKernel,hBd⟩ := hIdentify t ht
    exact ⟨(congrFun hKernel w).symm,hBd w⟩
  let α := fun (j : ℕ) (x : S4) => ∑ i : Fin k, ρ i x • Uloc i j (x,x)
  obtain ⟨Bα,hBα,hAlphaBd⟩ :=
    assembled_coefficients_bound (EuclideanSpace.basisFun (ι := Fin (n+n)) (𝕜 := ℂ)) ρ
      (fun i j x => Uloc i j (x,x)) hρb
      (fun i j v => (hUloc i j v).continuous.comp (continuous_id.prodMk continuous_id))
  have hDiagonal (t : ℝ) (ht : t ∈ band) (x : S4) :
      (4*Real.pi*t)^2 • K t (x,x) = ∑ j ∈ Finset.range (m+2+1), t^j • α j x := by
    have hGauss : gauss t (x,x) = ((4*Real.pi*t)^2)⁻¹ :=
      unit_sphere_diagonal_gaussian x t
    have hfac : (4*Real.pi*t)^2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht.1.ne')
    change (4*Real.pi*t)^2 •
        (∑ i : Fin k, ρ i x • (gauss t (x,x) • poly i t (x,x))) =
      ∑ j ∈ Finset.range (m+2+1), t^j • α j x
    simp only [hGauss]
    exact normalize_weighted_polynomial (fun i => ρ i x) (fun i j => Uloc i j (x,x))
      t ((4*Real.pi*t)^2) hfac (m+2+1)
  have hδ : 0 ≤ Bschur*r*Real.exp (r*vol) := mul_nonneg (mul_nonneg hBschur hr) (Real.exp_pos _).le
  have hCubic := normalized_diagonal_cubic_remainder m α
    (fun t x => K t (x,x)) (fun t x => Heat t (x,x)) Bα (Bschur*r*Real.exp (r*vol))
    hBα hδ hAlphaBd hDiagonal (fun t ht x => (hCorrected t ht (x,x)).2)
  exact ⟨Bschur, hBschur, W, hW0, hW, hWstep, hHeatCont, hHeatProj, hCorrected, hSupport, hUdiag,
    (fun t ht w v => (hKCalc t ht w v).2.2), hUdiag, hCubic⟩

run_cmd recordBoundary "SAME_SUPPLIED_PATCH_AND_NATIVE_SPECTRAL_HEAT_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SpectralHeatOfSuppliedFiniteNativeCoefficients
