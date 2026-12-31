import KnotHolonomy.ProofExecution20261113.S4SameOriginalSpectralHeatReadsItsIntrinsicFirstAxisCoefficient
import KnotHolonomy.ProofExecution20261113.S4SameAmbientTwistedHeatInActualFixedTube
import KnotHolonomy.ProofExecution20261113.S4SamePhysicalFixedTubeSuppliesItsCyclicCharacter
import KnotHolonomy.ProofExecution20261113.S4SameCyclicSpectralDiagonalCharacter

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

namespace KnotHolonomy.ProofExecution20261113.SameOriginalSpectralHeatGivesItsNonidentityCharacter

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B810:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B796_B731_B759_B589_IMPORTS"

local elab "same_original " h:ident : tactic =>
  Lean.Elab.Tactic.closeMainGoalUsing `sameOriginalField fun expected _ => do
    let proof := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName h.getId).fvarId
    let actual ← Lean.Meta.inferType proof
    let start ← liftM IO.getNumHeartbeats
    let compatible ← withTheReader Lean.Core.Context
      (fun ctx => { ctx with initHeartbeats := start, maxHeartbeats := 300000000 })
      (Lean.Meta.withReducible (Lean.Meta.isDefEq actual expected))
    unless compatible do
      throwError "The original proof field {h.getId} differs from the exact expected field"
    pure proof

private theorem sineHalfNonzero {r ν : ℕ} (hr : 0 < r) (hrν : r < ν) :
    Real.sin ((2 * Real.pi * (r : ℝ) / (ν : ℝ)) / 2) ≠ 0 := by
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hr.trans hrν
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrν' : (r : ℝ) < (ν : ℝ) := by exact_mod_cast hrν
  rw [show (2 * Real.pi * (r : ℝ) / (ν : ℝ)) / 2 = Real.pi * (r : ℝ) / (ν : ℝ) by ring]
  exact (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hr') hν)
    ((div_lt_iff₀ hν).2 (by simpa only [mul_comm] using mul_lt_mul_of_pos_left hrν' Real.pi_pos))).ne'

private theorem sumWithoutZero (N : ℕ) (f : ℕ → ℂ) (hf : f 0 = 0) :
    (∑ j ∈ Finset.Icc 0 N, f j) = ∑ j ∈ Finset.Icc 1 N, f j := by
  have hIndices : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hNotMem : 0 ∉ Finset.Icc 1 N := fun h => by
    have := (Finset.mem_Icc.mp h).1
    omega
  rw [hIndices, Finset.sum_insert hNotMem, hf, zero_add]

private theorem scaled_coefficient (w : ℂ) (t : ℝ) (ht : 0 < t) (j : ℕ) (hj : 1 ≤ j) :
    (t : ℂ)^j / ((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2) * w =
      ((4 * (Real.pi : ℂ))^2)⁻¹ * ((t : ℂ)^(j-1) * ((t : ℂ)⁻¹ * w)) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hPower : (t : ℂ)^j = (t : ℂ)^(j-1) * (t : ℂ) := by
    conv_lhs => rw [show j = (j-1)+1 by omega]
    rw [pow_succ]
  rw [hPower]
  field_simp [htC, hπ]

private theorem sum_first_coefficient (N : ℕ) (hN : 1 ≤ N) (weighted : ℝ → ℕ → ℂ)
    (value : ℕ → ℂ) (remainder : ℝ → ℂ)
    (hScaled : ∀ j, Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * weighted t j)
      (𝓝[Set.Ioi 0] 0) (𝓝 (value j)))
    (hRem : Tendsto remainder (𝓝[Set.Ioi 0] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ => remainder t + ∑ j ∈ Finset.Icc 1 N,
      (t : ℂ)^j / ((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2) * weighted t j)
      (𝓝[Set.Ioi 0] 0) (𝓝 (((4 * (Real.pi : ℂ))^2)⁻¹ * value 1)) := by
  let c : ℂ := ((4 * (Real.pi : ℂ))^2)⁻¹
  have hT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hAlg (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      Tendsto (fun t : ℝ => (t : ℂ)^j / ((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2) * weighted t j)
        (𝓝[Set.Ioi 0] 0) (𝓝 (if j = 1 then c * value 1 else 0)) := by
    have h₁ := (Finset.mem_Icc.mp hj).1
    have hValue : c * ((0 : ℂ)^(j-1) * value j) = if j = 1 then c * value 1 else 0 := by
      by_cases hj' : j = 1
      · subst j
        simp
      · have hSub : j - 1 ≠ 0 := by omega
        simp [hj', zero_pow hSub]
    have hL := ((hT.pow (j-1)).mul (hScaled j)).const_mul c
    rw [hValue] at hL
    refine hL.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (scaled_coefficient (weighted t j) t ht j h₁).symm
  have hSum := tendsto_finsetSum (Finset.Icc 1 N) hAlg
  have hMem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,hN⟩
  have hEval : (∑ j ∈ Finset.Icc 1 N, if j = 1 then c * value 1 else 0) = c * value 1 := by
    simp [hMem]
  rw [hEval] at hSum
  simpa only [zero_add] using hRem.add hSum

private theorem normalize_first_coefficient (θ : ℝ) (ell : ℕ) (C : ℂ)
    (hs : Real.sin (θ/2) ≠ 0) :
    ((4 * (Real.pi : ℂ))^2)⁻¹ *
      (((Real.pi / (Real.sin (θ/2))^2 : ℝ) : ℂ) *
        ((4 * (Real.sin (θ/2) : ℂ)) *
          (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
            Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) * C)) =
      -((Complex.I / (2 * (Real.pi : ℂ))) * C) *
        ((Real.sin ((ell : ℝ) * θ) : ℂ) / (Real.sin (θ/2) : ℂ)) := by
  let x : ℝ := (ell : ℝ) * θ
  have hNeg : -Complex.I * (ell : ℂ) * (θ : ℂ) = -(x : ℂ) * Complex.I := by
    dsimp only [x]
    push_cast
    ring
  have hPos : Complex.I * (ell : ℂ) * (θ : ℂ) = (x : ℂ) * Complex.I := by
    dsimp only [x]
    push_cast
    ring
  have hEuler : Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
      Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) =
      -(2 * Complex.I) * (Real.sin x : ℂ) := by
    rw [hNeg,hPos,← Complex.cos_sub_sin_I,← Complex.cos_add_sin_I,← Complex.ofReal_sin]
    ring
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsC : (Real.sin (θ/2) : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [hEuler, Complex.ofReal_div, Complex.ofReal_pow]
  change _ = -((Complex.I / (2 * (Real.pi : ℂ))) * C) * ((Real.sin x : ℂ) / _)
  field_simp [hπ, hsC]
  ring

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_original_spectral_heat_gives_its_nonidentity_character :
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
    ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
      (hC : ∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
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
        (P : S4 → Famb →L[ℂ] Famb) (Ga : Famb →L[ℂ] Famb) (ΓH : H ≃ₗᵢ[ℂ] H),
        (∀ y z : C, Ga (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (y,-z))) →
        (∀ x : H, WithLp.ofLp (ΓH x) = ((WithLp.ofLp x).1,-(WithLp.ofLp x).2)) →
        (∀ x : H, (fun p : S4 => J (ΓH x) p) =ᵐ[μ] fun p : S4 => Ga (J x p)) →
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
        ∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
        let θgen := 2 * Real.pi / (ν : ℝ);
        let Rg := RoundS4CyclicGeometry.sphereRotate θgen;
        let Rginv := RoundS4CyclicGeometry.sphereRotate (-θgen);
        ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Rg p))
          (liftP : (p : S4) → VP p ≃ₗᵢ[ℂ] VP (Rg p))
          (liftM : (p : S4) → VM p ≃ₗᵢ[ℂ] VM (Rg p)),
          (∀ (p : S4) (s : NativePlus p) (z : E.Fiber p),
            liftP p (s ⊗ₜ[ℂ] z) = S4NativeSpinLift.liftPlus θgen p s ⊗ₜ[ℂ] lift p z) →
          (∀ (p : S4) (s : NativeMinus p) (z : E.Fiber p),
            liftM p (s ⊗ₜ[ℂ] z) = S4NativeSpinLift.liftMinus θgen p s ⊗ₜ[ℂ] lift p z) →
        ∀ (Tdeck : S4 → M) (Tpow : ℕ → S4 → M),
          (∀ (p : S4) (v w : C),
            Tdeck (Rg p) (Xi (WithLp.toLp 2 (v,w))) =
              Xi (WithLp.toLp 2 (IP (Rg p) (liftP p (JP p v)), IM (Rg p) (liftM p (JM p w))))) →
          (∀ p : S4, Tpow 0 p = ContinuousLinearMap.id ℂ Famb) →
          (∀ (r : ℕ) (p : S4), Tpow (r + 1) p = (Tdeck p).comp (Tpow r (Rginv p))) →
          (∀ r : ℕ, Continuous (Tpow r)) →
        let AxisGeom := ↥RoundS4CyclicGeometry.axis;
        let fixedDeck : (p : AxisGeom) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
          fun p => Eq.mp
            (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
              (RoundS4CyclicGeometry.axis_fixed θgen (p : S4) p.property))
            (lift (p : S4));
        let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θgen : ℂ));
        let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θgen : ℂ));
        (∀ p : AxisGeom, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
          fixedDeck p (e 0) = eigFirst • e 0 ∧ fixedDeck p (e 1) = eigOther • e 1) →
        (∀ a : S4,
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          ∀ p ∈ chart.baseSet, ∀ v w : ASDSectors.SU2Model,
            E.determinant p ![chart.symmL ℂ p v, chart.symmL ℂ p w] =
              v 0 * w 1 - v 1 * w 0) →
        (∀ (σ τ : (p : S4) → E.Fiber p),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (σ p)) →
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (τ p)) →
          ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            mvfderiv (𝓡 4) (fun x => E.determinant x ![σ x, τ x]) p v =
              E.determinant p ![A σ p v, τ p] + E.determinant p ![σ p, A τ p v]) →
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
                      (let I:= (Fin 2 ⊕ Fin 2) × Fin 2;
                        let H := EuclideanSpace ℂ I;
                        let K := Matrix (Fin 2) (Fin 2) ℂ;
                        let M := S4AmbientClifford.M;
                        let W := Matrix I I ℂ;
                        let b₀ := S4StereographicMetric.basis;
                        let e := S4LocalTwistedCharts.fundamentalChart E q;
                        let phi := fun (q : S4StereographicMetric.S4) => (e.continuousLinearMapAt ℂ q).toLinearMap;
                        let V := H4 ⊗[ℂ] ASDSectors.SU2Model;
                        let tBasis : Basis I ℂ V := (EuclideanSpace.basisFun (Fin 2 ⊕ Fin 2) ℂ).toBasis.tensorProduct
                          (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
                        let hBasis := (EuclideanSpace.basisFun I ℂ).toBasis;
                        let rT : V ≃ₗ[ℂ] H := tBasis.equiv hBasis (Equiv.refl I);
                        let eP := fun (q : S4StereographicMetric.S4) =>
                          TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus q)).subtype (phi q);
                        let eM := fun (q : S4StereographicMetric.S4) =>
                          TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus q)).subtype (phi q);
                        let dN := fun (i : Fin 4) (z : Z) => fderiv ℝ (fun w : Z => (N w : E5)) z (b₀ i, (0 : E4));
                          let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (dN i z);
                          let Γg := fun (i : Fin 4) (z : Z) =>
                            S4FundamentalConnectionCoordinates.fundamentalGamma E A q (N z) (tN i z);
                          let Λ : Fin 4 → Z → W := fun i z => Matrix.kronecker
                            (S4GrassmannConnection.connectionForm (N z) (tN i z)) (1 : K) +
                              Matrix.kronecker (1 : M) (Γg i z);
                          let frameValue := fun (z : Z) (v w : C) => rT
                            (eP (N z) (∑ j : B, v j • cp j (N z)) + eM (N z) (∑ j : B, w j • cm j (N z)));
                          ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω ∧
                          (∀ (i : Fin 4) z, z ∈ Ω →
                            dN i z = fderiv ℝ (fun t : E4 => (N (t,z.2) : E5)) z.1 (b₀ i) ∧
                              inner ℝ (N z : E5) (dN i z) = 0) ∧
                          (∀ i, ContDiffOn ℝ ∞ (Γg i) Ω) ∧ (∀ i, ContDiffOn ℝ ∞ (Λ i) Ω) ∧
                          ∃ (J : Z → F₈ →L[ℂ] H) (Jinv : Z → H →L[ℂ] F₈),
                            ContDiffOn ℝ ∞ J Ω ∧ ContDiffOn ℝ ∞ Jinv Ω ∧
                            (∀ z ∈ Ω, ∀ v : F₈, Jinv z (J z v) = v) ∧
                            (∀ z ∈ Ω, ∀ v : H, J z (Jinv z v) = v) ∧
                            (∀ z ∈ Ω, ∃ Jy : F₈ ≃L[ℂ] H, Jy.toContinuousLinearMap = J z ∧
                              Jy.symm.toContinuousLinearMap = Jinv z) ∧
                            (∀ z ∈ Ω, ∀ v w : C, J z (Xi (WithLp.toLp 2 (v,w))) = frameValue z v w) ∧
                            ∀ z ∈ Ω, ∀ (i : Fin 4) (v : F₈),
                              (fderiv ℝ J z (b₀ i, (0 : E4))) v + Matrix.toEuclideanLin (Λ i z) (J z v) = J z (Γ i z v)) ∧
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
          ∃ B : ℝ, 0 ≤ B ∧ (∀ (t : ℝ), t ∈ band → ∀ x : S4,
            Heat t (x,x) = ((4 * Real.pi * t) ^ 2)⁻¹ •
              (α 0 x + t • α 1 x + t ^ 2 • α 2 x + remainder t x) ∧
            ‖remainder t x‖ ≤ B * t ^ 3) ∧
          let V := fun p : S4 => TangentSpace (𝓡 4) p;
          let Ktensor := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
              (v w : V p) =>
            S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
              (exteriorPower.ιMulti ℝ 2 ![v,w]);
          let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
              (e : Fin 4 → V p) =>
            (2 : ℂ) * Matrix.trace
              (Ktensor a p hp (e 0) (e 1) * Ktensor a p hp (e 2) (e 3) -
                Ktensor a p hp (e 0) (e 2) * Ktensor a p hp (e 1) (e 3) +
                Ktensor a p hp (e 0) (e 3) * Ktensor a p hp (e 1) (e 2));
          let tr := fun L : M => LinearMap.trace ℂ Famb (Ga.toLinearMap.comp L.toLinearMap);
          let heatIntegral := fun t : ℝ => ∫ x : S4, tr (Heat t (x,x)) ∂μ;
          let Axis := ↥RoundS4CyclicGeometry.axis;
          let normalRadius := fun p : S4 => Real.sqrt (((p : E5) 3)^2 + ((p : E5) 4)^2);
          (∀ p : Axis, ∃ e : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (p : S4)),
            e.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
            (∀ i j, S4StereographicMetric.roundInner (p : S4) (e i) (e j) = if i = j then 1 else 0) ∧
            S4OutwardNativeOrientation.ambientColumn (p : S4) (e 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
            S4OutwardNativeOrientation.ambientColumn (p : S4) (e 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5)) ∧
          (∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 4 ∧
            ∀ (r : ℕ), 0 < r → r < ν → ∀ y : S4, normalRadius y < Real.sin ε →
              let x := (Rginv^[r]) y;
              (∑ i : Fin k, (ρ i y : ℂ) * tr ((Tpow r y).comp (Uloc i 0 (x,y)))) = 0) ∧
          (∀ (i : Fin k) (j : ℕ), Continuous (Uloc i j)) ∧
          let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
            fun p => (eigFirst - eigOther)⁻¹ • (fixedDeck p).toLinearEquiv.toLinearMap -
              ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
          let readProj := fun (a : S4) (p : Axis) =>
            let ec := S4LocalTwistedCharts.fundamentalChart E a;
            LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
              ((ec.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
                ((proj p).comp (ec.symmL ℂ (p : S4)).toLinearMap));
          (∃ (axisBivector : (p : Axis) → ⋀[ℝ]^2 (V (p : S4))) (lineCurvature : Axis → ℂ),
            (∀ (p : Axis) (e : Basis (Fin 4) ℝ (V (p : S4))),
              e.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) →
              (∀ i j, S4StereographicMetric.roundInner (p : S4) (e i) (e j) = if i = j then 1 else 0) →
              S4OutwardNativeOrientation.ambientColumn (p : S4) (e 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) →
              S4OutwardNativeOrientation.ambientColumn (p : S4) (e 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5) →
              axisBivector p = exteriorPower.ιMulti ℝ 2 ![e 0,e 1]) ∧
            (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
              let F := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
                E A hA hC a (p : S4) hp (axisBivector p);
              lineCurvature p = Matrix.trace (readProj a p * F)) ∧
            Continuous lineCurvature ∧
            (∀ (r : ℕ), 0 < r → r < ν → ∀ p : Axis,
              let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
              let x := (Rginv^[r]) (p : S4);
              (∑ i : Fin k, (ρ i (p : S4) : ℂ) *
                tr ((Tpow r (p : S4)).comp (Uloc i 1 (x,p)))) =
                (4 * (Real.sin (θ / 2) : ℂ)) *
                  (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
                    Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) * lineCurvature p) ∧
            let E2 := EuclideanSpace ℝ (Fin 2);
            let axisEmb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
            ∃ axChart : E2 → Axis,
              (∀ u : E2, (axChart u : S4) = S4StereographicMetric.sphereMap false (axisEmb u)) ∧
              Measurable axChart ∧
              let area := Measure.map axChart ((volume : Measure E2).withDensity
                (fun u : E2 => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (axisEmb u))^2)));
              IsFiniteMeasure area ∧ Integrable lineCurvature area ∧
              let lineMass := (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p : Axis, lineCurvature p ∂area);
              ∀ (Udeck : H ≃ₗᵢ[ℂ] H) (Vminus : Submodule ℂ H) [FiniteDimensional ℂ Vminus]
                (rep : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vminus),
                (∀ x : H, x ∈ Vminus ↔ (x,0) ∈ D.graph ∧ ΓH x = -x) →
                Continuous Tdeck →
                (∀ x : H, (fun p : S4 => J (Udeck x) p) =ᵐ[μ]
                  fun p : S4 => Tdeck p (J x (Rginv p))) →
                (∀ (r : ℕ) (t : ℝ≥0), 0 < t →
                  (∑' i, inner ℂ (eig i) (ΓH (((fun x : H => Udeck x)^[r]) (T t (eig i))))) =
                    -LinearMap.trace ℂ Vminus (rep (Multiplicative.ofAdd (r : ZMod (2 * ν))))) →
                ∀ (r : ℕ), 0 < r → r < ν →
                  let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
                  let ratio := (Real.sin ((ell : ℝ) * θ) : ℂ) / (Real.sin (θ / 2) : ℂ);
                  let physicalTrace := fun t : ℝ => ∫ p : S4,
                    tr ((Tpow r p).comp (Heat t ((Rginv^[r]) p,p))) ∂μ;
                  let traceK := LinearMap.trace ℂ Vminus
                    (rep (Multiplicative.ofAdd (r : ZMod (2 * ν))));
                  Tendsto physicalTrace (𝓝[Set.Ioi 0] 0) (𝓝 (-lineMass * ratio)) ∧
                  (∀ t : ℝ, 0 < t → physicalTrace t = -traceK) ∧
                  traceK = lineMass * ratio) ∧
          ∀ (Vminus : Submodule ℂ H) [FiniteDimensional ℂ Vminus]
            (rep : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vminus),
            (∀ x : H, x ∈ Vminus ↔ (x,0) ∈ D.graph ∧ ΓH x = -x) →
            (∀ t : ℝ, 0 < t →
              heatIntegral t = -LinearMap.trace ℂ Vminus (rep (Multiplicative.ofAdd (0 : ZMod (2 * ν))))) →
              ∃ (wedgeForm : (x : S4) → AlternatingMap ℝ (V x) ℂ (Fin 4)) (density : S4 → ℂ),
                (∀ (a x : S4) (ha : x ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (e : Fin 4 → V x),
                  wedgeForm x e = wedge a x ha e) ∧
                (∀ (x : S4) (e : Fin 4 → V x),
                  wedgeForm x e = (S4OutwardRoundVolume.outwardRoundVolume x e : ℂ) * density x) ∧
                Continuous density ∧ Integrable density μ ∧
                (∀ x : S4, tr (α 0 x) = 0 ∧ tr (α 1 x) = 0 ∧
                  tr (α 2 x) / ((4 * (Real.pi : ℂ))^2) = -density x / (8 * (Real.pi : ℂ)^2)) ∧
                Tendsto heatIntegral (𝓝[Set.Ioi 0] 0) (𝓝 (-(∫ x : S4, density x ∂μ) / (8 * (Real.pi : ℂ)^2))) ∧
                (Module.finrank ℂ Vminus : ℂ) = (∫ x : S4, density x ∂μ) / (8 * (Real.pi : ℂ)^2) ∧
                ∀ t : ℝ, 0 < t → heatIntegral t = -(Module.finrank ℂ Vminus : ℂ) := by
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
  intro n C F H IP IM JP JM Xi J P Ga ΓH hGa hΓH hGraded hJP hJM hBlock hIPSmooth hIMSmooth hJPSmooth hJMSmooth hJRaw
    TP TM D D₂ hGraph hSquare hCoreP hCoreM readP readM Dnat
    band M Ker joint projected angle gauss
    PP PM cPP bPP cPM bPM hPP hPM QP QM eP eM LP LM hLP hLM hJ hP hTangent
    ι _ eig ev e T hEigRead hEigProj hDiag hNorm hMult Ccount Aeval porder
    hCount0 hEval0 hCount hEval Heat m hm Camb XiAmb jointPos
    ν ell hEll hEllν θgen Rg Rginv lift liftP liftM hLiftP hLiftM Tdeck Tpow hDeck hPowZero hPowRec
    hPowCont AxisGeom fixedDeck eigFirst eigOther hEigen hDet hDetLeibniz
  run_tac do liftM (recordBoundary "ORIGINAL_HEAT_AND_ORDERED_DECK_INPUTS")
  have hSupply :=
    S4SameOriginalSpectralHeatReadsItsIntrinsicFirstAxisCoefficient.the_same_original_spectral_heat_reads_its_intrinsic_first_axis_coefficient.{u,v}
      E A hA hLeib hHerm gSP gSM iSP iSM completeSP completeSM n
      IP IM JP JM Xi J P Ga ΓH hGa hΓH hGraded hJP hJM hBlock hIPSmooth hIMSmooth hJPSmooth hJMSmooth hJRaw
      TP TM D D₂ hGraph hSquare hCoreP hCoreM
      PP PM cPP bPP cPM bPM hPP hPM eP eM LP LM hLP hLM hJ hP hTangent
      ι eig ev e T hEigRead hEigProj hDiag hNorm hMult
      Ccount Aeval porder hCount0 hEval0 hCount hEval m hm
      ν ell hEll hEllν lift liftP liftM hLiftP hLiftM Tdeck Tpow hDeck hPowZero hPowRec
      hPowCont hEigen hDet hDetLeibniz
  run_tac do liftM (recordBoundary "SAME_B796_HEAT_WITNESS_APPLIED")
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
  have hPhysical := hChosen7.1
  have hSpectral := hChosen7.2
  have hRhoSmooth := hPhysical.2.2.2.2.1
  have hC₁ := hPhysical.2.2.2.1
  refine ⟨k,a,ρ,Uloc,R,C₀,C₁,?_,?_⟩
  · same_original hPhysical
  obtain ⟨Bschur,hBschur,W,hW₀,hWJoint,hWRec,hHeatCont,hHeatProj,hVolterra,hSupport,
    hDiagonal,hGaussian,hAlpha,B,hB,hRemainder,hBases,hLeadingZero,hUlocCont,hLineData,hIdentity⟩ :=
    hSpectral
  refine ⟨Bschur,hBschur,W,hW₀,hWJoint,hWRec,hHeatCont,hHeatProj,hVolterra,hSupport,
    hDiagonal,hGaussian,hAlpha,B,hB,hRemainder,?_⟩
  intro V Ktensor wedge tr heatIntegral Axis normalRadius
  refine ⟨hBases,hLeadingZero,hUlocCont,?_⟩
  intro proj readProj
  refine ⟨?_,?_⟩
  swap
  · exact hIdentity
  obtain ⟨axisBivector,lineCurvature,hAxisBivector,hLineChart,hCurvatureCont,hFirstAxis⟩ := hLineData
  refine ⟨axisBivector,lineCurvature,hAxisBivector,hLineChart,hCurvatureCont,hFirstAxis,?_⟩
  run_tac do liftM (recordBoundary "UNCHANGED_NATIVE_PATCHES_LINE_CURVATURE_AND_IDENTITY")
  intro E2 axisEmb
  obtain ⟨_,Faxis,_,hFaxis,_,_,_⟩ :=
    S4ActualFixedAxisNormalTubeAndGaussianPhase.the_original_fixed_axis_has_its_actual_normal_tube_and_phase
  obtain ⟨_,_,_,axChart,hChart,hChartMeas,hFinite,_,_⟩ :=
    S4ActualFixedAxisTubeRoundMeasure.actual_fixed_tube_transports_round_volume_with_exact_normal_weight
      Faxis hFaxis
  refine ⟨axChart,hChart,hChartMeas,?_⟩
  intro area
  letI : IsFiniteMeasure area := hFinite
  have hCoordinate (i : Fin 5) :
      Continuous (fun p : S4StereographicMetric.S4 => (p : E5) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i).comp continuous_subtype_val
  have hAxisClosed : IsClosed RoundS4CyclicGeometry.axis :=
    (isClosed_eq (hCoordinate 3) continuous_const).inter
      (isClosed_eq (hCoordinate 4) continuous_const)
  letI : CompactSpace Axis := isCompact_iff_compactSpace.mp hAxisClosed.isCompact
  have hCurvatureInt : Integrable lineCurvature area :=
    hCurvatureCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hFinite,hCurvatureInt,?_⟩
  intro lineMass Udeck Vminus _ rep _hKernel hTdeckCont hUdeck hHilbertTrace
  run_tac do liftM (recordBoundary "SAME_INTRINSIC_CURVATURE_IN_ACTUAL_FIXED_AXIS_AREA")
  have hν : 0 < ν := hEll.trans hEllν
  have hHeatEigen (t : ℝ≥0) (_ht : 0 < t) (i : ι) :
      T t (eig i) = (Real.exp (-(t : ℝ) * (ev i)^2) : ℂ) • eig i := by
    classical
    apply eig.repr.injective
    apply lp.ext
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp only [hMult, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    · have hj : eig.repr (eig i) j = 0 := by
        rw [eig.repr_self]
        exact lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i 1 h
      simp only [hMult, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hj, mul_zero]
  obtain ⟨Ts,hTsZero,hTsRec,_,_,hSpecTrace⟩ :=
    S4SameCyclicSpectralDiagonalCharacter.same_graded_cyclic_diagonal_integral_is_negative_kernel_character.{v,u}
      (n+n) ι ev Ccount hCount0 hCount (fun i p => e i p) Aeval porder hEval0
      (fun i => (e i).continuous) hEval H J eig hEigRead
      ν hν Udeck ΓH Tdeck Ga hTdeckCont hUdeck hGraded T Vminus rep hHeatEigen hHilbertTrace
  have hSamePowers (r : ℕ) : Ts r = Tpow r := by
    induction r with
    | zero =>
        funext p
        rw [hTsZero,hPowZero]
    | succ r ih =>
        funext p
        rw [hTsRec,hPowRec,ih]
  let heatRead (r : ℕ) (t : ℝ) (p : S4StereographicMetric.S4) : ℂ :=
    tr ((Tpow r p).comp (Heat t ((Rginv^[r]) p,p)))
  let kernelTrace (r : ℕ) : ℂ :=
    LinearMap.trace ℂ Vminus (rep (Multiplicative.ofAdd (r : ZMod (2 * ν))))
  have hTraceActual (r : ℕ) (t : ℝ) (ht : 0 < t) :
      Integrable (heatRead r t) μ ∧ (∫ p, heatRead r t p ∂μ) = -kernelTrace r := by
    let τ : ℝ≥0 := ⟨t,ht.le⟩
    have hτ : 0 < τ := ht
    have hτReal : (τ : ℝ) = t := rfl
    have hSpec := hSpecTrace r τ hτ
    rw [hSamePowers r] at hSpec
    refine ⟨?_,?_⟩
    · simpa only [heatRead, tr, Heat, Rginv, θgen, μ, F, hτReal,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc] using hSpec.1
    · simpa only [heatRead, tr, Heat, Rginv, θgen, μ, F, hτReal, kernelTrace,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc] using hSpec.2.1
  run_tac do liftM (recordBoundary "SAME_B589_POWERS_AND_POINTWISE_HEAT_TRACE")
  obtain ⟨ε,hε,hεπ,hLeading⟩ := hLeadingZero
  have hHalf : ε < Real.pi / 2 := by linarith [Real.pi_pos]
  let vol := max 1 (μ.real (Set.univ : Set S4StereographicMetric.S4))
  let rate := C₁ * ((4 * Real.pi)^2)⁻¹
  let Btube := Bschur * rate * Real.exp (rate * vol)
  have hRate : 0 ≤ rate := mul_nonneg hC₁ (inv_nonneg.mpr (sq_nonneg _))
  have hB : 0 ≤ Btube := mul_nonneg (mul_nonneg hBschur hRate) (Real.exp_pos _).le
  intro r hr hrν θ ratio physicalTrace traceK
  let Wnormal := ℝ × ℝ
  let radius := fun z : Wnormal => Real.sqrt (z.1^2 + z.2^2)
  let x := fun y : S4StereographicMetric.S4 => (Rginv^[r]) y
  let phaseAngle := fun y : S4StereographicMetric.S4 =>
    InnerProductGeometry.angle (y : E5) (x y : E5)
  let tube := {y : S4StereographicMetric.S4 | normalRadius y < Real.sin ε}
  let K := fun (t : ℝ) (y : S4StereographicMetric.S4) => ∑ i : Fin k, ρ i y •
    ((((4 * Real.pi * t)^2)⁻¹ * Real.exp (-(phaseAngle y)^2 / (4*t))) •
      ∑ j ∈ Finset.range (m+2+1), t^j • Uloc i j (x y,y))
  let aLocal := fun (j : ℕ) (y : S4StereographicMetric.S4) => ∑ i : Fin k, (ρ i y : ℂ) *
    tr ((Tpow r y).comp (Uloc i j (x y,y)))
  let s := Real.sin (θ / 2)
  let phase := fun z : Wnormal => 4 * (Real.arcsin (|s| * Real.sin (radius z)))^2
  let ball := {q : Axis × Wnormal | radius q.2 < ε}
  let jac := fun z : Wnormal => (Real.cos (radius z))^2 * Real.sinc (radius z)
  let weight := fun (t : ℝ) (y : S4StereographicMetric.S4) =>
    (Real.exp (-(phaseAngle y)^2 / (4*t)) : ℂ)
  let coeff := fun (t : ℝ) (j : ℕ) => (t : ℂ)^j / ((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2)
  let remainder := fun (t : ℝ) =>
    (∫ y : S4StereographicMetric.S4, tr ((Tpow r y).comp (Heat t (x y,y) - K t y)) ∂μ) +
       ∑ j ∈ Finset.Icc 0 (m+2), coeff t j * ∫ y in tubeᶜ, weight t y * aLocal j y ∂μ
  have hTail (t : ℝ) (ht : t ∈ band) (y : S4StereographicMetric.S4) :
      ‖Heat t (x y,y) - K t y‖ ≤ Btube * t^(m+1) :=
    (hVolterra t ht (x y,y)).2
  have hTube :=
    S4SameAmbientTwistedHeatInActualFixedTube.same_ambient_twisted_heat_localizes_on_its_actual_fixed_tube
      n k ν r m ε hr hrν hε hHalf Ga Heat ρ Uloc Tpow Btube hB (hPowCont r)
      (fun i => (hRhoSmooth i).continuous) hUlocCont hTail
      (fun t ht => (hTraceActual r t ht.1).1)
  obtain ⟨Fnormal,axisChart,_,_,_,_,hAxisChart,⟨tubeEquiv,hTubeValue⟩,_,hA,_,hRem,hExp⟩ :=
    hTube
  have hSameChart : axisChart = axChart :=
    funext fun u => Subtype.ext ((hAxisChart u).trans (hChart u).symm)
  subst axisChart
  let coeffField := fun (j : ℕ) (q : Axis × Wnormal) =>
    if radius q.2 < ε then (jac q.2 : ℂ) * aLocal j (Fnormal q) else 0
  let weighted := fun (t : ℝ) (f : Axis × Wnormal → ℂ) =>
    ∫ q, (if radius q.2 < ε then (Real.exp (-phase q.2 / (4*t)) : ℂ) * f q else 0)
      ∂(area.prod (volume : Measure Wnormal))
  have hE : ∀ q : ↥ball, (tubeEquiv q : S4StereographicMetric.S4) = Fnormal q.1 := hTubeValue
  have hExpansion (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      physicalTrace t = remainder t +
        ∑ j ∈ Finset.Icc 0 (m+2), coeff t j * weighted t (coeffField j) :=
    hExp t ht
  run_tac do liftM (recordBoundary "SAME_B731_TUBE_ERROR_AND_ZERO_CHART")
  have hZero (q : Axis × Wnormal) : coeffField 0 q = 0 := by
    change (if radius q.2 < ε then (jac q.2 : ℂ) * aLocal 0 (Fnormal q) else 0) = 0
    split
    · rename_i hq
      let qb : ↥ball := ⟨q,hq⟩
      have hFq : Fnormal q ∈ tube := by
        rw [← hE qb]
        exact (tubeEquiv qb).2
      have hZeroAt : aLocal 0 (Fnormal q) = 0 := hLeading r hr hrν (Fnormal q) hFq
      rw [hZeroAt,mul_zero]
    · rfl
  have hWZero (t : ℝ) : weighted t (coeffField 0) = 0 := by
    simp only [weighted,hZero,mul_zero,ite_self,integral_zero]
  have hPositive (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      physicalTrace t = remainder t +
        ∑ j ∈ Finset.Icc 1 (m+2), coeff t j * weighted t (coeffField j) := by
    rw [hExpansion t ht, sumWithoutZero (m+2) _ (by rw [hWZero,mul_zero])]
  let firstFactor : ℂ := (4 * (s : ℂ)) *
    (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
      Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)))
  have hFirst (y : Axis) : coeffField 1 (y,(0 : Wnormal)) = firstFactor * lineCurvature y :=
    ((hA 1).2.2.2 y).trans (hFirstAxis r hr hrν y)
  have hs : s ≠ 0 := sineHalfNonzero hr hrν
  let Q := fun j : ℕ => ((Real.pi / s^2 : ℝ) : ℂ) * (∫ y : Axis, coeffField j (y,0) ∂area)
  have hScale (j : ℕ) :
      Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * weighted t (coeffField j))
        (𝓝[Set.Ioi 0] 0) (𝓝 (Q j)) := by
    obtain ⟨hMeas,hBound,hCont,_⟩ := hA j
    exact S4FixedSurfaceNormalHeatLocalization.round_normal_gaussian_scaling Axis area θ ε
      hs hε hHalf (coeffField j) ⟨hMeas,hBound,hCont⟩
  have hSum := sum_first_coefficient (m+2) (by omega)
    (fun t j => weighted t (coeffField j)) Q remainder hScale hRem
  have hAxisIntegral : (∫ y : Axis, coeffField 1 (y,0) ∂area) =
      firstFactor * (∫ y : Axis, lineCurvature y ∂area) := by
    calc
      _ = ∫ y : Axis, firstFactor * lineCurvature y ∂area :=
        integral_congr_ae (Filter.Eventually.of_forall hFirst)
      _ = _ := integral_const_mul _ _
  have hNormalized : ((4 * (Real.pi : ℂ))^2)⁻¹ * Q 1 = -lineMass * ratio := by
    change ((4 * (Real.pi : ℂ))^2)⁻¹ *
      (((Real.pi / s^2 : ℝ) : ℂ) * (∫ y : Axis, coeffField 1 (y,0) ∂area)) = _
    rw [hAxisIntegral]
    exact normalize_first_coefficient θ ell (∫ y : Axis, lineCurvature y ∂area) hs
  rw [hNormalized] at hSum
  run_tac do liftM (recordBoundary "ORIGINAL_FIRST_COEFFICIENT_COMPLEX_CURVATURE_INTEGRAL")
  have hBand : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, t ∈ Set.Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  have hPhysical : Tendsto physicalTrace (𝓝[Set.Ioi 0] 0) (𝓝 (-lineMass * ratio)) := by
    refine hSum.congr' ?_
    filter_upwards [hBand] with t ht
    exact (hPositive t ht).symm
  have hExact (t : ℝ) (ht : 0 < t) : physicalTrace t = -traceK := (hTraceActual r t ht).2
  have hConstant : Tendsto physicalTrace (𝓝[Set.Ioi 0] 0) (𝓝 (-traceK)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hBand] with t ht
    exact (hExact t ht.1).symm
  refine ⟨hPhysical,hExact,?_⟩
  apply neg_injective
  simpa only [neg_mul] using tendsto_nhds_unique hConstant hPhysical

run_cmd recordBoundary "ORIGINAL_NONIDENTITY_CHARACTER_AND_IDENTITY"

end KnotHolonomy.ProofExecution20261113.SameOriginalSpectralHeatGivesItsNonidentityCharacter
