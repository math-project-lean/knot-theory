import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SmoothCutoffRoundEnergy

universe u

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B398:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d7f1fb5dc868_B398_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B398" then
    IO.FS.withFile "B398_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev S4 := S4StereographicMetric.S4
private abbrev RoundMeasure := S4RoundVolume.roundVolume
private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p
private abbrev Projected (p : S4) (i : Fin 5) : Tangent p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private theorem projected_cutoff_derivative_continuous (χ : S4 → ℝ)
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (i : Fin 5) :
    Continuous (fun p : S4 => mvfderiv (𝓡 4) χ p (Projected p i)) := by
  have hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (Projected p i)) :=
    S4TwistedDiracSmooth.projected_constant_field_smooth (EuclideanSpace.single i (1 : ℝ))
  have hT : Continuous (tangentMap (𝓡 4) 𝓘(ℝ, ℝ) χ) :=
    hχ.continuous_tangentMap (by simp)
  have hSnd : ContMDiff (𝓘(ℝ, ℝ)).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle 𝓘(ℝ, ℝ) ℝ => q.snd) :=
    contMDiff_snd_tangentBundle_modelSpace _ _
  have hComp := hSnd.continuous.comp (hT.comp hX.continuous)
  change Continuous (fun p : S4 =>
    (tangentMap (𝓡 4) 𝓘(ℝ, ℝ) χ (Bundle.TotalSpace.mk' E4 p (Projected p i))).snd) at hComp
  exact hComp

private theorem cutoff_bounds (χ : S4 → ℝ)
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ p : S4, ‖χ p‖ ≤ M) ∧
      ∀ (p : S4) (i : Fin 5), ‖mvfderiv (𝓡 4) χ p (Projected p i)‖ ≤ M := by
  classical
  have hc : IsCompact (Set.univ : Set S4) := isCompact_univ
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hi (i : Fin 5) : ∃ L : ℝ, ∀ p : S4,
      ‖mvfderiv (𝓡 4) χ p (Projected p i)‖ ≤ L := by
    obtain ⟨L, hL⟩ := hc.exists_bound_of_continuousOn
      (projected_cutoff_derivative_continuous χ hχ i).continuousOn
    exact ⟨L, fun p => hL p (mem_univ p)⟩
  choose L hL using hi
  let R' := max 0 R
  let L' (i : Fin 5) := max 0 (L i)
  have hL' (i : Fin 5) : 0 ≤ L' i := le_max_left _ _
  have hSum : 0 ≤ ∑ i, L' i := Finset.sum_nonneg fun i _ => hL' i
  refine ⟨R' + ∑ i, L' i, add_nonneg (le_max_left _ _) hSum, ?_, ?_⟩
  · intro p
    exact (hR p (mem_univ p)).trans ((le_max_right 0 R).trans (le_add_of_nonneg_right hSum))
  · intro p i
    refine (hL i p).trans ((le_max_right 0 (L i)).trans ?_)
    exact (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => hL' j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (le_max_left 0 R))

private theorem cutoff_derivative_zero {χ : S4 → ℝ} {p : S4} (hp : p ∉ tsupport χ) :
    χ p = 0 ∧ mvfderiv (𝓡 4) χ p = 0 := by
  have hzero : χ =ᶠ[𝓝 p] (fun _ : S4 => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hp
  have hv : χ p = 0 := hzero.eq_of_nhds
  have hm := hzero.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))
  refine ⟨hv, ?_⟩
  simp only [mvfderiv, hm, mfderiv_const, ContinuousLinearMap.comp_zero]

run_cmd recordBoundary "ACTUAL_PROJECTED_CUTOFF_BOUNDS_AND_SUPPORT_READY"

private theorem norm_smul_sq_le {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a M : ℝ} (ha : ‖a‖ ≤ M) (x : W) : ‖a • x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg a) ha 2) (sq_nonneg _)

private theorem norm_add_smul_sq_le {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a b M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (x y : W) :
    ‖a • x + b • y‖ ^ 2 ≤ 2 * M ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hsum : ‖a • x + b • y‖ ≤ M * (‖x‖ + ‖y‖) := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ ≤ M * ‖x‖ + M * ‖y‖ := by
        simp only [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      _ = M * (‖x‖ + ‖y‖) := (mul_add _ _ _).symm
  have hsq : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  calc
    ‖a • x + b • y‖ ^ 2 ≤ (M * (‖x‖ + ‖y‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ = M ^ 2 * (‖x‖ + ‖y‖) ^ 2 := mul_pow _ _ _
    _ ≤ M ^ 2 * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by ring

private theorem energy_bound_at_point {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a M : ℝ} (ha : ‖a‖ ≤ M) (b : Fin 5 → ℝ) (hb : ∀ i, ‖b i‖ ≤ M)
    (x : W) (y : Fin 5 → W) :
    ‖a • x‖ ^ 2 + ∑ i, ‖a • y i + b i • x‖ ^ 2 ≤
      (1 + 12 * M ^ 2) * (‖x‖ ^ 2 + ∑ i, ‖y i‖ ^ 2) := by
  let S := ‖x‖ ^ 2
  let J := ∑ i, ‖y i‖ ^ 2
  have hS : 0 ≤ S := sq_nonneg _
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj : 2 * M ^ 2 ≤ 1 + 12 * M ^ 2 := by linarith [sq_nonneg M]
  calc
    _ ≤ M ^ 2 * S + ∑ i, 2 * M ^ 2 * (‖y i‖ ^ 2 + S) :=
      add_le_add (norm_smul_sq_le ha x)
        (Finset.sum_le_sum fun i _ => norm_add_smul_sq_le ha (hb i) (y i) x)
    _ = (11 * M ^ 2) * S + (2 * M ^ 2) * J := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change M ^ 2 * S + 2 * M ^ 2 * (J + (5 : ℝ) * S) = _
      ring
    _ ≤ (1 + 12 * M ^ 2) * S + (1 + 12 * M ^ 2) * J :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg M]) hS)
        (mul_le_mul_of_nonneg_right hj hJ)
    _ = _ := (mul_add _ _ _).symm

private theorem integral_energy_bound (N : ℝ) (s j s' j' : S4 → ℝ)
    (hs : Integrable s RoundMeasure) (hj : Integrable j RoundMeasure)
    (hs' : Integrable s' RoundMeasure) (hj' : Integrable j' RoundMeasure)
    (h : ∀ p, s' p + j' p ≤ N * (s p + j p)) :
    (∫ p, s' p ∂RoundMeasure) + (∫ p, j' p ∂RoundMeasure) ≤
      N * ((∫ p, s p ∂RoundMeasure) + (∫ p, j p ∂RoundMeasure)) := by
  rw [← integral_add' hs' hj', ← integral_add' hs hj, ← integral_const_mul]
  exact integral_mono (hs'.add hj') ((hs.add hj).const_mul N) h

run_cmd recordBoundary "POINTWISE_AND_ROUND_INTEGRAL_ENERGY_READY"

section Cutoff
variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
variable [VectorBundle ℝ TensorModel V]

private abbrev SmoothSection (σ : (p : S4) → V p) :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p))

private theorem smooth_cutoff_energy (D : CovariantDerivative (𝓡 4) TensorModel V)
    (measured : ∀ σ : (p : S4) → V p, SmoothSection σ →
      ∃ (s : S4NativeRoundL2Quotient.RoundL2Raw V)
        (j : S4NativeMeasuredJetQuotient.RoundJetRaw V TensorModel),
        (∀ p, s.1 p = σ p) ∧ (∀ p, j.1 p = D σ p))
    (χ : S4 → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) :
    ∃ N : ℝ, 0 < N ∧ ∀ σ : (p : S4) → V p, SmoothSection σ →
      let τ := fun p : S4 => χ p • σ p;
      SmoothSection τ ∧
      (∀ (p : S4) (v : Tangent p),
        D τ p v = χ p • D σ p v + mvfderiv (𝓡 4) χ p v • σ p) ∧
      (∀ p : S4, p ∉ tsupport χ → τ p = 0 ∧ ∀ v : Tangent p, D τ p v = 0) ∧
      ∃ (s : S4NativeRoundL2Quotient.RoundL2Raw V)
        (j : S4NativeMeasuredJetQuotient.RoundJetRaw V TensorModel),
        (∀ p : S4, s.1 p = τ p ∧ j.1 p = D τ p) ∧
        (∫ p : S4, ‖s.1 p‖ ^ 2 ∂RoundMeasure) +
          (∫ p : S4, ∑ i : Fin 5, ‖j.1 p (Projected p i)‖ ^ 2 ∂RoundMeasure) ≤
        N * ((∫ p : S4, ‖σ p‖ ^ 2 ∂RoundMeasure) +
          (∫ p : S4, ∑ i : Fin 5, ‖D σ p (Projected p i)‖ ^ 2 ∂RoundMeasure)) := by
  obtain ⟨M, _, hχB, hdB⟩ := cutoff_bounds χ hχ
  let N := 1 + 12 * M ^ 2
  refine ⟨N, by dsimp [N]; positivity, ?_⟩
  intro σ hσ τ
  have hτ : SmoothSection τ := hχ.smul_section hσ
  have hLeibniz (p : S4) (v : Tangent p) :
      D τ p v = χ p • D σ p v + mvfderiv (𝓡 4) χ p v • σ p := by
    have h := D.isCovariantDerivativeOnUniv.leibniz (x := p)
      (hσ.mdifferentiableAt (by simp)) (hχ.mdifferentiableAt (by simp))
    exact congrArg (fun f : Tangent p →L[ℝ] V p => f v) h
  have hSupport (p : S4) (hp : p ∉ tsupport χ) : τ p = 0 ∧ ∀ v : Tangent p, D τ p v = 0 := by
    obtain ⟨hχp, hdp⟩ := cutoff_derivative_zero hp
    constructor
    · change χ p • σ p = 0
      rw [hχp, zero_smul]
    · intro v
      simp only [hLeibniz, hχp, hdp, ContinuousLinearMap.zero_apply, zero_smul, add_zero]
  obtain ⟨s, j, hs, hj⟩ := measured σ hσ
  obtain ⟨s', j', hs', hj'⟩ := measured τ hτ
  have hIs : Integrable (fun p : S4 => ‖σ p‖ ^ 2) RoundMeasure :=
    s.2.2.congr (Eventually.of_forall fun p => congrArg (fun z : V p => ‖z‖ ^ 2) (hs p))
  have hIj : Integrable (fun p : S4 => ∑ i : Fin 5, ‖D σ p (Projected p i)‖ ^ 2) RoundMeasure :=
    j.2.2.congr (Eventually.of_forall fun p => by simp only [hj p])
  refine ⟨hτ, hLeibniz, hSupport, s', j', fun p => ⟨hs' p, hj' p⟩, ?_⟩
  apply integral_energy_bound N _ _ _ _ hIs hIj s'.2.2 j'.2.2
  intro p
  simp only [hs' p, hj' p, hLeibniz]
  change ‖χ p • σ p‖ ^ 2 + (∑ i : Fin 5,
      ‖χ p • D σ p (Projected p i) + mvfderiv (𝓡 4) χ p (Projected p i) • σ p‖ ^ 2) ≤ _
  exact energy_bound_at_point (hχB p) (fun i => mvfderiv (𝓡 4) χ p (Projected p i)) (hdB p)
    (σ p) (fun i => D σ p (Projected p i))

end Cutoff

run_cmd recordBoundary "GENERIC_EXACT_CUTOFF_LEIBNIZ_RAW_AND_ENERGY_READY"

theorem plus_smooth_cutoff_round_energy :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  let V := TwistedPlus E;
        let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
        let μ := S4RoundVolume.roundVolume;
        let X := fun (p : S4) (i : Fin 5) =>
          S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
        ∀ (χ : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ →
          ∃ N : ℝ, 0 < N ∧
          ∀ (σ : (p : S4) → V p),
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            let τ := fun p : S4 => χ p • σ p;
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p)) ∧
            (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              D τ p v = χ p • D σ p v + mvfderiv (𝓡 4) χ p v • σ p) ∧
            (∀ p : S4, p ∉ tsupport χ → τ p = 0 ∧
              ∀ v : TangentSpace (𝓡 4) p, D τ p v = 0) ∧
            ∃ (s : S4NativeRoundL2Quotient.RoundL2Raw V)
              (j : S4NativeMeasuredJetQuotient.RoundJetRaw V TensorModel),
              (∀ p : S4, s.1 p = τ p ∧ j.1 p = D τ p) ∧
              (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) +
                (∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ≤
              N * ((∫ p : S4, ‖σ p‖ ^ 2 ∂μ) +
                (∫ p : S4, ∑ i : Fin 5, ‖D σ p (X p i)‖ ^ 2 ∂μ)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have hRaw := S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
    E A hA hC
  exact smooth_cutoff_energy (V := TwistedPlus E)
    (S4TwistedCovariantDerivative.tensorConnectionPlus E A) hRaw.1
run_cmd recordBoundary "PLUS_EXACT_WHOLE_READY"

theorem minus_smooth_cutoff_round_energy :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  let V := TwistedMinus E;
        let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
        let μ := S4RoundVolume.roundVolume;
        let X := fun (p : S4) (i : Fin 5) =>
          S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
        ∀ (χ : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ →
          ∃ N : ℝ, 0 < N ∧
          ∀ (σ : (p : S4) → V p),
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
            let τ := fun p : S4 => χ p • σ p;
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p)) ∧
            (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              D τ p v = χ p • D σ p v + mvfderiv (𝓡 4) χ p v • σ p) ∧
            (∀ p : S4, p ∉ tsupport χ → τ p = 0 ∧
              ∀ v : TangentSpace (𝓡 4) p, D τ p v = 0) ∧
            ∃ (s : S4NativeRoundL2Quotient.RoundL2Raw V)
              (j : S4NativeMeasuredJetQuotient.RoundJetRaw V TensorModel),
              (∀ p : S4, s.1 p = τ p ∧ j.1 p = D τ p) ∧
              (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) +
                (∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ≤
              N * ((∫ p : S4, ‖σ p‖ ^ 2 ∂μ) +
                (∫ p : S4, ∑ i : Fin 5, ‖D σ p (X p i)‖ ^ 2 ∂μ)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have hRaw := S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
    E A hA hC
  exact smooth_cutoff_energy (V := TwistedMinus E)
    (S4TwistedCovariantDerivative.tensorConnectionMinus E A) hRaw.2
run_cmd recordBoundary "MINUS_EXACT_WHOLE_READY"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SmoothCutoffRoundEnergy
