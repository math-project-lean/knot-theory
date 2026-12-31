import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Hilbert
import KnotHolonomy.ProofExecution20261113.S4RoundJetCoordinates
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4MeasuredDirectionalClifford
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume

noncomputable section

open Set Bundle Manifold Module Function MeasureTheory Filter
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4RoundL2Projection S4NativeRoundL2Quotient S4NativeMeasuredJetQuotient S4NativeRoundL2Hilbert
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal Topology Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeMeasuredDiracContraction

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B251:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0e3ee7169c6c_B251_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B251" then
    IO.FS.withFile "B251_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev roundMeasure := S4RoundVolume.roundVolume
private abbrev Measured (n : ℕ) := Lp (Coordinates n) 2 roundMeasure
private abbrev direction (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev fieldRange (n : ℕ) (P : S4 → Coordinates n →L[ℂ] Coordinates n)
    (hP : Continuous P) (hNorm : ∀ p y, ‖P p y‖ ≤ ‖y‖) :=
  LinearMap.range (roundL2FieldOperator n P hP hNorm).toLinearMap

private def transportedSum (n : ℕ) (R S : Submodule ℂ (Measured n))
    {A B Q : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (eA : A ≃ₗᵢ[ℂ] R) (eB : B ≃ₗᵢ[ℂ] S)
    (eval : Fin 5 → Q →L[ℂ] A) (T : Fin 5 → R →L[ℂ] S) : Q →L[ℂ] B :=
  eB.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (∑ i, (T i).comp (eA.toContinuousLinearEquiv.toContinuousLinearMap.comp (eval i)))

private theorem transportedSum_ae (n : ℕ) (R S : Submodule ℂ (Measured n))
    {A B Q : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (eA : A ≃ₗᵢ[ℂ] R) (eB : B ≃ₗᵢ[ℂ] S)
    (eval : Fin 5 → Q →L[ℂ] A) (T : Fin 5 → R →L[ℂ] S) (j : Q) :
    (fun p : S4 => (eB (transportedSum n R S eA eB eval T j)).1 p) =ᵐ[roundMeasure]
      fun p => ∑ i : Fin 5, (T i (eA (eval i j))).1 p := by
  have hSum : (eB (transportedSum n R S eA eB eval T j)).1 =
      ∑ i : Fin 5, (T i (eA (eval i j))).1 := by
    change S.subtype (eB (eB.symm
        ((∑ i, (T i).comp (eA.toContinuousLinearEquiv.toContinuousLinearMap.comp (eval i))) j))) = _
    rw [eB.apply_symm_apply, sum_apply, map_sum]; rfl
  rw [hSum]
  exact Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 5 => (T i (eA (eval i j))).1)

private theorem integral_norm_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : S4 → ℝ} (hf : Integrable f roundMeasure) (hg : Integrable g roundMeasure)
    (hfa : a ^ 2 = ∫ p, f p ∂roundMeasure) (hgb : b ^ 2 = ∫ p, g p ∂roundMeasure)
    (hPoint : f ≤ᵐ[roundMeasure] fun p => 4 * g p) : a ≤ 2 * b := by
  have h := integral_mono_ae hf (hg.const_mul (4 : ℝ)) hPoint
  rw [integral_const_mul, ← hfa, ← hgb] at h
  apply (sq_le_sq₀ ha (mul_nonneg (by norm_num) hb)).mp
  nlinarith only [h]

run_cmd recordBoundary "MEASURED_SUM_AND_NORM_HELPERS_END"

run_cmd recordBoundary "CONTRACTION_BOTH_CHIRALITIES_BEGIN"

theorem native_round_measured_dirac_contractions :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (n : ℕ),
      let C := EuclideanSpace ℂ (Fin n);
      ∀ (Iplus : (p : S4) → TwistedPlus E p →ₗᵢ[ℂ] C)
        (Jplus : (p : S4) → C →ₗ[ℂ] TwistedPlus E p)
        (Iminus : (p : S4) → TwistedMinus E p →ₗᵢ[ℂ] C)
        (Jminus : (p : S4) → C →ₗ[ℂ] TwistedMinus E p)
        (Pplus Pminus : S4 → C →L[ℂ] C)
        (cPlus : Continuous Pplus)
        (bPlus : ∀ (p : S4) (y : C), ‖Pplus p y‖ ≤ ‖y‖)
        (cMinus : Continuous Pminus)
        (bMinus : ∀ (p : S4) (y : C), ‖Pminus p y‖ ≤ ‖y‖),
      (∀ (p : S4) (z : TwistedPlus E p), Jplus p (Iplus p z) = z) →
      (∀ (p : S4) (z : TwistedMinus E p), Jminus p (Iminus p z) = z) →
      (∀ (p : S4) (y : C), Pplus p y = Iplus p (Jplus p y)) →
      (∀ (p : S4) (y : C), Pminus p y = Iminus p (Jminus p y)) →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => Iplus q.proj q.snd) →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
        (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => Iminus q.proj q.snd) →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (Jplus y.1 y.2)) →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (Jminus y.1 y.2)) →
      let μ := S4RoundVolume.roundVolume;
      let Qplus := roundL2FieldOperator n Pplus cPlus bPlus;
      let Qminus := roundL2FieldOperator n Pminus cMinus bMinus;
      let Rplus := LinearMap.range Qplus.toLinearMap;
      let Rminus := LinearMap.range Qminus.toLinearMap;
      let SecPlus := Quotient (roundL2SectionSetoid (TwistedPlus E));
      let SecMinus := Quotient (roundL2SectionSetoid (TwistedMinus E));
      let JetPlus := Quotient (roundJetSetoid (TwistedPlus E) TensorModel);
      let JetMinus := Quotient (roundJetSetoid (TwistedMinus E) TensorModel);
      ∀ [gSplus : NormedAddCommGroup SecPlus] [gSminus : NormedAddCommGroup SecMinus]
        [gJplus : NormedAddCommGroup JetPlus] [gJminus : NormedAddCommGroup JetMinus]
        [InnerProductSpace ℂ SecPlus] [InnerProductSpace ℂ SecMinus]
        [InnerProductSpace ℂ JetPlus] [InnerProductSpace ℂ JetMinus],
      letI : TopologicalSpace SecPlus := gSplus.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace SecMinus := gSminus.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace JetPlus := gJplus.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace JetMinus := gJminus.toMetricSpace.toUniformSpace.toTopologicalSpace;
      let X := fun (p : S4) (i : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
      ∀ (esPlus : SecPlus ≃ₗᵢ[ℂ] Rplus) (esMinus : SecMinus ≃ₗᵢ[ℂ] Rminus)
        (evalPlus : Fin 5 → JetPlus →L[ℂ] SecPlus)
        (evalMinus : Fin 5 → JetMinus →L[ℂ] SecMinus),
      (∀ s : RoundL2Raw (TwistedPlus E),
        (fun p => (esPlus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1 p) =ᵐ[μ]
          fun p => Iplus p (s.1 p)) →
      (∀ s : RoundL2Raw (TwistedMinus E),
        (fun p => (esMinus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1 p) =ᵐ[μ]
          fun p => Iminus p (s.1 p)) →
      (∀ s : RoundL2Raw (TwistedPlus E),
        ‖(Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s : SecPlus)‖ ^ 2 =
          ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
      (∀ s : RoundL2Raw (TwistedMinus E),
        ‖(Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s : SecMinus)‖ ^ 2 =
          ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
      (∀ (i : Fin 5) (j : RoundJetRaw (TwistedPlus E) TensorModel),
        (fun p => (esPlus (evalPlus i (Quotient.mk (roundJetSetoid (TwistedPlus E) TensorModel) j))).1 p)
          =ᵐ[μ] fun p => Iplus p (j.1 p (X p i))) →
      (∀ (i : Fin 5) (j : RoundJetRaw (TwistedMinus E) TensorModel),
        (fun p => (esMinus (evalMinus i (Quotient.mk (roundJetSetoid (TwistedMinus E) TensorModel) j))).1 p)
          =ᵐ[μ] fun p => Iminus p (j.1 p (X p i))) →
      (∀ j : RoundJetRaw (TwistedPlus E) TensorModel,
        ‖(Quotient.mk (roundJetSetoid (TwistedPlus E) TensorModel) j : JetPlus)‖ ^ 2 =
          ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) →
      (∀ j : RoundJetRaw (TwistedMinus E) TensorModel,
        ‖(Quotient.mk (roundJetSetoid (TwistedMinus E) TensorModel) j : JetMinus)‖ ^ 2 =
          ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) →
      ∃ (Dplus : JetPlus →L[ℂ] SecMinus) (Dminus : JetMinus →L[ℂ] SecPlus),
        (∀ j : RoundJetRaw (TwistedPlus E) TensorModel, ∃ s : RoundL2Raw (TwistedMinus E),
          Dplus (Quotient.mk (roundJetSetoid (TwistedPlus E) TensorModel) j) =
            Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s ∧
          ∀ᵐ p ∂μ, s.1 p = S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p)) ∧
        (∀ j : RoundJetRaw (TwistedMinus E) TensorModel, ∃ s : RoundL2Raw (TwistedPlus E),
          Dminus (Quotient.mk (roundJetSetoid (TwistedMinus E) TensorModel) j) =
            Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s ∧
          ∀ᵐ p ∂μ, s.1 p = S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p)) ∧
        (∀ j : JetPlus, ‖Dplus j‖ ≤ 2 * ‖j‖) ∧
        (∀ j : JetMinus, ‖Dminus j‖ ≤ 2 * ‖j‖) := by
  classical
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro n Iplus Jplus Iminus Jminus Pplus Pminus cPlus bPlus cMinus bMinus
    hLeftPlus hLeftMinus hPplus hPminus hIplus hIminus hJplus hJminus
    gSplus gSminus gJplus gJminus _ _ _ _ esPlus esMinus evalPlus evalMinus
    hEncodePlus hEncodeMinus hSecNormPlus hSecNormMinus hEvalPlus hEvalMinus
    hJetNormPlus hJetNormMinus
  letI : TopologicalSpace (Quotient (roundL2SectionSetoid (TwistedPlus E))) :=
    gSplus.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Quotient (roundL2SectionSetoid (TwistedMinus E))) :=
    gSminus.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Quotient (roundJetSetoid (TwistedPlus E) TensorModel)) :=
    gJplus.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Quotient (roundJetSetoid (TwistedMinus E) TensorModel)) :=
    gJminus.toMetricSpace.toUniformSpace.toTopologicalSpace
  let Rplus := fieldRange n Pplus cPlus bPlus
  let Rminus := fieldRange n Pminus cMinus bMinus
  have hDirectional (i : Fin 5) :
      ∃ (Tp : Rplus →L[ℂ] Rminus) (Tm : Rminus →L[ℂ] Rplus),
        (∀ f : Rplus, (fun p : S4 => (Tp f).1 p) =ᵐ[roundMeasure] fun p =>
          Iminus p (S4TwistedClifford.twistedCliffordPlus E p (direction p i) (Jplus p (f.1 p)))) ∧
        (∀ f : Rminus, (fun p : S4 => (Tm f).1 p) =ᵐ[roundMeasure] fun p =>
          Iplus p (S4TwistedClifford.twistedCliffordMinus E p (direction p i) (Jminus p (f.1 p)))) := by
    have h := S4MeasuredDirectionalClifford.round_measured_directional_clifford_fields
      E n Iplus Jplus Iminus Jminus Pplus Pminus cPlus bPlus cMinus bMinus
      hLeftPlus hLeftMinus hPplus hPminus hIplus hIminus hJplus hJminus i
    rcases h with ⟨Mp, Mm, hcP, hcM, hbP, hbM, hvP, hvM, _, _, Tp, Tm, _, _, _, _, haP, haM⟩
    refine ⟨Tp, Tm, ?_, ?_⟩
    · intro f
      filter_upwards [haP f] with p hp
      exact hp.trans (hvP p (f.1 p))
    · intro f
      filter_upwards [haM f] with p hp
      exact hp.trans (hvM p (f.1 p))
  choose Tplus Tminus hTplus hTminus using hDirectional
  let Dplus := transportedSum n Rplus Rminus esPlus esMinus evalPlus Tplus
  let Dminus := transportedSum n Rminus Rplus esMinus esPlus evalMinus Tminus
  have hRawPlus (j : RoundJetRaw (TwistedPlus E) TensorModel) :
      ∃ s : RoundL2Raw (TwistedMinus E),
        Dplus (Quotient.mk (roundJetSetoid (TwistedPlus E) TensorModel) j) =
          Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s ∧
        ∀ᵐ p ∂roundMeasure, s.1 p =
          S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p) := by
    let q := Quotient.mk (roundJetSetoid (TwistedPlus E) TensorModel) j
    obtain ⟨s, hs⟩ := Quotient.mk_surjective (Dplus q)
    refine ⟨s, hs.symm, ?_⟩
    have hTerms : ∀ᵐ p : S4 ∂roundMeasure, ∀ i : Fin 5,
        (Tplus i (esPlus (evalPlus i q))).1 p =
          Iminus p (S4TwistedClifford.twistedCliffordPlus E p (direction p i) (j.1 p (direction p i))) := by
      apply Filter.eventually_all.mpr
      intro i
      filter_upwards [hTplus i (esPlus (evalPlus i q)), hEvalPlus i j] with p hc hj
      change (Tplus i (esPlus (evalPlus i q))).1 p =
        Iminus p (S4TwistedClifford.twistedCliffordPlus E p (direction p i) (j.1 p (direction p i)))
      change (esPlus (evalPlus i q)).1 p = Iplus p (j.1 p (direction p i)) at hj
      rw [hc, hj, hLeftPlus]
    have hSum := transportedSum_ae n Rplus Rminus esPlus esMinus evalPlus Tplus q
    filter_upwards [hEncodeMinus s, hSum, hTerms] with p hEncoded hSummed hTerm
    apply (Iminus p).injective
    calc
      Iminus p (s.1 p) = (esMinus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1 p :=
        hEncoded.symm
      _ = (esMinus (Dplus q)).1 p := by rw [hs]
      _ = ∑ i : Fin 5, (Tplus i (esPlus (evalPlus i q))).1 p := hSummed
      _ = Iminus p (S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p)) := by
        rw [congrFun (congrFun (congrFun
          S4TwistedDiracContraction.contraction_data_values.2.1 E) p) (j.1 p)]
        change _ = (Iminus p).toLinearMap (∑ i : Fin 5,
          S4TwistedClifford.twistedCliffordPlus E p (direction p i) (j.1 p (direction p i)))
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => hTerm i)
  have hRawMinus (j : RoundJetRaw (TwistedMinus E) TensorModel) :
      ∃ s : RoundL2Raw (TwistedPlus E),
        Dminus (Quotient.mk (roundJetSetoid (TwistedMinus E) TensorModel) j) =
          Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s ∧
        ∀ᵐ p ∂roundMeasure, s.1 p =
          S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p) := by
    let q := Quotient.mk (roundJetSetoid (TwistedMinus E) TensorModel) j
    obtain ⟨s, hs⟩ := Quotient.mk_surjective (Dminus q)
    refine ⟨s, hs.symm, ?_⟩
    have hTerms : ∀ᵐ p : S4 ∂roundMeasure, ∀ i : Fin 5,
        (Tminus i (esMinus (evalMinus i q))).1 p =
          Iplus p (S4TwistedClifford.twistedCliffordMinus E p (direction p i) (j.1 p (direction p i))) := by
      apply Filter.eventually_all.mpr
      intro i
      filter_upwards [hTminus i (esMinus (evalMinus i q)), hEvalMinus i j] with p hc hj
      change (Tminus i (esMinus (evalMinus i q))).1 p =
        Iplus p (S4TwistedClifford.twistedCliffordMinus E p (direction p i) (j.1 p (direction p i)))
      change (esMinus (evalMinus i q)).1 p = Iminus p (j.1 p (direction p i)) at hj
      rw [hc, hj, hLeftMinus]
    have hSum := transportedSum_ae n Rminus Rplus esMinus esPlus evalMinus Tminus q
    filter_upwards [hEncodePlus s, hSum, hTerms] with p hEncoded hSummed hTerm
    apply (Iplus p).injective
    calc
      Iplus p (s.1 p) = (esPlus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1 p :=
        hEncoded.symm
      _ = (esPlus (Dminus q)).1 p := by rw [hs]
      _ = ∑ i : Fin 5, (Tminus i (esMinus (evalMinus i q))).1 p := hSummed
      _ = Iplus p (S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p)) := by
        rw [congrFun (congrFun (congrFun
          S4TwistedDiracContraction.contraction_data_values.2.2 E) p) (j.1 p)]
        change _ = (Iplus p).toLinearMap (∑ i : Fin 5,
          S4TwistedClifford.twistedCliffordMinus E p (direction p i) (j.1 p (direction p i)))
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => hTerm i)
  refine ⟨Dplus, Dminus, hRawPlus, hRawMinus, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn q ?_
    intro j
    obtain ⟨s, hs, hValue⟩ := hRawPlus j
    rw [hs]
    refine integral_norm_bound (norm_nonneg _) (norm_nonneg _) s.2.2 j.2.2
      (hSecNormMinus s) (hJetNormPlus j) ?_
    filter_upwards [hValue] with p hp
    obtain ⟨b, hb⟩ := S4TwistedDiracContraction.round_orthonormal_basis_exists p
    obtain ⟨_, _, decode, _, _, _, _, hParseval⟩ :=
      S4RoundJetCoordinates.round_projected_jet_coordinates (TwistedPlus E p) p
    change ‖s.1 p‖ ^ 2 ≤ 4 * ∑ i : Fin 5, ‖j.1 p (direction p i)‖ ^ 2
    rw [hp, hParseval (j.1 p) b hb]
    exact S4TwistedDiracContraction.contraction_intrinsic_bound.1 E p b hb (j.1 p)
  · intro q
    refine Quotient.inductionOn q ?_
    intro j
    obtain ⟨s, hs, hValue⟩ := hRawMinus j
    rw [hs]
    refine integral_norm_bound (norm_nonneg _) (norm_nonneg _) s.2.2 j.2.2
      (hSecNormPlus s) (hJetNormMinus j) ?_
    filter_upwards [hValue] with p hp
    obtain ⟨b, hb⟩ := S4TwistedDiracContraction.round_orthonormal_basis_exists p
    obtain ⟨_, _, decode, _, _, _, _, hParseval⟩ :=
      S4RoundJetCoordinates.round_projected_jet_coordinates (TwistedMinus E p) p
    change ‖s.1 p‖ ^ 2 ≤ 4 * ∑ i : Fin 5, ‖j.1 p (direction p i)‖ ^ 2
    rw [hp, hParseval (j.1 p) b hb]
    exact S4TwistedDiracContraction.contraction_intrinsic_bound.2 E p b hb (j.1 p)

run_cmd recordBoundary "TWO_ORIGINAL_CONTRACTIONS_AND_BOUND_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeMeasuredDiracContraction

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
