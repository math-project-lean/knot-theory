import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4NativeChartSupportedRawEnergy
import KnotHolonomy.ProofExecution20261113.S4StandardChartFirstJetEnergyComparison
import KnotHolonomy.ProofExecution20261113.S4SupportedSmoothChartJet
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open scoped _root_.Topology

set_option linter.ambiguousOpen false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4MinusActualChartQuantitativeReadoutEnergy

universe u

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped BigOperators
open scoped Topology
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
open scoped ComplexConjugate
open scoped MeasureTheory
open scoped ENNReal

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev flatVolume : Measure E4 := volume
private abbrev ChartL2 := Lp Coordinates 2 flatVolume
private abbrev roundMeasure := S4RoundVolume.roundVolume

run_cmd Lean.logInfo "B499_ACTUAL_MINUS_CHART_AND_CONNECTION"

theorem minus_actual_native_chart_readout_quantitative_first_jet_energy :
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
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    ∀ (a b : S4) (c : Bool),
    let V := TwistedMinus E;
    let U := S4LocalTwistedCharts.minusBase E a b;
    let O := sphereMap c ⁻¹' U;
    let e := S4LocalTwistedCharts.minusChart a;
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
    let B := Fin 2 × Fin 2;
    let C := EuclideanSpace ℂ B;
    let column := fun (j : B) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
    let coord := fun (p : S4) (z : V p) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
    let μS := S4RoundVolume.roundVolume;
          let μ : Measure E4 := volume;
          let H := Lp C 2 μ;
          let X := fun (p : S4) (i : Fin 5) =>
            S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
          let smooth := fun (σ : (p : S4) → V p) =>
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p));
          let energy := fun (σ : (p : S4) → V p) =>
            (∫ p : S4, ‖σ p‖ ^ 2 ∂μS) +
              (∫ p : S4, ∑ i : Fin 5, ‖D σ p (X p i)‖ ^ 2 ∂μS);
          ∀ (K : Set E4), IsCompact K → K ⊆ O →
            let supported := fun (σ : (p : S4) → V p) =>
              ∀ p : S4, p ∉ sphereMap c '' K →
                σ p = 0 ∧ ∀ v : TangentSpace (𝓡 4) p, D σ p v = 0;
            let z := fun (σ : (p : S4) → V p) (x : E4) =>
              coord (sphereMap c x) (σ (sphereMap c x));
            ∃ N : ℝ, 0 < N ∧
              ∀ σ : (p : S4) → V p, smooth σ → supported σ →
                ContDiff ℝ ∞ (z σ) ∧ Function.support (z σ) ⊆ K ∧ MemLp (z σ) 2 μ ∧
                Integrable (fun x : E4 => ‖z σ x‖ ^ 2) μ ∧
                Integrable (fun x : E4 => ‖fderiv ℝ (z σ) x‖ ^ 2) μ ∧
                (∫ x : E4, ‖z σ x‖ ^ 2 ∂μ) +
                  (∫ x : E4, ‖fderiv ℝ (z σ) x‖ ^ 2 ∂μ) ≤ N * energy σ := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c
  dsimp only
  intro K hK hKO
  let V := TwistedMinus E
  let U := S4LocalTwistedCharts.minusBase E a b
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let column (j : Column) (p : S4) : V p :=
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ p
        (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p)
  let coord (p : S4) (v : V p) : Coordinates :=
    WithLp.toLp 2 (fun j : Column => inner ℂ (column j p) v)
  let Y (i : Fin 4) (x : E4) := nativeTangent c x (basis i)
  let X (p : S4) (i : Fin 5) :=
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
  let smooth (σ : (p : S4) → V p) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p))
  let supported (σ : (p : S4) → V p) : Prop :=
    ∀ p : S4, p ∉ sphereMap c '' K →
      σ p = 0 ∧ ∀ v : TangentSpace (𝓡 4) p, D σ p v = 0
  let readout (σ : (p : S4) → V p) (x : E4) := coord (sphereMap c x) (σ (sphereMap c x))
  let jetReadout (σ : (p : S4) → V p) (i : Fin 4) (x : E4) :=
    coord (sphereMap c x) (D σ (sphereMap c x) (Y i x))
  let sectionEnergy (σ : (p : S4) → V p) := ∫ p : S4, ‖σ p‖ ^ 2 ∂roundMeasure
  let jetEnergy (σ : (p : S4) → V p) :=
    ∫ p : S4, ∑ i : Fin 5, ‖D σ p (X p i)‖ ^ 2 ∂roundMeasure
  let energy (σ : (p : S4) → V p) := sectionEnergy σ + jetEnergy σ
  change ∃ N : ℝ, 0 < N ∧ ∀ σ : (p : S4) → V p, smooth σ → supported σ →
    ContDiff ℝ ∞ (readout σ) ∧ Function.support (readout σ) ⊆ K ∧ MemLp (readout σ) 2 flatVolume ∧
    Integrable (fun x : E4 => ‖readout σ x‖ ^ 2) flatVolume ∧
    Integrable (fun x : E4 => ‖fderiv ℝ (readout σ) x‖ ^ 2) flatVolume ∧
    (∫ x : E4, ‖readout σ x‖ ^ 2 ∂flatVolume) +
      (∫ x : E4, ‖fderiv ℝ (readout σ) x‖ ^ 2 ∂flatVolume) ≤ N * energy σ
  obtain ⟨conn, M, hM, hConn, hPointBound, _, hJets⟩ :=
    S4SupportedSmoothChartJet.minus_supported_smooth_chart_jet E A hA hC hMetric a b c K hK hKO
  have hMeasured :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hC).2
  obtain ⟨N, hN, hFlatEnergy⟩ :=
    S4StandardChartFirstJetEnergyComparison.actual_standard_chart_first_jet_energy_controls_flat_energy
      K M hK hM
  refine ⟨N, hN, ?_⟩
  intro σ hsmooth hsupp
  have hJet := hJets σ hsmooth.contMDiffOn hsupp
  have hzSmooth : ContDiff ℝ ∞ (readout σ) := hJet.1
  have hzSupport : Function.support (readout σ) ⊆ K := hJet.2.1
  have hzLp : MemLp (readout σ) 2 flatVolume := hJet.2.2.1
  have hJetLp (i : Fin 4) : MemLp (jetReadout σ i) 2 flatVolume := (hJet.2.2.2.1 i).2.2
  have hJetEq (i : Fin 4) (x : E4) :
      jetReadout σ i x = fderiv ℝ (readout σ) x (basis i) + conn i x (readout σ x) :=
    hJet.2.2.2.2 i x
  obtain ⟨s, l, hs, hl⟩ := hMeasured σ hsmooth
  have hOutside (p : S4) (hp : p ∉ U) : s.1 p = 0 ∧ l.1 p = 0 := by
    have hOut : p ∉ sphereMap c '' K := by
      rintro ⟨x, hx, rfl⟩
      exact hp (hKO hx)
    refine ⟨(hs p).trans (hsupp p hOut).1, ?_⟩
    rw [hl p]
    ext v
    exact (hsupp p hOut).2 v
  let v : ChartL2 := hzLp.toLp (readout σ)
  let w (i : Fin 4) : ChartL2 := (hJetLp i).toLp (jetReadout σ i)
  have hv : (fun x : E4 => v x) =ᵐ[flatVolume] readout σ := hzLp.coeFn_toLp
  have hw (i : Fin 4) : (fun x : E4 => w i x) =ᵐ[flatVolume] jetReadout σ i :=
    (hJetLp i).coeFn_toLp
  have hReadouts : ∀ᵐ x : E4 ∂flatVolume,
      coord (sphereMap c x) (s.1 (sphereMap c x)) = v x ∧
      ∀ i, coord (sphereMap c x) (l.1 (sphereMap c x) (Y i x)) = w i x := by
    filter_upwards [hv, ae_all_iff.mpr hw] with x hx hxi
    refine ⟨?_, fun i => ?_⟩
    · rw [hs]
      exact hx.symm
    · rw [hl]
      exact (hxi i).symm
  have hActual :=
    S4NativeChartSupportedRawEnergy.twistedMinus_chart_supported_native_raw_energy
      E a b c s l hOutside v w hReadouts
  simp only [hs, hl] at hActual
  have hSectionIntegral : sectionEnergy σ =
      (∫ x : E4, conformalFactor x ^ 4 * ‖readout σ x‖ ^ 2 ∂flatVolume) := by
    refine hActual.1.trans (integral_congr_ae ?_)
    exact hv.mono fun x hx =>
      congrArg (fun q : Coordinates => conformalFactor x ^ 4 * ‖q‖ ^ 2) hx
  have hJetIntegral : jetEnergy σ =
      (∫ x : E4, conformalFactor x ^ 2 *
        (∑ i : Fin 4, ‖fderiv ℝ (readout σ) x (basis i) +
          conn i x (readout σ x)‖ ^ 2) ∂flatVolume) := by
    refine hActual.2.1.trans (integral_congr_ae ?_)
    exact (ae_all_iff.mpr hw).mono fun x hx => by
      have hxi (i : Fin 4) : w i x = jetReadout σ i x := hx i
      simp only [hxi, hJetEq]
  have hFlat := hFlatEnergy conn hConn hPointBound (readout σ) hzSmooth hzSupport
  refine ⟨hzSmooth, hzSupport, hzLp, hFlat.2.2.1, hFlat.2.2.2.1, ?_⟩
  rw [show energy σ = sectionEnergy σ + jetEnergy σ from rfl, hSectionIntegral, hJetIntegral]
  exact hFlat.2.2.2.2

run_cmd Lean.logInfo "B499_ACTUAL_MINUS_WEIGHTED_ENERGY_COMPARISON"

end KnotHolonomy.ProofExecution20261113.S4MinusActualChartQuantitativeReadoutEnergy

run_cmd Lean.logInfo "B499_SOURCE_EOF"
