import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
import KnotHolonomy.ProofExecution20261113.S4NativeChartSupportedRawEnergy
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateLocalSmoothRellich
import KnotHolonomy.ProofExecution20261113.S4StandardChartFirstJetEnergyComparison
import KnotHolonomy.ProofExecution20261113.S4SupportedSmoothChartJet
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Pseudo.Basic

noncomputable section
open scoped _root_.Topology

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

namespace KnotHolonomy.ProofExecution20261113.S4CompactRoundEnergyChartImage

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

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev flatVolume : Measure E4 := volume
private abbrev ChartL2 := Lp Coordinates 2 flatVolume
private abbrev roundMeasure := S4RoundVolume.roundVolume

#eval IO.eprintln "NOT_PASS B399 BEGIN"

private theorem integral_lp_norm_sq (z : ChartL2) :
    (∫ x : E4, ‖z x‖ ^ 2 ∂flatVolume) = ‖z‖ ^ 2 := by
  calc
    _ = ∫ x : E4, RCLike.re (inner ℂ (z x) (z x)) ∂flatVolume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (z x)
    _ = RCLike.re (∫ x : E4, inner ℂ (z x) (z x) ∂flatVolume) :=
      integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) z z)
    _ = _ := by
      rw [← MeasureTheory.L2.inner_def]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) z).symm

private theorem unique_coordinate_rep {f : E4 → Coordinates} (hf : MemLp f 2 flatVolume) :
    ∃! z : ChartL2, (fun x : E4 => z x) =ᵐ[flatVolume] f := by
  refine ⟨hf.toLp f, hf.coeFn_toLp, ?_⟩
  intro z hz
  exact Lp.ext (hz.trans hf.coeFn_toLp.symm)

private theorem compact_coordinate_family {Sections : Type u}
    (K : Set E4) (hK : IsCompact K) (N : ℝ) (hN : 0 ≤ N)
    (smooth supported : Sections → Prop) (energy : Sections → ℝ) (readout : Sections → E4 → Coordinates)
    (hBound : ∀ σ, smooth σ → supported σ →
      ContDiff ℝ ∞ (readout σ) ∧ Function.support (readout σ) ⊆ K ∧
      MemLp (readout σ) 2 flatVolume ∧
      (∫ x : E4, ‖readout σ x‖ ^ 2 ∂flatVolume) +
        (∫ x : E4, ‖fderiv ℝ (readout σ) x‖ ^ 2 ∂flatVolume) ≤ N * energy σ) :
    ∀ R : ℝ, 0 ≤ R → IsCompact (closure {z : ChartL2 | ∃ σ,
      smooth σ ∧ supported σ ∧ energy σ ≤ R ∧ (fun x : E4 => z x) =ᵐ[flatVolume] readout σ}) := by
  intro R hR
  let M := Real.sqrt (N * R)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = N * R := Real.sq_sqrt (mul_nonneg hN hR)
  have hRellich :=
    (S4FourCoordinateLocalSmoothRellich.actual_four_coordinate_supported_smooth_rellich
      K M M hK hM hM).2
  refine hRellich.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro z ⟨σ, hsmooth, hsupported, hEnergy, hRep⟩
  obtain ⟨hfSmooth, hfSupport, hfLp, hEstim⟩ := hBound σ hsmooth hsupported
  let f := readout σ
  let w := hfLp.toLp f
  have hAE : (fun x : E4 => w x) =ᵐ[flatVolume] f := hfLp.coeFn_toLp
  have hEq : z = w := Lp.ext (hRep.trans hAE.symm)
  have hSection :
      (∫ x : E4, ‖f x‖ ^ 2 ∂flatVolume) = ‖w‖ ^ 2 := by
    calc
      _ = ∫ x : E4, ‖w x‖ ^ 2 ∂flatVolume := by
        apply integral_congr_ae
        exact hAE.mono (fun _ hx => congrArg (fun v : Coordinates => ‖v‖ ^ 2) hx.symm)
      _ = _ := integral_lp_norm_sq w
  have hDerivNonneg : 0 ≤ ∫ x : E4, ‖fderiv ℝ f x‖ ^ 2 ∂flatVolume :=
    integral_nonneg (fun x => sq_nonneg _)
  have hTotal : ‖w‖ ^ 2 + (∫ x : E4, ‖fderiv ℝ f x‖ ^ 2 ∂flatVolume) ≤ N * R := by
    rw [← hSection]
    exact hEstim.trans (mul_le_mul_of_nonneg_left hEnergy hN)
  have hNorm : ‖w‖ ≤ M := (sq_le_sq₀ (norm_nonneg _) hM).mp (by
    rw [hM2]
    exact (le_add_of_nonneg_right hDerivNonneg).trans hTotal)
  have hDeriv : Real.sqrt (∫ x : E4, ‖fderiv ℝ f x‖ ^ 2 ∂flatVolume) ≤ M :=
    Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg ‖w‖)).trans hTotal)
  exact ⟨f, hfLp, hfSmooth, hfSupport, hNorm, hDeriv, hEq⟩

#eval IO.eprintln "NOT_PASS B399 FLAT_RELATIVE_COMPACTNESS"

set_option linter.style.haveILetI false in
theorem plus_compact_round_energy_chart_image :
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
    let V := TwistedPlus E;
    let U := S4LocalTwistedCharts.plusBase E a b;
    let O := sphereMap c ⁻¹' U;
    let e := S4LocalTwistedCharts.plusChart a;
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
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
            let rep := fun (σ : (p : S4) → V p) (z : H) =>
              (fun x : E4 => z x) =ᵐ[μ] fun x : E4 =>
                coord (sphereMap c x) (σ (sphereMap c x));
            (∀ σ : (p : S4) → V p, smooth σ → supported σ → ∃! z : H, rep σ z) ∧
            (∀ R : ℝ, 0 ≤ R →
              IsCompact (closure {z : H | ∃ σ : (p : S4) → V p,
                smooth σ ∧ supported σ ∧ energy σ ≤ R ∧ rep σ z})) ∧
            (∀ (σ τ : (p : S4) → V p) (z z' : H),
              smooth σ → smooth τ → supported σ → supported τ → rep σ z → rep τ z' →
              (∫ p : S4, ‖σ p - τ p‖ ^ 2 ∂μS) ≤ 16 * ‖z - z'‖ ^ 2) := by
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
  let V := TwistedPlus E
  let U := S4LocalTwistedCharts.plusBase E a b
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let column (j : Column) (p : S4) : V p :=
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ p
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
  let rep (σ : (p : S4) → V p) (z : ChartL2) :=
    (fun x : E4 => z x) =ᵐ[flatVolume] readout σ
  change (∀ (σ : (p : S4) → V p), smooth σ → supported σ → ∃! z : ChartL2, rep σ z) ∧
    (∀ R : ℝ, 0 ≤ R → IsCompact (closure {z : ChartL2 | ∃ (σ : (p : S4) → V p),
      smooth σ ∧ supported σ ∧ energy σ ≤ R ∧ rep σ z})) ∧
    (∀ (σ τ : (p : S4) → V p) (z z' : ChartL2),
      smooth σ → smooth τ → supported σ → supported τ → rep σ z → rep τ z' →
        (∫ p : S4, ‖σ p - τ p‖ ^ 2 ∂roundMeasure) ≤ 16 * ‖z - z'‖ ^ 2)
  obtain ⟨conn, M, hM, hConn, hPointBound, _, hJets⟩ :=
    S4SupportedSmoothChartJet.plus_supported_smooth_chart_jet E A hA hC hMetric a b c
      K hK hKO
  have hJet (σ : (p : S4) → V p) (hsmooth : smooth σ) (hsupp : supported σ) :
      ContDiff ℝ ∞ (readout σ) ∧ Function.support (readout σ) ⊆ K ∧
      MemLp (readout σ) 2 flatVolume ∧ (∀ i, MemLp (jetReadout σ i) 2 flatVolume) ∧
      ∀ i x, jetReadout σ i x = fderiv ℝ (readout σ) x (basis i) + conn i x (readout σ x) := by
    have h := hJets σ hsmooth.contMDiffOn hsupp
    exact ⟨h.1, h.2.1, h.2.2.1, fun i => (h.2.2.2.1 i).2.2, h.2.2.2.2⟩
  have hMeasured :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hC).1
  have hNativeEnergy (σ : (p : S4) → V p) (hsmooth : smooth σ) (hsupp : supported σ)
      (hJetLp : ∀ i, MemLp (jetReadout σ i) 2 flatVolume)
      (z : ChartL2) (hz : rep σ z) :
      sectionEnergy σ = (∫ x : E4, conformalFactor x ^ 4 * ‖readout σ x‖ ^ 2 ∂flatVolume) ∧
      jetEnergy σ =
        (∫ x : E4, conformalFactor x ^ 2 *
          (∑ i : Fin 4, ‖jetReadout σ i x‖ ^ 2) ∂flatVolume) ∧
      sectionEnergy σ ≤ 16 * ‖z‖ ^ 2 := by
    obtain ⟨s, l, hs, hl⟩ := hMeasured σ hsmooth
    have hOutside (p : S4) (hp : p ∉ U) : s.1 p = 0 ∧ l.1 p = 0 := by
      have hOut : p ∉ sphereMap c '' K := by
        rintro ⟨x, hx, rfl⟩
        exact hp (hKO hx)
      refine ⟨(hs p).trans (hsupp p hOut).1, ?_⟩
      rw [hl p]
      ext v
      exact (hsupp p hOut).2 v
    let w (i : Fin 4) : ChartL2 := (hJetLp i).toLp (jetReadout σ i)
    have hw : ∀ (i : Fin 4), (fun x : E4 => w i x) =ᵐ[flatVolume] jetReadout σ i :=
      fun i => (hJetLp i).coeFn_toLp
    have hReadouts : ∀ᵐ x : E4 ∂flatVolume,
        coord (sphereMap c x) (s.1 (sphereMap c x)) = z x ∧
        ∀ i, coord (sphereMap c x) (l.1 (sphereMap c x) (Y i x)) = w i x := by
      filter_upwards [hz, ae_all_iff.mpr hw] with x hx hxi
      refine ⟨?_, fun i => ?_⟩
      · rw [hs]
        exact hx.symm
      · rw [hl]
        exact (hxi i).symm
    have hActual :=
      S4NativeChartSupportedRawEnergy.twistedPlus_chart_supported_native_raw_energy
        E a b c s l hOutside z w hReadouts
    simp only [hs, hl] at hActual
    refine ⟨hActual.1.trans ?_, hActual.2.1.trans ?_, hActual.2.2.1⟩
    · apply integral_congr_ae
      exact hz.mono fun x hx =>
        congrArg (fun v : Coordinates => conformalFactor x ^ 4 * ‖v‖ ^ 2) hx
    · apply integral_congr_ae
      exact (ae_all_iff.mpr hw).mono fun x hx => by
        have hxi (i : Fin 4) : w i x = jetReadout σ i x := hx i
        simp only [hxi]
  obtain ⟨N, hN, hFlatEnergy⟩ :=
    S4StandardChartFirstJetEnergyComparison.actual_standard_chart_first_jet_energy_controls_flat_energy
      K M hK hM
  have hEnergyBound (σ : (p : S4) → V p) (hsmooth : smooth σ) (hsupp : supported σ) :
      ContDiff ℝ ∞ (readout σ) ∧ Function.support (readout σ) ⊆ K ∧
      MemLp (readout σ) 2 flatVolume ∧
      (∫ x : E4, ‖readout σ x‖ ^ 2 ∂flatVolume) +
        (∫ x : E4, ‖fderiv ℝ (readout σ) x‖ ^ 2 ∂flatVolume) ≤ N * energy σ := by
    obtain ⟨hzSmooth, hzSupport, hzLp, hJetLp, hJetEq⟩ := hJet σ hsmooth hsupp
    have hRaw := hNativeEnergy σ hsmooth hsupp hJetLp (hzLp.toLp (readout σ)) hzLp.coeFn_toLp
    have hFlat := (hFlatEnergy conn hConn hPointBound (readout σ) hzSmooth hzSupport).2.2.2.2
    have hJetIntegral : (∫ x : E4, conformalFactor x ^ 2 *
        (∑ i : Fin 4, ‖fderiv ℝ (readout σ) x (basis i) +
          conn i x (readout σ x)‖ ^ 2) ∂flatVolume) = jetEnergy σ := by
      refine (integral_congr_ae (Filter.Eventually.of_forall ?_)).trans hRaw.2.1.symm
      intro x
      simp only [← hJetEq]
    refine ⟨hzSmooth, hzSupport, hzLp, ?_⟩
    calc
      _ ≤ N * ((∫ x : E4, conformalFactor x ^ 4 * ‖readout σ x‖ ^ 2 ∂flatVolume) +
        (∫ x : E4, conformalFactor x ^ 2 *
          (∑ i : Fin 4, ‖fderiv ℝ (readout σ) x (basis i) +
            conn i x (readout σ x)‖ ^ 2) ∂flatVolume)) := hFlat
      _ = _ := by rw [← hRaw.1, hJetIntegral]
  refine ⟨?_, compact_coordinate_family K hK N hN.le smooth supported energy readout hEnergyBound, ?_⟩
  · intro σ hsmooth hsupp
    exact unique_coordinate_rep (hJet σ hsmooth hsupp).2.2.1
  · intro σ τ z z' hσ hτ hσSupp hτSupp hz hz'
    have hDifference : smooth (σ - τ) := hσ.sub_section hτ
    have hDSub (p : S4) : D (σ - τ) p = D σ p - D τ p := by
      have hadd : D ((σ - τ) + τ) p = D (σ - τ) p + D τ p :=
        D.isCovariantDerivativeOnUniv.add
          (hDifference.contMDiffAt.mdifferentiableAt (by simp))
          (hτ.contMDiffAt.mdifferentiableAt (by simp))
      rw [sub_add_cancel] at hadd
      calc
        D (σ - τ) p = (D (σ - τ) p + D τ p) - D τ p :=
          (add_sub_cancel_right (D (σ - τ) p) (D τ p)).symm
        _ = D σ p - D τ p :=
          congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] V p => L - D τ p) hadd.symm
    have hDiffSupport : supported (σ - τ) := by
      intro p hp
      refine ⟨?_, fun v => ?_⟩
      · change σ p - τ p = 0
        rw [(hσSupp p hp).1, (hτSupp p hp).1, sub_zero]
      · rw [hDSub p]
        change D σ p v - D τ p v = 0
        simp only [(hσSupp p hp).2 v, (hτSupp p hp).2 v, sub_zero]
    have hCoordSub (p : S4) (v w : V p) : coord p (v - w) = coord p v - coord p w := by
      apply PiLp.ext
      intro j
      change inner ℂ (column j p) (v - w) =
        inner ℂ (column j p) v - inner ℂ (column j p) w
      exact inner_sub_right (𝕜 := ℂ) (column j p) v w
    have hDiffRep : rep (σ - τ) (z - z') := by
      filter_upwards [Lp.coeFn_sub z z', hz, hz'] with x hSub hzx hzx'
      calc
        (z - z') x = z x - z' x := hSub
        _ = readout σ x - readout τ x := congrArg₂ (fun l r : Coordinates => l - r) hzx hzx'
        _ = readout (σ - τ) x := (hCoordSub (sphereMap c x) _ _).symm
    exact (hNativeEnergy (σ - τ) hDifference hDiffSupport
      (hJet (σ - τ) hDifference hDiffSupport).2.2.2.1 (z - z') hDiffRep).2.2

#eval IO.eprintln "NOT_PASS B399 ACTUAL_PLUS_END"

set_option linter.style.haveILetI false in
theorem minus_compact_round_energy_chart_image :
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
            let rep := fun (σ : (p : S4) → V p) (z : H) =>
              (fun x : E4 => z x) =ᵐ[μ] fun x : E4 =>
                coord (sphereMap c x) (σ (sphereMap c x));
            (∀ σ : (p : S4) → V p, smooth σ → supported σ → ∃! z : H, rep σ z) ∧
            (∀ R : ℝ, 0 ≤ R →
              IsCompact (closure {z : H | ∃ σ : (p : S4) → V p,
                smooth σ ∧ supported σ ∧ energy σ ≤ R ∧ rep σ z})) ∧
            (∀ (σ τ : (p : S4) → V p) (z z' : H),
              smooth σ → smooth τ → supported σ → supported τ → rep σ z → rep τ z' →
              (∫ p : S4, ‖σ p - τ p‖ ^ 2 ∂μS) ≤ 16 * ‖z - z'‖ ^ 2) := by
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
  let rep (σ : (p : S4) → V p) (z : ChartL2) :=
    (fun x : E4 => z x) =ᵐ[flatVolume] readout σ
  change (∀ (σ : (p : S4) → V p), smooth σ → supported σ → ∃! z : ChartL2, rep σ z) ∧
    (∀ R : ℝ, 0 ≤ R → IsCompact (closure {z : ChartL2 | ∃ (σ : (p : S4) → V p),
      smooth σ ∧ supported σ ∧ energy σ ≤ R ∧ rep σ z})) ∧
    (∀ (σ τ : (p : S4) → V p) (z z' : ChartL2),
      smooth σ → smooth τ → supported σ → supported τ → rep σ z → rep τ z' →
        (∫ p : S4, ‖σ p - τ p‖ ^ 2 ∂roundMeasure) ≤ 16 * ‖z - z'‖ ^ 2)
  obtain ⟨conn, M, hM, hConn, hPointBound, _, hJets⟩ :=
    S4SupportedSmoothChartJet.minus_supported_smooth_chart_jet E A hA hC hMetric a b c
      K hK hKO
  have hJet (σ : (p : S4) → V p) (hsmooth : smooth σ) (hsupp : supported σ) :
      ContDiff ℝ ∞ (readout σ) ∧ Function.support (readout σ) ⊆ K ∧
      MemLp (readout σ) 2 flatVolume ∧ (∀ i, MemLp (jetReadout σ i) 2 flatVolume) ∧
      ∀ i x, jetReadout σ i x = fderiv ℝ (readout σ) x (basis i) + conn i x (readout σ x) := by
    have h := hJets σ hsmooth.contMDiffOn hsupp
    exact ⟨h.1, h.2.1, h.2.2.1, fun i => (h.2.2.2.1 i).2.2, h.2.2.2.2⟩
  have hMeasured :=
    (S4NativeSmoothMeasuredCovariantJet.smooth_native_sections_and_covariant_jets_are_round_L2
      E A hA hC).2
  have hNativeEnergy (σ : (p : S4) → V p) (hsmooth : smooth σ) (hsupp : supported σ)
      (hJetLp : ∀ i, MemLp (jetReadout σ i) 2 flatVolume)
      (z : ChartL2) (hz : rep σ z) :
      sectionEnergy σ = (∫ x : E4, conformalFactor x ^ 4 * ‖readout σ x‖ ^ 2 ∂flatVolume) ∧
      jetEnergy σ =
        (∫ x : E4, conformalFactor x ^ 2 *
          (∑ i : Fin 4, ‖jetReadout σ i x‖ ^ 2) ∂flatVolume) ∧
      sectionEnergy σ ≤ 16 * ‖z‖ ^ 2 := by
    obtain ⟨s, l, hs, hl⟩ := hMeasured σ hsmooth
    have hOutside (p : S4) (hp : p ∉ U) : s.1 p = 0 ∧ l.1 p = 0 := by
      have hOut : p ∉ sphereMap c '' K := by
        rintro ⟨x, hx, rfl⟩
        exact hp (hKO hx)
      refine ⟨(hs p).trans (hsupp p hOut).1, ?_⟩
      rw [hl p]
      ext v
      exact (hsupp p hOut).2 v
    let w (i : Fin 4) : ChartL2 := (hJetLp i).toLp (jetReadout σ i)
    have hw : ∀ (i : Fin 4), (fun x : E4 => w i x) =ᵐ[flatVolume] jetReadout σ i :=
      fun i => (hJetLp i).coeFn_toLp
    have hReadouts : ∀ᵐ x : E4 ∂flatVolume,
        coord (sphereMap c x) (s.1 (sphereMap c x)) = z x ∧
        ∀ i, coord (sphereMap c x) (l.1 (sphereMap c x) (Y i x)) = w i x := by
      filter_upwards [hz, ae_all_iff.mpr hw] with x hx hxi
      refine ⟨?_, fun i => ?_⟩
      · rw [hs]
        exact hx.symm
      · rw [hl]
        exact (hxi i).symm
    have hActual :=
      S4NativeChartSupportedRawEnergy.twistedMinus_chart_supported_native_raw_energy
        E a b c s l hOutside z w hReadouts
    simp only [hs, hl] at hActual
    refine ⟨hActual.1.trans ?_, hActual.2.1.trans ?_, hActual.2.2.1⟩
    · apply integral_congr_ae
      exact hz.mono fun x hx =>
        congrArg (fun v : Coordinates => conformalFactor x ^ 4 * ‖v‖ ^ 2) hx
    · apply integral_congr_ae
      exact (ae_all_iff.mpr hw).mono fun x hx => by
        have hxi (i : Fin 4) : w i x = jetReadout σ i x := hx i
        simp only [hxi]
  obtain ⟨N, hN, hFlatEnergy⟩ :=
    S4StandardChartFirstJetEnergyComparison.actual_standard_chart_first_jet_energy_controls_flat_energy
      K M hK hM
  have hEnergyBound (σ : (p : S4) → V p) (hsmooth : smooth σ) (hsupp : supported σ) :
      ContDiff ℝ ∞ (readout σ) ∧ Function.support (readout σ) ⊆ K ∧
      MemLp (readout σ) 2 flatVolume ∧
      (∫ x : E4, ‖readout σ x‖ ^ 2 ∂flatVolume) +
        (∫ x : E4, ‖fderiv ℝ (readout σ) x‖ ^ 2 ∂flatVolume) ≤ N * energy σ := by
    obtain ⟨hzSmooth, hzSupport, hzLp, hJetLp, hJetEq⟩ := hJet σ hsmooth hsupp
    have hRaw := hNativeEnergy σ hsmooth hsupp hJetLp (hzLp.toLp (readout σ)) hzLp.coeFn_toLp
    have hFlat := (hFlatEnergy conn hConn hPointBound (readout σ) hzSmooth hzSupport).2.2.2.2
    have hJetIntegral : (∫ x : E4, conformalFactor x ^ 2 *
        (∑ i : Fin 4, ‖fderiv ℝ (readout σ) x (basis i) +
          conn i x (readout σ x)‖ ^ 2) ∂flatVolume) = jetEnergy σ := by
      refine (integral_congr_ae (Filter.Eventually.of_forall ?_)).trans hRaw.2.1.symm
      intro x
      simp only [← hJetEq]
    refine ⟨hzSmooth, hzSupport, hzLp, ?_⟩
    calc
      _ ≤ N * ((∫ x : E4, conformalFactor x ^ 4 * ‖readout σ x‖ ^ 2 ∂flatVolume) +
        (∫ x : E4, conformalFactor x ^ 2 *
          (∑ i : Fin 4, ‖fderiv ℝ (readout σ) x (basis i) +
            conn i x (readout σ x)‖ ^ 2) ∂flatVolume)) := hFlat
      _ = _ := by rw [← hRaw.1, hJetIntegral]
  refine ⟨?_, compact_coordinate_family K hK N hN.le smooth supported energy readout hEnergyBound, ?_⟩
  · intro σ hsmooth hsupp
    exact unique_coordinate_rep (hJet σ hsmooth hsupp).2.2.1
  · intro σ τ z z' hσ hτ hσSupp hτSupp hz hz'
    have hDifference : smooth (σ - τ) := hσ.sub_section hτ
    have hDSub (p : S4) : D (σ - τ) p = D σ p - D τ p := by
      have hadd : D ((σ - τ) + τ) p = D (σ - τ) p + D τ p :=
        D.isCovariantDerivativeOnUniv.add
          (hDifference.contMDiffAt.mdifferentiableAt (by simp))
          (hτ.contMDiffAt.mdifferentiableAt (by simp))
      rw [sub_add_cancel] at hadd
      calc
        D (σ - τ) p = (D (σ - τ) p + D τ p) - D τ p :=
          (add_sub_cancel_right (D (σ - τ) p) (D τ p)).symm
        _ = D σ p - D τ p :=
          congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] V p => L - D τ p) hadd.symm
    have hDiffSupport : supported (σ - τ) := by
      intro p hp
      refine ⟨?_, fun v => ?_⟩
      · change σ p - τ p = 0
        rw [(hσSupp p hp).1, (hτSupp p hp).1, sub_zero]
      · rw [hDSub p]
        change D σ p v - D τ p v = 0
        simp only [(hσSupp p hp).2 v, (hτSupp p hp).2 v, sub_zero]
    have hCoordSub (p : S4) (v w : V p) : coord p (v - w) = coord p v - coord p w := by
      apply PiLp.ext
      intro j
      change inner ℂ (column j p) (v - w) =
        inner ℂ (column j p) v - inner ℂ (column j p) w
      exact inner_sub_right (𝕜 := ℂ) (column j p) v w
    have hDiffRep : rep (σ - τ) (z - z') := by
      filter_upwards [Lp.coeFn_sub z z', hz, hz'] with x hSub hzx hzx'
      calc
        (z - z') x = z x - z' x := hSub
        _ = readout σ x - readout τ x := congrArg₂ (fun l r : Coordinates => l - r) hzx hzx'
        _ = readout (σ - τ) x := (hCoordSub (sphereMap c x) _ _).symm
    exact (hNativeEnergy (σ - τ) hDifference hDiffSupport
      (hJet (σ - τ) hDifference hDiffSupport).2.2.2.1 (z - z') hDiffRep).2.2

#eval IO.eprintln "NOT_PASS B399 SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4CompactRoundEnergyChartImage
