import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4SmoothCutoffRoundEnergy
import KnotHolonomy.ProofExecution20261113.S4PlusActualChartQuantitativeReadoutEnergy
import KnotHolonomy.ProofExecution20261113.S4MinusActualChartQuantitativeReadoutEnergy
import KnotHolonomy.ProofExecution20261113.FourCoordinateCenteredComplexReadoutWeakJet
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualNativeCenteredScalarCutoffReadoutEnergy

universe u

open Set Function Filter Bundle Manifold Module MeasureTheory
open _root_.KnotHolonomy.Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace
  Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory ENNReal

private abbrev S4 := S4StereographicMetric.S4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev flatVolume : Measure E4 := volume

private def directional (f : E4 → ℂ) (i : Fin 4) (y : E4) : ℂ :=
  fderiv ℝ f y (basis i)

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B513:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "SHARED_CUTOFF_AND_CENTERED_COORDINATE_ENERGY_START"

private theorem cutoff_and_centered_chart_energy
    {Section : Type u} (smooth supported : Section → Prop) (cutoff : Section → Section)
    (readout : Section → E4 → Coordinates) (energy : Section → ℝ)
    (x₀ : E4) (r : ℝ) (hr : 0 < r) {Ncut Nchart : ℝ}
    (hNcut : 0 < Ncut) (hNchart : 0 < Nchart)
    (hCutoff : ∀ σ, smooth σ → smooth (cutoff σ) ∧ supported (cutoff σ) ∧
      energy (cutoff σ) ≤ Ncut * energy σ)
    (hChart : ∀ τ, smooth τ → supported τ →
      ContDiff ℝ ∞ (readout τ) ∧ Function.support (readout τ) ⊆ Metric.closedBall x₀ r ∧
      (∫ x : E4, ‖readout τ x‖ ^ 2 ∂flatVolume) +
        (∫ x : E4, ‖fderiv ℝ (readout τ) x‖ ^ 2 ∂flatVolume) ≤ Nchart * energy τ) :
    let K := Metric.closedBall (0 : E4) r;
    ∃ (M : ℝ) (χ : E4 → ℝ), 0 < M ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y ∈ K, χ y = 1 ∧ ∀ i : Fin 4, fderiv ℝ χ y (basis i) = 0) ∧
      ∀ σ, smooth σ →
        let z := fun (j : Column) (y : E4) => readout (cutoff σ) (y + x₀) j;
        ∀ j : Column,
          ContDiff ℝ ∞ (z j) ∧ MemLp (z j) 2 flatVolume ∧ Function.support (z j) ⊆ K ∧
          (∀ i, MemLp (directional (z j) i) 2 flatVolume ∧
            Function.support (directional (z j) i) ⊆ K) ∧
          (∀ (i : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            Integrable (fun y : E4 => inner ℂ (φ y) (directional (z j) i y)) flatVolume ∧
            Integrable (fun y : E4 => inner ℂ (directional φ i y) (z j y)) flatVolume ∧
            (∫ y : E4, inner ℂ (φ y) (directional (z j) i y) ∂flatVolume) =
              -(∫ y : E4, inner ℂ (directional φ i y) (z j y) ∂flatVolume)) ∧
          (∫ y : E4, ‖z j y‖ ^ 2 ∂flatVolume) +
            (∑ i : Fin 4, ∫ y : E4, ‖directional (z j) i y‖ ^ 2 ∂flatVolume) ≤ M * energy σ := by
  intro K
  obtain ⟨⟨χ, hχ, hχCompact, hχPlateau⟩, _⟩ :=
    FourCoordinateCenteredComplexReadoutWeakJet.original_centered_same_complex_readout_has_actual_weak_coordinate_jet
      x₀ r (fun _ : E4 => (0 : Coordinates)) hr contDiff_const (by simp)
  refine ⟨4 * Ncut * Nchart, χ, mul_pos (mul_pos (by norm_num) hNcut) hNchart,
    hχ, hχCompact, hχPlateau, ?_⟩
  intro σ hσ z j
  obtain ⟨hτSmooth, hτSupported, hτEnergy⟩ := hCutoff σ hσ
  let Y := readout (cutoff σ)
  obtain ⟨hYSmooth, hYSupport, hYEnergy⟩ := hChart (cutoff σ) hτSmooth hτSupported
  obtain ⟨_, hScalar⟩ :=
    FourCoordinateCenteredComplexReadoutWeakJet.original_centered_same_complex_readout_has_actual_weak_coordinate_jet
      x₀ r Y hr hYSmooth hYSupport
  obtain ⟨hSmooth, hLp, hSupport, hDeriv, hWeak, hBound, hDerivBound⟩ := hScalar j
  have hDerivative (i : Fin 4) :
      directional (z j) i = fun y : E4 => (fderiv ℝ Y (y + x₀) (basis i)) j :=
    (hDeriv i).2.2
  refine ⟨hSmooth, hLp, hSupport, ?_, ?_, ?_⟩
  · intro i
    rw [hDerivative i]
    exact ⟨(hDeriv i).1, (hDeriv i).2.1⟩
  · intro i φ hφ hφCompact
    rw [hDerivative i]
    exact hWeak i φ hφ hφCompact
  · have hActualDerivBound :
        (∑ i : Fin 4, ∫ y : E4, ‖directional (z j) i y‖ ^ 2 ∂flatVolume) ≤
          4 * (∫ x : E4, ‖fderiv ℝ Y x‖ ^ 2 ∂flatVolume) := by
      simp_rw [hDerivative]
      exact hDerivBound
    have hNormNonneg : 0 ≤ ∫ x : E4, ‖Y x‖ ^ 2 ∂flatVolume :=
      integral_nonneg fun x => sq_nonneg ‖Y x‖
    calc
      _ ≤ (∫ x : E4, ‖Y x‖ ^ 2 ∂flatVolume) +
          4 * (∫ x : E4, ‖fderiv ℝ Y x‖ ^ 2 ∂flatVolume) :=
        add_le_add hBound hActualDerivBound
      _ ≤ 4 * ((∫ x : E4, ‖Y x‖ ^ 2 ∂flatVolume) +
          (∫ x : E4, ‖fderiv ℝ Y x‖ ^ 2 ∂flatVolume)) := by linarith only [hNormNonneg]
      _ ≤ 4 * (Nchart * energy (cutoff σ)) :=
        mul_le_mul_of_nonneg_left hYEnergy (by norm_num)
      _ ≤ 4 * (Nchart * (Ncut * energy σ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτEnergy hNchart.le) (by norm_num)
      _ = 4 * Ncut * Nchart * energy σ := by ring

run_cmd recordBoundary "SHARED_CUTOFF_AND_CENTERED_COORDINATE_ENERGY_END"

run_cmd recordBoundary "PLUS_ORIGINAL_NATIVE_READOUT_START"

theorem plus_actual_native_cutoff_centered_scalar_readout_weak_energy :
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
  let μS := S4RoundVolume.roundVolume;
        let μ : Measure E4 := volume;
        let X := fun (p : S4) (i : Fin 5) =>
          S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
        let smooth := fun (σ : (p : S4) → V p) =>
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p));
        let energy := fun (σ : (p : S4) → V p) =>
          (∫ p : S4, ‖σ p‖ ^ 2 ∂μS) +
            (∫ p : S4, ∑ i : Fin 5, ‖D σ p (X p i)‖ ^ 2 ∂μS);
        ∀ (x₀ : E4) (r : ℝ), 0 < r →
          Metric.closedBall x₀ r ⊆ O →
          ∀ (η : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
            tsupport η ⊆ sphereMap c '' Metric.closedBall x₀ r →
          let K := Metric.closedBall (0 : E4) r;
          let chart := fun y : E4 => sphereMap c (y + x₀);
          let Dr := fun (f : E4 → ℂ) (i : Fin 4) (y : E4) => fderiv ℝ f y (basis i);
          ∃ (M : ℝ) (χ : E4 → ℝ), 0 < M ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
            (∀ y ∈ K, χ y = 1 ∧ ∀ i : Fin 4, fderiv ℝ χ y (basis i) = 0) ∧
            ∀ (σ : (p : S4) → V p), smooth σ →
              let z := fun (j : B) (y : E4) =>
                inner ℂ (column j (chart y)) (η (chart y) • σ (chart y));
              ∀ j : B, ContDiff ℝ ∞ (z j) ∧ MemLp (z j) 2 μ ∧ Function.support (z j) ⊆ K ∧
                (∀ i, MemLp (Dr (z j) i) 2 μ ∧ Function.support (Dr (z j) i) ⊆ K) ∧
                (∀ (i : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                  Integrable (fun y : E4 => inner ℂ (φ y) (Dr (z j) i y)) μ ∧
                  Integrable (fun y : E4 => inner ℂ (Dr φ i y) (z j y)) μ ∧
                  (∫ y : E4, inner ℂ (φ y) (Dr (z j) i y) ∂μ) =
                    -(∫ y : E4, inner ℂ (Dr φ i y) (z j y) ∂μ)) ∧
                (∫ y : E4, ‖z j y‖ ^ 2 ∂μ) +
                  (∑ i : Fin 4, ∫ y : E4, ‖Dr (z j) i y‖ ^ 2 ∂μ) ≤ M * energy σ := by
  intro E A
  let := (plusRealPrebundle E).totalSpaceTopology
  let := (minusRealPrebundle E).totalSpaceTopology
  let := (plusRealPrebundle E).toFiberBundle
  let := (minusRealPrebundle E).toFiberBundle
  let := (plusRealPrebundle E).toVectorBundle
  let := (minusRealPrebundle E).toVectorBundle
  let := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c V U O e D B C column coord μS μ X smooth energy
    x₀ r hr hBall η hη hηSupport K chart Dr
  obtain ⟨Ncut, hNcut, hCut⟩ :=
    S4SmoothCutoffRoundEnergy.plus_smooth_cutoff_round_energy E A hA hC η hη
  obtain ⟨Nchart, hNchart, hRead⟩ :=
    S4PlusActualChartQuantitativeReadoutEnergy.plus_actual_native_chart_readout_quantitative_first_jet_energy
      E A hA hC hMetric a b c (Metric.closedBall x₀ r) (isCompact_closedBall _ _) hBall
  let cutoff (σ : (p : S4) → V p) (p : S4) := η p • σ p
  let supported (τ : (p : S4) → V p) :=
    ∀ p : S4, p ∉ sphereMap c '' Metric.closedBall x₀ r →
      τ p = 0 ∧ ∀ v : TangentSpace (𝓡 4) p, D τ p v = 0
  let readout (τ : (p : S4) → V p) (x : E4) := coord (sphereMap c x) (τ (sphereMap c x))
  refine cutoff_and_centered_chart_energy smooth supported cutoff readout energy
    x₀ r hr hNcut hNchart ?_ ?_
  · intro σ hσ
    obtain ⟨hSmooth, _, hOff, s, j, hRaw, hEnergy⟩ := hCut σ hσ
    have hs (p : S4) : s.1 p = cutoff σ p := (hRaw p).1
    have hj (p : S4) : j.1 p = D (cutoff σ) p := (hRaw p).2
    refine ⟨hSmooth, fun p hp => hOff p (fun hm => hp (hηSupport hm)), ?_⟩
    simp_rw [hs, hj] at hEnergy
    exact hEnergy
  · intro τ hτ hSupport
    obtain ⟨hSmooth, hCompact, _, _, _, hEnergy⟩ := hRead τ hτ hSupport
    exact ⟨hSmooth, hCompact, hEnergy⟩

run_cmd recordBoundary "PLUS_ORIGINAL_NATIVE_READOUT_END"

run_cmd recordBoundary "MINUS_ORIGINAL_NATIVE_READOUT_START"

theorem minus_actual_native_cutoff_centered_scalar_readout_weak_energy :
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
  let μS := S4RoundVolume.roundVolume;
        let μ : Measure E4 := volume;
        let X := fun (p : S4) (i : Fin 5) =>
          S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
        let smooth := fun (σ : (p : S4) → V p) =>
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p));
        let energy := fun (σ : (p : S4) → V p) =>
          (∫ p : S4, ‖σ p‖ ^ 2 ∂μS) +
            (∫ p : S4, ∑ i : Fin 5, ‖D σ p (X p i)‖ ^ 2 ∂μS);
        ∀ (x₀ : E4) (r : ℝ), 0 < r →
          Metric.closedBall x₀ r ⊆ O →
          ∀ (η : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
            tsupport η ⊆ sphereMap c '' Metric.closedBall x₀ r →
          let K := Metric.closedBall (0 : E4) r;
          let chart := fun y : E4 => sphereMap c (y + x₀);
          let Dr := fun (f : E4 → ℂ) (i : Fin 4) (y : E4) => fderiv ℝ f y (basis i);
          ∃ (M : ℝ) (χ : E4 → ℝ), 0 < M ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
            (∀ y ∈ K, χ y = 1 ∧ ∀ i : Fin 4, fderiv ℝ χ y (basis i) = 0) ∧
            ∀ (σ : (p : S4) → V p), smooth σ →
              let z := fun (j : B) (y : E4) =>
                inner ℂ (column j (chart y)) (η (chart y) • σ (chart y));
              ∀ j : B, ContDiff ℝ ∞ (z j) ∧ MemLp (z j) 2 μ ∧ Function.support (z j) ⊆ K ∧
                (∀ i, MemLp (Dr (z j) i) 2 μ ∧ Function.support (Dr (z j) i) ⊆ K) ∧
                (∀ (i : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                  Integrable (fun y : E4 => inner ℂ (φ y) (Dr (z j) i y)) μ ∧
                  Integrable (fun y : E4 => inner ℂ (Dr φ i y) (z j y)) μ ∧
                  (∫ y : E4, inner ℂ (φ y) (Dr (z j) i y) ∂μ) =
                    -(∫ y : E4, inner ℂ (Dr φ i y) (z j y) ∂μ)) ∧
                (∫ y : E4, ‖z j y‖ ^ 2 ∂μ) +
                  (∑ i : Fin 4, ∫ y : E4, ‖Dr (z j) i y‖ ^ 2 ∂μ) ≤ M * energy σ := by
  intro E A
  let := (plusRealPrebundle E).totalSpaceTopology
  let := (minusRealPrebundle E).totalSpaceTopology
  let := (plusRealPrebundle E).toFiberBundle
  let := (minusRealPrebundle E).toFiberBundle
  let := (plusRealPrebundle E).toVectorBundle
  let := (minusRealPrebundle E).toVectorBundle
  let := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c V U O e D B C column coord μS μ X smooth energy
    x₀ r hr hBall η hη hηSupport K chart Dr
  obtain ⟨Ncut, hNcut, hCut⟩ :=
    S4SmoothCutoffRoundEnergy.minus_smooth_cutoff_round_energy E A hA hC η hη
  obtain ⟨Nchart, hNchart, hRead⟩ :=
    S4MinusActualChartQuantitativeReadoutEnergy.minus_actual_native_chart_readout_quantitative_first_jet_energy
      E A hA hC hMetric a b c (Metric.closedBall x₀ r) (isCompact_closedBall _ _) hBall
  let cutoff (σ : (p : S4) → V p) (p : S4) := η p • σ p
  let supported (τ : (p : S4) → V p) :=
    ∀ p : S4, p ∉ sphereMap c '' Metric.closedBall x₀ r →
      τ p = 0 ∧ ∀ v : TangentSpace (𝓡 4) p, D τ p v = 0
  let readout (τ : (p : S4) → V p) (x : E4) := coord (sphereMap c x) (τ (sphereMap c x))
  refine cutoff_and_centered_chart_energy smooth supported cutoff readout energy
    x₀ r hr hNcut hNchart ?_ ?_
  · intro σ hσ
    obtain ⟨hSmooth, _, hOff, s, j, hRaw, hEnergy⟩ := hCut σ hσ
    have hs (p : S4) : s.1 p = cutoff σ p := (hRaw p).1
    have hj (p : S4) : j.1 p = D (cutoff σ) p := (hRaw p).2
    refine ⟨hSmooth, fun p hp => hOff p (fun hm => hp (hηSupport hm)), ?_⟩
    simp_rw [hs, hj] at hEnergy
    exact hEnergy
  · intro τ hτ hSupport
    obtain ⟨hSmooth, hCompact, _, _, _, hEnergy⟩ := hRead τ hτ hSupport
    exact ⟨hSmooth, hCompact, hEnergy⟩

run_cmd recordBoundary "MINUS_ORIGINAL_NATIVE_READOUT_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualNativeCenteredScalarCutoffReadoutEnergy
