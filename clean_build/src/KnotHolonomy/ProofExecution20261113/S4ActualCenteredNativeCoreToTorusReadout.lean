import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.FourTorusActualScalarChartContinuousReadout
import KnotHolonomy.ProofExecution20261113.S4ActualNativeCenteredScalarCutoffReadoutEnergy
import KnotHolonomy.ProofExecution20261113.S4ActualChosenCenteredNativeReadoutAELinear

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

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4ActualCenteredNativeCoreToTorusReadout

universe u v

open Set Function Filter Bundle Manifold Module MeasureTheory UnitAddTorus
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
private abbrev flatVolume : Measure E4 := volume

private abbrev directional (f : E4 → ℂ) (i : Fin 4) (y : E4) : ℂ :=
  fderiv ℝ f y (basis i)

private abbrev WeakReadout (K : Set E4) (f : E4 → ℂ) : Prop :=
  MemLp f 2 flatVolume ∧ Function.support f ⊆ K ∧
    (∀ i, MemLp (directional f i) 2 flatVolume ∧ Function.support (directional f i) ⊆ K) ∧
    ∀ (i : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun y : E4 => inner ℂ (φ y) (directional f i y)) flatVolume ∧
      Integrable (fun y : E4 => inner ℂ (directional φ i y) (f y)) flatVolume ∧
      (∫ y : E4, inner ℂ (φ y) (directional f i y) ∂flatVolume) =
        -(∫ y : E4, inner ℂ (directional φ i y) (f y) ∂flatVolume)

private abbrev scalarEnergy (f : E4 → ℂ) : ℝ :=
  ∫ y : E4, ‖f y‖ ^ 2 ∂flatVolume

private abbrev derivativeEnergy (f : E4 → ℂ) : ℝ :=
  ∑ i : Fin 4, ∫ y : E4, ‖directional f i y‖ ^ 2 ∂flatVolume

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B520:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "SHARED_ACTUAL_TORUS_READOUT_START"

private theorem bounded_torus_readout_of_weak_energy :
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let X₄ := UnitAddTorus (Fin 4);
    let ν : Measure X₄ := volume;
    let W := Lp ℂ 2 ν;
    let scale : ℝ := (2 * Real.pi) ^ 4;
    let xMap : X₄ → E4 := fun t => WithLp.toLp 2 ((2 * Real.pi) •
      ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) t).1));
    let Cbox : Set E4 := {x | ∀ i, WithLp.ofLp x i ∈ Set.Ioc (-Real.pi) Real.pi};
    ∀ (G : Type v) [NormedAddCommGroup G] [NormedSpace ℂ G]
      (K : Set E4), IsCompact K → K ⊆ Cbox →
      ∀ (u : Column → G → E4 → ℂ) (M : ℝ), 0 ≤ M →
      (∀ j z, WeakReadout K (u j z) ∧
        scalarEnergy (u j z) + derivativeEnergy (u j z) ≤ M * ‖z‖ ^ 2) →
      (∀ j x y, u j (x + y) =ᵐ[flatVolume] fun p => u j x p + u j y p) →
      (∀ j (a : ℂ) x, u j (a • x) =ᵐ[flatVolume] fun p => a • u j x p) →
      ∃ R : Column → G →L[ℂ] W,
        (∀ j, ‖R j‖ ≤ Real.sqrt (scale⁻¹ * M)) ∧
        ∀ j z, ((fun t : X₄ => R j z t) =ᵐ[ν] (u j z) ∘ xMap) ∧
          MemLp (u j z) 2 flatVolume ∧ Function.support (u j z) ⊆ K ∧
          (∀ i, MemLp (directional (u j z) i) 2 flatVolume ∧
            Function.support (directional (u j z) i) ⊆ K) ∧
          (∀ (i : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            Integrable (fun y : E4 => inner ℂ (φ y) (directional (u j z) i y)) flatVolume ∧
            Integrable (fun y : E4 => inner ℂ (directional φ i y) (u j z y)) flatVolume ∧
            (∫ y : E4, inner ℂ (φ y) (directional (u j z) i y) ∂flatVolume) =
              -(∫ y : E4, inner ℂ (directional φ i y) (u j z y) ∂flatVolume)) ∧
          derivativeEnergy (u j z) ≤ M * ‖z‖ ^ 2 := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro X₄ ν W scale xMap Cbox G _ _ K hK hBox u M hM hFields hAdd hSmul
  have hScalarNonneg (f : E4 → ℂ) : 0 ≤ scalarEnergy f :=
    integral_nonneg fun _ => sq_nonneg _
  have hDerivativeNonneg (f : E4 → ℂ) : 0 ≤ derivativeEnergy f :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hEach (j : Column) :
      ∃ R : G →L[ℂ] W, ‖R‖ ≤ Real.sqrt (scale⁻¹ * M) ∧
        ∀ z, ((fun t : X₄ => R z t) =ᵐ[ν] (u j z) ∘ xMap) := by
    have hLpSupport (z : G) : MemLp (u j z) 2 flatVolume ∧ Function.support (u j z) ⊆ K :=
      ⟨(hFields j z).1.1, (hFields j z).1.2.1⟩
    have hBound (z : G) : scalarEnergy (u j z) ≤ M * ‖z‖ ^ 2 :=
      (le_add_of_nonneg_right (hDerivativeNonneg (u j z))).trans (hFields j z).2
    obtain ⟨R, hR, hValue, _⟩ :=
      FourTorusActualScalarChartContinuousReadout.original_actual_scalar_chart_readouts_form_bounded_torus_linear_map
        G K hK hBox (u j) M hM hLpSupport (hAdd j) (hSmul j) hBound
    exact ⟨R, hR, hValue⟩
  choose R hR hValue using hEach
  refine ⟨R, hR, ?_⟩
  intro j z
  obtain ⟨⟨hLp, hSupport, hDerivative, hTests⟩, hEnergy⟩ := hFields j z
  exact ⟨hValue j z, hLp, hSupport, hDerivative, hTests,
    (le_add_of_nonneg_left (hScalarNonneg (u j z))).trans hEnergy⟩

run_cmd recordBoundary "SHARED_ACTUAL_TORUS_READOUT_END"

run_cmd recordBoundary "PLUS_NATIVE_READOUT_START"

theorem plus_actual_native_centered_cutoff_graph_to_torus_readout :
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let X₄ := UnitAddTorus (Fin 4);
  let ν : Measure X₄ := volume;
  let W := Lp ℂ 2 ν;
  let scale : ℝ := (2 * Real.pi) ^ 4;
  let xMap : X₄ → E4 := fun t => WithLp.toLp 2 ((2 * Real.pi) •
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) t).1));
  let Cbox : Set E4 := {x | ∀ i, WithLp.ofLp x i ∈ Set.Ioc (-Real.pi) Real.pi};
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
        let Q := Quotient (roundL2SectionSetoid V);
        let qs := Quotient.mk (roundL2SectionSetoid V);
        ∀ [AddCommGroup Q] [Module ℂ Q],
        (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
          qs r = qs s + qs t ∧ ∀ᵐ p ∂μS, r.1 p = s.1 p + t.1 p) →
        (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
          qs r = a • qs s ∧ ∀ᵐ p ∂μS, r.1 p = a • s.1 p) →
        ∀ (x₀ : E4) (r : ℝ), 0 < r →
          Metric.closedBall x₀ r ⊆ O →
          Metric.closedBall (0 : E4) r ⊆ Cbox →
        ∀ (η : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
          tsupport η ⊆ sphereMap c '' Metric.closedBall x₀ r →
        ∀ (G : Type v) [NormedAddCommGroup G] [NormedSpace ℂ G]
          (L : G →ₗ[ℂ] Q) (s : G → RoundL2Raw V) (M₀ : ℝ), 0 < M₀ →
          (∀ z : G, qs (s z) = L z ∧ smooth (s z).1 ∧ energy (s z).1 ≤ M₀ * ‖z‖ ^ 2) →
          let K := Metric.closedBall (0 : E4) r;
          let chart := fun y : E4 => sphereMap c (y + x₀);
          let Dr := fun (f : E4 → ℂ) (i : Fin 4) (y : E4) => fderiv ℝ f y (basis i);
          let u := fun (j : B) (z : G) (y : E4) =>
            inner ℂ (column j (chart y)) (η (chart y) • (s z).1 (chart y));
          ∃ (M : ℝ) (χ : E4 → ℝ) (R : B → G →L[ℂ] W),
            0 < M ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
            (∀ y ∈ K, χ y = 1 ∧ ∀ i : Fin 4, fderiv ℝ χ y (basis i) = 0) ∧
            (∀ j : B, ‖R j‖ ≤ Real.sqrt (scale⁻¹ * M)) ∧
            ∀ j z, ((fun t : X₄ => R j z t) =ᵐ[ν] (u j z) ∘ xMap) ∧
              MemLp (u j z) 2 μ ∧ Function.support (u j z) ⊆ K ∧
              (∀ l, MemLp (Dr (u j z) l) 2 μ ∧ Function.support (Dr (u j z) l) ⊆ K) ∧
              (∀ (l : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                Integrable (fun y : E4 => inner ℂ (φ y) (Dr (u j z) l y)) μ ∧
                Integrable (fun y : E4 => inner ℂ (Dr φ l y) (u j z y)) μ ∧
                (∫ y : E4, inner ℂ (φ y) (Dr (u j z) l y) ∂μ) =
                  -(∫ y : E4, inner ℂ (Dr φ l y) (u j z y) ∂μ)) ∧
              (∑ l : Fin 4, ∫ y : E4, ‖Dr (u j z) l y‖ ^ 2 ∂μ) ≤ M * ‖z‖ ^ 2 := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro X₄ ν W scale xMap Cbox E A
  let := (plusRealPrebundle E).totalSpaceTopology
  let := (minusRealPrebundle E).totalSpaceTopology
  let := (plusRealPrebundle E).toFiberBundle
  let := (minusRealPrebundle E).toFiberBundle
  let := (plusRealPrebundle E).toVectorBundle
  let := (minusRealPrebundle E).toVectorBundle
  let := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c V U O e D B C column coord μS μ X smooth energy Q qs _ _
    hAdd hSmul x₀ r hr hBall hBox η hη hηSupport G _ _ L s M₀ hM₀ hSection K chart Dr u
  obtain ⟨N, χ, hN, hχ, hχCompact, hχPlateau, hReadout⟩ :=
    S4ActualNativeCenteredScalarCutoffReadoutEnergy.plus_actual_native_cutoff_centered_scalar_readout_weak_energy
      E A hA hC hMetric a b c x₀ r hr hBall η hη hηSupport
  obtain ⟨hAddReadout, hSmulReadout⟩ :=
    S4ActualChosenCenteredNativeReadoutAELinear.plus_literal_centered_native_scalar_readout_is_ae_linear
      E a b hAdd hSmul G L s (fun z => (hSection z).1) c x₀ η
  let M := N * M₀
  have hM : 0 < M := mul_pos hN hM₀
  have hFields (j : B) (z : G) :
      WeakReadout K (u j z) ∧ scalarEnergy (u j z) + derivativeEnergy (u j z) ≤ M * ‖z‖ ^ 2 := by
    obtain ⟨_, hLp, hSupport, hDerivative, hTests, hBound⟩ :=
      hReadout (s z).1 (hSection z).2.1 j
    refine ⟨⟨hLp, hSupport, hDerivative, hTests⟩, hBound.trans ?_⟩
    change N * energy (s z).1 ≤ (N * M₀) * ‖z‖ ^ 2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hSection z).2.2 hN.le
  obtain ⟨R, hNorm, hValue⟩ :=
    bounded_torus_readout_of_weak_energy G K (isCompact_closedBall _ _) hBox
      u M hM.le hFields hAddReadout hSmulReadout
  exact ⟨M, χ, R, hM, hχ, hχCompact, hχPlateau, hNorm, hValue⟩

run_cmd recordBoundary "PLUS_NATIVE_READOUT_END"

run_cmd recordBoundary "MINUS_NATIVE_READOUT_START"

theorem minus_actual_native_centered_cutoff_graph_to_torus_readout :
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let X₄ := UnitAddTorus (Fin 4);
  let ν : Measure X₄ := volume;
  let W := Lp ℂ 2 ν;
  let scale : ℝ := (2 * Real.pi) ^ 4;
  let xMap : X₄ → E4 := fun t => WithLp.toLp 2 ((2 * Real.pi) •
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) t).1));
  let Cbox : Set E4 := {x | ∀ i, WithLp.ofLp x i ∈ Set.Ioc (-Real.pi) Real.pi};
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
        let Q := Quotient (roundL2SectionSetoid V);
        let qs := Quotient.mk (roundL2SectionSetoid V);
        ∀ [AddCommGroup Q] [Module ℂ Q],
        (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
          qs r = qs s + qs t ∧ ∀ᵐ p ∂μS, r.1 p = s.1 p + t.1 p) →
        (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
          qs r = a • qs s ∧ ∀ᵐ p ∂μS, r.1 p = a • s.1 p) →
        ∀ (x₀ : E4) (r : ℝ), 0 < r →
          Metric.closedBall x₀ r ⊆ O →
          Metric.closedBall (0 : E4) r ⊆ Cbox →
        ∀ (η : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η →
          tsupport η ⊆ sphereMap c '' Metric.closedBall x₀ r →
        ∀ (G : Type v) [NormedAddCommGroup G] [NormedSpace ℂ G]
          (L : G →ₗ[ℂ] Q) (s : G → RoundL2Raw V) (M₀ : ℝ), 0 < M₀ →
          (∀ z : G, qs (s z) = L z ∧ smooth (s z).1 ∧ energy (s z).1 ≤ M₀ * ‖z‖ ^ 2) →
          let K := Metric.closedBall (0 : E4) r;
          let chart := fun y : E4 => sphereMap c (y + x₀);
          let Dr := fun (f : E4 → ℂ) (i : Fin 4) (y : E4) => fderiv ℝ f y (basis i);
          let u := fun (j : B) (z : G) (y : E4) =>
            inner ℂ (column j (chart y)) (η (chart y) • (s z).1 (chart y));
          ∃ (M : ℝ) (χ : E4 → ℝ) (R : B → G →L[ℂ] W),
            0 < M ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
            (∀ y ∈ K, χ y = 1 ∧ ∀ i : Fin 4, fderiv ℝ χ y (basis i) = 0) ∧
            (∀ j : B, ‖R j‖ ≤ Real.sqrt (scale⁻¹ * M)) ∧
            ∀ j z, ((fun t : X₄ => R j z t) =ᵐ[ν] (u j z) ∘ xMap) ∧
              MemLp (u j z) 2 μ ∧ Function.support (u j z) ⊆ K ∧
              (∀ l, MemLp (Dr (u j z) l) 2 μ ∧ Function.support (Dr (u j z) l) ⊆ K) ∧
              (∀ (l : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                Integrable (fun y : E4 => inner ℂ (φ y) (Dr (u j z) l y)) μ ∧
                Integrable (fun y : E4 => inner ℂ (Dr φ l y) (u j z y)) μ ∧
                (∫ y : E4, inner ℂ (φ y) (Dr (u j z) l y) ∂μ) =
                  -(∫ y : E4, inner ℂ (Dr φ l y) (u j z y) ∂μ)) ∧
              (∑ l : Fin 4, ∫ y : E4, ‖Dr (u j z) l y‖ ^ 2 ∂μ) ≤ M * ‖z‖ ^ 2 := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro X₄ ν W scale xMap Cbox E A
  let := (plusRealPrebundle E).totalSpaceTopology
  let := (minusRealPrebundle E).totalSpaceTopology
  let := (plusRealPrebundle E).toFiberBundle
  let := (minusRealPrebundle E).toFiberBundle
  let := (plusRealPrebundle E).toVectorBundle
  let := (minusRealPrebundle E).toVectorBundle
  let := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c V U O e D B C column coord μS μ X smooth energy Q qs _ _
    hAdd hSmul x₀ r hr hBall hBox η hη hηSupport G _ _ L s M₀ hM₀ hSection K chart Dr u
  obtain ⟨N, χ, hN, hχ, hχCompact, hχPlateau, hReadout⟩ :=
    S4ActualNativeCenteredScalarCutoffReadoutEnergy.minus_actual_native_cutoff_centered_scalar_readout_weak_energy
      E A hA hC hMetric a b c x₀ r hr hBall η hη hηSupport
  obtain ⟨hAddReadout, hSmulReadout⟩ :=
    S4ActualChosenCenteredNativeReadoutAELinear.minus_literal_centered_native_scalar_readout_is_ae_linear
      E a b hAdd hSmul G L s (fun z => (hSection z).1) c x₀ η
  let M := N * M₀
  have hM : 0 < M := mul_pos hN hM₀
  have hFields (j : B) (z : G) :
      WeakReadout K (u j z) ∧ scalarEnergy (u j z) + derivativeEnergy (u j z) ≤ M * ‖z‖ ^ 2 := by
    obtain ⟨_, hLp, hSupport, hDerivative, hTests, hBound⟩ :=
      hReadout (s z).1 (hSection z).2.1 j
    refine ⟨⟨hLp, hSupport, hDerivative, hTests⟩, hBound.trans ?_⟩
    change N * energy (s z).1 ≤ (N * M₀) * ‖z‖ ^ 2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hSection z).2.2 hN.le
  obtain ⟨R, hNorm, hValue⟩ :=
    bounded_torus_readout_of_weak_energy G K (isCompact_closedBall _ _) hBox
      u M hM.le hFields hAddReadout hSmulReadout
  exact ⟨M, χ, R, hM, hχ, hχCompact, hχPlateau, hNorm, hValue⟩

run_cmd recordBoundary "MINUS_NATIVE_READOUT_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualCenteredNativeCoreToTorusReadout
