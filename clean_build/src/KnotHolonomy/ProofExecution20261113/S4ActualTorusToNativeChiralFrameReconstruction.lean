import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
import KnotHolonomy.ProofExecution20261113.S4ActualTorusScalarNativeChartTransfer
import KnotHolonomy.ProofExecution20261113.S4ActualNativeMaskedFrameReconstructionOperator
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualTorusToNativeChiralFrameReconstruction

universe u

open Set
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open MeasureTheory
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open UnitAddTorus
open Function
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped ENNReal
open scoped MeasureTheory
open scoped S4RoundVolume

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Column := Fin 2 × Fin 2

private theorem ambient_indicator_from_torus {T : Type} [MeasurableSpace T]
    (ν : Measure T) (μE : Measure E4) (C K : Set E4) (η : ℝ≥0∞)
    (hη : η ≠ 0) (hK : IsCompact K) (hKC : K ⊆ C)
    (xMap : T → E4) (zMap : E4 → T) (hEmbed : MeasurableEmbedding xMap)
    (hPreserve : MeasurePreserving xMap ν (η • μE.restrict C))
    (hTorusInverse : ∀ z : T, zMap (xMap z) = z)
    (hBoxInverse : ∀ y : E4, y ∈ C → xMap (zMap y) = y)
    (f : T → ℂ) (u : E4 → ℂ) (hAE : f =ᵐ[ν] u ∘ xMap) :
    K.indicator (fun y : E4 => f (zMap y)) =ᵐ[μE] K.indicator u := by
  have hOnTorus : ∀ᵐ z ∂ν, f (zMap (xMap z)) = u (xMap (zMap (xMap z))) := by
    exact hAE.mono fun z hz => by
      change f z = u (xMap z) at hz
      simpa only [hTorusInverse z] using hz
  have hScaled : ∀ᵐ y ∂(η • μE.restrict C), f (zMap y) = u (xMap (zMap y)) := by
    rw [← hPreserve.map_eq]
    exact hEmbed.ae_map_iff.mpr hOnTorus
  have hBox : ∀ᵐ y ∂(μE.restrict C), f (zMap y) = u (xMap (zMap y)) :=
    (Measure.ae_ennreal_smul_measure_iff hη).mp hScaled
  have hOnK : ∀ᵐ y ∂μE, y ∈ K → f (zMap y) = u (xMap (zMap y)) :=
    (ae_restrict_iff' hK.isClosed.measurableSet).mp
      (ae_mono (Measure.restrict_mono_set μE hKC) hBox)
  exact hOnK.mono fun y hy => by
    change K.indicator (fun z : E4 => f (zMap z)) y = K.indicator u y
    by_cases hyK : y ∈ K
    · simp only [Set.indicator_of_mem hyK]
      exact (hy hyK).trans (congrArg u (hBoxInverse y (hKC hyK)))
    · simp only [Set.indicator_of_notMem hyK]

private theorem reconstruction_norm_constant (w : ℝ) : Real.sqrt (16 * w ^ 4) = 4 * w ^ 2 := by
  rw [show 16 * w ^ 4 = (4 * w ^ 2) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

run_cmd Lean.logInfo "B521_ACTUAL_PHYSICAL_BOX_AE_TRANSFER"

theorem plus_actual_torus_native_masked_frame_bounded_extension :
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let X := UnitAddTorus (Fin 4);
      let Flat := Fin 4 → ℝ;
      let a := fun _ : Fin 4 => -(1 / 2 : ℝ);
      let w : ℝ := 2 * Real.pi;
      let c : ℝ := (w ^ 4)⁻¹;
      let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Set.Ioc (-Real.pi) Real.pi};
      let ν : Measure X := volume;
      let μE : Measure E4 := volume;
      let q : X → Flat := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1;
      let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z);
      let zMap : E4 → X := fun x j => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle);
      let W := Lp ℂ 2 ν;
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4),
    let U := S4LocalTwistedCharts.plusBase E a b;
    let e := S4LocalTwistedCharts.plusChart a;
    let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
    let V := TwistedPlus E;
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    let μ := S4RoundVolume.roundVolume;
    let Q := Quotient (roundL2SectionSetoid V);
    let qs := Quotient.mk (roundL2SectionSetoid V);
    ∀ (gQ : NormedAddCommGroup Q),
      letI : NormedAddCommGroup Q := gQ;
      letI : TopologicalSpace Q := gQ.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∀ [NormedSpace ℂ Q],
      (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
        qs r = qs s + qs t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
      (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
        qs r = a • qs s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
      (∀ s : RoundL2Raw V, ‖qs s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
      ∀ (χ : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ U →
        (∀ p : S4, 0 ≤ χ p ∧ χ p ≤ 1) →
      ∀ (side : Bool) (x₀ : E4) (K : Set E4), IsCompact K → K ⊆ C →
        let chart := fun y : E4 => sphereMap side (y + x₀);
        let h := fun (f : W) =>
          Function.extend chart (K.indicator (fun y : E4 => f (zMap y))) (fun _ => (0 : ℂ));
        ∃ R : (Fin 2 × Fin 2) → W →L[ℂ] Q,
          (∀ j, ‖R j‖ ≤ 4 * w ^ 2) ∧
          (∀ (j : Fin 2 × Fin 2) (f : W), ∃ s : RoundL2Raw V,
            qs s = R j f ∧ (∀ p : S4, s.1 p = h f p • ((χ p : ℂ) • c j p))) ∧
          ∀ (j : Fin 2 × Fin 2) (f : W) (u : E4 → ℂ),
            ((fun t : X => f t) =ᵐ[ν] u ∘ xMap) →
            ∃ s : RoundL2Raw V, qs s = R j f ∧
              ∀ᵐ y : E4 ∂μE, s.1 (chart y) =
                (K.indicator u y) • ((χ (chart y) : ℂ) • c j (chart y)) := by
  intro X Flat a₀ w scale C ν μE q xMap zMap W E
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b
  dsimp only
  let V := TwistedPlus E
  let Q := Quotient (roundL2SectionSetoid V)
  intro gQ
  letI : NormedAddCommGroup Q := gQ
  letI : TopologicalSpace Q := gQ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ hAdd hSmul hNorm χ hχ hSupport hChi side x₀ K hK hKC
  let e := S4LocalTwistedCharts.plusChart a
  let c (ij : Column) (p : S4) : V p :=
    (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p)
  let chart : E4 → S4 := fun y => sphereMap side (y + x₀)
  let h (f : W) : S4 → ℂ :=
    Function.extend chart (K.indicator (fun y : E4 => f (zMap y))) (fun _ => 0)
  have hInput :=
    S4ActualTorusScalarNativeChartTransfer.original_actual_torus_scalar_values_transfer_to_native_centered_chart
      side x₀ K hK hKC
  have hBox := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  have hw : 0 < w := mul_pos (by norm_num) Real.pi_pos
  have hScale : 0 < scale := inv_pos.mpr (pow_pos hw 4)
  have hη : ENNReal.ofReal scale ≠ 0 := (ENNReal.ofReal_pos.mpr hScale).ne'
  have hKTransfer (f : W) (u : E4 → ℂ) (hAE : (fun t : X => f t) =ᵐ[ν] u ∘ xMap) :
      K.indicator (fun y : E4 => f (zMap y)) =ᵐ[μE] K.indicator u :=
    ambient_indicator_from_torus ν μE C K (ENNReal.ofReal scale) hη hK hKC xMap zMap
      hBox.1 hBox.2.1 (fun z => (hBox.2.2.1 z).2) hBox.2.2.2.1 f u hAE
  have hM : 0 ≤ 16 * w ^ 4 := by positivity
  obtain ⟨R, hRNorm, hR⟩ :=
    S4ActualNativeMaskedFrameReconstructionOperator.plus_actual_masked_frame_bounded_native_reconstruction_operator
      E a b gQ hAdd hSmul hNorm χ hχ hSupport hChi W h (16 * w ^ 4) hM
      hInput.2.2.1 hInput.2.2.2.1 hInput.2.2.2.2
  refine ⟨R, fun j => (hRNorm j).trans_eq (reconstruction_norm_constant w), ?_, ?_⟩
  · intro j f
    obtain ⟨s, hsQ, hs, _⟩ := hR j f
    exact ⟨s, hsQ, hs⟩
  · intro j f u hAE
    obtain ⟨s, hsQ, hs, _⟩ := hR j f
    refine ⟨s, hsQ, ?_⟩
    exact (hKTransfer f u hAE).mono fun y hy => by
      change K.indicator (fun z : E4 => f (zMap z)) y = K.indicator u y at hy
      change s.1 (chart y) = (K.indicator u y) • ((χ (chart y) : ℂ) • c j (chart y))
      rw [hs (chart y)]
      have hValue : h f (chart y) = K.indicator (fun z : E4 => f (zMap z)) y :=
        hInput.1 f y
      rw [hValue, hy]

run_cmd Lean.logInfo "B521_PLUS_NATIVE_TORUS_RECONSTRUCTION"

theorem minus_actual_torus_native_masked_frame_bounded_extension :
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let X := UnitAddTorus (Fin 4);
      let Flat := Fin 4 → ℝ;
      let a := fun _ : Fin 4 => -(1 / 2 : ℝ);
      let w : ℝ := 2 * Real.pi;
      let c : ℝ := (w ^ 4)⁻¹;
      let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Set.Ioc (-Real.pi) Real.pi};
      let ν : Measure X := volume;
      let μE : Measure E4 := volume;
      let q : X → Flat := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1;
      let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z);
      let zMap : E4 → X := fun x j => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle);
      let W := Lp ℂ 2 ν;
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4),
    let U := S4LocalTwistedCharts.minusBase E a b;
    let e := S4LocalTwistedCharts.minusChart a;
    let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
    let V := TwistedMinus E;
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    let μ := S4RoundVolume.roundVolume;
    let Q := Quotient (roundL2SectionSetoid V);
    let qs := Quotient.mk (roundL2SectionSetoid V);
    ∀ (gQ : NormedAddCommGroup Q),
      letI : NormedAddCommGroup Q := gQ;
      letI : TopologicalSpace Q := gQ.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∀ [NormedSpace ℂ Q],
      (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
        qs r = qs s + qs t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
      (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
        qs r = a • qs s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
      (∀ s : RoundL2Raw V, ‖qs s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
      ∀ (χ : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ U →
        (∀ p : S4, 0 ≤ χ p ∧ χ p ≤ 1) →
      ∀ (side : Bool) (x₀ : E4) (K : Set E4), IsCompact K → K ⊆ C →
        let chart := fun y : E4 => sphereMap side (y + x₀);
        let h := fun (f : W) =>
          Function.extend chart (K.indicator (fun y : E4 => f (zMap y))) (fun _ => (0 : ℂ));
        ∃ R : (Fin 2 × Fin 2) → W →L[ℂ] Q,
          (∀ j, ‖R j‖ ≤ 4 * w ^ 2) ∧
          (∀ (j : Fin 2 × Fin 2) (f : W), ∃ s : RoundL2Raw V,
            qs s = R j f ∧ (∀ p : S4, s.1 p = h f p • ((χ p : ℂ) • c j p))) ∧
          ∀ (j : Fin 2 × Fin 2) (f : W) (u : E4 → ℂ),
            ((fun t : X => f t) =ᵐ[ν] u ∘ xMap) →
            ∃ s : RoundL2Raw V, qs s = R j f ∧
              ∀ᵐ y : E4 ∂μE, s.1 (chart y) =
                (K.indicator u y) • ((χ (chart y) : ℂ) • c j (chart y)) := by
  intro X Flat a₀ w scale C ν μE q xMap zMap W E
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b
  dsimp only
  let V := TwistedMinus E
  let Q := Quotient (roundL2SectionSetoid V)
  intro gQ
  letI : NormedAddCommGroup Q := gQ
  letI : TopologicalSpace Q := gQ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ hAdd hSmul hNorm χ hχ hSupport hChi side x₀ K hK hKC
  let e := S4LocalTwistedCharts.minusChart a
  let c (ij : Column) (p : S4) : V p :=
    (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p)
  let chart : E4 → S4 := fun y => sphereMap side (y + x₀)
  let h (f : W) : S4 → ℂ :=
    Function.extend chart (K.indicator (fun y : E4 => f (zMap y))) (fun _ => 0)
  have hInput :=
    S4ActualTorusScalarNativeChartTransfer.original_actual_torus_scalar_values_transfer_to_native_centered_chart
      side x₀ K hK hKC
  have hBox := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  have hw : 0 < w := mul_pos (by norm_num) Real.pi_pos
  have hScale : 0 < scale := inv_pos.mpr (pow_pos hw 4)
  have hη : ENNReal.ofReal scale ≠ 0 := (ENNReal.ofReal_pos.mpr hScale).ne'
  have hKTransfer (f : W) (u : E4 → ℂ) (hAE : (fun t : X => f t) =ᵐ[ν] u ∘ xMap) :
      K.indicator (fun y : E4 => f (zMap y)) =ᵐ[μE] K.indicator u :=
    ambient_indicator_from_torus ν μE C K (ENNReal.ofReal scale) hη hK hKC xMap zMap
      hBox.1 hBox.2.1 (fun z => (hBox.2.2.1 z).2) hBox.2.2.2.1 f u hAE
  have hM : 0 ≤ 16 * w ^ 4 := by positivity
  obtain ⟨R, hRNorm, hR⟩ :=
    S4ActualNativeMaskedFrameReconstructionOperator.minus_actual_masked_frame_bounded_native_reconstruction_operator
      E a b gQ hAdd hSmul hNorm χ hχ hSupport hChi W h (16 * w ^ 4) hM
      hInput.2.2.1 hInput.2.2.2.1 hInput.2.2.2.2
  refine ⟨R, fun j => (hRNorm j).trans_eq (reconstruction_norm_constant w), ?_, ?_⟩
  · intro j f
    obtain ⟨s, hsQ, hs, _⟩ := hR j f
    exact ⟨s, hsQ, hs⟩
  · intro j f u hAE
    obtain ⟨s, hsQ, hs, _⟩ := hR j f
    refine ⟨s, hsQ, ?_⟩
    exact (hKTransfer f u hAE).mono fun y hy => by
      change K.indicator (fun z : E4 => f (zMap z)) y = K.indicator u y at hy
      change s.1 (chart y) = (K.indicator u y) • ((χ (chart y) : ℂ) • c j (chart y))
      rw [hs (chart y)]
      have hValue : h f (chart y) = K.indicator (fun z : E4 => f (zMap z)) y :=
        hInput.1 f y
      rw [hValue, hy]

run_cmd Lean.logInfo "B521_MINUS_NATIVE_TORUS_RECONSTRUCTION"

end KnotHolonomy.ProofExecution20261113.S4ActualTorusToNativeChiralFrameReconstruction

run_cmd Lean.logInfo "B521_SOURCE_EOF"
