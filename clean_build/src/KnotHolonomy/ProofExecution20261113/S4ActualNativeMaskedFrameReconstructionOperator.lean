import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4ActualMaskedUnitaryFrameScalarExtension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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

namespace KnotHolonomy.ProofExecution20261113.S4ActualNativeMaskedFrameReconstructionOperator

universe u v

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
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped ENNReal
open scoped MeasureTheory
open scoped S4RoundVolume

private abbrev S4 := S4StereographicMetric.S4
private abbrev μ := S4RoundVolume.roundVolume
private abbrev Column := Fin 2 × Fin 2

section OriginalQuotient

variable (V : S4 → Type u) [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] [TopologicalSpace (Bundle.TotalSpace TensorModel V)]

private abbrev SectionQ := Quotient (roundL2SectionSetoid V)
private abbrev sectionClass := Quotient.mk (roundL2SectionSetoid V)

variable [qNorm : NormedAddCommGroup (SectionQ V)] [NormedSpace ℂ (SectionQ V)]

private theorem reconstruction
    (χ : S4 → ℝ) (C : Column → (p : S4) → V p)
    (H : Type v) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (h : H → S4 → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hLp : ∀ f : H, MemLp (h f) 2 μ ∧
      (∫ p : S4, ‖h f p‖ ^ 2 ∂μ) ≤ M * ‖f‖ ^ 2)
    (hScalarAdd : ∀ f g : H, h (f + g) =ᵐ[μ] fun p : S4 => h f p + h g p)
    (hScalarSmul : ∀ (a : ℂ) (f : H), h (a • f) =ᵐ[μ] fun p : S4 => a • h f p)
    (hAdd : ∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      sectionClass V r = sectionClass V s + sectionClass V t ∧
        ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p)
    (hSmul : ∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
      sectionClass V r = a • sectionClass V s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p)
    (hNormSq : ∀ s : RoundL2Raw V, ‖sectionClass V s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ)
    (hExtension : ∀ (g : S4 → ℂ), MemLp g 2 μ → ∀ j : Column,
      ∃ s : RoundL2Raw V,
        (∀ p : S4, s.1 p = g p • C j p) ∧
        (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) = (∫ p : S4, χ p ^ 2 * ‖g p‖ ^ 2 ∂μ) ∧
        (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ≤ ∫ p : S4, ‖g p‖ ^ 2 ∂μ) :
    letI : TopologicalSpace (SectionQ V) := qNorm.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∃ E : Column → H →L[ℂ] SectionQ V,
      (∀ j, ‖E j‖ ≤ Real.sqrt M) ∧
      ∀ (j : Column) (f : H), ∃ s : RoundL2Raw V,
        sectionClass V s = E j f ∧
        (∀ p : S4, s.1 p = h f p • C j p) ∧
        ‖E j f‖ ^ 2 = ∫ p : S4, χ p ^ 2 * ‖h f p‖ ^ 2 ∂μ := by
  letI : TopologicalSpace (SectionQ V) := qNorm.toMetricSpace.toUniformSpace.toTopologicalSpace
  let raw (j : Column) (f : H) := Classical.choose (hExtension (h f) (hLp f).1 j)
  have hSpec (j : Column) (f : H) :
      (∀ p : S4, (raw j f).1 p = h f p • C j p) ∧
      (∫ p : S4, ‖(raw j f).1 p‖ ^ 2 ∂μ) = (∫ p : S4, χ p ^ 2 * ‖h f p‖ ^ 2 ∂μ) ∧
      (∫ p : S4, ‖(raw j f).1 p‖ ^ 2 ∂μ) ≤ ∫ p : S4, ‖h f p‖ ^ 2 ∂μ :=
    Classical.choose_spec (hExtension (h f) (hLp f).1 j)
  have hValue (j : Column) (f : H) (p : S4) : (raw j f).1 p = h f p • C j p :=
    (hSpec j f).1 p
  have hSameClass (s t : RoundL2Raw V) (hAE : ∀ᵐ p ∂μ, s.1 p = t.1 p) :
      sectionClass V s = sectionClass V t :=
    Quotient.sound ((roundL2SectionSetoid_value V s t).2 hAE)
  let L (j : Column) : H →ₗ[ℂ] SectionQ V :=
    { toFun := fun f => sectionClass V (raw j f)
      map_add' := by
        intro f g
        obtain ⟨r, hr, hrAE⟩ := hAdd (raw j f) (raw j g)
        refine (hSameClass (raw j (f + g)) r ?_).trans hr
        filter_upwards [hScalarAdd f g, hrAE] with p hp hrp
        change h (f + g) p = h f p + h g p at hp
        rw [hValue j (f + g) p, hp, hrp, hValue j f p, hValue j g p, add_smul]
      map_smul' := by
        intro a f
        change sectionClass V (raw j (a • f)) = a • sectionClass V (raw j f)
        obtain ⟨r, hr, hrAE⟩ := hSmul a (raw j f)
        refine (hSameClass (raw j (a • f)) r ?_).trans hr
        filter_upwards [hScalarSmul a f, hrAE] with p hp hrp
        change h (a • f) p = a • h f p at hp
        rw [hValue j (a • f) p, hp, hrp, hValue j f p]
        exact (smul_smul a (h f p) (C j p)).symm }
  have hBound (j : Column) (f : H) : ‖L j f‖ ≤ Real.sqrt M * ‖f‖ := by
    change ‖sectionClass V (raw j f)‖ ≤ Real.sqrt M * ‖f‖
    refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg f)) ?_
    rw [mul_pow, Real.sq_sqrt hM, hNormSq]
    exact (hSpec j f).2.2.trans (hLp f).2
  let E (j : Column) : H →L[ℂ] SectionQ V := (L j).mkContinuous (Real.sqrt M) (hBound j)
  refine ⟨E, fun j => (L j).mkContinuous_norm_le (Real.sqrt_nonneg M) (hBound j), ?_⟩
  intro j f
  exact ⟨raw j f, rfl, hValue j f, (hNormSq _).trans (hSpec j f).2.1⟩

end OriginalQuotient

run_cmd Lean.logInfo "B511_EXACT_RAW_QUOTIENT_LINEAR_NORM"

theorem plus_actual_masked_frame_bounded_native_reconstruction_operator :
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
      ∀ (H : Type v) [NormedAddCommGroup H] [NormedSpace ℂ H]
        (h : H → S4 → ℂ) (M : ℝ), 0 ≤ M →
        (∀ f : H, MemLp (h f) 2 μ ∧
          (∫ p : S4, ‖h f p‖ ^ 2 ∂μ) ≤ M * ‖f‖ ^ 2) →
        (∀ f g : H, h (f + g) =ᵐ[μ] fun p : S4 => h f p + h g p) →
        (∀ (a : ℂ) (f : H), h (a • f) =ᵐ[μ] fun p : S4 => a • h f p) →
        ∃ E : (Fin 2 × Fin 2) → H →L[ℂ] Q,
          (∀ j, ‖E j‖ ≤ Real.sqrt M) ∧
          ∀ (j : Fin 2 × Fin 2) (f : H), ∃ s : RoundL2Raw V,
            qs s = E j f ∧
            (∀ p : S4, s.1 p = h f p • ((χ p : ℂ) • c j p)) ∧
            ‖E j f‖ ^ 2 = ∫ p : S4, (χ p) ^ 2 * ‖h f p‖ ^ 2 ∂μ := by
  intro E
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
  let Q := SectionQ V
  intro gQ
  letI : NormedAddCommGroup Q := gQ
  letI : TopologicalSpace Q := gQ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ hAdd hSmul hNormSq χ hχ hSupport hChi H _ _ h M hM hLp hScalarAdd hScalarSmul
  let e := S4LocalTwistedCharts.plusChart a
  let c (ij : Column) (p : S4) : V p :=
    (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p)
  let C (j : Column) (p : S4) : V p := (χ p : ℂ) • c j p
  have hExtension :=
    (S4ActualMaskedUnitaryFrameScalarExtension.plus_actual_masked_frame_scalar_l2_extension E a b χ hχ hSupport hChi).2.2
  exact reconstruction V χ C H h M hM hLp hScalarAdd hScalarSmul hAdd hSmul hNormSq hExtension

run_cmd Lean.logInfo "B511_PLUS_NATIVE_RECONSTRUCTION"

theorem minus_actual_masked_frame_bounded_native_reconstruction_operator :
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
      ∀ (H : Type v) [NormedAddCommGroup H] [NormedSpace ℂ H]
        (h : H → S4 → ℂ) (M : ℝ), 0 ≤ M →
        (∀ f : H, MemLp (h f) 2 μ ∧
          (∫ p : S4, ‖h f p‖ ^ 2 ∂μ) ≤ M * ‖f‖ ^ 2) →
        (∀ f g : H, h (f + g) =ᵐ[μ] fun p : S4 => h f p + h g p) →
        (∀ (a : ℂ) (f : H), h (a • f) =ᵐ[μ] fun p : S4 => a • h f p) →
        ∃ E : (Fin 2 × Fin 2) → H →L[ℂ] Q,
          (∀ j, ‖E j‖ ≤ Real.sqrt M) ∧
          ∀ (j : Fin 2 × Fin 2) (f : H), ∃ s : RoundL2Raw V,
            qs s = E j f ∧
            (∀ p : S4, s.1 p = h f p • ((χ p : ℂ) • c j p)) ∧
            ‖E j f‖ ^ 2 = ∫ p : S4, (χ p) ^ 2 * ‖h f p‖ ^ 2 ∂μ := by
  intro E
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
  let Q := SectionQ V
  intro gQ
  letI : NormedAddCommGroup Q := gQ
  letI : TopologicalSpace Q := gQ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ hAdd hSmul hNormSq χ hχ hSupport hChi H _ _ h M hM hLp hScalarAdd hScalarSmul
  let e := S4LocalTwistedCharts.minusChart a
  let c (ij : Column) (p : S4) : V p :=
    (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p)
  let C (j : Column) (p : S4) : V p := (χ p : ℂ) • c j p
  have hExtension :=
    (S4ActualMaskedUnitaryFrameScalarExtension.minus_actual_masked_frame_scalar_l2_extension E a b χ hχ hSupport hChi).2.2
  exact reconstruction V χ C H h M hM hLp hScalarAdd hScalarSmul hAdd hSmul hNormSq hExtension

run_cmd Lean.logInfo "B511_MINUS_NATIVE_RECONSTRUCTION"

end KnotHolonomy.ProofExecution20261113.S4ActualNativeMaskedFrameReconstructionOperator

run_cmd Lean.logInfo "B511_SOURCE_EOF"
