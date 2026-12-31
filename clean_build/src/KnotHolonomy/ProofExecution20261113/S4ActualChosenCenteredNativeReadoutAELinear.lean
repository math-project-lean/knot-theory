import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4ActualCenteredChartRoundVolumeTransport
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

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

namespace KnotHolonomy.ProofExecution20261113.S4ActualChosenCenteredNativeReadoutAELinear

universe u v

open Set Bundle Manifold Module MeasureTheory
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace ENNReal MeasureTheory

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B518:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "SHARED_AE_QUOTIENT_AND_CHART_START"

private theorem chosen_centered_scalar_is_ae_linear
    (V : S4 → Type u) [∀ p : S4, NormedAddCommGroup (V p)]
    [∀ p : S4, InnerProductSpace ℂ (V p)]
    [∀ p : S4, Module ℝ (V p)]
    [∀ p : S4, SMulCommClass ℂ ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    (column : (Fin 2 × Fin 2) → (p : S4) → V p) :
    let μ := S4RoundVolume.roundVolume;
    let Q := Quotient (roundL2SectionSetoid V);
    let qs := Quotient.mk (roundL2SectionSetoid V);
    let μE : Measure E4 := volume;
    ∀ [AddCommGroup Q] [Module ℂ Q],
      (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
        qs r = qs s + qs t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
      (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
        qs r = a • qs s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
      ∀ (G : Type v) [AddCommGroup G] [Module ℂ G]
        (L : G →ₗ[ℂ] Q) (s : G → RoundL2Raw V),
        (∀ x, qs (s x) = L x) →
      ∀ (side : Bool) (x₀ : E4) (η : S4 → ℝ),
        let chart := fun y : E4 => sphereMap side (y + x₀);
        let z := fun (j : Fin 2 × Fin 2) (x : G) (y : E4) =>
          inner ℂ (column j (chart y)) (η (chart y) • (s x).1 (chart y));
        (∀ j x y, z j (x + y) =ᵐ[μE] fun p : E4 => z j x p + z j y p) ∧
        (∀ j (a : ℂ) x, z j (a • x) =ᵐ[μE] fun p : E4 => a • z j x p) := by
  intro μ Q qs μE _ _ hAdd hSmul G _ _ L s hs side x₀ η chart z
  have hPullback (P : S4 → Prop) (h : ∀ᵐ p ∂μ, P p) :
      ∀ᵐ y ∂μE, P (chart y) := by
    have hTransport :=
      S4ActualCenteredChartRoundVolumeTransport.original_native_round_volume_transports_to_same_centered_stereographic_chart
        side x₀
    exact (hTransport.2.2.2.1 P).mp h
  constructor
  · intro j x y
    obtain ⟨r, hClass, hRaw⟩ := hAdd (s x) (s y)
    have hSameClass : qs (s (x + y)) = qs r := by
      calc
        _ = L (x + y) := hs _
        _ = L x + L y := L.map_add x y
        _ = qs r := by rw [← hs x, ← hs y, hClass]
    have hEq : ∀ᵐ p ∂μ, (s (x + y)).1 p = r.1 p :=
      (roundL2SectionSetoid_value V (s (x + y)) r).mp (Quotient.exact hSameClass)
    have hRound : ∀ᵐ p ∂μ, (s (x + y)).1 p = (s x).1 p + (s y).1 p := by
      filter_upwards [hEq, hRaw] with p h₁ h₂ using h₁.trans h₂
    exact (hPullback _ hRound).mono fun t ht => by
      simp only [z, ht, smul_add, inner_add_right]
  · intro j α x
    obtain ⟨r, hClass, hRaw⟩ := hSmul α (s x)
    have hSameClass : qs (s (α • x)) = qs r := by
      calc
        _ = L (α • x) := hs _
        _ = α • L x := L.map_smul α x
        _ = qs r := by rw [← hs x, hClass]
    have hEq : ∀ᵐ p ∂μ, (s (α • x)).1 p = r.1 p :=
      (roundL2SectionSetoid_value V (s (α • x)) r).mp (Quotient.exact hSameClass)
    have hRound : ∀ᵐ p ∂μ, (s (α • x)).1 p = α • (s x).1 p := by
      filter_upwards [hEq, hRaw] with p h₁ h₂ using h₁.trans h₂
    exact (hPullback _ hRound).mono fun t ht => by
      simp only [z, ht, ← smul_comm α (η (chart t)) ((s x).1 (chart t)),
        inner_smul_right, smul_eq_mul]

run_cmd recordBoundary "SHARED_AE_QUOTIENT_AND_CHART_END"

run_cmd recordBoundary "PLUS_ACTUAL_READOUT_START"

theorem plus_literal_centered_native_scalar_readout_is_ae_linear :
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
  let μE : Measure E4 := volume;
  ∀ [AddCommGroup Q] [Module ℂ Q],
    (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      qs r = qs s + qs t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
    (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
      qs r = a • qs s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
    ∀ (G : Type v) [AddCommGroup G] [Module ℂ G]
      (L : G →ₗ[ℂ] Q) (s : G → RoundL2Raw V),
      (∀ x, qs (s x) = L x) →
    ∀ (side : Bool) (x₀ : E4) (η : S4 → ℝ),
      let chart := fun y : E4 => sphereMap side (y + x₀);
      let z := fun (j : Fin 2 × Fin 2) (x : G) (y : E4) =>
        inner ℂ (c j (chart y)) (η (chart y) • (s x).1 (chart y));
      (∀ j x y, z j (x + y) =ᵐ[μE] fun p : E4 => z j x p + z j y p) ∧
      (∀ j (a : ℂ) x, z j (a • x) =ᵐ[μE] fun p : E4 => a • z j x p) := by
  intro E
  let := (plusRealPrebundle E).totalSpaceTopology
  let := (minusRealPrebundle E).totalSpaceTopology
  let := (plusRealPrebundle E).toFiberBundle
  let := (minusRealPrebundle E).toFiberBundle
  let := (plusRealPrebundle E).toVectorBundle
  let := (minusRealPrebundle E).toVectorBundle
  let := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b U e c V μ Q qs μE
  exact chosen_centered_scalar_is_ae_linear V c

run_cmd recordBoundary "PLUS_ACTUAL_READOUT_END"

run_cmd recordBoundary "MINUS_ACTUAL_READOUT_START"

theorem minus_literal_centered_native_scalar_readout_is_ae_linear :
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
  let μE : Measure E4 := volume;
  ∀ [AddCommGroup Q] [Module ℂ Q],
    (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      qs r = qs s + qs t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
    (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
      qs r = a • qs s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
    ∀ (G : Type v) [AddCommGroup G] [Module ℂ G]
      (L : G →ₗ[ℂ] Q) (s : G → RoundL2Raw V),
      (∀ x, qs (s x) = L x) →
    ∀ (side : Bool) (x₀ : E4) (η : S4 → ℝ),
      let chart := fun y : E4 => sphereMap side (y + x₀);
      let z := fun (j : Fin 2 × Fin 2) (x : G) (y : E4) =>
        inner ℂ (c j (chart y)) (η (chart y) • (s x).1 (chart y));
      (∀ j x y, z j (x + y) =ᵐ[μE] fun p : E4 => z j x p + z j y p) ∧
      (∀ j (a : ℂ) x, z j (a • x) =ᵐ[μE] fun p : E4 => a • z j x p) := by
  intro E
  let := (plusRealPrebundle E).totalSpaceTopology
  let := (minusRealPrebundle E).totalSpaceTopology
  let := (plusRealPrebundle E).toFiberBundle
  let := (minusRealPrebundle E).toFiberBundle
  let := (plusRealPrebundle E).toVectorBundle
  let := (minusRealPrebundle E).toVectorBundle
  let := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b U e c V μ Q qs μE
  exact chosen_centered_scalar_is_ae_linear V c

run_cmd recordBoundary "MINUS_ACTUAL_READOUT_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualChosenCenteredNativeReadoutAELinear
