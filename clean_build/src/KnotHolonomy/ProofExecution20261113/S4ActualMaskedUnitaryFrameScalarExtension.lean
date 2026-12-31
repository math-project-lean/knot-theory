import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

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

namespace KnotHolonomy.ProofExecution20261113.S4ActualMaskedUnitaryFrameScalarExtension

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

section MaskedColumn

variable (V : S4 → Type u) [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
  [VectorBundle ℂ TensorModel V]

private theorem joint_scalar_action_continuous (s : (p : S4) → V p)
    (hs : Continuous (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p))) :
    Continuous (fun z : S4 × ℂ => Bundle.TotalSpace.mk' TensorModel z.1 (z.2 • s z.1)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply (FiberBundle.continuousAt_totalSpace TensorModel
    (fun w : S4 × ℂ => Bundle.TotalSpace.mk' TensorModel w.1 (w.2 • s w.1)) (x₀ := z)).2
  refine ⟨continuous_fst.continuousAt, ?_⟩
  let e := trivializationAt TensorModel V z.1
  change ContinuousAt (fun w : S4 × ℂ => (e ⟨w.1, w.2 • s w.1⟩).2) z
  have hCoord : ContinuousAt (fun p : S4 => (e ⟨p, s p⟩).2) z.1 :=
    (FiberBundle.continuousAt_section TensorModel z.1).1 hs.continuousAt
  have hPull : ContinuousAt (fun w : S4 × ℂ => (e ⟨w.1, s w.1⟩).2) z :=
    hCoord.comp continuous_fst.continuousAt
  have hSnd : ContinuousAt (fun w : S4 × ℂ => w.2) z := continuous_snd.continuousAt
  apply (hSnd.smul hPull).congr_of_eventuallyEq
  have he : z.1 ∈ e.baseSet := mem_baseSet_trivializationAt TensorModel V z.1
  have hNear : ∀ᶠ w : S4 × ℂ in 𝓝 z, w.1 ∈ e.baseSet :=
    continuous_fst.continuousAt (e.open_baseSet.mem_nhds he)
  filter_upwards [hNear] with w hw
  exact (e.linear ℂ hw).2 w.2 (s w.1)

run_cmd Lean.logInfo "B506_ACTUAL_JOINT_FIBER_SCALAR_ACTION"

variable [∀ p, NormedSpace ℝ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
  [VectorBundle ℝ TensorModel V]

private theorem masked_extension (U : Set S4) (c : Column → (p : S4) → V p)
    (hU : IsOpen U)
    (hc : ∀ a : Column, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (c a p)) U)
    (hUnit : ∀ (a : Column) (p : S4), p ∈ U → ‖c a p‖ = 1)
    (χ : S4 → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)
    (hSupport : tsupport χ ⊆ U) (hBound : ∀ p : S4, 0 ≤ χ p ∧ χ p ≤ 1) :
    let C := fun (a : Column) (p : S4) => (χ p : ℂ) • c a p;
    (∀ a : Column, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (C a p))) ∧
    (∀ (a : Column) (p : S4), ‖C a p‖ = χ p) ∧
    ∀ (h : S4 → ℂ), MemLp h 2 μ → ∀ a : Column,
      ∃ s : RoundL2Raw V,
        (∀ p : S4, s.1 p = h p • C a p) ∧
        (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) =
          (∫ p : S4, (χ p) ^ 2 * ‖h p‖ ^ 2 ∂μ) ∧
        (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ≤ ∫ p : S4, ‖h p‖ ^ 2 ∂μ := by
  intro C
  have hCSmooth (a : Column) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (C a p)) := by
    have hReal := hχ.contMDiffOn.smul_section_of_tsupport hU hSupport (hc a)
    have hSame : C a = fun p : S4 => χ p • c a p :=
      funext fun p => algebraMap_smul ℂ (χ p) (c a p)
    rw [hSame]
    exact hReal
  have hCNorm (a : Column) (p : S4) : ‖C a p‖ = χ p := by
    change ‖(χ p : ℂ) • c a p‖ = χ p
    by_cases hZero : χ p = 0
    · simp [hZero]
    · have hp : p ∈ U := hSupport (subset_closure (show p ∈ Function.support χ from hZero))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hBound p).1, hUnit a p hp, mul_one]
  refine ⟨hCSmooth, hCNorm, ?_⟩
  intro h hh a
  let s (p : S4) : V p := h p • C a p
  letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _
  letI : BorelSpace (Bundle.TotalSpace TensorModel V) := ⟨rfl⟩
  have hJoint := joint_scalar_action_continuous V (C a) (hCSmooth a).continuous
  have hPair : AEMeasurable (fun p : S4 => (p, h p)) μ :=
    measurable_id.aemeasurable.prodMk hh.aemeasurable
  have hsMeas : AEMeasurable (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p)) μ :=
    hJoint.measurable.comp_aemeasurable' hPair
  have hsSq (p : S4) : ‖s p‖ ^ 2 = χ p ^ 2 * ‖h p‖ ^ 2 := by
    change ‖h p • C a p‖ ^ 2 = χ p ^ 2 * ‖h p‖ ^ 2
    rw [norm_smul, hCNorm, mul_pow, mul_comm]
  have hDom (p : S4) : ‖s p‖ ^ 2 ≤ ‖h p‖ ^ 2 := by
    rw [hsSq]
    have hChi : χ p ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (hBound p).1 (hBound p).2 2
    simpa using mul_le_mul_of_nonneg_right hChi (sq_nonneg ‖h p‖)
  have hScalarInt : Integrable (fun p : S4 => ‖h p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hsSqMeas : AEStronglyMeasurable (fun p : S4 => ‖s p‖ ^ 2) μ := by
    rw [show (fun p : S4 => ‖s p‖ ^ 2) = (fun p : S4 => χ p ^ 2 * ‖h p‖ ^ 2) from funext hsSq]
    exact (((hχ.continuous.pow 2).measurable.aemeasurable).mul
      hScalarInt.aemeasurable).aestronglyMeasurable
  have hsInt : Integrable (fun p : S4 => ‖s p‖ ^ 2) μ :=
    hScalarInt.mono_nonneg hsSqMeas (Filter.Eventually.of_forall fun p => sq_nonneg ‖s p‖)
      (Filter.Eventually.of_forall hDom)
  refine ⟨⟨s, hsMeas, hsInt⟩, fun _ => rfl, ?_, ?_⟩
  · exact integral_congr_ae (Filter.Eventually.of_forall hsSq)
  · exact integral_mono hsInt hScalarInt hDom

end MaskedColumn

run_cmd Lean.logInfo "B506_ACTUAL_ROUND_RAW_MASKED_EXTENSION"

theorem plus_actual_masked_frame_scalar_l2_extension :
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
    ∀ (χ : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ U →
      (∀ p : S4, 0 ≤ χ p ∧ χ p ≤ 1) →
      let column := fun (a : Fin 2 × Fin 2) (p : S4) => (χ p : ℂ) • c a p;
      (∀ a : Fin 2 × Fin 2,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (column a p))) ∧
      (∀ (a : Fin 2 × Fin 2) (p : S4), ‖column a p‖ = χ p) ∧
      ∀ (h : S4 → ℂ), MemLp h 2 μ → ∀ a : Fin 2 × Fin 2,
        ∃ s : RoundL2Raw V,
          (∀ p : S4, s.1 p = h p • column a p) ∧
          (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) =
            (∫ p : S4, (χ p) ^ 2 * ‖h p‖ ^ 2 ∂μ) ∧
          (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ≤ ∫ p : S4, ‖h p‖ ^ 2 ∂μ := by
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
  intro χ hχ hSupport hBound
  let U := S4LocalTwistedCharts.plusBase E a b
  let e := S4LocalTwistedCharts.plusChart a
  let c (ij : Column) (p : S4) : TwistedPlus E p :=
    (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p)
  have hU : IsOpen U :=
    e.open_baseSet.inter (S4LocalTwistedCharts.fundamentalChart E b).open_baseSet
  have hColumns := S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b
  have hUnit (i : Column) (p : S4) (hp : p ∈ U) : ‖c i p‖ = 1 :=
    (hColumns.2 p hp).1.norm_eq_one i
  exact masked_extension (TwistedPlus E) U c hU hColumns.1 hUnit χ hχ hSupport hBound

run_cmd Lean.logInfo "B506_PLUS_ACTUAL_COLUMN_EXTENSION"

theorem minus_actual_masked_frame_scalar_l2_extension :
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
    ∀ (χ : S4 → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ U →
      (∀ p : S4, 0 ≤ χ p ∧ χ p ≤ 1) →
      let column := fun (a : Fin 2 × Fin 2) (p : S4) => (χ p : ℂ) • c a p;
      (∀ a : Fin 2 × Fin 2,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (column a p))) ∧
      (∀ (a : Fin 2 × Fin 2) (p : S4), ‖column a p‖ = χ p) ∧
      ∀ (h : S4 → ℂ), MemLp h 2 μ → ∀ a : Fin 2 × Fin 2,
        ∃ s : RoundL2Raw V,
          (∀ p : S4, s.1 p = h p • column a p) ∧
          (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) =
            (∫ p : S4, (χ p) ^ 2 * ‖h p‖ ^ 2 ∂μ) ∧
          (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ≤ ∫ p : S4, ‖h p‖ ^ 2 ∂μ := by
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
  intro χ hχ hSupport hBound
  let U := S4LocalTwistedCharts.minusBase E a b
  let e := S4LocalTwistedCharts.minusChart a
  let c (ij : Column) (p : S4) : TwistedMinus E p :=
    (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p)
  have hU : IsOpen U :=
    e.open_baseSet.inter (S4LocalTwistedCharts.fundamentalChart E b).open_baseSet
  have hColumns := S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b
  have hUnit (i : Column) (p : S4) (hp : p ∈ U) : ‖c i p‖ = 1 :=
    (hColumns.2 p hp).1.norm_eq_one i
  exact masked_extension (TwistedMinus E) U c hU hColumns.1 hUnit χ hχ hSupport hBound

run_cmd Lean.logInfo "B506_MINUS_ACTUAL_COLUMN_EXTENSION"

end KnotHolonomy.ProofExecution20261113.S4ActualMaskedUnitaryFrameScalarExtension

run_cmd Lean.logInfo "B506_SOURCE_EOF"
