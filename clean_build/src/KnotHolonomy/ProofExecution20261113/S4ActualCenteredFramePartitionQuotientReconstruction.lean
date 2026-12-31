import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4ActualCenteredChartRoundVolumeTransport
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualCenteredFramePartitionQuotientReconstruction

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

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B512:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a227dac6b5c9_B512_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B512" then
    IO.FS.withFile "B512_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ := S4RoundVolume.roundVolume

section SectionAlgebra

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [TopologicalSpace (Bundle.TotalSpace TensorModel V)]

private abbrev NativeSec (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] :=
  Quotient (roundL2SectionSetoid V)

private abbrev qS (s : RoundL2Raw V) : NativeSec V :=
  Quotient.mk (roundL2SectionSetoid V) s

variable [AddCommMonoid (NativeSec V)]

private theorem raw_finset_sum {ι : Type}
    (hZero : ∃ z : RoundL2Raw V, qS z = (0 : NativeSec V) ∧ ∀ᵐ p ∂μ, z.1 p = 0)
    (hAdd : ∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      qS r = qS s + qS t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p)
    (f : ι → RoundL2Raw V) (K : Finset ι) :
    ∃ z : RoundL2Raw V, qS z = (∑ k ∈ K, qS (f k)) ∧
      ∀ᵐ p ∂μ, z.1 p = ∑ k ∈ K, (f k).1 p := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using hZero
  | insert k K hk ih =>
      obtain ⟨t, htQ, ht⟩ := ih
      obtain ⟨z, hzQ, hz⟩ := hAdd (f k) t
      refine ⟨z, ?_, ?_⟩
      · rw [hzQ, htQ, Finset.sum_insert hk]
      · filter_upwards [hz, ht] with p hzp htp
        rw [hzp, htp, Finset.sum_insert hk]

run_cmd recordBoundary "RAW_FINITE_SUM_REPRESENTATIVES"

private theorem reconstruct_from_actual_columns
    [∀ p, InnerProductSpace ℂ (V p)] [∀ p, Module ℝ (V p)]
    (hZero : ∃ z : RoundL2Raw V, qS z = (0 : NativeSec V) ∧ ∀ᵐ p ∂μ, z.1 p = 0)
    (hAdd : ∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      qS r = qS s + qS t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p)
    {n : ℕ} (side : Fin n → Bool) (x₀ : Fin n → E4)
    (K : Fin n → Set E4) (ψ χ : Fin n → S4 → ℝ)
    (column : (i : Fin n) → (Fin 2 × Fin 2) → (p : S4) → V p) :
    let chart := fun (i : Fin n) (y : E4) => sphereMap (side i) (y + x₀ i);
    (∀ i p, p ∉ chart i '' K i → ψ i p = 0) →
    (∀ i p, ψ i p ≠ 0 → χ i p = 1) →
    (∀ p : S4, (∑ i : Fin n, (ψ i p) ^ 2) = 1) →
    (∀ i (y : E4), y ∈ K i → ∀ v : V (chart i y),
      (∑ j : Fin 2 × Fin 2, inner ℂ (column i j (chart i y)) v • column i j (chart i y)) = v) →
    ∀ (s : RoundL2Raw V) (r : Fin n → (Fin 2 × Fin 2) → RoundL2Raw V),
      (∀ i j, ∀ᵐ y : E4 ∂(volume : Measure E4),
        (r i j).1 (chart i y) =
          ((K i).indicator (fun x : E4 =>
            inner ℂ (column i j (chart i x)) (((ψ i (chart i x)) ^ 2) • s.1 (chart i x))) y) •
          ((χ i (chart i y) : ℂ) • column i j (chart i y))) →
      (∑ i : Fin n, ∑ j : Fin 2 × Fin 2, qS (r i j)) = qS s := by
  intro chart hSupport hPlateau hUnity hExpand s r hRaw
  have hPiece (i : Fin n) :
      ∀ᵐ p ∂μ, (∑ j : Fin 2 × Fin 2, (r i j).1 p) = (ψ i p) ^ 2 • s.1 p := by
    have hChart :=
      S4ActualCenteredChartRoundVolumeTransport.original_native_round_volume_transports_to_same_centered_stereographic_chart
        (side i) (x₀ i)
    apply (hChart.2.2.2.1 (fun p : S4 =>
      (∑ j : Fin 2 × Fin 2, (r i j).1 p) = (ψ i p) ^ 2 • s.1 p)).2
    filter_upwards [ae_all_iff.2 (hRaw i)] with y hy
    change (∑ j : Fin 2 × Fin 2, (r i j).1 (chart i y)) = (ψ i (chart i y)) ^ 2 • s.1 (chart i y)
    calc
      _ = ∑ j : Fin 2 × Fin 2,
          ((K i).indicator (fun x : E4 =>
            inner ℂ (column i j (chart i x)) (((ψ i (chart i x)) ^ 2) • s.1 (chart i x))) y) •
          ((χ i (chart i y) : ℂ) • column i j (chart i y)) :=
        Finset.sum_congr rfl (fun j _ => hy j)
      _ = _ := by
        by_cases hK : y ∈ K i
        · by_cases hψ : ψ i (chart i y) = 0
          · simp [Set.indicator_of_mem hK, hψ]
          · have hχ : χ i (chart i y) = 1 := hPlateau i (chart i y) hψ
            simpa only [Set.indicator_of_mem hK, hχ, Complex.ofReal_one, one_smul] using
              hExpand i y hK ((ψ i (chart i y)) ^ 2 • s.1 (chart i y))
        · have hOutside : chart i y ∉ chart i '' K i := by
            rintro ⟨y', hy', hEq⟩
            have hEqual : y' = y := hChart.1.injective hEq
            exact hK (hEqual ▸ hy')
          have hψ := hSupport i (chart i y) hOutside
          simp [Set.indicator_of_notMem hK, hψ]
  run_tac do
    liftM (recordBoundary "CENTERED_UNITARY_CHART_AE")
  have hRow (i : Fin n) : ∃ t : RoundL2Raw V,
      qS t = (∑ j : Fin 2 × Fin 2, qS (r i j)) ∧
      ∀ᵐ p ∂μ, t.1 p = ∑ j : Fin 2 × Fin 2, (r i j).1 p :=
    raw_finset_sum hZero hAdd (r i) Finset.univ
  choose t htQ ht using hRow
  obtain ⟨total, hTotalQ, hTotal⟩ := raw_finset_sum hZero hAdd t Finset.univ
  have hEq : ∀ᵐ p ∂μ, total.1 p = s.1 p := by
    filter_upwards [hTotal, ae_all_iff.2 ht, ae_all_iff.2 hPiece] with p hp htp hpp
    calc
      total.1 p = ∑ i : Fin n, (t i).1 p := hp
      _ = ∑ i : Fin n, (ψ i p) ^ 2 • s.1 p :=
        Finset.sum_congr rfl (fun i _ => (htp i).trans (hpp i))
      _ = (∑ i : Fin n, (ψ i p) ^ 2) • s.1 p := Finset.sum_smul.symm
      _ = s.1 p := by rw [hUnity p, one_smul]
  have hSame : qS total = qS s :=
    Quotient.sound ((roundL2SectionSetoid_value V total s).mpr hEq)
  calc
    (∑ i : Fin n, ∑ j : Fin 2 × Fin 2, qS (r i j)) = ∑ i : Fin n, qS (t i) :=
      Finset.sum_congr rfl (fun i _ => (htQ i).symm)
    _ = qS total := hTotalQ.symm
    _ = qS s := hSame

end SectionAlgebra

run_cmd recordBoundary "ACTUAL_RAW_AE_QUOTIENT_RECONSTRUCTION"

theorem plus_actual_native_centered_chart_frame_reconstruction_identity :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  let V := TwistedPlus E;
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
  let μS := S4RoundVolume.roundVolume;
  let μ : Measure E4 := volume;
  let Q := Quotient (roundL2SectionSetoid V);
  let qs := Quotient.mk (roundL2SectionSetoid V);
  ∀ [AddCommMonoid Q],
    (∃ z : RoundL2Raw V, qs z = (0 : Q) ∧ ∀ᵐ p ∂μS, z.1 p = 0) →
    (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      qs r = qs s + qs t ∧ ∀ᵐ p ∂μS, r.1 p = s.1 p + t.1 p) →
    ∀ (n : ℕ) (a : Fin n → S4) (side : Fin n → Bool) (x₀ : Fin n → E4)
      (K : Fin n → Set E4) (ψ χ : Fin n → S4 → ℝ),
      let chart := fun (i : Fin n) (y : E4) => sphereMap (side i) (y + x₀ i);
      let column := fun (i : Fin n) (j : Fin 2 × Fin 2) (p : S4) =>
        ((S4LocalTwistedCharts.plusChart (a i)).symmL ℂ p
          (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p);
      (∀ i y, y ∈ K i → chart i y ∈ S4LocalTwistedCharts.plusBase E (a i) (a i)) →
      (∀ i p, p ∉ chart i '' K i → ψ i p = 0) →
      (∀ i p, ψ i p ≠ 0 → χ i p = 1) →
      (∀ p : S4, (∑ i : Fin n, (ψ i p) ^ 2) = 1) →
      ∀ (s : RoundL2Raw V) (r : Fin n → (Fin 2 × Fin 2) → RoundL2Raw V),
        (∀ i j, ∀ᵐ y : E4 ∂μ,
          (r i j).1 (chart i y) =
            ((K i).indicator (fun x : E4 =>
              inner ℂ (column i j (chart i x)) (((ψ i (chart i x)) ^ 2) • s.1 (chart i x))) y) •
            ((χ i (chart i y) : ℂ) • column i j (chart i y))) →
        (∑ i : Fin n, ∑ j : Fin 2 × Fin 2, qs (r i j)) = qs s := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  dsimp only
  intro _ hZero hAdd n a side x₀ K ψ χ hBase hSupport hPlateau hUnity s r hRaw
  let chart (i : Fin n) (y : E4) : S4 := sphereMap (side i) (y + x₀ i)
  let column (i : Fin n) (j : Fin 2 × Fin 2) (p : S4) : TwistedPlus E p :=
    ((S4LocalTwistedCharts.plusChart (a i)).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p)
  have hExpand (i : Fin n) (y : E4) (hy : y ∈ K i) (v : TwistedPlus E (chart i y)) :
      (∑ j : Fin 2 × Fin 2, inner ℂ (column i j (chart i y)) v • column i j (chart i y)) = v := by
    have hUnitary := S4TwistedUnitaryColumns.twistedPlus_unitary_columns E (a i) (a i)
    exact (((hUnitary.2 (chart i y) (hBase i y hy)).2) v).1
  exact reconstruct_from_actual_columns (V := TwistedPlus E) hZero hAdd side x₀ K ψ χ
    column hSupport hPlateau hUnity hExpand s r hRaw

run_cmd recordBoundary "PLUS_COLUMNS_RECONSTRUCTED"

theorem minus_actual_native_centered_chart_frame_reconstruction_identity :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  let V := TwistedMinus E;
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
  let μS := S4RoundVolume.roundVolume;
  let μ : Measure E4 := volume;
  let Q := Quotient (roundL2SectionSetoid V);
  let qs := Quotient.mk (roundL2SectionSetoid V);
  ∀ [AddCommMonoid Q],
    (∃ z : RoundL2Raw V, qs z = (0 : Q) ∧ ∀ᵐ p ∂μS, z.1 p = 0) →
    (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      qs r = qs s + qs t ∧ ∀ᵐ p ∂μS, r.1 p = s.1 p + t.1 p) →
    ∀ (n : ℕ) (a : Fin n → S4) (side : Fin n → Bool) (x₀ : Fin n → E4)
      (K : Fin n → Set E4) (ψ χ : Fin n → S4 → ℝ),
      let chart := fun (i : Fin n) (y : E4) => sphereMap (side i) (y + x₀ i);
      let column := fun (i : Fin n) (j : Fin 2 × Fin 2) (p : S4) =>
        ((S4LocalTwistedCharts.minusChart (a i)).symmL ℂ p
          (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p);
      (∀ i y, y ∈ K i → chart i y ∈ S4LocalTwistedCharts.minusBase E (a i) (a i)) →
      (∀ i p, p ∉ chart i '' K i → ψ i p = 0) →
      (∀ i p, ψ i p ≠ 0 → χ i p = 1) →
      (∀ p : S4, (∑ i : Fin n, (ψ i p) ^ 2) = 1) →
      ∀ (s : RoundL2Raw V) (r : Fin n → (Fin 2 × Fin 2) → RoundL2Raw V),
        (∀ i j, ∀ᵐ y : E4 ∂μ,
          (r i j).1 (chart i y) =
            ((K i).indicator (fun x : E4 =>
              inner ℂ (column i j (chart i x)) (((ψ i (chart i x)) ^ 2) • s.1 (chart i x))) y) •
            ((χ i (chart i y) : ℂ) • column i j (chart i y))) →
        (∑ i : Fin n, ∑ j : Fin 2 × Fin 2, qs (r i j)) = qs s := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  dsimp only
  intro _ hZero hAdd n a side x₀ K ψ χ hBase hSupport hPlateau hUnity s r hRaw
  let chart (i : Fin n) (y : E4) : S4 := sphereMap (side i) (y + x₀ i)
  let column (i : Fin n) (j : Fin 2 × Fin 2) (p : S4) : TwistedMinus E p :=
    ((S4LocalTwistedCharts.minusChart (a i)).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) j.2 p)
  have hExpand (i : Fin n) (y : E4) (hy : y ∈ K i) (v : TwistedMinus E (chart i y)) :
      (∑ j : Fin 2 × Fin 2, inner ℂ (column i j (chart i y)) v • column i j (chart i y)) = v := by
    have hUnitary := S4TwistedUnitaryColumns.twistedMinus_unitary_columns E (a i) (a i)
    exact (((hUnitary.2 (chart i y) (hBase i y hy)).2) v).1
  exact reconstruct_from_actual_columns (V := TwistedMinus E) hZero hAdd side x₀ K ψ χ
    column hSupport hPlateau hUnity hExpand s r hRaw

run_cmd recordBoundary "MINUS_COLUMNS_RECONSTRUCTED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualCenteredFramePartitionQuotientReconstruction
