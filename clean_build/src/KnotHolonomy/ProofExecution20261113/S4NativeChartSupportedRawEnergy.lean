import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4StereographicSobolevEnergy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open scoped _root_.Topology ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeChartSupportedRawEnergy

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
private abbrev lebesgue : Measure E4 := volume
private abbrev roundMeasure := S4RoundVolume.roundVolume
private abbrev H := Lp Coordinates 2 lebesgue

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B278:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2933b25168a3_B278_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B278" then
    IO.FS.withFile "B278_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem ae_round_to_chart (chart : Bool) {P : S4 → Prop}
    (h : ∀ᵐ p ∂roundMeasure, P p) : ∀ᵐ x ∂lebesgue, P (sphereMap chart x) := by
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  haveI : BorelSpace S4 := ⟨rfl⟩
  have hPres : MeasurePreserving (sphereMap chart) (lebesgue.withDensity S4RoundVolume.density)
      roundMeasure :=
    ⟨(sphereMap_smooth chart ∞).continuous.measurable,
      (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral chart).1.symm⟩
  have hWeighted := hPres.quasiMeasurePreserving.ae h
  have hLeb := (ae_withDensity_iff S4RoundVolume.density_measurable).mp hWeighted
  filter_upwards [hLeb] with x hx
  apply hx
  change ENNReal.ofReal (conformalFactor x ^ 4) ≠ 0
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (conformalFactor_positive x) 4))

private theorem measurable_from_round_borel (f : S4 → ℝ)
    (h : @Measurable S4 ℝ S4RoundVolume.borelMeasurableSpace Real.measurableSpace f) :
    Measurable f := by
  have hBorel : (inferInstance : MeasurableSpace S4) = borel S4 :=
    BorelSpace.measurable_eq (α := S4)
  change @Measurable S4 ℝ (inferInstance : MeasurableSpace S4) Real.measurableSpace f
  rw [hBorel]
  exact h

private theorem integral_lp_norm_sq (f : H) :
    (∫ x : E4, ‖f x‖ ^ 2 ∂lebesgue) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x : E4, RCLike.re (inner ℂ (f x) (f x)) ∂lebesgue := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)
    _ = RCLike.re (∫ x : E4, inner ℂ (f x) (f x) ∂lebesgue) :=
      integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)
    _ = _ := by
      rw [← MeasureTheory.L2.inner_def]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f).symm

run_cmd recordBoundary "TRUE_DENSITY_AND_L2_NORM_END"

private abbrev projected (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

section ChiralEnergy

variable {V : S4 → Type u} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, InnerProductSpace ℂ (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, IsScalarTower ℝ ℂ (V p)]

private abbrev frameCoordinates (column : Column → (p : S4) → V p)
    (p : S4) (z : V p) : Coordinates :=
  WithLp.toLp 2 (fun j : Column => inner ℂ (column j p) z)

private theorem frameCoordinates_zero (column : Column → (p : S4) → V p) (p : S4) :
    frameCoordinates column p 0 = 0 := by
  apply PiLp.ext
  intro j
  exact inner_zero_right (column j p)

private theorem chart_supported_energy
    (U : Set S4) (column : Column → (p : S4) → V p) (chart : Bool)
    (hFrame : ∀ (p : S4), p ∈ U → ∀ t : V p,
      (∑ k : Column, ‖inner ℂ (column k p) t‖ ^ 2) = ‖t‖ ^ 2)
    (s : (p : S4) → V p) (l : (p : S4) → TangentSpace (𝓡 4) p →L[ℝ] V p)
    (hSInt : Integrable (fun p : S4 => ‖s p‖ ^ 2) roundMeasure)
    (hLInt : Integrable (fun p : S4 => ∑ i : Fin 5, ‖l p (projected p i)‖ ^ 2) roundMeasure)
    (hSupport : ∀ p : S4, p ∉ U → s p = 0 ∧ l p = 0)
    (z : H) (w : Fin 4 → H)
    (hValues : ∀ᵐ x : E4 ∂lebesgue,
      frameCoordinates column (sphereMap chart x) (s (sphereMap chart x)) = z x ∧
      ∀ i : Fin 4, frameCoordinates column (sphereMap chart x)
        (l (sphereMap chart x) (nativeTangent chart x (basis i))) = w i x) :
    (∫ p : S4, ‖s p‖ ^ 2 ∂roundMeasure) =
      (∫ x : E4, conformalFactor x ^ 4 * ‖z x‖ ^ 2 ∂lebesgue) ∧
    (∫ p : S4, ∑ i : Fin 5, ‖l p (projected p i)‖ ^ 2 ∂roundMeasure) =
      (∫ x : E4, conformalFactor x ^ 2 * (∑ i : Fin 4, ‖w i x‖ ^ 2) ∂lebesgue) ∧
    (∫ p : S4, ‖s p‖ ^ 2 ∂roundMeasure) ≤ 16 * ‖z‖ ^ 2 ∧
    (∫ p : S4, ∑ i : Fin 5, ‖l p (projected p i)‖ ^ 2 ∂roundMeasure) ≤
      4 * (∑ i : Fin 4, ‖w i‖ ^ 2) := by
  let sEnergy (p : S4) := ‖s p‖ ^ 2
  let lEnergy (p : S4) := ∑ i : Fin 5, ‖l p (projected p i)‖ ^ 2
  have hCoordinateNorm (p : S4) (t : V p) (hzero : p ∉ U → t = 0) :
      ‖frameCoordinates column p t‖ ^ 2 = ‖t‖ ^ 2 := by
    by_cases hp : p ∈ U
    · rw [EuclideanSpace.norm_sq_eq]
      exact hFrame p hp t
    · rw [hzero hp, frameCoordinates_zero]
      simp only [norm_zero]
  have hPointSection (x : E4) :
      sEnergy (sphereMap chart x) =
        ‖frameCoordinates column (sphereMap chart x) (s (sphereMap chart x))‖ ^ 2 :=
    (hCoordinateNorm _ _ (fun hp => (hSupport _ hp).1)).symm
  have hPointJet (x : E4) :
      conformalFactor x ^ 2 * lEnergy (sphereMap chart x) =
        ∑ i : Fin 4, ‖frameCoordinates column (sphereMap chart x)
          (l (sphereMap chart x) (nativeTangent chart x (basis i)))‖ ^ 2 := by
    have hScale := S4StereographicSobolevEnergy.stereographic_projected_jet_energy_scale
      (V (sphereMap chart x)) chart x (l (sphereMap chart x))
    refine hScale.symm.trans (Finset.sum_congr rfl ?_)
    intro i _
    exact (hCoordinateNorm _ _ (fun hp => by
      rw [(hSupport _ hp).2, ContinuousLinearMap.zero_apply])).symm
  have hsMeas : AEMeasurable sEnergy roundMeasure := hSInt.aemeasurable
  have hlMeas : AEMeasurable lEnergy roundMeasure := hLInt.aemeasurable
  let sRep := hsMeas.mk sEnergy
  let lRep := hlMeas.mk lEnergy
  have hsAE : sEnergy =ᵐ[roundMeasure] sRep := hsMeas.ae_eq_mk
  have hlAE : lEnergy =ᵐ[roundMeasure] lRep := hlMeas.ae_eq_mk
  have hInputs : ∀ᵐ x : E4 ∂lebesgue,
      sRep (sphereMap chart x) = ‖z x‖ ^ 2 ∧
      conformalFactor x ^ 2 * lRep (sphereMap chart x) = ∑ i : Fin 4, ‖w i x‖ ^ 2 := by
    filter_upwards [hValues, ae_round_to_chart chart hsAE, ae_round_to_chart chart hlAE]
      with x hx hs hl
    refine ⟨?_, ?_⟩
    · calc
        _ = sEnergy (sphereMap chart x) := hs.symm
        _ = _ := by rw [hPointSection x, hx.1]
    · calc
        _ = conformalFactor x ^ 2 * lEnergy (sphereMap chart x) := by rw [hl]
        _ = ∑ i : Fin 4, ‖frameCoordinates column (sphereMap chart x)
            (l (sphereMap chart x) (nativeTangent chart x (basis i)))‖ ^ 2 := hPointJet x
        _ = _ := Finset.sum_congr rfl (fun i _ => congrArg (fun t : Coordinates => ‖t‖ ^ 2) (hx.2 i))
  obtain ⟨_, _, hSection, hJet, hSectionBound, hJetBound⟩ :=
    S4StereographicSobolevEnergy.round_energy_of_stereographic_l2_readouts
      chart (fun x => z x) (fun i x => w i x) sRep lRep
      (Lp.memLp z) (fun i => Lp.memLp (w i))
      (measurable_from_round_borel sRep hsMeas.measurable_mk)
      (measurable_from_round_borel lRep hlMeas.measurable_mk) hInputs
  have hsIntegral : (∫ p : S4, sEnergy p ∂roundMeasure) =
      ∫ p : S4, sRep p ∂roundMeasure := integral_congr_ae hsAE
  have hlIntegral : (∫ p : S4, lEnergy p ∂roundMeasure) =
      ∫ p : S4, lRep p ∂roundMeasure := integral_congr_ae hlAE
  change (∫ p : S4, sEnergy p ∂roundMeasure) = _ ∧
    (∫ p : S4, lEnergy p ∂roundMeasure) = _ ∧
    (∫ p : S4, sEnergy p ∂roundMeasure) ≤ _ ∧
    (∫ p : S4, lEnergy p ∂roundMeasure) ≤ _
  rw [hsIntegral, hlIntegral]
  refine ⟨hSection, hJet, ?_, ?_⟩
  · simpa only [integral_lp_norm_sq] using hSectionBound
  · simpa only [integral_lp_norm_sq] using hJetBound

end ChiralEnergy

run_cmd recordBoundary "ACTUAL_CHART_SUPPORTED_ENERGIES_END"

theorem twistedPlus_chart_supported_native_raw_energy :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
        letI := (plusRealPrebundle E).totalSpaceTopology;
        letI := (minusRealPrebundle E).totalSpaceTopology;
        letI := (plusRealPrebundle E).toFiberBundle;
        letI := (minusRealPrebundle E).toFiberBundle;
        letI := (plusRealPrebundle E).toVectorBundle;
        letI := (minusRealPrebundle E).toVectorBundle;
        letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
        letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
        ∀ (a b : S4) (chart : Bool),
        let U := S4LocalTwistedCharts.plusBase E a b;
        let e := S4LocalTwistedCharts.plusChart a;
        let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
          (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
        let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
        let V := TwistedPlus E;
        let μ : Measure E4 := volume;
        let μS := S4RoundVolume.roundVolume;
        let H := Lp model 2 μ;
        let X := fun (p : S4) (i : Fin 5) =>
          S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
        let coord := fun (p : S4) (z : V p) =>
          (WithLp.toLp 2 (fun j : Fin 2 × Fin 2 => inner ℂ (c j p) z) : model);
        ∀ (s : RoundL2Raw V) (l : RoundJetRaw V TensorModel),
          (∀ p : S4, p ∉ U → s.1 p = 0 ∧ l.1 p = 0) →
          ∀ (z : H) (w : Fin 4 → H),
            (∀ᵐ x : E4 ∂μ,
              coord (sphereMap chart x) (s.1 (sphereMap chart x)) = z x ∧
              (∀ i : Fin 4, coord (sphereMap chart x)
                (l.1 (sphereMap chart x) (nativeTangent chart x (basis i))) = w i x)) →
            (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μS) =
              (∫ x : E4, conformalFactor x ^ 4 * ‖z x‖ ^ 2 ∂μ) ∧
            (∫ p : S4, ∑ i : Fin 5, ‖l.1 p (X p i)‖ ^ 2 ∂μS) =
              (∫ x : E4, conformalFactor x ^ 2 * (∑ i : Fin 4, ‖w i x‖ ^ 2) ∂μ) ∧
            (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μS) ≤ 16 * ‖z‖ ^ 2 ∧
            (∫ p : S4, ∑ i : Fin 5, ‖l.1 p (X p i)‖ ^ 2 ∂μS) ≤
              4 * (∑ i : Fin 4, ‖w i‖ ^ 2) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let fiberProof := @chart_supported_energy (TwistedPlus E)
  let normProof := @fiberProof (fun p => inferInstanceAs (NormedAddCommGroup (TwistedPlus E p)))
  let innerProof := @normProof (fun p => inferInstanceAs (InnerProductSpace ℂ (TwistedPlus E p)))
  let realProof := @innerProof (fun p => inferInstanceAs (NormedSpace ℝ (TwistedPlus E p)))
  let scalarProof := @realProof
    (fun p => inferInstanceAs (IsScalarTower ℝ ℂ (TwistedPlus E p)))
  intro a b chart U e column model V μ μS H X coord s l hSupport z w hValues
  have hFrame (p : S4) (hp : p ∈ U) (t : TwistedPlus E p) :
      (∑ k : Column, ‖inner ℂ (column k p) t‖ ^ 2) = ‖t‖ ^ 2 :=
    (((S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 p hp).2 t).2
  let frameProof := scalarProof U column chart hFrame
  let sectionValue (p : S4) : TwistedPlus E p := s.1 p
  let jetValue (p : S4) : TangentSpace (𝓡 4) p →L[ℝ] TwistedPlus E p := l.1 p
  let payloadProof := frameProof sectionValue jetValue
  have hsInt : Integrable (fun p : S4 => ‖sectionValue p‖ ^ 2) roundMeasure := s.2.2
  have hlInt : Integrable (fun p : S4 => ∑ i : Fin 5, ‖jetValue p (projected p i)‖ ^ 2)
      roundMeasure := l.2.2
  let integrableProof := payloadProof hsInt hlInt
  let supportedProof := integrableProof hSupport
  let valuesProof := supportedProof z w
  exact valuesProof hValues


run_cmd recordBoundary "PLUS_NATIVE_RAW_ENERGY_END"

theorem twistedMinus_chart_supported_native_raw_energy :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
        letI := (plusRealPrebundle E).totalSpaceTopology;
        letI := (minusRealPrebundle E).totalSpaceTopology;
        letI := (plusRealPrebundle E).toFiberBundle;
        letI := (minusRealPrebundle E).toFiberBundle;
        letI := (plusRealPrebundle E).toVectorBundle;
        letI := (minusRealPrebundle E).toVectorBundle;
        letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
        letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
        ∀ (a b : S4) (chart : Bool),
        let U := S4LocalTwistedCharts.minusBase E a b;
        let e := S4LocalTwistedCharts.minusChart a;
        let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
          (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
        let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
        let V := TwistedMinus E;
        let μ : Measure E4 := volume;
        let μS := S4RoundVolume.roundVolume;
        let H := Lp model 2 μ;
        let X := fun (p : S4) (i : Fin 5) =>
          S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
        let coord := fun (p : S4) (z : V p) =>
          (WithLp.toLp 2 (fun j : Fin 2 × Fin 2 => inner ℂ (c j p) z) : model);
        ∀ (s : RoundL2Raw V) (l : RoundJetRaw V TensorModel),
          (∀ p : S4, p ∉ U → s.1 p = 0 ∧ l.1 p = 0) →
          ∀ (z : H) (w : Fin 4 → H),
            (∀ᵐ x : E4 ∂μ,
              coord (sphereMap chart x) (s.1 (sphereMap chart x)) = z x ∧
              (∀ i : Fin 4, coord (sphereMap chart x)
                (l.1 (sphereMap chart x) (nativeTangent chart x (basis i))) = w i x)) →
            (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μS) =
              (∫ x : E4, conformalFactor x ^ 4 * ‖z x‖ ^ 2 ∂μ) ∧
            (∫ p : S4, ∑ i : Fin 5, ‖l.1 p (X p i)‖ ^ 2 ∂μS) =
              (∫ x : E4, conformalFactor x ^ 2 * (∑ i : Fin 4, ‖w i x‖ ^ 2) ∂μ) ∧
            (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μS) ≤ 16 * ‖z‖ ^ 2 ∧
            (∫ p : S4, ∑ i : Fin 5, ‖l.1 p (X p i)‖ ^ 2 ∂μS) ≤
              4 * (∑ i : Fin 4, ‖w i‖ ^ 2) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let fiberProof := @chart_supported_energy (TwistedMinus E)
  let normProof := @fiberProof (fun p => inferInstanceAs (NormedAddCommGroup (TwistedMinus E p)))
  let innerProof := @normProof (fun p => inferInstanceAs (InnerProductSpace ℂ (TwistedMinus E p)))
  let realProof := @innerProof (fun p => inferInstanceAs (NormedSpace ℝ (TwistedMinus E p)))
  let scalarProof := @realProof
    (fun p => inferInstanceAs (IsScalarTower ℝ ℂ (TwistedMinus E p)))
  intro a b chart U e column model V μ μS H X coord s l hSupport z w hValues
  have hFrame (p : S4) (hp : p ∈ U) (t : TwistedMinus E p) :
      (∑ k : Column, ‖inner ℂ (column k p) t‖ ^ 2) = ‖t‖ ^ 2 :=
    (((S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 p hp).2 t).2
  let frameProof := scalarProof U column chart hFrame
  let sectionValue (p : S4) : TwistedMinus E p := s.1 p
  let jetValue (p : S4) : TangentSpace (𝓡 4) p →L[ℝ] TwistedMinus E p := l.1 p
  let payloadProof := frameProof sectionValue jetValue
  have hsInt : Integrable (fun p : S4 => ‖sectionValue p‖ ^ 2) roundMeasure := s.2.2
  have hlInt : Integrable (fun p : S4 => ∑ i : Fin 5, ‖jetValue p (projected p i)‖ ^ 2)
      roundMeasure := l.2.2
  let integrableProof := payloadProof hsInt hlInt
  let supportedProof := integrableProof hSupport
  let valuesProof := supportedProof z w
  exact valuesProof hValues


run_cmd recordBoundary "MINUS_NATIVE_RAW_ENERGY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeChartSupportedRawEnergy
