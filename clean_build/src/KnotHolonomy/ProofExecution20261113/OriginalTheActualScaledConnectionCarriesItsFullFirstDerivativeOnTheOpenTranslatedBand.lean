import KnotHolonomy.ProofExecution20261113.OriginalOneBoundedEndPlateauTransportsAllPhysicalTensorLimitsThroughTheExactMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalFirstSlotIsClosedForGlobalMetricLimitsOfSmoothOpenDerivativePairs
import KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingConnectionYieldsANormalizedNonzeroSingleEndProfile
import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalZeroReadIsInvariantUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureTransformsUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private measured_tensor_readout_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open OriginalOneBoundedEndPlateauTransportsAllPhysicalTensorLimitsThroughTheExactMetricReadout OriginalTheLocalFirstSlotIsClosedForGlobalMetricLimitsOfSmoothOpenDerivativePairs OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
open private scaleNative from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingConnectionYieldsANormalizedNonzeroSingleEndProfile
set_option maxHeartbeats 720000000
set_option maxRecDepth 147000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualScaledConnectionCarriesItsFullFirstDerivativeOnTheOpenTranslatedBand

universe u

private theorem close_read_of_slot
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] {μ : Measure P}
    (v : ℕ → Lp F 2 μ) (v₀ : Lp F 2 μ)
    (y : ℕ → P → F) (y₀ : P → F)
    (hv : Tendsto v atTop (𝓝 v₀))
    (hrep : ∀ n, (fun q => v n q) =ᵐ[μ] y n)
    (hlim : ∀ᵐ q ∂μ, y₀ q = v₀ q) :
    ∃ w : ℕ → Lp F 2 μ,
      CauchySeq w ∧ (∀ n, (fun q => w n q) =ᵐ[μ] y n) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ᵐ q ∂μ, Tendsto (fun i => y (φ i) q) atTop (𝓝 (y₀ q)) := by
  obtain ⟨φ, hφ, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hall : ∀ᵐ q ∂μ, ∀ n, v n q = y n q := ae_all_iff.mpr hrep
  refine ⟨v, hv.cauchySeq, hrep, φ, hφ, ?_⟩
  filter_upwards [hall, hlim, ha] with q hq he ht
  rw [he]
  change Tendsto (fun i => v (φ i) q) atTop (𝓝 (v₀ q)) at ht
  exact ht.congr' (Eventually.of_forall fun i => hq (φ i))

theorem the_first_native_covariant_derivative_of_the_scaled_shifted_connection_is_the_same_shifted_tensor_in_the_entire_open_buffer :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let read := fun (m : ℕ) (A : T m) => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    S.GeometryConditions → Measured S → ∀ hk : 0 < k,
      ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
        f.source = U e → MapsTo f (U e) (U e) →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
          g.tensor p x y = g.tensor (f p)
            (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p x)
            (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p y)) →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) →
        let push : P → P := by classical exact (U e).piecewise f id
        MeasurePreserving push (μ.restrict (U e)) (μ.restrict f.target) →
        ∀ (u x : S.Configuration) (A B : H) (DA DB : T 2) (c : ℝ), 0 < c →
          Phys u A → Phys x B →
          (∀ᵐ q ∂μ, read 2 DA q = u.val ⟨1,Nat.succ_lt_succ hk⟩ q) →
          (∀ᵐ q ∂μ, read 2 DB q = x.val ⟨1,Nat.succ_lt_succ hk⟩ q) →
          (∀ p ∈ mid e, B p = c • originalActualAdjointTensorPullback E J e f A p) →
          ∀ᵐ p ∂μ.restrict (mid e), DB p = c • originalActualAdjointTensorPullback E J e f DA p := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys g ad b T read h Emap U mid hGeom hM hk e a ha f hSource
    hMap hf hInv hMetric hLaw push hPush u x A B DA DB c hc hu hx hDA hDB hB
  have hEnds :=
    the_same_open_end_translates_onto_its_actual_tail_and_preserves_the_measure_of_each_moving_strip
      S hGeom
  obtain ⟨hU, hRegion, _, _⟩ := hEnds.1 e
  have hh : Continuous h := (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hmid : IsOpen (mid e) :=
    hU.inter ((isOpen_lt continuous_const hh).inter (isOpen_lt hh continuous_const))
  obtain ⟨χ, _, _, hone, _, hmove⟩ :=
    one_true_bounded_plateau_transfers_strong_metric_readings_and_the_same_pointwise_limit_in_every_rank
      S hGeom hM e
  have hχ (q : P) (hq : q ∈ mid e) : χ q = 1 := by
    refine hone q ⟨hq.1.1, ?_, ?_⟩
    · exact le_trans (by norm_num : ((3 - 1 : ℕ) : ℝ) ≤ 5 / 2) hq.2.1.le
    · exact lt_trans hq.2.2 (by norm_num : (129 : ℝ) / 32 < ((3 + 1 + 1 : ℕ) : ℝ))
  let shift (m : ℕ) (C : T m) : T m :=
    fun q => χ q • originalActualAdjointTensorPullback E J e f C q
  have hlocal (m : ℕ) (C : T m) (q : P) (hq : q ∈ mid e) :
      shift m C q = originalActualAdjointTensorPullback E J e f C q := by
    let Z : TangentSpace (𝓡 4) q [×m]→L[ℝ] ASDAdjoint.Fiber E q :=
      originalActualAdjointTensorPullback E J e f C q
    exact (congrArg (fun d : ℝ => d • Z) (hχ q hq)).trans (one_smul ℝ Z)
  let D := S.nativeAdjoint
  let Aref := S.reference.val.val
  let coreMap := ASDDomains.jetMap E J S.atlas g μ Aref D 1 k
  have hcl : u.val ∈ closure (Set.range coreMap) := u.property
  obtain ⟨v, hv⟩ := mem_closure_iff_seq_limit.mp hcl
  choose t ht using hv.1
  have htend : Tendsto (fun n => coreMap (t n)) atTop (𝓝 u.val) :=
    hv.2.congr (fun n => (ht n).symm)
  let C : ℕ → H := fun n => (t n).val.val
  have hC (n : ℕ) : SmoothTensor ad (C n) := (t n).val.property.1
  let DC : ℕ → T 2 := fun n =>
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (C n) (hC n) 1
  have hDC (n : ℕ) : SmoothTensor ad (DC n) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref D (C n) (hC n) 1
  let j₁ : Fin (k+1) := ⟨1, Nat.succ_lt_succ hk⟩
  have hSlot (j : Fin (k+1)) :
      Tendsto (fun n => (coreMap (t n)).ofLp j) atTop (𝓝 (u.val.ofLp j)) := by
    let proj : ASDDomains.JetSpace μ 1 k →L[ℝ]
        Lp (JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ :=
      PiLp.proj 2 _ j
    exact (proj.continuous.tendsto u.val).comp htend
  have hBaseRep (n : ℕ) :
      (fun q => (coreMap (t n)).ofLp 0 q) =ᵐ[μ] read 1 (C n) := by
    filter_upwards [((t n).val.property.2 0).coeFn_toLp] with q hq
    change (((t n).val.property.2 0).toLp _) q = _
    rw [hq]
    apply WithLp.ofLp_injective 2
    funext i
    have hv' := AdjointHigherCovariantJets.smoothJetTensor_full_value
      E J g Aref D (C n) (hC n) 0 q
    exact congrArg (fun z : ASDAdjoint.Fiber E q =>
      (1 : ℝ) * metricFiberCoefficient ad b q z i.2)
        (congrFun hv' (fun l => metricFrame g q (i.1 l))).symm
  have hFirstRep (n : ℕ) :
      (fun q => (coreMap (t n)).ofLp j₁ q) =ᵐ[μ] read 2 (DC n) := by
    filter_upwards [((t n).val.property.2 j₁).coeFn_toLp] with q hq
    change (((t n).val.property.2 j₁).toLp _) q = _
    rw [hq]
    apply WithLp.ofLp_injective 2
    funext i
    have hv' := AdjointHigherCovariantJets.smoothJetTensor_full_value
      E J g Aref D (C n) (hC n) 1 q
    exact congrArg (fun z : ASDAdjoint.Fiber E q =>
      (1 : ℝ) * metricFiberCoefficient ad b q z i.2)
        (congrFun hv' (fun l => metricFrame g q (i.1 l))).symm
  have hPhys (z : S.Configuration) (L : H) (hz : Phys z L) :
      ∀ᵐ q ∂μ, read 1 L q = z.val 0 q := by
    filter_upwards [hz] with q hq
    change read 1 L q = (1 : ℝ) • z.val 0 q at hq
    exact hq.trans (one_smul ℝ _)
  have hBase := close_read_of_slot
    (fun n => (coreMap (t n)).ofLp 0) (u.val.ofLp 0)
    (fun n => read 1 (C n)) (read 1 A) (hSlot 0) hBaseRep (hPhys u A hu)
  have hFirst := close_read_of_slot
    (fun n => (coreMap (t n)).ofLp j₁) (u.val.ofLp j₁)
    (fun n => read 2 (DC n)) (read 2 DA) (hSlot j₁) hFirstRep hDA
  have hTransport := hmove f hSource hMap hf hInv hMetric hPush
  obtain ⟨hSC, hSCclose⟩ := hTransport 1 C A hC hBase
  obtain ⟨hSDC, hSDCclose⟩ := hTransport 2 DC DA hDC hFirst
  have hMetric' : ∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q,
      g.tensor q v w = g.tensor (f q)
        (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)
        (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q w) :=
    fun q hq v w => hMetric q (hSource ▸ hq) v w
  have hPair (n : ℕ) :
      ∃ hs : SmoothTensor ad (shift 1 (C n)),
        ∀ q ∈ mid e, shift 2 (DC n) q =
          AdjointFirstCovariantTensor.firstTensor E J g D.val (shift 1 (C n)) hs q := by
    have hs : SmoothTensor ad (shift 1 (C n)) := hSC n
    refine ⟨hs, ?_⟩
    intro q hq
    have hNear : ∀ᶠ y in 𝓝 q, shift 1 (C n) y =
        originalActualAdjointTensorPullback E J e f (C n) y :=
      Filter.mem_of_superset (hmid.mem_nhds hq) (fun {y} hy => hlocal 1 (C n) y hy)
    have hGerm :=
      original_actual_end_time_map_preserves_all_native_tensor_jet_germs
        E J S.boundary S.reference hGeom.ends D g e (U e) hU hRegion
        a ha f hSource hf hInv hMetric'
        (fun z ht' hz => Subtype.ext (hLaw z ht' hz))
        (shift 1 (C n)) (C n) hs (hC n) q hq.1 hNear 1
    have hAt : AdjointHigherCovariantJets.smoothJetTensor E J g Aref D
        (shift 1 (C n)) hs 1 q =
        originalActualAdjointTensorPullback E J e f (DC n) q :=
      Filter.Eventually.self_of_nhds (p := fun y =>
        AdjointHigherCovariantJets.smoothJetTensor E J g Aref D
          (shift 1 (C n)) hs 1 y =
          originalActualAdjointTensorPullback E J e f (DC n) y) hGerm
    exact (hlocal 2 (DC n) q hq).trans hAt.symm
  obtain ⟨x', hx', hscale, _⟩ := scaleNative S x B c⁻¹ hx
  have hscaled (q : P) (hq : q ∈ mid e) :
      shift 1 A q = c⁻¹ • B q := by
    rw [hlocal 1 A q hq, hB q hq]
    let Z : TangentSpace (𝓡 4) q [×1]→L[ℝ] ASDAdjoint.Fiber E q :=
      originalActualAdjointTensorPullback E J e f A q
    exact (inv_smul_smul₀ hc.ne' Z).symm
  have hmatch : ∀ᵐ q ∂μ.restrict (mid e), read 1 (shift 1 A) q = x'.val 0 q := by
    filter_upwards [ae_restrict_mem hmid.measurableSet,
      ae_restrict_of_ae (hPhys x' (fun p => c⁻¹ • B p) hx')] with q hq he
    refine Eq.trans ?_ he
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (shift 1 A) q =
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1)
        (fun p => c⁻¹ • B p) q
    rw [unweighted_tensor_readout b g (shift 1 A) q,
      unweighted_tensor_readout b g (fun p => c⁻¹ • B p) q, hscaled q hq]
  obtain ⟨_, _, _, _, _, hDetect⟩ :=
    the_same_open_first_tensor_is_forced_by_the_two_smooth_metric_limits_with_only_local_derivative_agreement
      S hGeom hk x'
  have hResult := hDetect (mid e) (fun n => shift 1 (C n))
    (fun n => shift 2 (DC n)) (shift 1 A) (shift 2 DA)
    hmid hSDC hPair hSCclose hSDCclose hmatch
  filter_upwards [ae_restrict_mem hmid.measurableSet, hResult,
    ae_restrict_of_ae (hscale j₁), ae_restrict_of_ae hDB] with q hq he hs hd
  have hslot : read 2 (shift 2 DA) q = c⁻¹ • read 2 DB q := by
    change x'.val j₁ q = c⁻¹ • x.val j₁ q at hs
    exact he.2.2.trans (hs.trans (congrArg (fun z => c⁻¹ • z) hd.symm))
  have hfull : read 2 DB q = c • read 2 (shift 2 DA) q := by
    rw [hslot, smul_inv_smul₀ hc.ne']
  apply measured_tensor_readout_injective (V := ASDAdjoint.Fiber E) (p := 2)
    ad g b q
  change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) DB q =
    c • CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (shift 2 DA) q at hfull
  rw [unweighted_tensor_readout b g DB q,
    unweighted_tensor_readout b g (shift 2 DA) q, hlocal 2 DA q hq] at hfull
  rw [map_smul]
  exact hfull

end KnotHolonomy.ProofExecution20261113.OriginalTheActualScaledConnectionCarriesItsFullFirstDerivativeOnTheOpenTranslatedBand
