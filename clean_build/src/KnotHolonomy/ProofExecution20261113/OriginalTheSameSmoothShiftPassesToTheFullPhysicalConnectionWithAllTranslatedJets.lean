import KnotHolonomy.ProofExecution20261113.OriginalTheTranslatedSmoothPhysicalConnectionHasItsExactCompletedRankOneJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue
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
open OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
open OriginalTheTranslatedSmoothPhysicalConnectionHasItsExactCompletedRankOneJets
open private smooth_sub weightedJet_sub pullback_sub from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue
open private measured_tensor_readout_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
set_option maxHeartbeats 510000000
set_option maxRecDepth 125000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothShiftPassesToTheFullPhysicalConnectionWithAllTranslatedJets

universe u

private theorem linear_action_on_zero_readout :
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
    let _μ := S.measure
    let _k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let V := ASDAdjoint.Fiber E
    let b := ASDDomains.coefficientBasis
    let Slot := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
    let read := fun q : P => CFCMetricReadout.originalTensorReadout (p := 1) (V := V) ad g q b
    ∀ (e : Bool) (f : OpenPartialHomeomorph P P) (χ : P → ℝ) (q : P),
    ∃ L : Slot →ₗ[ℝ] Slot, ∀ C : H, L (read (f q) (C (f q))) =
      read q (χ q • originalActualAdjointTensorPullback E J e f C q) := by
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
  intro μ k H g ad V b Slot read e f χ q
  let F (q : P) := TangentSpace (𝓡 4) q [×1]→L[ℝ] V q
  have hi : Function.Injective (read (f q)) :=
    measured_tensor_readout_injective (V := V) (p := 1) ad g b (f q)
  obtain ⟨inv, hinv⟩ := (read (f q)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let d := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q
  let c := (originalActualAdjointEndCoefficientLinear E e q).inverse.comp
    (originalActualAdjointEndCoefficientLinear E e (f q))
  let pull : F (f q) →ₗ[ℝ] F q :=
    { toFun := fun T => c.compContinuousMultilinearMap
        (T.compContinuousLinearMap (fun _ : Fin 1 => d))
      map_add' := by
        intro T₁ T₂
        apply ContinuousMultilinearMap.ext
        intro v
        exact map_add c (T₁ (fun i => d (v i))) (T₂ (fun i => d (v i)))
      map_smul' := by
        intro r T
        apply ContinuousMultilinearMap.ext
        intro v
        exact map_smul c r (T (fun i => d (v i))) }
  refine ⟨(read q).comp ((χ q • pull).comp inv), ?_⟩
  intro C
  have hrec : inv (read (f q) (C (f q))) = C (f q) := LinearMap.congr_fun hinv _
  change read q (χ q • pull (inv (read (f q) (C (f q))))) = _
  rw [hrec]
  apply congrArg (read q)
  change χ q • pull (C (f q)) = χ q • originalActualAdjointTensorPullback E J e f C q
  apply congrArg (fun t : F q => χ q • t)
  apply ContinuousMultilinearMap.ext
  intro v
  rw [original_actual_adjoint_tensor_pullback_full_value,
    ← original_actual_adjoint_end_coefficient_linear_full_value]
  rfl

theorem every_limit_of_supported_cores_has_the_actual_shifted_tensor_and_the_same_norm_of_each_physical_jet :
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
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (e : Bool) (U : Set P), IsOpen U →
      (∀ q, q ∈ U ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P), f.source = U →
        MapsTo f U U →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ q ∈ U, ∀ (u v : TangentSpace (𝓡 4) q),
          g.tensor q u v =
            g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)) →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) →
        let push : P → P := by classical exact U.piecewise f id
        MeasurePreserving push (μ.restrict U) (μ.restrict f.target) →
        ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ U →
        let Core := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val S.nativeAdjoint 1 k
        let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val S.nativeAdjoint 1 k
        ∀ (x : S.Configuration) (A : H), Phys x A →
          (∃ T : ℕ → Core, Tendsto (fun n => jet (T n)) atTop (𝓝 x.val) ∧
            ∀ n, ∀ q ∈ U, χ q = 1 ∨ (T n).val.val (f q) = 0) →
          ∃ y : S.Configuration,
            Phys y (fun q => χ q • originalActualAdjointTensorPullback E J e f A q) ∧
            ‖y.val‖ ≤ ‖x.val‖ ∧
            (∀ j : Fin (k+1),
              (∀ᵐ q ∂μ.restrict U, ‖y.val j q‖ = ‖x.val j (f q)‖) ∧
              (∀ᵐ q ∂μ, q ∉ U → y.val j q = 0)) := by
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
  intro μ k H Phys g Emap hν hS hM e U hU hRegion a ha f hSource hMap hf hInv
    hMetric hLaw push hPush χ hχ hSupp Core jet x A hA hApprox
  obtain ⟨T, hTend, hCompat⟩ := hApprox
  let ad := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let D := S.nativeAdjoint
  let Aref := S.reference.val.val
  let Js := ASDDomains.JetSpace μ 1 k
  let Slot (i : Fin (k+1)) := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 1 i.val
  let W (B : H) (i : Fin (k+1)) :=
    CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) B i.val
  let R (B : H) : H := fun q => χ q • originalActualAdjointTensorPullback E J e f B q
  let B (n : ℕ) : H := (T n).val.val
  let X (n : ℕ) : Js := jet (T n)
  have hB (n : ℕ) : CovariantSobolev.SmoothTensor ad (B n) := (T n).val.property.1
  have hMem (n : ℕ) (i : Fin (k+1)) : MemLp (W (B n) i) 2 μ := (T n).val.property.2 i
  have hX (n : ℕ) (i : Fin (k+1)) : ⇑(X n i) =ᵐ[μ] W (B n) i :=
    (hMem n i).coeFn_toLp
  have hShift := the_pulled_one_form_belongs_to_the_original_native_domain_and_every_actual_slot_has_the_translated_norm
    S hν hS hM e U hU hRegion a ha f hSource hMap hf hInv hMetric hLaw hPush χ hχ hSupp
  have hMove (n : ℕ) := hShift (B n) (hB n) (hMem n) (hCompat n)
  have hR (n : ℕ) : CovariantSobolev.SmoothTensor ad (R (B n)) := (hMove n).1
  have hPoint (n : ℕ) (i : Fin (k+1)) :
      (∀ q ∈ U, ‖W (R (B n)) i q‖ = ‖W (B n) i (f q)‖) ∧
      (∀ q ∉ U, W (R (B n)) i q = 0) := (hMove n).2.2.1 i
  choose z hz using fun n => (hMove n).2.2.2
  let Y (n : ℕ) : Js := (z n).val
  have hY (n : ℕ) (i : Fin (k+1)) : ⇑(Y n i) =ᵐ[μ] W (R (B n)) i := ((hz n).2 i).1
  have hBound (u v : Js) (huv : ∀ i, ‖u i‖ ≤ ‖v i‖) : ‖u‖ ≤ ‖v‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (huv i) 2)
  have hContract (n : ℕ) : ‖Y n‖ ≤ ‖X n‖ := by
    apply hBound
    intro i
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp (X n i)).eLpNorm_ne_top
    calc
      _ = eLpNorm (W (B n) i) 2 (μ.restrict f.target) := ((hz n).2 i).2
      _ ≤ eLpNorm (W (B n) i) 2 μ := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = _ := (eLpNorm_congr_ae (hX n i)).symm
  have hDist (n m : ℕ) : dist (Y n) (Y m) ≤ dist (X n) (X m) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply hBound
    intro i
    let C : H := B n - B m
    have hC : CovariantSobolev.SmoothTensor ad C := smooth_sub E J _ _ (hB n) (hB m)
    have hSub (j : Fin (k+1)) : W C j = W (B n) j - W (B m) j :=
      weightedJet_sub E J g Aref D (B n) (B m) (hB n) (hB m) j.val
    have hCMem (j : Fin (k+1)) : MemLp (W C j) 2 μ := by
      rw [hSub j]
      exact (hMem n j).sub (hMem m j)
    have hCC (q : P) (hq : q ∈ U) : χ q = 1 ∨ C (f q) = 0 := by
      by_cases h : χ q = 1
      · exact Or.inl h
      · right
        change B n (f q) - B m (f q) = 0
        exact sub_eq_zero.mpr (((hCompat n q hq).resolve_left h).trans
          ((hCompat m q hq).resolve_left h).symm)
    obtain ⟨w, _, hw⟩ := (hShift C hC hCMem hCC).2.2.2
    have hRC : R C = R (B n) - R (B m) := by
      funext q
      change χ q • originalActualAdjointTensorPullback E J e f (B n - B m) q =
        χ q • originalActualAdjointTensorPullback E J e f (B n) q -
        χ q • originalActualAdjointTensorPullback E J e f (B m) q
      rw [pullback_sub E J e f (B n) (B m), Pi.sub_apply]
      let Z (i : ℕ) : TangentSpace (𝓡 4) q [×1]→L[ℝ] V q :=
        originalActualAdjointTensorPullback E J e f (B i) q
      exact smul_sub (χ q) (Z n) (Z m)
    have hSubR : W (R C) i = W (R (B n)) i - W (R (B m)) i := by
      rw [hRC]
      exact weightedJet_sub E J g Aref D _ _ (hR n) (hR m) i.val
    have hXC : ⇑(X n i - X m i) =ᵐ[μ] W C i := by
      rw [hSub]
      filter_upwards [Lp.coeFn_sub (X n i) (X m i), hX n i, hX m i] with q h hn hm
      rw [h, Pi.sub_apply, hn, hm]
      rfl
    have hYC : ⇑(Y n i - Y m i) =ᵐ[μ] W (R C) i := by
      rw [hSubR]
      filter_upwards [Lp.coeFn_sub (Y n i) (Y m i), hY n i, hY m i] with q h hn hm
      rw [h, Pi.sub_apply, hn, hm]
      rfl
    change ‖Y n i - Y m i‖ ≤ ‖X n i - X m i‖
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp (X n i - X m i)).eLpNorm_ne_top
    calc
      _ = eLpNorm (w.val i) 2 μ := eLpNorm_congr_ae (hYC.trans (hw i).1.symm)
      _ = eLpNorm (W C i) 2 (μ.restrict f.target) := (hw i).2
      _ ≤ eLpNorm (W C i) 2 μ := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = _ := (eLpNorm_congr_ae hXC).symm
  have hCauchy : CauchySeq Y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hTend.cauchySeq ε hε
    exact ⟨N, fun n hn m hm => (hDist n m).trans_lt (hN n hn m hm)⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hClosed : v ∈ closure (Set.range jet) :=
    isClosed_closure.mem_of_tendsto hv (Filter.Eventually.of_forall fun n => (z n).property)
  let y : S.Configuration := ⟨v, hClosed⟩
  have hNorm : ‖y.val‖ ≤ ‖x.val‖ :=
    le_of_tendsto_of_tendsto hv.norm hTend.norm (Filter.Eventually.of_forall hContract)
  have hSeq (i : Fin (k+1)) :
      ∃ s : ℕ → ℕ,
        (∀ᵐ q ∂μ, Tendsto (fun n => W (B (s n)) i q) atTop (𝓝 (x.val i q))) ∧
        (∀ᵐ q ∂μ, Tendsto (fun n => W (R (B (s n))) i q) atTop (𝓝 (y.val i q))) := by
    have hProj : Continuous (fun v : Js => v.ofLp i) :=
      PiLp.continuous_apply (2 : ℝ≥0∞) (fun j : Fin (k+1) => Lp (Slot j) 2 μ) i
    have hx : Tendsto (fun n => X n i) atTop (𝓝 (x.val i)) :=
      (hProj.tendsto x.val).comp hTend
    have hy : Tendsto (fun n => Y n i) atTop (𝓝 (y.val i)) :=
      (hProj.tendsto y.val).comp hv
    obtain ⟨s, hs, hxs⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
    have hys : Tendsto (fun n => Y (s n) i) atTop (𝓝 (y.val i)) :=
      hy.comp hs.tendsto_atTop
    obtain ⟨t, ht, hyt⟩ := (tendstoInMeasure_of_tendsto_Lp hys).exists_seq_tendsto_ae
    refine ⟨s ∘ t, ?_, ?_⟩
    · have hAll : ∀ᵐ q ∂μ, ∀ n, X n i q = W (B n) i q :=
        ae_all_iff.mpr fun n => hX n i
      filter_upwards [hxs, hAll] with q hq he
      exact (hq.comp ht.tendsto_atTop).congr fun n => he (s (t n))
    · have hAll : ∀ᵐ q ∂μ, ∀ n, Y n i q = W (R (B n)) i q :=
        ae_all_iff.mpr fun n => hY n i
      filter_upwards [hyt, hAll] with q hq he
      exact hq.congr fun n => he (s (t n))
  have hPullAE {p : P → Prop} (hp : ∀ᵐ q ∂μ, p q) :
      ∀ᵐ q ∂μ.restrict U, p (f q) := by
    have ht : ∀ᵐ q ∂μ.restrict f.target, p q := ae_restrict_of_ae hp
    filter_upwards [hPush.quasiMeasurePreserving.ae ht, ae_restrict_mem hU.measurableSet]
      with q hq hu
    have he : push q = f q := Set.piecewise_eq_of_mem _ _ _ hu
    exact he ▸ (show p (push q) from hq)
  have hJets (i : Fin (k+1)) :
      (∀ᵐ q ∂μ.restrict U, ‖y.val i q‖ = ‖x.val i (f q)‖) ∧
      (∀ᵐ q ∂μ, q ∉ U → y.val i q = 0) := by
    obtain ⟨s, hx, hy⟩ := hSeq i
    constructor
    · filter_upwards [ae_restrict_mem hU.measurableSet, hPullAE hx, ae_restrict_of_ae hy]
        with q hq hqx hqy
      exact tendsto_nhds_unique hqy.norm
        (hqx.norm.congr fun n => ((hPoint (s n) i).1 q hq).symm)
    · filter_upwards [hy] with q hqy
      intro hq
      exact tendsto_nhds_unique hqy
        (tendsto_const_nhds.congr fun n => ((hPoint (s n) i).2 q hq).symm)
  refine ⟨y, ?_, hNorm, hJets⟩
  let read (q : P) := CFCMetricReadout.originalTensorReadout (p := 1) (V := V) ad g q b
  have hRead (L : H) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) L q = read q (L q) := by
    dsimp only [read]
    rw [congrFun (CFCMetricReadout.originalTensorReadout_full_value (p := 1) ad g q b) (L q)]
    simp only [CovariantWeakSobolev.weightedTensor, one_mul]
  have hZero (L : H) (q : P) : W L 0 q = read q (L q) := by
    rw [← hRead]
    change CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) L 0 q = _
    simp only [CovariantSobolev.weightedJet, CovariantWeakSobolev.weightedTensor,
      CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet, FiberBundle.extend_apply_self]
    rfl
  have hPhysX : ∀ᵐ q ∂μ, read q (A q) = x.val 0 q := by
    change (fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) A q) =ᵐ[μ]
      (fun q => (1 : ℝ) • (x.val 0) q) at hA
    filter_upwards [hA] with q hq
    exact (hRead A q).symm.trans (hq.trans (one_smul ℝ _))
  have hOn : ∀ᵐ q ∂μ.restrict U, read q (R A q) = y.val 0 q := by
    obtain ⟨s, hx, hy⟩ := hSeq 0
    filter_upwards [hPullAE hx, hPullAE hPhysX, ae_restrict_of_ae hy] with q hqx hqa hqy
    obtain ⟨L, hL⟩ := linear_action_on_zero_readout S e f χ q
    have hL' (C : H) : L (read (f q) (C (f q))) = read q (R C q) := hL C
    have hlim : Tendsto (fun n => L (W (B (s n)) 0 (f q))) atTop
        (𝓝 (L (x.val 0 (f q)))) :=
      (L.continuous_of_finiteDimensional.tendsto _).comp hqx
    rw [← hqa, hL' A] at hlim
    apply tendsto_nhds_unique _ hqy
    apply hlim.congr
    intro n
    rw [hZero, hZero, hL']
  change (fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (R A) q) =ᵐ[μ]
    (fun q => (1 : ℝ) • (y.val 0) q)
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hOn, (hJets 0).2] with q hon hoff
  rw [one_smul, hRead]
  by_cases hq : q ∈ U
  · exact hon hq
  · have hzero : χ q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hSupp h))
    let Z : TangentSpace (𝓡 4) q [×1]→L[ℝ] V q := originalActualAdjointTensorPullback E J e f A q
    have hr : R A q = 0 := (congrArg (fun c : ℝ => c • Z) hzero).trans (zero_smul ℝ Z)
    rw [hr, map_zero, hoff hq]

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothShiftPassesToTheFullPhysicalConnectionWithAllTranslatedJets
