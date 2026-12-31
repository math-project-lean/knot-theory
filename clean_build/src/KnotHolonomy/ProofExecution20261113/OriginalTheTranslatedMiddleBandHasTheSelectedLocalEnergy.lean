import KnotHolonomy.ProofExecution20261113.OriginalEveryActualShiftPreservesTheNormOfTheChosenCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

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
open OriginalEveryActualShiftPreservesTheNormOfTheChosenCurvature
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTranslatedMiddleBandHasTheSelectedLocalEnergy

universe u

-- The only global square integral used below belongs to the given L² value.
private theorem energy_on_target
    {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure P} (B : Set P) (v : Lp V 2 μ) :
    Integrable (fun p => ‖v p‖ ^ 2 / 2) μ ∧
      (∫ p in B, ‖v p‖ ^ 2 / 2 ∂μ) ≤ ‖v‖ ^ 2 / 2 := by
  have hv : Integrable (fun p => ‖v p‖ ^ 2) μ :=
    (Lp.memLp v).norm.integrable_sq
  have hF : Integrable (fun p => ‖v p‖ ^ 2 / 2) μ := hv.div_const 2
  have hsq : ‖v‖ ^ 2 = ∫ q, ‖v q‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  refine ⟨hF, ?_⟩
  calc
    _ ≤ ∫ p, ‖v p‖ ^ 2 / 2 ∂μ :=
      setIntegral_le_integral hF
        (Eventually.of_forall fun p => div_nonneg (sq_nonneg _) (by norm_num))
    _ = ‖v‖ ^ 2 / 2 := by rw [integral_div, ← hsq]

-- Change variables on the whole source window. A subsequent restriction
-- does not require a measurable image for the smaller set.
private theorem transport_on_window
    {P : Type*} [MeasurableSpace P] {μ : Measure P} {A B : Set P} {push : P → P}
    (hp : MeasurePreserving push (μ.restrict A) (μ.restrict B))
    (F : P → ℝ) (hF : Integrable F μ) :
    IntegrableOn (fun p => F (push p)) A μ ∧
      (∫ p in A, F (push p) ∂μ) = ∫ p in B, F p ∂μ := by
  have hB : Integrable F (μ.restrict B) := hF.integrableOn
  have hm : AEStronglyMeasurable F ((μ.restrict A).map push) := by
    rw [hp.map_eq]
    exact hB.aestronglyMeasurable
  constructor
  · exact (integrable_map_measure hm hp.measurable.aemeasurable).mp
      (by rw [hp.map_eq]; exact hB)
  · calc
      _ = ∫ p, F p ∂((μ.restrict A).map push) :=
        (integral_map hp.measurable.aemeasurable hm).symm
      _ = ∫ p in B, F p ∂μ := by rw [hp.map_eq]

-- The comparison of readouts is only needed on C. In particular no
-- integrability of w outside C is required for the estimate on Q.
private theorem local_energy_of_norm_agreement
    {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure P} {A B C : Set P} {push f : P → P}
    (hp : MeasurePreserving push (μ.restrict A) (μ.restrict B))
    (hCA : C ⊆ A) (hpush : ∀ᵐ p ∂μ.restrict C, push p = f p)
    (v : Lp V 2 μ) (w : P → V)
    (hw : ∀ᵐ p ∂μ.restrict C, ‖w p‖ = ‖v (f p)‖) :
    IntegrableOn (fun p => ‖w p‖ ^ 2 / 2) C μ ∧
    ∀ Q ⊆ C,
      (∫ p in Q, ‖w p‖ ^ 2 / 2 ∂μ) = (∫ p in Q, ‖v (f p)‖ ^ 2 / 2 ∂μ) ∧
      (∫ p in Q, ‖w p‖ ^ 2 / 2 ∂μ) ≤ (∫ p in B, ‖v p‖ ^ 2 / 2 ∂μ) ∧
      (∫ p in B, ‖v p‖ ^ 2 / 2 ∂μ) ≤ ‖v‖ ^ 2 / 2 := by
  let F : P → ℝ := fun p => ‖v p‖ ^ 2 / 2
  obtain ⟨hF, hBound⟩ := energy_on_target B v
  obtain ⟨hA, hMap⟩ := transport_on_window hp F hF
  have hEq : (fun p => ‖w p‖ ^ 2 / 2) =ᵐ[μ.restrict C] (fun p => F (f p)) := by
    filter_upwards [hw] with p h
    change ‖w p‖ ^ 2 / 2 = ‖v (f p)‖ ^ 2 / 2
    rw [h]
  have hComp : (fun p => ‖w p‖ ^ 2 / 2) =ᵐ[μ.restrict C] (fun p => F (push p)) := by
    filter_upwards [hEq, hpush] with p h he
    exact h.trans (congrArg F he.symm)
  refine ⟨(hA.mono_set hCA).congr_fun_ae hComp.symm, ?_⟩
  intro Q hQ
  refine ⟨integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hQ hEq), ?_, hBound⟩
  have hQA : Q ⊆ A := hQ.trans hCA
  have hnn : ∀ᵐ p ∂μ.restrict A, 0 ≤ F (push p) :=
    Eventually.of_forall fun p => div_nonneg (sq_nonneg _) (by norm_num)
  calc
    _ = ∫ p in Q, F (push p) ∂μ :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hQ hComp)
    _ ≤ ∫ p in A, F (push p) ∂μ := setIntegral_mono_set hA hnn hQA.eventuallyLE
    _ = ∫ p in B, F p ∂μ := hMap

-- Equality at all vectors determines the metric readout at this very point.
set_option maxHeartbeats 900000 in
private theorem read_equal_tensor_at_point :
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
    let TF := ASDClosedGraph.TwoForm E
    let T := ASDAdjoint.CovariantTensor E 2
    let read := fun A : T =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) A
    ∀ (F : TF) (A : T) (p : P),
      (∀ v : Fin 2 → TangentSpace (𝓡 4) p, F p v = A p v) →
      readOriginalFullCurvature S F p = read A p := by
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
  intro TF T read F A p hF
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let D : T := fun q => (F q).toContinuousMultilinearMap
  let L := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
    ASDAdjoint.AdjointModel S.metricData.metric p ASDDomains.coefficientBasis
  have hD : D p = A p := by
    apply ContinuousMultilinearMap.ext
    intro v
    exact hF v
  have hLeft : readOriginalFullCurvature S F p = L (D p) :=
    unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric D p
  have hRight : read A p = L (A p) :=
    unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric A p
  rw [hLeft, hRight, hD]

set_option maxHeartbeats 1500000 in
theorem the_translated_middle_band_has_the_selected_local_energy :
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
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let TF := ASDClosedGraph.TwoForm E
    S.GeometryConditions →
    ∀ (e : Bool) (t : ℕ) (f : OpenPartialHomeomorph P P),
      f.source = U e → f.target ⊆ U e →
      (∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
        S.metricData.metric.tensor p x y = S.metricData.metric.tensor (f p)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p x)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p y)) →
      let push : P → P := by classical exact (U e).piecewise f id
      MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e t 1)) →
      ∀ (R F' : TF) (v : Lp ActualReadVector 2 μ),
        ((fun q => v q) =ᵐ[μ] readOriginalFullCurvature S R) →
        (∀ᵐ p ∂μ.restrict (mid e), ∀ z : Fin 2 → TangentSpace (𝓡 4) p,
          F' p z = originalActualAdjointTensorPullback E J e f
            (fun q => (R q).toContinuousMultilinearMap) p z) →
        (∀ᵐ p ∂μ.restrict (mid e), ‖readOriginalFullCurvature S F' p‖ = ‖v (f p)‖) ∧
        IntegrableOn (fun p => ‖readOriginalFullCurvature S F' p‖ ^ 2 / 2) (mid e) μ ∧
        ∀ Q ⊆ mid e,
          (∫ p in Q, ‖readOriginalFullCurvature S F' p‖ ^ 2 / 2 ∂μ) =
            (∫ p in Q, ‖v (f p)‖ ^ 2 / 2 ∂μ) ∧
          (∫ p in Q, ‖readOriginalFullCurvature S F' p‖ ^ 2 / 2 ∂μ) ≤
            (∫ p in W e t 1, ‖v p‖ ^ 2 / 2 ∂μ) ∧
          (∫ p in W e t 1, ‖v p‖ ^ 2 / 2 ∂μ) ≤ ‖v‖ ^ 2 / 2 := by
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
  intro μ h Emap W U mid TF hG e t f hSource hTarget hIso push
    hp R F' v hRead hTensor
  have hh : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hRange : IsOpen {p : P | p.val ∈ Set.range (Emap e)} := by
    have emb : Topology.IsOpenEmbedding (Emap e) := by
      cases e
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    exact emb.isOpen_range.preimage continuous_subtype_val
  have hU : IsOpen (U e) := hRange.inter (isOpen_lt continuous_const hh)
  have hMid : MeasurableSet (mid e) :=
    (hU.inter ((isOpen_lt continuous_const hh).inter
      (isOpen_lt hh continuous_const))).measurableSet
  have hSub : mid e ⊆ W e 3 1 := by
    intro p hp
    refine ⟨hp.1.1, ?_, ?_⟩
    · exact le_trans (by norm_num : (((3 - 1 : ℕ) : ℝ)) ≤ 5 / 2) hp.2.1.le
    · exact lt_trans hp.2.2 (by norm_num : (129 / 32 : ℝ) < ((3 + 1 + 1 : ℕ) : ℝ))

  have hPush : ∀ᵐ p ∂μ.restrict (mid e), push p = f p := by
    filter_upwards [ae_restrict_mem hMid] with p hmem
    simp only [push, Set.piecewise, ite_eq_left hmem.1]
  have hReadB : ∀ᵐ q ∂μ.restrict (W e t 1), v q = readOriginalFullCurvature S R q :=
    ae_restrict_of_ae hRead
  have hReadA : ∀ᵐ p ∂μ.restrict (W e 3 1),
      v (push p) = readOriginalFullCurvature S R (push p) :=
    hp.quasiMeasurePreserving.ae hReadB
  have hReadMid := ae_restrict_of_ae_restrict_of_subset hSub hReadA
  have hIsoRead := (every_actual_shift_preserves_the_norm_of_the_chosen_curvature
    S hG e t f hSource hTarget hIso hp R).1
  let A := originalActualAdjointTensorPullback E J e f
    (fun q => (R q).toContinuousMultilinearMap)
  let w := CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) A
  have hNorm : ∀ᵐ p ∂μ.restrict (mid e), ‖readOriginalFullCurvature S F' p‖ = ‖v (f p)‖ := by
    filter_upwards [ae_restrict_mem hMid, hTensor, hReadMid, hPush] with p hm hT hV he
    have hw : readOriginalFullCurvature S F' p = w p :=
      read_equal_tensor_at_point S F' A p hT
    change v (push p) = readOriginalFullCurvature S R (push p) at hV
    rw [he] at hV
    calc
      _ = ‖w p‖ := congrArg norm hw
      _ = ‖readOriginalFullCurvature S R (f p)‖ := hIsoRead p hm.1
      _ = ‖v (f p)‖ := congrArg norm hV.symm
  exact ⟨hNorm, local_energy_of_norm_agreement hp hSub hPush v
    (readOriginalFullCurvature S F') hNorm⟩

private theorem checkedExpected :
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
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let TF := ASDClosedGraph.TwoForm E
    S.GeometryConditions →
    ∀ (e : Bool) (t : ℕ) (f : OpenPartialHomeomorph P P),
      f.source = U e → f.target ⊆ U e →
      (∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
        S.metricData.metric.tensor p x y = S.metricData.metric.tensor (f p)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p x)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p y)) →
      let push : P → P := by classical exact (U e).piecewise f id
      MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e t 1)) →
      ∀ (R F' : TF) (v : Lp ActualReadVector 2 μ),
        ((fun q => v q) =ᵐ[μ] readOriginalFullCurvature S R) →
        (∀ᵐ p ∂μ.restrict (mid e), ∀ z : Fin 2 → TangentSpace (𝓡 4) p,
          F' p z = originalActualAdjointTensorPullback E J e f
            (fun q => (R q).toContinuousMultilinearMap) p z) →
        (∀ᵐ p ∂μ.restrict (mid e), ‖readOriginalFullCurvature S F' p‖ = ‖v (f p)‖) ∧
        IntegrableOn (fun p => ‖readOriginalFullCurvature S F' p‖ ^ 2 / 2) (mid e) μ ∧
        ∀ Q ⊆ mid e,
          (∫ p in Q, ‖readOriginalFullCurvature S F' p‖ ^ 2 / 2 ∂μ) =
            (∫ p in Q, ‖v (f p)‖ ^ 2 / 2 ∂μ) ∧
          (∫ p in Q, ‖readOriginalFullCurvature S F' p‖ ^ 2 / 2 ∂μ) ≤
            (∫ p in W e t 1, ‖v p‖ ^ 2 / 2 ∂μ) ∧
          (∫ p in W e t 1, ‖v p‖ ^ 2 / 2 ∂μ) ≤ ‖v‖ ^ 2 / 2 := the_translated_middle_band_has_the_selected_local_energy.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTranslatedMiddleBandHasTheSelectedLocalEnergy
