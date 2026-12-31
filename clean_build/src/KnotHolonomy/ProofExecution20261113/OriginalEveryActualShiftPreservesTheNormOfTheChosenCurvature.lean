import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeAndEndTranslationPreserveTheEntirePhysicalCurvatureOnTheMovingSlab
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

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
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private physical_tensor_readout_norm_eq_of_isometry from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ActiveEnd)
open private mem_nativeEndRegion from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualShiftPreservesTheNormOfTheChosenCurvature

universe u


/-- Transfer from a target slab only after restricting the exceptional set.
The map outside the source is irrelevant to this step. -/
private theorem transport_zero
    {Y V Z : Type*} [MeasurableSpace Y] [NormedAddCommGroup V] [NormedAddCommGroup Z]
    {μ : Measure Y} {A B : Set Y} {push : Y → Y}
    (hp : MeasurePreserving push (μ.restrict A) (μ.restrict B))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (R : Y → V) (T : Y → Z)
    (hR : ∀ᵐ q ∂μ, q ∈ B → R q = 0)
    (hT : ∀ p ∈ A, ‖T p‖ = ‖R (push p)‖) :
    ∀ᵐ p ∂μ.restrict A, T p = 0 := by
  have htarget : ∀ᵐ q ∂μ.restrict B, R q = 0 := by
    filter_upwards [ae_restrict_mem hB, ae_restrict_of_ae hR] with q hq hz
    exact hz hq
  have hm : ∀ᵐ p ∂μ.restrict A, R (push p) = 0 :=
    hp.quasiMeasurePreserving.ae htarget
  filter_upwards [ae_restrict_mem hA, hm] with p hpa hzero
  exact norm_eq_zero.mp ((hT p hpa).trans ((congrArg norm hzero).trans norm_zero))

/- Identify the signed end using the original positive time coordinate. -/
set_option maxHeartbeats 900000 in
private theorem active_above_one
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e))
    (ht : 1 < actualCompletedHeight disk q.val) :
    ActiveEnd S q := by
  obtain ⟨z, hz⟩ := hq
  have htime : actualCompletedHeight disk q.val = z.2.val :=
    (congrArg (actualCompletedHeight disk) hz.symm).trans (actualCompletedHeight_openEnd disk e z)
  have hreg : q ∈ nativeEndRegion S.completion e :=
    ⟨z, lt_of_lt_of_eq ht htime, hz⟩
  obtain ⟨w, hw, hpos, heq⟩ := (mem_nativeEndRegion S.completion e q).mp hreg
  exact ⟨e, w, hpos, hw, heq.symm⟩

set_option maxHeartbeats 900000 in
private theorem norm_at_every_source_point :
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
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let TF := ASDClosedGraph.TwoForm E
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    ∀ (e : Bool) (f : OpenPartialHomeomorph P P),
      f.source = U e → f.target ⊆ U e →
      (∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
        S.metricData.metric.tensor p x y = S.metricData.metric.tensor (f p)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p x)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p y)) →
      ∀ (F : TF) (p : P), p ∈ U e →
        ‖pull e f F p‖ = ‖readOriginalFullCurvature S F (f p)‖ := by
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
  intro h Emap U TF pull e f hSource hTarget hMetric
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
  let g := S.metricData.metric
  let read := readOriginalFullCurvature S
  let Tan := TangentSpace (𝓡 4) (M := P)
  let ad := ASDAdjoint.AdjointModel
  let bf := ASDDomains.coefficientBasis
  let tensor (F : TF) : ASDAdjoint.CovariantTensor E 2 :=
    fun p => (F p).toContinuousMultilinearMap
  have hRead (F : TF) (q : P) :
      read F q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
          ad g q bf (tensor F q) :=
    unweighted_tensor_readout bf g (tensor F) q
  have hMaps (p : P) (hp₀ : p ∈ U e) : f p ∈ U e :=
    hTarget (f.map_source (show p ∈ f.source from hSource.symm ▸ hp₀))
  have hCoord (p : P) (hp₀ : p ∈ U e) :
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G e z hz = p := by
    obtain ⟨z, hz⟩ := hp₀.1
    have hn : Emap e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    exact ⟨z, hn, Subtype.ext hz⟩
  have hCoeff (p : P) (hp₀ : p ∈ U e) :
      ∀ x : ASDAdjoint.Fiber E p, ‖originalActualAdjointEndCoefficient E e p x‖ = ‖x‖ := by
    obtain ⟨z, hz, rfl⟩ := hCoord p hp₀
    exact fun x => original_actual_adjoint_end_coefficient_norm E e z hz x
  have hPull (F : TF) (p : P) (hp₀ : p ∈ U e) :
      ‖pull e f F p‖ = ‖read F (f p)‖ := by
    obtain ⟨z, hz, rfl⟩ := hCoord p hp₀
    let q := ASDGeometry.endPoint G e z hz
    let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q
    let T := tensor F
    let A := originalActualAdjointTensorPullback E J e f T
    have hInv := original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
    have hEval (w : Fin 2 → Tan q) :
        ‖A q w‖ = ‖T (f q) (fun i => L (w i))‖ := by
      have hTransport := (original_actual_tensor_pullback_coefficient_at_vectors
        E J e f A T q hInv rfl w (fun i => L (w i)) (fun _ => rfl)).symm
      calc
        ‖A q w‖ = ‖originalActualAdjointEndCoefficient E e q (A q w)‖ :=
          (hCoeff q hp₀ _).symm
        _ = ‖originalActualAdjointEndCoefficient E e (f q)
            (T (f q) (fun i => L (w i)))‖ := congrArg norm hTransport
        _ = ‖T (f q) (fun i => L (w i))‖ := hCoeff (f q) (hMaps q hp₀) _
    have hLeft : pull e f F q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
          ad g q bf (A q) :=
      unweighted_tensor_readout bf g A q
    have hIso := physical_tensor_readout_norm_eq_of_isometry S 2 q (f q)
      L (hMetric q hp₀) (A q) (T (f q)) hEval
    exact (congrArg norm hLeft).trans
      (hIso.trans (congrArg norm (hRead F (f q))).symm)
  exact hPull

set_option maxHeartbeats 900000 in
theorem every_actual_shift_preserves_the_norm_of_the_chosen_curvature :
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
    let TF := ASDClosedGraph.TwoForm E
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    S.GeometryConditions →
    ∀ (e : Bool) (t : ℕ) (f : OpenPartialHomeomorph P P),
      f.source = U e → f.target ⊆ U e →
      (∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
        S.metricData.metric.tensor p x y = S.metricData.metric.tensor (f p)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p x)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p y)) →
      let push : P → P := by classical exact (U e).piecewise f id
      MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e t 1)) →
      ∀ F : TF,
        (∀ p ∈ U e, ‖pull e f F p‖ = ‖readOriginalFullCurvature S F (f p)‖) ∧
        (5 ≤ t →
          (∀ᵐ q ∂μ, ActiveEnd S q → 3 ≤ h q → readOriginalFullCurvature S F q = 0) →
          ∀ᵐ p ∂μ.restrict (W e 3 1), pull e f F p = 0) := by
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
  intro μ h Emap W U TF pull _hS e t f hSource hTarget hMetric push hp F
  have hnorm := norm_at_every_source_point S e f hSource hTarget hMetric F
  refine ⟨hnorm, ?_⟩
  intro ht hzero
  have hh : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hRange : IsOpen {p : P | p.val ∈ Set.range (Emap e)} := by
    have emb : Topology.IsOpenEmbedding (Emap e) := by
      cases e
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    exact emb.isOpen_range.preimage continuous_subtype_val
  have hW (k : ℕ) : MeasurableSet (W e k 1) :=
    hRange.measurableSet.inter (measurableSet_Ico.preimage hh.measurable)
  have hInside : W e 3 1 ⊆ U e := by
    intro p hW₀
    exact ⟨hW₀.1, lt_of_lt_of_le (by norm_num : (1 : ℝ) < ((3-1 : ℕ) : ℝ)) hW₀.2.1⟩
  have hPush (p : P) (hp₀ : p ∈ U e) : push p = f p :=
    by simp only [push, Set.piecewise, ite_eq_left hp₀]
  have htail (q : P) (hq : q ∈ W e t 1) : ActiveEnd S q ∧ 3 ≤ h q := by
    have hn : 3 ≤ t - 1 := by omega
    have h3 : (3 : ℝ) ≤ h q := le_trans (by exact_mod_cast hn : (3 : ℝ) ≤ ((t-1 : ℕ) : ℝ)) hq.2.1
    exact ⟨active_above_one S e q hq.1 (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) h3), h3⟩
  apply transport_zero hp (hW 3) (hW t) (readOriginalFullCurvature S F) (pull e f F)
  · filter_upwards [hzero] with q hz hq
    exact hz (htail q hq).1 (htail q hq).2
  · intro p hpa
    rw [hPush p (hInside hpa)]
    exact hnorm p (hInside hpa)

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
    let TF := ASDClosedGraph.TwoForm E
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    S.GeometryConditions →
    ∀ (e : Bool) (t : ℕ) (f : OpenPartialHomeomorph P P),
      f.source = U e → f.target ⊆ U e →
      (∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
        S.metricData.metric.tensor p x y = S.metricData.metric.tensor (f p)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p x)
          (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p y)) →
      let push : P → P := by classical exact (U e).piecewise f id
      MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e t 1)) →
      ∀ F : TF,
        (∀ p ∈ U e, ‖pull e f F p‖ = ‖readOriginalFullCurvature S F (f p)‖) ∧
        (5 ≤ t →
          (∀ᵐ q ∂μ, ActiveEnd S q → 3 ≤ h q → readOriginalFullCurvature S F q = 0) →
          ∀ᵐ p ∂μ.restrict (W e 3 1), pull e f F p = 0) := every_actual_shift_preserves_the_norm_of_the_chosen_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualShiftPreservesTheNormOfTheChosenCurvature
