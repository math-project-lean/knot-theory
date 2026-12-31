import KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedCoreKeepsItsOwnFixedFarEndWedgeInEveryNativeVector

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
open private literal_end_projection from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedCoreKeepsItsOwnFixedFarEndWedgeInEveryNativeVector
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalLiteralTranslationTransfersVanishingOfTheActualSelfDualProjection

universe u

-- Recover the time inequality in the coordinates used by the signed frame.
-- The same coordinate gives both the point and its proof of lying off the surface.
set_option maxHeartbeats 900000 in
private theorem source_coordinates
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (e : Bool) (p : ASDGeometry.Complement G)
    (hr : p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e))
    (ht : 1 < actualCompletedHeight disk p.val) :
    ∃ (z : UnitS3 × Completion.PositiveTime) (_ : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint G e z hz = p := by
  obtain ⟨z, hz⟩ := hr
  have htime : actualCompletedHeight disk p.val = z.2.val :=
    (congrArg (actualCompletedHeight disk) hz.symm).trans
      (actualCompletedHeight_openEnd disk e z)
  have hoff : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hz]
    exact p.property
  exact ⟨z, lt_of_lt_of_eq ht htime, hoff, Subtype.ext hz⟩

-- Apply the signed-frame computation to a point of the actual open end.
-- The target complement condition follows directly from the shift formula.
set_option maxHeartbeats 900000 in
private theorem projection_on_the_open_end :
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
    let T := fun (e : Bool) (f : OpenPartialHomeomorph P P) (R : TF) =>
      originalActualAdjointTensorPullback E J e f (fun q => (R q).toContinuousMultilinearMap)
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    S.GeometryConditions →
      ∀ (e : Bool) (δ : ℝ) (hδ : 0 ≤ δ) (f : OpenPartialHomeomorph P P),
        f.source = U e →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift δ hδ z)) →
        ∀ (R F' : TF) (c : ℝ) (p : P), p ∈ U e →
          (∀ v : Fin 2 → TangentSpace (𝓡 4) p, F' p v = c • T e f R p v) →
          ∀ v : Fin 2 → TangentSpace (𝓡 4) p, plus F' p v = c • T e f (plus R) p v := by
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
  intro h Emap U TF T plus hG e δ hδ f hSource hf hMove R F' c p hp
  obtain ⟨z, ht, hz, rfl⟩ := source_coordinates G e p hp.1 hp.2
  let q := ASDGeometry.endPoint G e z hz
  have hq : q ∈ f.source := by
    rw [hSource]
    exact hp
  have htarget : Emap e (originalCylinderTimeShift δ hδ z) ∉
      Set.range (Completion.surfaceMap disk) := by
    rw [← hMove z ht hz]
    exact (f q).property
  intro hF
  exact literal_end_projection S hG e δ hδ f hf hMove z ht hz htarget hq c F' R hF

-- In the physical readout the weight is one.  Pass through the linear
-- metric readout at the given point, without identifying different fibers.
set_option maxHeartbeats 900000 in
private theorem read_scaled_tensor_at_point :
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
    ∀ (F : TF) (A : T) (p : P) (c : ℝ),
      (∀ v : Fin 2 → TangentSpace (𝓡 4) p, F p v = c • A p v) →
      readOriginalFullCurvature S F p = c • read A p := by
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
  intro TF T read F A p c hF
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
  have hD : D p = c • A p := by
    apply ContinuousMultilinearMap.ext
    intro v
    exact hF v
  have hLeft : readOriginalFullCurvature S F p = L (D p) :=
    unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric D p
  have hRight : read A p = L (A p) :=
    unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric A p
  rw [hLeft, hRight, hD, map_smul]

-- The translated tensor identity and the zero readout have different
-- exceptional sets. Restrict both to the open middle band before projecting.
set_option maxHeartbeats 900000 in
theorem literal_translation_transfers_vanishing_of_the_actual_self_dual_projection :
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
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    S.GeometryConditions →
      ∀ (e : Bool) (δ : ℝ) (hδ : 0 ≤ δ) (f : OpenPartialHomeomorph P P),
        f.source = U e →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift δ hδ z)) →
        ∀ (R F' : TF) (c : ℝ),
          (∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → TangentSpace (𝓡 4) p,
            F' p v = c • originalActualAdjointTensorPullback E J e f
              (fun q => (R q).toContinuousMultilinearMap) p v) →
          (∀ᵐ p ∂μ.restrict (W e 3 1), pull e f (plus R) p = 0) →
          ∀ᵐ p ∂μ, p ∈ mid e → readOriginalFullCurvature S (plus F') p = 0 := by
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
  intro μ h Emap W U mid TF pull plus hG e δ hδ f hSource hf hMove R F' c hF hZero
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
  have hLocal : ∀ᵐ p ∂μ.restrict (mid e), pull e f (plus R) p = 0 :=
    ae_restrict_of_ae_restrict_of_subset hSub hZero
  apply (ae_restrict_iff' hMid).mp
  filter_upwards [ae_restrict_mem hMid, hF, hLocal] with p hp hEq hz
  let A := originalActualAdjointTensorPullback E J e f
    (fun q => (plus R q).toContinuousMultilinearMap)
  have hProj : ∀ v : Fin 2 → TangentSpace (𝓡 4) p, plus F' p v = c • A p v :=
    projection_on_the_open_end S hG e δ hδ f hSource hf hMove R F' c p hp.1 hEq
  calc
    readOriginalFullCurvature S (plus F') p = c • pull e f (plus R) p :=
      read_scaled_tensor_at_point S (plus F') A p c hProj
    _ = 0 := by rw [hz, smul_zero]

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
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    S.GeometryConditions →
      ∀ (e : Bool) (δ : ℝ) (hδ : 0 ≤ δ) (f : OpenPartialHomeomorph P P),
        f.source = U e →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift δ hδ z)) →
        ∀ (R F' : TF) (c : ℝ),
          (∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → TangentSpace (𝓡 4) p,
            F' p v = c • originalActualAdjointTensorPullback E J e f
              (fun q => (R q).toContinuousMultilinearMap) p v) →
          (∀ᵐ p ∂μ.restrict (W e 3 1), pull e f (plus R) p = 0) →
          ∀ᵐ p ∂μ, p ∈ mid e → readOriginalFullCurvature S (plus F') p = 0 := literal_translation_transfers_vanishing_of_the_actual_self_dual_projection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLiteralTranslationTransfersVanishingOfTheActualSelfDualProjection
