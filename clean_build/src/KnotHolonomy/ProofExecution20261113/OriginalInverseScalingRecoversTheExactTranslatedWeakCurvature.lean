import KnotHolonomy.ProofExecution20261113.OriginalInverseScalingOfTheConfigurationSuppliesItsGenuineWeakCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTrueTranslatedTwoFormWorksForEveryWeakRepresentativeOfTheScaledNativeConfiguration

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
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
set_option linter.style.haveILetI false
open OriginalInverseScalingOfTheConfigurationSuppliesItsGenuineWeakCurvature
open OriginalTheSameTrueTranslatedTwoFormWorksForEveryWeakRepresentativeOfTheScaledNativeConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalInverseScalingRecoversTheExactTranslatedWeakCurvature

universe u

-- Compare the two equations on the same pair of tangent vectors.
-- Both the derivative difference and the bracket have the same inputs.
set_option maxHeartbeats 900000 in
private theorem unit_bracket_agreement
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D Q F Y : V) (hF : F = D + Q) (hY : Y = D + (1 : ℝ)⁻¹ • Q) :
    F = Y := by
  rw [inv_one, one_smul] at hY
  exact hF.trans hY.symm

-- Use both slots at once so that the exceptional set does not depend
-- on the argument of either tensor.
set_option maxHeartbeats 900000 in
private theorem agree_on_every_argument
    {T W : Type*} (F Y : (Fin 2 → T) → W)
    (h : ∀ v w : T, F ![v,w] = Y ![v,w]) :
    ∀ s : Fin 2 → T, F s = Y s := by
  intro s
  have hs : ![s 0, s 1] = s := by
    funext j
    fin_cases j <;> rfl
  have hpair := h (s 0) (s 1)
  rw [hs] at hpair
  exact hpair

set_option maxHeartbeats 900000 in
theorem inverse_scaling_recovers_the_exact_translated_weak_curvature_on_the_open_middle_band :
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
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let TF := ASDClosedGraph.TwoForm E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Y₁ := originalNativeSobolevSubmodule S 1 k
    let lift := fun a : S.Configuration => (⟨a.val,a.property⟩ : Y₁)
    let enc := fun x : Y₁ => (⟨x.val,x.property⟩ : S.Configuration)
    S.GeometryConditions → Measured S → S.BoundaryIsFlat → 0 < k →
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
        ∀ (u x : S.Configuration) (A B : H) (R : TF) (c : ℝ), 0 < c →
          Phys u A → Phys x B → sameNativeWeakCurvature S u R →
          (∀ p ∈ mid e, B p = c • originalActualAdjointTensorPullback E J e f A p) →
          let x' := enc (c⁻¹ • lift x)
          let B' := c⁻¹ • B
          ∃ F' : TF, Phys x' B' ∧ sameNativeWeakCurvature S x' F' ∧
            ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
              F' p v = originalActualAdjointTensorPullback E J e f
                (fun q => (R q).toContinuousMultilinearMap) p v := by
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
  intro μ k H Phys g h Emap U mid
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
  intro TF Tan Y₁ lift enc hGeom hMeasured hFlat hk e t ht f hSource hMaps hf hfi
    hMetric hShift push hPres u x A B R c hc hA hB hR hValue x' B'
  obtain ⟨hB', ⟨F', hF'⟩, hEach⟩ :=
    inverse_scaling_preserves_the_physical_row_and_every_native_curvature_has_its_flat_end_equation
      S hGeom hFlat u x A B R c hc hA hB hR
  refine ⟨F', hB', hF', ?_⟩
  obtain ⟨a, da, ha, hda, hNative⟩ := hEach x' F' hF'

  -- The shift is unchanged. Only its connection factor becomes one.
  have hUnit : ∀ p ∈ mid e,
      B' p = (1 : ℝ) • originalActualAdjointTensorPullback E J e f A p := by
    intro p hp
    change c⁻¹ • B p = _
    rw [hValue p hp, inv_smul_smul₀ hc.ne', one_smul]
  obtain ⟨Y, hY, hAll⟩ :=
    one_genuine_pullback_two_form_is_the_normalized_curvature_for_every_weak_realization_on_the_whole_open_middle_band
      S hGeom hMeasured hFlat hk e t ht f hSource hMaps hf hfi hMetric hShift hPres
      u x' A B' R 1 zero_lt_one hA hB' hR hUnit
  have hTranslated := (hAll a da ha hda).2

  -- The auxiliary form Y is known pointwise only on the middle band.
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
  filter_upwards [hNative e, hTranslated, ae_restrict_mem hMid] with p hn hy hp
  have hSame : ∀ v : Fin 2 → Tan p, F' p v = Y p v := by
    apply agree_on_every_argument (fun v => F' p v) (fun v => Y p v)
    intro v w
    exact unit_bracket_agreement (da p ![v,w] - da p ![w,v])
      (originalAdjointCommutator (E.Fiber p) (a p ![v]) (a p ![w])) _ _ (hn v w) (hy v w)
  intro v
  rw [hSame v, hY p hp v, one_smul]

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
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let g := S.metricData.metric
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let TF := ASDClosedGraph.TwoForm E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Y₁ := originalNativeSobolevSubmodule S 1 k
    let lift := fun a : S.Configuration => (⟨a.val,a.property⟩ : Y₁)
    let enc := fun x : Y₁ => (⟨x.val,x.property⟩ : S.Configuration)
    S.GeometryConditions → Measured S → S.BoundaryIsFlat → 0 < k →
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
        ∀ (u x : S.Configuration) (A B : H) (R : TF) (c : ℝ), 0 < c →
          Phys u A → Phys x B → sameNativeWeakCurvature S u R →
          (∀ p ∈ mid e, B p = c • originalActualAdjointTensorPullback E J e f A p) →
          let x' := enc (c⁻¹ • lift x)
          let B' := c⁻¹ • B
          ∃ F' : TF, Phys x' B' ∧ sameNativeWeakCurvature S x' F' ∧
            ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
              F' p v = originalActualAdjointTensorPullback E J e f
                (fun q => (R q).toContinuousMultilinearMap) p v := inverse_scaling_recovers_the_exact_translated_weak_curvature_on_the_open_middle_band.{u}

end KnotHolonomy.ProofExecution20261113.OriginalInverseScalingRecoversTheExactTranslatedWeakCurvature
