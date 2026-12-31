import KnotHolonomy.ProofExecution20261113.OriginalTheTranslatedMiddleBandHasTheSelectedLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalInverseScaledTranslatedCurvaturesAreSelfDualFreeOnTheMiddleBand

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
open OriginalTheTranslatedMiddleBandHasTheSelectedLocalEnergy
open OriginalInverseScaledTranslatedCurvaturesAreSelfDualFreeOnTheMiddleBand
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalInverseScaledTranslatedCurvaturesRetainTheSelectedLocalEnergy

universe u

-- Every target point has a preimage in the specified source.
private theorem target_in_end
    {P : Type*} [TopologicalSpace P] (U : Set P) (f : OpenPartialHomeomorph P P)
    (hs : f.source = U) (hm : MapsTo f U U) :
    f.target ⊆ U := by
  intro q hq
  have hpre : f.symm q ∈ U := by
    rw [← hs]
    exact f.map_target hq
  have himage := hm hpre
  rw [f.right_inv hq] at himage
  exact himage

-- Keep the field selected by the native realization throughout the
-- energy comparison, including the conclusion on the projected field.
set_option maxHeartbeats 1500000 in
theorem inverse_scaled_translated_curvatures_retain_the_selected_local_energy :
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
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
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
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    S.GeometryConditions → Measured S → S.BoundaryIsFlat → 0 < k →
      ∀ (e : Bool) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
        (f : ℕ → OpenPartialHomeomorph P P),
        (∀ n, (f n).source = U e) →
        (∀ n, MapsTo (f n) (U e) (U e)) →
        (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source) →
        (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target) →
        (∀ n, ∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
          g.tensor p x y = g.tensor (f n p)
            (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) p x)
            (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) p y)) →
        (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val =
              Emap e (originalCylinderTimeShift (δ n) (hδ n) z)) →
        (∀ n,
          let push : P → P := by classical exact (U e).piecewise (f n) id
          MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target)) →
        ∀ (u x : ℕ → S.Configuration) (A B : ℕ → H) (R : ℕ → TF) (c : ℕ → ℝ),
          (∀ n, 0 < c n) →
          (∀ n, Phys (u n) (A n)) →
          (∀ n, Phys (x n) (B n)) →
          (∀ n, sameNativeWeakCurvature S (u n) (R n)) →
          (∀ n, ∀ p ∈ mid e,
            B n p = c n • originalActualAdjointTensorPullback E J e (f n) (A n) p) →
          (∀ᵐ p ∂μ.restrict (W e 3 1), ∀ n, pull e (f n) (plus (R n)) p = 0) →
          ∀ t : ℕ → ℕ,
          (∀ n,
            let push : P → P := by classical exact (U e).piecewise (f n) id
            MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (t n) 1))) →
          ∀ v : ℕ → Lp ActualReadVector 2 μ,
          (∀ n, (fun q => v n q) =ᵐ[μ] readOriginalFullCurvature S (R n)) →
          ∃ F' : ℕ → TF,
            (∀ n, Phys (enc ((c n)⁻¹ • lift (x n))) ((c n)⁻¹ • B n) ∧
              sameNativeWeakCurvature S (enc ((c n)⁻¹ • lift (x n))) (F' n) ∧
              ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
                F' n p v = originalActualAdjointTensorPullback E J e (f n)
                  (fun q => (R n q).toContinuousMultilinearMap) p v) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
            ∀ n,
              (∀ᵐ p ∂μ.restrict (mid e),
                ‖readOriginalFullCurvature S (F' n) p‖ = ‖v n (f n p)‖) ∧
              IntegrableOn (fun p => ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2) (mid e) μ ∧
              ∀ Q ⊆ mid e,
                (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) =
                  (∫ p in Q, ‖v n (f n p)‖ ^ 2 / 2 ∂μ) ∧
                (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) ≤
                  (∫ p in W e (t n) 1, ‖v n p‖ ^ 2 / 2 ∂μ) ∧
                (∫ p in W e (t n) 1, ‖v n p‖ ^ 2 / 2 ∂μ) ≤ ‖v n‖ ^ 2 / 2 := by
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
  intro μ k H Phys g h Emap W U mid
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
  intro TF Tan Y₁ lift enc pull plus hG hMeasured hFlat hk e δ hδ f
    hSource hMaps hf hfi hMetric hMove hPres u x A B R c hc hA hB hR hValue hZero t hPush v hRead
  obtain ⟨F', hNative, hPlus⟩ :=
    inverse_scaled_translated_curvatures_are_self_dual_free_on_the_middle_band
      S hG hMeasured hFlat hk e δ hδ f hSource hMaps hf hfi hMetric hMove hPres
      u x A B R c hc hA hB hR hValue hZero
  refine ⟨F', hNative, hPlus, ?_⟩
  intro n
  have hTarget : (f n).target ⊆ U e :=
    target_in_end (U e) (f n) (hSource n) (hMaps n)
  exact the_translated_middle_band_has_the_selected_local_energy
    S hG e (t n) (f n) (hSource n) hTarget (hMetric n) (hPush n)
    (R n) (F' n) (v n) (hRead n) (hNative n).2.2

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
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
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
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    S.GeometryConditions → Measured S → S.BoundaryIsFlat → 0 < k →
      ∀ (e : Bool) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
        (f : ℕ → OpenPartialHomeomorph P P),
        (∀ n, (f n).source = U e) →
        (∀ n, MapsTo (f n) (U e) (U e)) →
        (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source) →
        (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target) →
        (∀ n, ∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
          g.tensor p x y = g.tensor (f n p)
            (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) p x)
            (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) p y)) →
        (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val =
              Emap e (originalCylinderTimeShift (δ n) (hδ n) z)) →
        (∀ n,
          let push : P → P := by classical exact (U e).piecewise (f n) id
          MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target)) →
        ∀ (u x : ℕ → S.Configuration) (A B : ℕ → H) (R : ℕ → TF) (c : ℕ → ℝ),
          (∀ n, 0 < c n) →
          (∀ n, Phys (u n) (A n)) →
          (∀ n, Phys (x n) (B n)) →
          (∀ n, sameNativeWeakCurvature S (u n) (R n)) →
          (∀ n, ∀ p ∈ mid e,
            B n p = c n • originalActualAdjointTensorPullback E J e (f n) (A n) p) →
          (∀ᵐ p ∂μ.restrict (W e 3 1), ∀ n, pull e (f n) (plus (R n)) p = 0) →
          ∀ t : ℕ → ℕ,
          (∀ n,
            let push : P → P := by classical exact (U e).piecewise (f n) id
            MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (t n) 1))) →
          ∀ v : ℕ → Lp ActualReadVector 2 μ,
          (∀ n, (fun q => v n q) =ᵐ[μ] readOriginalFullCurvature S (R n)) →
          ∃ F' : ℕ → TF,
            (∀ n, Phys (enc ((c n)⁻¹ • lift (x n))) ((c n)⁻¹ • B n) ∧
              sameNativeWeakCurvature S (enc ((c n)⁻¹ • lift (x n))) (F' n) ∧
              ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
                F' n p v = originalActualAdjointTensorPullback E J e (f n)
                  (fun q => (R n q).toContinuousMultilinearMap) p v) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
            ∀ n,
              (∀ᵐ p ∂μ.restrict (mid e),
                ‖readOriginalFullCurvature S (F' n) p‖ = ‖v n (f n p)‖) ∧
              IntegrableOn (fun p => ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2) (mid e) μ ∧
              ∀ Q ⊆ mid e,
                (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) =
                  (∫ p in Q, ‖v n (f n p)‖ ^ 2 / 2 ∂μ) ∧
                (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) ≤
                  (∫ p in W e (t n) 1, ‖v n p‖ ^ 2 / 2 ∂μ) ∧
                (∫ p in W e (t n) 1, ‖v n p‖ ^ 2 / 2 ∂μ) ≤ ‖v n‖ ^ 2 / 2 := inverse_scaled_translated_curvatures_retain_the_selected_local_energy.{u}

end KnotHolonomy.ProofExecution20261113.OriginalInverseScaledTranslatedCurvaturesRetainTheSelectedLocalEnergy
