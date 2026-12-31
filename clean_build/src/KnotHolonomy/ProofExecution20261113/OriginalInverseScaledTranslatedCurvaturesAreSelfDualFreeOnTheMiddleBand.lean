import KnotHolonomy.ProofExecution20261113.OriginalLiteralTranslationTransfersVanishingOfTheActualSelfDualProjection
import KnotHolonomy.ProofExecution20261113.OriginalInverseScalingRecoversTheExactTranslatedWeakCurvature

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
open OriginalLiteralTranslationTransfersVanishingOfTheActualSelfDualProjection
open OriginalInverseScalingRecoversTheExactTranslatedWeakCurvature
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalInverseScaledTranslatedCurvaturesAreSelfDualFreeOnTheMiddleBand

universe u

-- Keep the physical realization and the weak curvature at the same index.
-- Choice is made on the two-forms, before taking a common conull set.
set_option maxHeartbeats 900000 in
private theorem choose_translated_representatives
    {P F : Type*} [MeasurableSpace P] (μ : Measure P)
    (realized : ℕ → Prop) (weak : ℕ → F → Prop) (agrees : ℕ → F → P → Prop)
    (h : ∀ n, ∃ Y : F, realized n ∧ weak n Y ∧ ∀ᵐ p ∂μ, agrees n Y p) :
    ∃ Y : ℕ → F,
      (∀ n, realized n ∧ weak n (Y n)) ∧
      ∀ᵐ p ∂μ, ∀ n, agrees n (Y n) p := by
  classical
  let Y : ℕ → F := fun n => Classical.choose (h n)
  have hY (n : ℕ) :
      realized n ∧ weak n (Y n) ∧ ∀ᵐ p ∂μ, agrees n (Y n) p :=
    Classical.choose_spec (h n)
  refine ⟨Y, ?_, ?_⟩
  · exact fun n => ⟨(hY n).1, (hY n).2.1⟩
  · exact ae_all_iff.mpr (fun n => (hY n).2.2)

-- The inverse scale already acts on the connection.  The corresponding
-- curvature agrees with the pullback at unit weight on every tangent pair.
-- In particular no division by a norm of a limiting connection occurs.
set_option maxHeartbeats 900000 in
private theorem unit_weight_at_every_argument :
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
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let TF := ASDClosedGraph.TwoForm E
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (e : Bool) (f : ℕ → OpenPartialHomeomorph P P) (R F' : ℕ → TF),
      (∀ᵐ p ∂μ.restrict (mid e), ∀ n, ∀ v : Fin 2 → Tan p,
        F' n p v = originalActualAdjointTensorPullback E J e (f n)
          (fun q => (R n q).toContinuousMultilinearMap) p v) →
      ∀ n, ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
        F' n p v = (1 : ℝ) • originalActualAdjointTensorPullback E J e (f n)
          (fun q => (R n q).toContinuousMultilinearMap) p v := by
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
  intro μ h Emap U mid TF Tan e f R F' hSame n
  filter_upwards [hSame] with p hp
  intro v
  rw [one_smul]
  exact hp n v

-- Use the exact inverse-scaled configuration in both native predicates.
-- The force is supplied on the wider strip while the identity of two-forms
-- is used only on the open middle band.
set_option maxHeartbeats 900000 in
theorem inverse_scaled_translated_curvatures_are_self_dual_free_on_the_middle_band :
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
          ∃ F' : ℕ → TF,
            (∀ n, Phys (enc ((c n)⁻¹ • lift (x n))) ((c n)⁻¹ • B n) ∧
              sameNativeWeakCurvature S (enc ((c n)⁻¹ • lift (x n))) (F' n) ∧
              ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
                F' n p v = originalActualAdjointTensorPullback E J e (f n)
                  (fun q => (R n q).toContinuousMultilinearMap) p v) ∧
            ∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0 := by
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
    hSource hMaps hf hfi hMetric hMove hPres u x A B R c hc hA hB hR hValue hZero
  let x' : ℕ → S.Configuration :=
    fun n => enc ((c n)⁻¹ • lift (x n))
  let B' : ℕ → H :=
    fun n => (c n)⁻¹ • B n
  let realized : ℕ → Prop :=
    fun n => Phys (x' n) (B' n)
  let weak : ℕ → TF → Prop :=
    fun n => sameNativeWeakCurvature S (x' n)
  let agrees := fun (n : ℕ) (Y : TF) (p : P) =>
    ∀ v : Fin 2 → Tan p, Y p v = originalActualAdjointTensorPullback E J e (f n)
      (fun q => (R n q).toContinuousMultilinearMap) p v

  -- First obtain the native representative at each index.  All geometric
  -- and physical data here use this same shift and this same positive scale.
  have hEach (n : ℕ) :
      ∃ Y : TF, realized n ∧ weak n Y ∧ ∀ᵐ p ∂μ.restrict (mid e), agrees n Y p := by
    exact inverse_scaling_recovers_the_exact_translated_weak_curvature_on_the_open_middle_band
      S hG hMeasured hFlat hk e (δ n) (hδ n) (f n)
      (hSource n) (hMaps n) (hf n) (hfi n) (hMetric n) (hMove n) (hPres n)
      (u n) (x n) (A n) (B n) (R n) (c n) (hc n)
      (hA n) (hB n) (hR n) (hValue n)
  obtain ⟨F', hNative, hSame⟩ :=
    choose_translated_representatives (μ.restrict (mid e)) realized weak agrees hEach
  refine ⟨F', ?_, ?_⟩
  · intro n
    refine ⟨(hNative n).1, (hNative n).2, ?_⟩
    filter_upwards [hSame] with p hp
    exact hp n
  · intro n
    have hz : ∀ᵐ p ∂μ.restrict (W e 3 1), pull e (f n) (plus (R n)) p = 0 := by
      filter_upwards [hZero] with p hp
      exact hp n
    have hUnit : ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
        F' n p v = (1 : ℝ) • originalActualAdjointTensorPullback E J e (f n)
          (fun q => (R n q).toContinuousMultilinearMap) p v :=
      unit_weight_at_every_argument S e f R F' hSame n
    exact literal_translation_transfers_vanishing_of_the_actual_self_dual_projection
      S hG e (δ n) (hδ n) (f n) (hSource n) (hf n) (hMove n)
      (R n) (F' n) 1 hUnit hz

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
          ∃ F' : ℕ → TF,
            (∀ n, Phys (enc ((c n)⁻¹ • lift (x n))) ((c n)⁻¹ • B n) ∧
              sameNativeWeakCurvature S (enc ((c n)⁻¹ • lift (x n))) (F' n) ∧
              ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
                F' n p v = originalActualAdjointTensorPullback E J e (f n)
                  (fun q => (R n q).toContinuousMultilinearMap) p v) ∧
            ∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0 := inverse_scaled_translated_curvatures_are_self_dual_free_on_the_middle_band.{u}

end KnotHolonomy.ProofExecution20261113.OriginalInverseScaledTranslatedCurvaturesAreSelfDualFreeOnTheMiddleBand
