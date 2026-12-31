import KnotHolonomy.ProofExecution20261113.OriginalInverseScaledTranslatedCurvaturesRetainTheSelectedLocalEnergy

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
open OriginalInverseScaledTranslatedCurvaturesRetainTheSelectedLocalEnergy
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenInverseScaledFieldsSatisfyTheWeightedEnergyBound

universe u

private theorem maps_to_end
    {P : Type*} [TopologicalSpace P] (f : OpenPartialHomeomorph P P)
    (U : Set P) (h : P → ℝ) (δ : ℝ)
    (hs : f.source = U) (ht : f.target = {q | q ∈ U ∧ 1 + δ < h q}) :
    MapsTo f U U := by
  intro p hp
  have hp' : p ∈ f.source := by rw [hs]; exact hp
  have hfp := f.map_source hp'
  rw [ht] at hfp
  exact hfp.1

private theorem weighted_window_bounds (ν : ℕ) (localEnergy window total : ℝ)
    (hlocal : localEnergy ≤ window) (hwindow : window ≤ total)
    (hbudget : (ν : ℝ) * total ≤ (15/16 : ℝ) * (4 * Real.pi^2)) :
    (ν : ℝ) * window ≤ (15/16 : ℝ) * (4 * Real.pi^2) ∧
    (ν : ℝ) * localEnergy ≤ (15/16 : ℝ) * (4 * Real.pi^2) := by
  have hν : 0 ≤ (ν : ℝ) := Nat.cast_nonneg _
  have hw := (mul_le_mul_of_nonneg_left hwindow hν).trans hbudget
  exact ⟨hw, (mul_le_mul_of_nonneg_left hlocal hν).trans hw⟩

set_option maxHeartbeats 4500000 in
theorem the_chosen_inverse_scaled_fields_satisfy_the_weighted_energy_bound :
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
      ∀ a : ℕ → S.Configuration,
      ∀ (e : Bool) (σ t : ℕ → ℕ) (c : ℕ → ℝ) (f : ℕ → OpenPartialHomeomorph P P)
        (x : ℕ → S.Configuration) (B : ℕ → H)
        (z : ℕ → S.Configuration) (A : ℕ → H) (D : ℕ → TF) (τ : ℕ → ℕ),
        (∀ i, S.Equivalent (a (σ (τ i))) (z (σ (τ i))) ∧
          Phys (z (σ (τ i))) (A (σ (τ i))) ∧ Phys (x (τ i)) (B (τ i)) ∧
          2 * (τ i) + 3 ≤ t (τ i) ∧ 0 < c (τ i) ∧
          (f (τ i)).source = U e ∧
          (f (τ i)).target = {q | q ∈ U e ∧ 1 + ((t (τ i) - 3 : ℕ) : ℝ) < h q} ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f (τ i)) (f (τ i)).source ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f (τ i)).symm (f (τ i)).target ∧
          (∀ q ∈ U e, ∀ (v w : TangentSpace (𝓡 4) q),
            g.tensor q v w = g.tensor (f (τ i) q)
              (mfderiv (𝓡 4) (𝓡 4) (f (τ i) : P → P) q v)
              (mfderiv (𝓡 4) (𝓡 4) (f (τ i) : P → P) q w)) ∧
          (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
              (f (τ i) (ASDGeometry.endPoint G e p hp)).val =
                Emap e (originalCylinderTimeShift (((t (τ i) - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
          (∀ q ∈ U e, h (f (τ i) q) = h q + ((t (τ i) - 3 : ℕ) : ℝ)) ∧
          (let push : P → P := by classical exact (U e).piecewise (f (τ i)) id
            MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f (τ i)).target) ∧
            MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (t (τ i)) 1))) ∧
          (∀ q ∈ mid e, B (τ i) q = c (τ i) •
            originalActualAdjointTensorPullback E J e (f (τ i)) (A (σ (τ i))) q) ∧
          sameNativeWeakCurvature S (z (σ (τ i))) (D (τ i))) →
        let m₀ := fun n : ℕ => τ (n+1)
        ∀ selectedRead : ℕ → Lp ActualReadVector 2 μ,
          (∀ n, ((fun p => selectedRead n p) =ᵐ[μ] readOriginalFullCurvature S (D (m₀ n))) ∧
            (ν : ℝ) * (‖selectedRead n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
          (∀ᵐ p ∂μ.restrict (W e 3 1), ∀ n,
            pull e (f (m₀ n)) (plus (D (m₀ n))) p = 0) →
          ∃ F' : ℕ → TF,
            (∀ n, Phys (enc ((c (m₀ n))⁻¹ • lift (x (m₀ n)))) ((c (m₀ n))⁻¹ • B (m₀ n)) ∧
              sameNativeWeakCurvature S (enc ((c (m₀ n))⁻¹ • lift (x (m₀ n)))) (F' n) ∧
              ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
                F' n p v = originalActualAdjointTensorPullback E J e (f (m₀ n))
                  (fun q => (D (m₀ n) q).toContinuousMultilinearMap) p v) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
            ∀ n,
              (∀ᵐ p ∂μ.restrict (mid e),
                ‖readOriginalFullCurvature S (F' n) p‖ = ‖selectedRead n (f (m₀ n) p)‖) ∧
              IntegrableOn (fun p => ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2) (mid e) μ ∧
              ∀ Q ⊆ mid e,
                (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) =
                  (∫ p in Q, ‖selectedRead n (f (m₀ n) p)‖ ^ 2 / 2 ∂μ) ∧
                (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) ≤
                  (∫ p in W e (t (m₀ n)) 1, ‖selectedRead n p‖ ^ 2 / 2 ∂μ) ∧
                (∫ p in W e (t (m₀ n)) 1, ‖selectedRead n p‖ ^ 2 / 2 ∂μ) ≤ ‖selectedRead n‖ ^ 2 / 2 ∧
                IntegrableOn (fun p => ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2) Q μ ∧
                (ν : ℝ) * (∫ p in W e (t (m₀ n)) 1, ‖selectedRead n p‖ ^ 2 / 2 ∂μ) ≤
                  (15/16 : ℝ) * (4 * Real.pi^2) ∧
                (ν : ℝ) * (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) ≤
                  (15/16 : ℝ) * (4 * Real.pi^2) := by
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
  intro TF Tan Y₁ lift enc pull plus hG hMeasured hFlat hk a
    e σ t c f x B z A D τ hprofile m₀ selectedRead hRead hZero
  let δ := fun n : ℕ => ((t (m₀ n) - 3 : ℕ) : ℝ)
  have hδ : ∀ n, 0 ≤ δ n := fun _ => Nat.cast_nonneg _
  have hMaps (n : ℕ) : MapsTo (f (m₀ n)) (U e) (U e) := by
    obtain ⟨_, _, _, _, _, hs, ht, _⟩ := hprofile (n+1)
    exact maps_to_end (f (m₀ n)) (U e) h (δ n) hs ht
  -- The index in the unshifted configuration sequence is σ (τ (n+1)).
  -- D, x, B and the translation itself use the inner index τ (n+1).
  obtain ⟨F', hNative, hPlus, hEnergy⟩ :=
    inverse_scaled_translated_curvatures_retain_the_selected_local_energy
      S hG hMeasured hFlat hk e δ hδ (fun n => f (m₀ n))
      (fun n => (hprofile (n+1)).2.2.2.2.2.1) hMaps
      (fun n => (hprofile (n+1)).2.2.2.2.2.2.2.1)
      (fun n => (hprofile (n+1)).2.2.2.2.2.2.2.2.1)
      (fun n => (hprofile (n+1)).2.2.2.2.2.2.2.2.2.1)
      (fun n => (hprofile (n+1)).2.2.2.2.2.2.2.2.2.2.1)
      (fun n => (hprofile (n+1)).2.2.2.2.2.2.2.2.2.2.2.2.1.1)
      (fun n => z (σ (m₀ n))) (fun n => x (m₀ n))
      (fun n => A (σ (m₀ n))) (fun n => B (m₀ n))
      (fun n => D (m₀ n)) (fun n => c (m₀ n))
      (fun n => (hprofile (n+1)).2.2.2.2.1)
      (fun n => (hprofile (n+1)).2.1)
      (fun n => (hprofile (n+1)).2.2.1)
      (fun n => (hprofile (n+1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (fun n => (hprofile (n+1)).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hZero (fun n => t (m₀ n))
      (fun n => (hprofile (n+1)).2.2.2.2.2.2.2.2.2.2.2.2.1.2)
      selectedRead (fun n => (hRead n).1)
  refine ⟨F', hNative, hPlus, ?_⟩
  intro n
  obtain ⟨hnorm, hint, hQ⟩ := hEnergy n
  refine ⟨hnorm, hint, ?_⟩
  intro Q hsub
  obtain ⟨heq, hlocal, hwindow⟩ := hQ Q hsub
  exact ⟨heq, hlocal, hwindow, hint.mono_set hsub,
    weighted_window_bounds ν _ _ _ hlocal hwindow (hRead n).2⟩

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
      ∀ a : ℕ → S.Configuration,
      ∀ (e : Bool) (σ t : ℕ → ℕ) (c : ℕ → ℝ) (f : ℕ → OpenPartialHomeomorph P P)
        (x : ℕ → S.Configuration) (B : ℕ → H)
        (z : ℕ → S.Configuration) (A : ℕ → H) (D : ℕ → TF) (τ : ℕ → ℕ),
        (∀ i, S.Equivalent (a (σ (τ i))) (z (σ (τ i))) ∧
          Phys (z (σ (τ i))) (A (σ (τ i))) ∧ Phys (x (τ i)) (B (τ i)) ∧
          2 * (τ i) + 3 ≤ t (τ i) ∧ 0 < c (τ i) ∧
          (f (τ i)).source = U e ∧
          (f (τ i)).target = {q | q ∈ U e ∧ 1 + ((t (τ i) - 3 : ℕ) : ℝ) < h q} ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f (τ i)) (f (τ i)).source ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f (τ i)).symm (f (τ i)).target ∧
          (∀ q ∈ U e, ∀ (v w : TangentSpace (𝓡 4) q),
            g.tensor q v w = g.tensor (f (τ i) q)
              (mfderiv (𝓡 4) (𝓡 4) (f (τ i) : P → P) q v)
              (mfderiv (𝓡 4) (𝓡 4) (f (τ i) : P → P) q w)) ∧
          (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
              (f (τ i) (ASDGeometry.endPoint G e p hp)).val =
                Emap e (originalCylinderTimeShift (((t (τ i) - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
          (∀ q ∈ U e, h (f (τ i) q) = h q + ((t (τ i) - 3 : ℕ) : ℝ)) ∧
          (let push : P → P := by classical exact (U e).piecewise (f (τ i)) id
            MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f (τ i)).target) ∧
            MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (t (τ i)) 1))) ∧
          (∀ q ∈ mid e, B (τ i) q = c (τ i) •
            originalActualAdjointTensorPullback E J e (f (τ i)) (A (σ (τ i))) q) ∧
          sameNativeWeakCurvature S (z (σ (τ i))) (D (τ i))) →
        let m₀ := fun n : ℕ => τ (n+1)
        ∀ selectedRead : ℕ → Lp ActualReadVector 2 μ,
          (∀ n, ((fun p => selectedRead n p) =ᵐ[μ] readOriginalFullCurvature S (D (m₀ n))) ∧
            (ν : ℝ) * (‖selectedRead n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
          (∀ᵐ p ∂μ.restrict (W e 3 1), ∀ n,
            pull e (f (m₀ n)) (plus (D (m₀ n))) p = 0) →
          ∃ F' : ℕ → TF,
            (∀ n, Phys (enc ((c (m₀ n))⁻¹ • lift (x (m₀ n)))) ((c (m₀ n))⁻¹ • B (m₀ n)) ∧
              sameNativeWeakCurvature S (enc ((c (m₀ n))⁻¹ • lift (x (m₀ n)))) (F' n) ∧
              ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
                F' n p v = originalActualAdjointTensorPullback E J e (f (m₀ n))
                  (fun q => (D (m₀ n) q).toContinuousMultilinearMap) p v) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
            ∀ n,
              (∀ᵐ p ∂μ.restrict (mid e),
                ‖readOriginalFullCurvature S (F' n) p‖ = ‖selectedRead n (f (m₀ n) p)‖) ∧
              IntegrableOn (fun p => ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2) (mid e) μ ∧
              ∀ Q ⊆ mid e,
                (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) =
                  (∫ p in Q, ‖selectedRead n (f (m₀ n) p)‖ ^ 2 / 2 ∂μ) ∧
                (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) ≤
                  (∫ p in W e (t (m₀ n)) 1, ‖selectedRead n p‖ ^ 2 / 2 ∂μ) ∧
                (∫ p in W e (t (m₀ n)) 1, ‖selectedRead n p‖ ^ 2 / 2 ∂μ) ≤ ‖selectedRead n‖ ^ 2 / 2 ∧
                IntegrableOn (fun p => ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2) Q μ ∧
                (ν : ℝ) * (∫ p in W e (t (m₀ n)) 1, ‖selectedRead n p‖ ^ 2 / 2 ∂μ) ≤
                  (15/16 : ℝ) * (4 * Real.pi^2) ∧
                (ν : ℝ) * (∫ p in Q, ‖readOriginalFullCurvature S (F' n) p‖ ^ 2 / 2 ∂μ) ≤
                  (15/16 : ℝ) * (4 * Real.pi^2) := the_chosen_inverse_scaled_fields_satisfy_the_weighted_energy_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenInverseScaledFieldsSatisfyTheWeightedEnergyBound
