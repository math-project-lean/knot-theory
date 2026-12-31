import KnotHolonomy.ProofExecution20261113.OriginalTheChosenInverseScaledFieldsSatisfyTheWeightedEnergyBound
import KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsGiveZeroForceOnTheEntireSelectedStrip

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDLinearizationToNativeFredholm
  (actualCompletedHeight actualCompletedHeight_continuous actualCompletedHeight_openEnd)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000
set_option linter.style.haveILetI false
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotComplement
open scoped Classical
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDLinearizationToNativeFredholm
open OriginalTheChosenInverseScaledFieldsSatisfyTheWeightedEnergyBound OriginalZeroFixedEndsGiveZeroForceOnTheEntireSelectedStrip

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsGiveTheChosenInverseScaledFieldsTheirSharpLocalEnergy

universe u

set_option maxHeartbeats 4500000 in
theorem zero_fixed_ends_give_the_chosen_inverse_scaled_fields_their_sharp_local_energy :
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
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ (e : Bool) (σ t : ℕ → ℕ) (c : ℕ → ℝ) (f : ℕ → OpenPartialHomeomorph P P)
        (x : ℕ → S.Configuration) (B : ℕ → H)
        (z : ℕ → S.Configuration) (A : ℕ → H) (D : ℕ → TF) (τ : ℕ → ℕ),
        StrictMono σ → StrictMono τ →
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
  intro TF Tan Y₁ lift enc plus hν hG hNormal hFlat hFrames hMeasured hk
    a R v Cbound hSource hPlus Z value further BN body htable
    P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero
    e σ t c f x B z A D τ hσ hτ hprofile m₀ selectedRead hRead
  -- Keep the original transition and the original trace witnesses.
  have hstrip := zero_fixed_ends_give_zero_force_on_the_entire_selected_strip
    S hν hG hNormal hFlat hFrames a R v Cbound hSource hPlus
    Z value further BN body htable P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero
    σ τ t z D e f c hσ hτ (by
      intro n
      obtain ⟨heq, _, _, ht, _, hs, htarget, _, _, hiso, _, _, hpush, _, hD⟩ :=
        hprofile (n+1)
      refine ⟨heq, hD, ht, hs, ?_, hiso, hpush.2⟩
      intro q hq
      change q ∈ (f (τ (n+1))).target at hq
      rw [htarget] at hq
      exact hq.1)
  refine the_chosen_inverse_scaled_fields_satisfy_the_weighted_energy_bound
    S hG hMeasured hFlat hk a e σ t c f x B z A D τ hprofile selectedRead hRead ?_
  filter_upwards [hstrip.2] with p hp
  exact fun n => (hp n).1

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
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S → Measured S → 0 < k →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (BN : ℕ → ℝ≥0) (body : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further BN body →
    ∀ (P₁ : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P₁.family e)),
      P₁.CutoffConditions → (∀ e, P₁.fixed e = 0) →
    ∀ (γ : ℝ) (ε₁ C₁ M₁ L₁ B₁ : Bool → ℝ) (b₁ : Coefficients),
      let path := fun e t => P₁.cutoff e t • P₁.fixed e + P₁.bump e t • P₁.transition e
      let Zero := fun x : S.Configuration =>
        ∃ (a : ℕ → ActualCore S) (r : ℕ → EquationSpace S) (F W : ℕ → TF),
          actualFullZeroTrace S P₁.family V path γ ε₁ C₁ M₁ L₁ B₁ body b₁ x a r F W
      (∀ i, Zero (a i)) →
      ∀ (e : Bool) (σ t : ℕ → ℕ) (c : ℕ → ℝ) (f : ℕ → OpenPartialHomeomorph P P)
        (x : ℕ → S.Configuration) (B : ℕ → H)
        (z : ℕ → S.Configuration) (A : ℕ → H) (D : ℕ → TF) (τ : ℕ → ℕ),
        StrictMono σ → StrictMono τ →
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
                  (15/16 : ℝ) * (4 * Real.pi^2) := zero_fixed_ends_give_the_chosen_inverse_scaled_fields_their_sharp_local_energy.{u}

end KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsGiveTheChosenInverseScaledFieldsTheirSharpLocalEnergy
