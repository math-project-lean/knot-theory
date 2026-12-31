import KnotHolonomy.ProofExecution20261113.OriginalContinuousCurvatureReadsPreserveEveryLocalEnergyBound
import KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsGiveTheChosenInverseScaledFieldsTheirSharpLocalEnergy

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
open OriginalContinuousCurvatureReadsPreserveEveryLocalEnergyBound
open OriginalZeroFixedEndsGiveTheChosenInverseScaledFieldsTheirSharpLocalEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalChosenInverseScaledFieldsHaveSubcriticalLocalCurvatureReads

universe u

private theorem strict_fraction_of_instanton_energy :
    0 ≤ (15/16 : ℝ) * (4 * Real.pi^2) ∧
    (15/16 : ℝ) * (4 * Real.pi^2) < 4 * Real.pi^2 := by
  have h : 0 < 4 * Real.pi^2 := by positivity
  exact ⟨mul_nonneg (by norm_num) h.le, mul_lt_of_lt_one_left h (by norm_num)⟩

private theorem restrict_vanishing_to_subsets
    {P : Type u} [MeasurableSpace P] {μ : Measure P}
    (R : ℕ → P → ActualReadVector) {Ω : Set P}
    (hz : ∀ n, ∀ᵐ q ∂μ, q ∈ Ω → R n q = 0) :
    ∀ Q ⊆ Ω, ∀ n, ∀ᵐ q ∂μ, q ∈ Q → R n q = 0 := by
  intro Q hQ n
  filter_upwards [hz n] with q hq
  exact fun h => hq (hQ h)

set_option maxHeartbeats 4500000 in
theorem chosen_inverse_scaled_fields_have_subcritical_local_curvature_reads :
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
          let x' := fun n => enc ((c (m₀ n))⁻¹ • lift (x (m₀ n)))
          let E₀ := (15/16 : ℝ) * (4 * Real.pi^2)
          0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
          IsOpen (mid e) ∧
          ∃ (O : Set (Completion.Ambient disk)) (F' : ℕ → TF)
            (raw proj : S.Configuration → Lp ActualReadVector 2 μ)
            (u₀ : ℕ → Lp ActualReadVector 2 μ),
            IsOpen O ∧ mid e = (fun p : P => p.val) ⁻¹' O ∧
            Continuous raw ∧ Continuous proj ∧
            u₀ = (fun n => raw (x' n)) ∧
            (∀ n, sameNativeWeakCurvature S (x' n) (F' n)) ∧
            (∀ n, (fun q => u₀ n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
            (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
            (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ (ι : ℕ → ℕ) (Ω' : Set P), Ω' ⊆ mid e →
              (∀ n, sameNativeWeakCurvature S ((x' ∘ ι) n) ((F' ∘ ι) n)) ∧
              (∀ n, (fun q => (u₀ ∘ ι) n q) =ᵐ[μ] readOriginalFullCurvature S ((F' ∘ ι) n)) ∧
              (∀ n, ∀ Q ⊆ Ω', (∫ q in Q, ‖(u₀ ∘ ι) n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ, q ∈ Ω' → readOriginalFullCurvature S (plus ((F' ∘ ι) n)) q = 0) ∧
              (∀ n, ∀ Q ⊆ Ω', (ν : ℝ) * (∫ q in Q, ‖(u₀ ∘ ι) n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ.restrict Ω',
                ‖(u₀ ∘ ι) n q‖ = ‖selectedRead (ι n) (f (m₀ (ι n)) q)‖)) ∧
            (∀ Q ⊆ mid e,
              (∀ n, (ν : ℝ) * (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ, q ∈ Q → readOriginalFullCurvature S (plus (F' n)) q = 0)) ∧
            (∀ n, (fun q => proj (x' n) q) =ᵐ[μ] readOriginalFullCurvature S (plus (F' n))) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → proj (x' n) q = 0) ∧
            (∀ n, ∀ᵐ q ∂μ.restrict (mid e), proj (x' n) q = 0) ∧
            (∀ n, ∀ᵐ q ∂μ.restrict (mid e),
              ‖u₀ n q‖ = ‖selectedRead n (f (m₀ n) q)‖) ∧
            (∀ n, ∀ Q ⊆ mid e,
              IntegrableOn (fun q => ‖u₀ n q‖ ^ 2 / 2) Q μ ∧
              (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) =
                (∫ q in Q, ‖readOriginalFullCurvature S (F' n) q‖ ^ 2 / 2 ∂μ) ∧
              (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) =
                (∫ q in Q, ‖selectedRead n (f (m₀ n) q)‖ ^ 2 / 2 ∂μ) ∧
              (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) ≤
                (∫ q in W e (t (m₀ n)) 1, ‖selectedRead n q‖ ^ 2 / 2 ∂μ) ∧
              (∫ q in Q, ‖readOriginalFullCurvature S (F' n) q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, Phys (x' n) ((c (m₀ n))⁻¹ • B (m₀ n)) ∧
              ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
                F' n p v = originalActualAdjointTensorPullback E J e (f (m₀ n))
                  (fun q => (D (m₀ n) q).toContinuousMultilinearMap) p v) ∧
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
    e σ t c f x B z A D τ hσ hτ hprofile m₀ selectedRead hRead x' E₀
  obtain ⟨F', hphys, hzero, henergy⟩ :=
    zero_fixed_ends_give_the_chosen_inverse_scaled_fields_their_sharp_local_energy
      S hν hG hNormal hFlat hFrames hMeasured hk a R v Cbound hSource hPlus
      Z value further BN body htable P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero
      e σ t c f x B z A D τ hσ hτ hprofile selectedRead hRead
  have hF (n : ℕ) : sameNativeWeakCurvature S (x' n) (F' n) := (hphys n).2.1
  have hWeighted (n : ℕ) (Q : Set P) (hQ : Q ⊆ mid e) :
      (ν : ℝ) * (∫ q in Q, ‖readOriginalFullCurvature S (F' n) q‖ ^ 2 / 2 ∂μ) ≤ E₀ :=
    ((henergy n).2.2 Q hQ).2.2.2.2.2
  obtain ⟨hopen, raw, proj, hr, hp, _, _, transfer⟩ :=
    continuous_curvature_reads_preserve_every_local_energy_bound S hν hG hNormal hFlat hFrames
  obtain ⟨hm, O, hO, hmid⟩ := hopen e
  obtain ⟨u₀, hu, hread, hproj, hproj0, hprojMid, hsmall, hweighted, hreindex, hlocal⟩ :=
    transfer x' F' (mid e) E₀ hF hzero hWeighted
  have hnormMid (n : ℕ) : ∀ᵐ q ∂μ.restrict (mid e),
      ‖u₀ n q‖ = ‖selectedRead n (f (m₀ n) q)‖ := by
    filter_upwards [ae_restrict_of_ae (hread n), (henergy n).1] with q hq hnorm
    exact (congrArg (fun y : ActualReadVector => ‖y‖) hq).trans hnorm
  have hsub := restrict_vanishing_to_subsets
    (fun n => readOriginalFullCurvature S (plus (F' n))) (Ω := mid e) hzero
  obtain ⟨hnn, hlt⟩ := strict_fraction_of_instanton_energy
  refine ⟨hnn, hlt, hm, O, F', raw, proj, u₀, hO, hmid, hr, hp, hu, hF, hread,
    hsmall, hzero, hweighted, ?_, ?_, hproj, hproj0, hprojMid hm.measurableSet,
    hnormMid, ?_, ?_, henergy⟩
  · intro ι Ω' hΩ
    obtain ⟨hxι, hfι, huι, hsι, hwι⟩ := hreindex ι Ω' hΩ
    refine ⟨hxι, hfι, huι, hsι, hwι, ?_⟩
    intro n
    exact ae_mono (Measure.restrict_mono hΩ le_rfl) (hnormMid (ι n))
  · exact fun Q hQ => ⟨fun n => hweighted n Q hQ, hsub Q hQ⟩
  · intro n Q hQ
    obtain ⟨hi, _, hEq, hb⟩ := hlocal n Q hQ
    obtain ⟨he, hle, _⟩ := (henergy n).2.2 Q hQ
    exact ⟨hi, hEq, hEq.trans he, hEq.le.trans hle, hb⟩
  · exact fun n => ⟨(hphys n).1, (hphys n).2.2⟩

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
          let x' := fun n => enc ((c (m₀ n))⁻¹ • lift (x (m₀ n)))
          let E₀ := (15/16 : ℝ) * (4 * Real.pi^2)
          0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
          IsOpen (mid e) ∧
          ∃ (O : Set (Completion.Ambient disk)) (F' : ℕ → TF)
            (raw proj : S.Configuration → Lp ActualReadVector 2 μ)
            (u₀ : ℕ → Lp ActualReadVector 2 μ),
            IsOpen O ∧ mid e = (fun p : P => p.val) ⁻¹' O ∧
            Continuous raw ∧ Continuous proj ∧
            u₀ = (fun n => raw (x' n)) ∧
            (∀ n, sameNativeWeakCurvature S (x' n) (F' n)) ∧
            (∀ n, (fun q => u₀ n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
            (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
            (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ (ι : ℕ → ℕ) (Ω' : Set P), Ω' ⊆ mid e →
              (∀ n, sameNativeWeakCurvature S ((x' ∘ ι) n) ((F' ∘ ι) n)) ∧
              (∀ n, (fun q => (u₀ ∘ ι) n q) =ᵐ[μ] readOriginalFullCurvature S ((F' ∘ ι) n)) ∧
              (∀ n, ∀ Q ⊆ Ω', (∫ q in Q, ‖(u₀ ∘ ι) n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ, q ∈ Ω' → readOriginalFullCurvature S (plus ((F' ∘ ι) n)) q = 0) ∧
              (∀ n, ∀ Q ⊆ Ω', (ν : ℝ) * (∫ q in Q, ‖(u₀ ∘ ι) n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ.restrict Ω',
                ‖(u₀ ∘ ι) n q‖ = ‖selectedRead (ι n) (f (m₀ (ι n)) q)‖)) ∧
            (∀ Q ⊆ mid e,
              (∀ n, (ν : ℝ) * (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
              (∀ n, ∀ᵐ q ∂μ, q ∈ Q → readOriginalFullCurvature S (plus (F' n)) q = 0)) ∧
            (∀ n, (fun q => proj (x' n) q) =ᵐ[μ] readOriginalFullCurvature S (plus (F' n))) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → proj (x' n) q = 0) ∧
            (∀ n, ∀ᵐ q ∂μ.restrict (mid e), proj (x' n) q = 0) ∧
            (∀ n, ∀ᵐ q ∂μ.restrict (mid e),
              ‖u₀ n q‖ = ‖selectedRead n (f (m₀ n) q)‖) ∧
            (∀ n, ∀ Q ⊆ mid e,
              IntegrableOn (fun q => ‖u₀ n q‖ ^ 2 / 2) Q μ ∧
              (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) =
                (∫ q in Q, ‖readOriginalFullCurvature S (F' n) q‖ ^ 2 / 2 ∂μ) ∧
              (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) =
                (∫ q in Q, ‖selectedRead n (f (m₀ n) q)‖ ^ 2 / 2 ∂μ) ∧
              (∫ q in Q, ‖u₀ n q‖ ^ 2 / 2 ∂μ) ≤
                (∫ q in W e (t (m₀ n)) 1, ‖selectedRead n q‖ ^ 2 / 2 ∂μ) ∧
              (∫ q in Q, ‖readOriginalFullCurvature S (F' n) q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, Phys (x' n) ((c (m₀ n))⁻¹ • B (m₀ n)) ∧
              ∀ᵐ p ∂μ.restrict (mid e), ∀ v : Fin 2 → Tan p,
                F' n p v = originalActualAdjointTensorPullback E J e (f (m₀ n))
                  (fun q => (D (m₀ n) q).toContinuousMultilinearMap) p v) ∧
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
                  (15/16 : ℝ) * (4 * Real.pi^2) := chosen_inverse_scaled_fields_have_subcritical_local_curvature_reads.{u}

end KnotHolonomy.ProofExecution20261113.OriginalChosenInverseScaledFieldsHaveSubcriticalLocalCurvatureReads
