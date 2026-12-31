import KnotHolonomy.ProofExecution20261113.OriginalChosenInverseScaledFieldsHaveSubcriticalLocalCurvatureReads
import KnotHolonomy.ProofExecution20261113.OriginalASDOriginalOrbitsReduceToTheirLiteralGaugeComposition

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
open OriginalChosenInverseScaledFieldsHaveSubcriticalLocalCurvatureReads
open OriginalASDOriginalOrbitsReduceToTheirLiteralGaugeComposition

namespace KnotHolonomy.ProofExecution20261113.OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature

universe u

set_option maxHeartbeats 4500000 in
private theorem middle_includes_the_closed_strip_even_on_the_surface :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    ∀ e : Bool,
      let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
        (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
      IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
      (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P h Emap U mid e Ω
  have hEnd : Topology.IsOpenEmbedding (Emap e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hH := actualCompletedHeight_continuous disk
  have hΩ : IsOpen Ω :=
    (hEnd.isOpen_range.inter (isOpen_Ioi.preimage hH)).inter (isOpen_Ioo.preimage hH)
  refine ⟨hΩ, rfl, ?_⟩
  intro p hp hband
  have h₃ : (3 : ℝ) ≤ actualCompletedHeight disk p := hband.1
  have h₄ : actualCompletedHeight disk p ≤ (4 : ℝ) := hband.2
  exact ⟨⟨hp, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) h₃⟩,
    lt_of_lt_of_le (by norm_num : (5/2 : ℝ) < 3) h₃,
    lt_of_le_of_lt h₄ (by norm_num : (4 : ℝ) < 129/32)⟩

set_option maxHeartbeats 16000000 in
theorem each_far_strip_of_the_same_weak_sequence_has_the_actual_interior_curvature :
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
      ∀ (e : Bool) (j : ℕ → ℕ) (f : ℕ → OpenPartialHomeomorph P P)
        (x : ℕ → S.Configuration) (B A : ℕ → H),
        (∀ n, Phys (a n) (A n) ∧ Phys (x n) (B n) ∧ 2 * n + 5 ≤ j n ∧
          (f n).source = U e ∧
          (f n).target = {q | q ∈ U e ∧ 1 + ((j n - 3 : ℕ) : ℝ) < h q} ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
          (∀ q ∈ U e, ∀ (v w : TangentSpace (𝓡 4) q),
            g.tensor q v w = g.tensor (f n q)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q w)) ∧
          (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
              (f n (ASDGeometry.endPoint G e p hp)).val =
                Emap e (originalCylinderTimeShift (((j n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
          (∀ q ∈ U e, h (f n q) = h q + ((j n - 3 : ℕ) : ℝ)) ∧
          (let push : P → P := by classical exact (U e).piecewise (f n) id
            MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
            MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (j n) 1))) ∧
          (∀ q ∈ mid e, B n q = originalActualAdjointTensorPullback E J e (f n) (A n) q)) →
        let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
          (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
        let E₀ : ℝ := (15/16) * (4 * Real.pi^2)
        IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
        (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) ∧
        0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
        ∃ (F' : ℕ → TF) (u : ℕ → Lp ActualReadVector 2 μ),
          (∀ n, sameNativeWeakCurvature S (x n) (F' n)) ∧
          (∀ n, (fun q => u n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
          (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
          (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
          (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
          (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ∀ w : Fin 2 → Tan p,
            F' n p w = originalActualAdjointTensorPullback E J e (f n)
              (fun q => (R n q).toContinuousMultilinearMap) p w) ∧
          (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ‖u n p‖ = ‖v n (f n p)‖) ∧
          (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤
            (∫ q in W e (j n) 1, ‖v n q‖ ^ 2 / 2 ∂μ)) := by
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
  intro TF Tan plus hν hG hNormal hFlat hFrames hMeasured hk
    a R v Cbound hSource hPlus Z value further BN body htable
    P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero
    e j f x B A hshift Ω E₀
  obtain ⟨hΩ, hmid, hcenters⟩ :=
    middle_includes_the_closed_strip_even_on_the_surface S e
  have hrefl : ∀ z : S.Configuration, S.Equivalent z z :=
    (the_same_original_intertwining_is_reflexive_and_symmetric_and_reduces_to_literal_composition
      S hG (fun p => (hMeasured.1 p).2.2.2)).1
  -- The parent reads positions n+1. Duplicate just the initial datum at position zero.
  let b : ℕ → ℕ := fun i => i - 1
  have htime (i : ℕ) : 2 * i + 3 ≤ j (b i) := by
    have hj := (hshift (b i)).2.2.1
    have hi : i ≤ b i + 1 := by
      change i ≤ i - 1 + 1
      omega
    omega
  have hpull (i : ℕ) (q : P) (hq : q ∈ mid e) :
      B (b i) q = (1 : ℝ) • originalActualAdjointTensorPullback E J e
        (f (b i)) (A (b i)) q := by
    rw [one_smul]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := hshift (b i)
    exact h q hq
  have hprofile (i : ℕ) :
      S.Equivalent (a (b i)) (a (b i)) ∧
      Phys (a (b i)) (A (b i)) ∧ Phys (x (b i)) (B (b i)) ∧
      2 * i + 3 ≤ j (b i) ∧ 0 < (1 : ℝ) ∧
      (f (b i)).source = U e ∧
      (f (b i)).target = {q | q ∈ U e ∧ 1 + ((j (b i) - 3 : ℕ) : ℝ) < h q} ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f (b i)) (f (b i)).source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f (b i)).symm (f (b i)).target ∧
      (∀ q ∈ U e, ∀ (v w : TangentSpace (𝓡 4) q),
        g.tensor q v w = g.tensor (f (b i) q)
          (mfderiv (𝓡 4) (𝓡 4) (f (b i) : P → P) q v)
          (mfderiv (𝓡 4) (𝓡 4) (f (b i) : P → P) q w)) ∧
      (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
          (f (b i) (ASDGeometry.endPoint G e p hp)).val =
            Emap e (originalCylinderTimeShift (((j (b i) - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
      (∀ q ∈ U e, h (f (b i) q) = h q + ((j (b i) - 3 : ℕ) : ℝ)) ∧
      (let push : P → P := by classical exact (U e).piecewise (f (b i)) id
        MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f (b i)).target) ∧
        MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (j (b i)) 1))) ∧
      (∀ q ∈ mid e, B (b i) q = (1 : ℝ) •
        originalActualAdjointTensorPullback E J e (f (b i)) (A (b i)) q) ∧
      sameNativeWeakCurvature S (a (b i)) (R (b i)) := by
    obtain ⟨ha, hx, _, hs, ht, hforw, hinv, hiso, hpoint, hh, hmp, _⟩ := hshift (b i)
    exact ⟨hrefl _, ha, hx, htime i, zero_lt_one, hs, ht, hforw, hinv, hiso,
      hpoint, hh, hmp, hpull i, (hSource (b i)).1⟩
  have hread (n : ℕ) :
      ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R (b (n+1)))) ∧
      (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ E₀ :=
    (hSource n).2
  have hresult :=
    chosen_inverse_scaled_fields_have_subcritical_local_curvature_reads
      S hν hG hNormal hFlat hFrames hMeasured hk
      (fun i => a (b i)) (fun i => R (b i)) (fun i => v (b i)) Cbound
      (fun i => hSource (b i)) (fun i => hPlus (b i))
      Z value further BN body htable P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁
      (fun i => hZero (b i)) e id (fun i => j (b i)) (fun _ => 1)
      (fun i => f (b i)) (fun i => x (b i)) (fun i => B (b i))
      (fun i => a (b i)) (fun i => A (b i)) (fun i => R (b i))
      id strictMono_id strictMono_id hprofile v hread
  obtain ⟨hnn, hlt, _, _, F', _, _, u, _, _, _, _, _, hF, hu, hsmall,
    hzero, hweighted, _, _, _, _, _, hnorm, hcost, hphysical, _⟩ := hresult
  let Y₁ := originalNativeSobolevSubmodule S 1 k
  let lift := fun a : S.Configuration => (⟨a.val,a.property⟩ : Y₁)
  let enc := fun x : Y₁ => (⟨x.val,x.property⟩ : S.Configuration)
  have hunit (z : Y₁) : (1 : ℝ)⁻¹ • z = z := by
    rw [inv_one, one_smul]
  have hx (n : ℕ) : enc ((1 : ℝ)⁻¹ • lift (x (b (n+1)))) = x n :=
    congrArg enc (hunit (lift (x (b (n+1)))))
  -- The weak curvature is taken on x itself. Its physical pullback uses the same f.
  refine ⟨hΩ, hmid, hcenters, hnn, hlt, F', u, ?_, hu, hsmall, hzero,
    hweighted, ?_, ?_, ?_⟩
  · intro n
    have hf : sameNativeWeakCurvature S
        (enc ((1 : ℝ)⁻¹ • lift (x (b (n+1))))) (F' n) := hF n
    rw [hx n] at hf
    exact hf
  · intro n
    exact (hphysical n).2
  · intro n
    exact hnorm n
  · intro n Q hQ
    exact (hcost n Q hQ).2.2.2.1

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
      ∀ (e : Bool) (j : ℕ → ℕ) (f : ℕ → OpenPartialHomeomorph P P)
        (x : ℕ → S.Configuration) (B A : ℕ → H),
        (∀ n, Phys (a n) (A n) ∧ Phys (x n) (B n) ∧ 2 * n + 5 ≤ j n ∧
          (f n).source = U e ∧
          (f n).target = {q | q ∈ U e ∧ 1 + ((j n - 3 : ℕ) : ℝ) < h q} ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
          (∀ q ∈ U e, ∀ (v w : TangentSpace (𝓡 4) q),
            g.tensor q v w = g.tensor (f n q)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q w)) ∧
          (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
              (f n (ASDGeometry.endPoint G e p hp)).val =
                Emap e (originalCylinderTimeShift (((j n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
          (∀ q ∈ U e, h (f n q) = h q + ((j n - 3 : ℕ) : ℝ)) ∧
          (let push : P → P := by classical exact (U e).piecewise (f n) id
            MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
            MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (j n) 1))) ∧
          (∀ q ∈ mid e, B n q = originalActualAdjointTensorPullback E J e (f n) (A n) q)) →
        let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
          (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
        let E₀ : ℝ := (15/16) * (4 * Real.pi^2)
        IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
        (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) ∧
        0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
        ∃ (F' : ℕ → TF) (u : ℕ → Lp ActualReadVector 2 μ),
          (∀ n, sameNativeWeakCurvature S (x n) (F' n)) ∧
          (∀ n, (fun q => u n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
          (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
          (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
          (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
          (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ∀ w : Fin 2 → Tan p,
            F' n p w = originalActualAdjointTensorPullback E J e (f n)
              (fun q => (R n q).toContinuousMultilinearMap) p w) ∧
          (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ‖u n p‖ = ‖v n (f n p)‖) ∧
          (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤
            (∫ q in W e (j n) 1, ‖v n q‖ ^ 2 / 2 ∂μ)) := each_far_strip_of_the_same_weak_sequence_has_the_actual_interior_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature
