import KnotHolonomy.ProofExecution20261113.OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature
import KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip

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
open OriginalEachFarStripOfTheSameWeakSequenceHasTheActualInteriorCurvature
open OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLiteralShiftSuppliesAllAxisAndOrdinaryCentersOfEveryFarStrip

universe u

set_option maxHeartbeats 16000000 in
theorem one_literal_shift_supplies_all_axis_and_ordinary_centers_of_every_far_strip :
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
      let F := fun (z : S.Configuration) (p : P) => ∑ i, ‖z.val i p‖ ^ 2
      ∃ D : ℝ, 0 < D ∧ ∀ (e : Bool) (j : ℕ → ℕ) (A : ℕ → H),
        (∀ n, 2 * n + 5 ≤ j n) → (∀ n, Phys (a n) (A n)) →
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (x : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n,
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
              ∀ l : ℕ, l ≤ 1 →
                MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (j n) l))) ∧
            Phys (x n) (B n) ∧
            (∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A n) p) ∧
            (∀ i : Fin (k+1),
              (∀ᵐ q ∂μ.restrict (mid e), ‖(x n).val i q‖ = ‖(a n).val i (f n q)‖) ∧
              (∀ᵐ q ∂μ, q ∉ W e 3 1 → (x n).val i q = 0)) ∧
            (∫ p in W e 3 0, F (x n) p ∂μ) = (∫ p in W e (j n) 0, F (a n) p ∂μ) ∧
            ‖(x n).val‖ ^ 2 ≤ D * (∫ p in W e (j n) 1, F (a n) p ∂μ)) ∧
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
    P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero F
  obtain ⟨D, hD, htranslate⟩ :=
    the_actual_height_translation_returns_every_connection_on_a_neighborhood_of_the_full_closed_unit_slab_with_all_jets
      S hν hG hMeasured
  refine ⟨D, hD, ?_⟩
  intro e j A hj ha
  have hfar (n : ℕ) : 3 ≤ j n := by
    have := hj n
    omega
  have hmove := fun n => htranslate e (j n) (hfar n)
  let f := fun n => Classical.choose (hmove n)
  have hf := fun n => Classical.choose_spec (hmove n)
  have hfield := fun n => (hf n).2.2.2.2.2.2.2.2 (a n) (A n) (ha n)
  let x := fun n => Classical.choose (hfield n)
  have hx := fun n => Classical.choose_spec (hfield n)
  let B := fun n => Classical.choose (hx n)
  have hB := fun n => Classical.choose_spec (hx n)
  refine ⟨f, x, B, ?_, ?_⟩
  · intro n
    obtain ⟨hs, ht, hforw, hinv, hiso, hpoint, hh, hmp, _⟩ := hf n
    exact ⟨hs, ht, hforw, hinv, hiso, hpoint, hh, hmp, hB n⟩
  · refine each_far_strip_of_the_same_weak_sequence_has_the_actual_interior_curvature
      S hν hG hNormal hFlat hFrames hMeasured hk a R v Cbound hSource hPlus
      Z value further BN body htable P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero
      e j f x B A ?_
    intro n
    obtain ⟨hs, ht, hforw, hinv, hiso, hpoint, hh, hmp, _⟩ := hf n
    exact ⟨ha n, (hB n).1, hj n, hs, ht, hforw, hinv, hiso, hpoint, hh,
      ⟨hmp.1, hmp.2 1 le_rfl⟩, (hB n).2.1⟩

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
      let F := fun (z : S.Configuration) (p : P) => ∑ i, ‖z.val i p‖ ^ 2
      ∃ D : ℝ, 0 < D ∧ ∀ (e : Bool) (j : ℕ → ℕ) (A : ℕ → H),
        (∀ n, 2 * n + 5 ≤ j n) → (∀ n, Phys (a n) (A n)) →
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (x : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n,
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
              ∀ l : ℕ, l ≤ 1 →
                MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (j n) l))) ∧
            Phys (x n) (B n) ∧
            (∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A n) p) ∧
            (∀ i : Fin (k+1),
              (∀ᵐ q ∂μ.restrict (mid e), ‖(x n).val i q‖ = ‖(a n).val i (f n q)‖) ∧
              (∀ᵐ q ∂μ, q ∉ W e 3 1 → (x n).val i q = 0)) ∧
            (∫ p in W e 3 0, F (x n) p ∂μ) = (∫ p in W e (j n) 0, F (a n) p ∂μ) ∧
            ‖(x n).val‖ ^ 2 ≤ D * (∫ p in W e (j n) 1, F (a n) p ∂μ)) ∧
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
              (∫ q in W e (j n) 1, ‖v n q‖ ^ 2 / 2 ∂μ)) := one_literal_shift_supplies_all_axis_and_ordinary_centers_of_every_far_strip.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLiteralShiftSuppliesAllAxisAndOrdinaryCentersOfEveryFarStrip
