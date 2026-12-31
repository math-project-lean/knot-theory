import KnotHolonomy.ProofExecution20261113.OriginalOneLiteralShiftSuppliesAllAxisAndOrdinaryCentersOfEveryFarStrip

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
set_option maxRecDepth 159000
set_option synthInstance.maxSize 8100
set_option synthInstance.maxHeartbeats 5000000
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
open OriginalOneLiteralShiftSuppliesAllAxisAndOrdinaryCentersOfEveryFarStrip
set_option maxHeartbeats 1510000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryShiftPastFiveCarriesTheSamePhysicalCurvatureBounds

universe u

theorem every_shift_past_five_carries_the_same_physical_curvature_bounds :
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
    let _g := S.metricData.metric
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
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ), (∀ n, 5 ≤ t₀ n) →
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n,
            (f n).source = U e ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (U e) ∧
            (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
              ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
                (f n (ASDGeometry.endPoint G e p hp)).val =
                  Emap e (originalCylinderTimeShift (((t₀ n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
            Phys (y n) (B n) ∧
            (∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p)) ∧
          let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
            (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
          let E₀ : ℝ := (15/16) * (4 * Real.pi^2)
          IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
          (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) ∧
          0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
          ∃ (F' : ℕ → TF) (u : ℕ → Lp ActualReadVector 2 μ),
            (∀ n, sameNativeWeakCurvature S (y n) (F' n)) ∧
            (∀ n, (fun q => u n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
            (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
            (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ∀ w : Fin 2 → Tan p,
              F' n p w = originalActualAdjointTensorPullback E J e (f n)
                (fun q => (R (d n) q).toContinuousMultilinearMap) p w) ∧
            (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ‖u n p‖ = ‖v (d n) (f n p)‖) ∧
            (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤
              (∫ q in W e (t₀ n) 1, ‖v (d n) q‖ ^ 2 / 2 ∂μ)) := by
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
    A hA e d t₀ ht
  let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
    (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
  let E₀ : ℝ := (15/16) * (4 * Real.pi^2)
  -- Freeze only the source. At auxiliary index zero the translation is exactly t₀ n.
  have one (n : ℕ) :
      ∃ (f₀ : OpenPartialHomeomorph P P) (y₀ : S.Configuration) (B₀ : H)
        (F₀ : TF) (u₀ : Lp ActualReadVector 2 μ),
        (IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
          (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) ∧
          0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2) ∧
        (f₀.source = U e ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ f₀ (U e) ∧
          (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
              (f₀ (ASDGeometry.endPoint G e p hp)).val =
                Emap e (originalCylinderTimeShift (((t₀ n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
          Phys y₀ B₀ ∧
          (∀ p ∈ mid e, B₀ p = originalActualAdjointTensorPullback E J e f₀ (A (d n)) p)) ∧
        sameNativeWeakCurvature S y₀ F₀ ∧
        ((fun q => u₀ q) =ᵐ[μ] readOriginalFullCurvature S F₀) ∧
        (∀ Q ⊆ mid e, (∫ q in Q, ‖u₀ q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
        (∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus F₀) q = 0) ∧
        (∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u₀ q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
        (∀ᵐ p ∂μ.restrict (mid e), ∀ w : Fin 2 → Tan p,
          F₀ p w = originalActualAdjointTensorPullback E J e f₀
            (fun q => (R (d n) q).toContinuousMultilinearMap) p w) ∧
        (∀ᵐ p ∂μ.restrict (mid e), ‖u₀ p‖ = ‖v (d n) (f₀ p)‖) ∧
        (∀ Q ⊆ mid e, (∫ q in Q, ‖u₀ q‖ ^ 2 / 2 ∂μ) ≤
          (∫ q in W e (t₀ n) 1, ‖v (d n) q‖ ^ 2 / 2 ∂μ)) := by
    let j := fun m : ℕ => t₀ n + 2 * m
    have hj (m : ℕ) : 2 * m + 5 ≤ j m := by
      rw [show j m = 2 * m + t₀ n from Nat.add_comm _ _]
      exact Nat.add_le_add (Nat.le_refl _) (ht n)
    obtain ⟨_, _, shifts⟩ :=
      one_literal_shift_supplies_all_axis_and_ordinary_centers_of_every_far_strip
        S hν hG hNormal hFlat hFrames hMeasured hk
        (fun _ => a (d n)) (fun _ => R (d n)) (fun _ => v (d n)) Cbound
        (fun _ => hSource (d n)) (fun _ => hPlus (d n))
        Z value further BN body htable P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁
        (fun _ => hZero (d n))
    obtain ⟨f, y, B, hrow, hlocal⟩ :=
      shifts e j (fun _ => A (d n)) hj (fun _ => hA (d n))
    obtain ⟨hs, _, hc, _, _, hend, _, _, hphys, hpull, _⟩ := hrow 0
    rw [hs] at hc
    obtain ⟨ho, hm, hcenter, hE, hsmall, F', u, hw, hr, he, hz, hνe, hF, hu, hstrip⟩ := hlocal
    exact ⟨f 0, y 0, B 0, F' 0, u 0, ⟨ho, hm, hcenter, hE, hsmall⟩,
      ⟨hs, hc, hend, hphys, hpull⟩, hw 0, hr 0, he 0, hz 0, hνe 0, hF 0, hu 0, hstrip 0⟩
  choose f y B F' u hdata using one
  obtain ⟨ho, hm, hcenter, hE, hsmall⟩ := (hdata 0).1
  have hcurv := fun n => (hdata n).2.2
  refine ⟨f, y, B, fun n => (hdata n).2.1, ho, hm, hcenter, hE, hsmall, F', u,
    fun n => (hcurv n).1, fun n => (hcurv n).2.1, fun n => (hcurv n).2.2.1,
    fun n => (hcurv n).2.2.2.1, fun n => (hcurv n).2.2.2.2.1, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨_, _, _, _, _, hF, _, _⟩ := hcurv n
    exact hF
  · intro n
    obtain ⟨_, _, _, _, _, _, hu, _⟩ := hcurv n
    exact hu
  · intro n
    obtain ⟨_, _, _, _, _, _, _, hstrip⟩ := hcurv n
    exact hstrip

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
    let _g := S.metricData.metric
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
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ), (∀ n, 5 ≤ t₀ n) →
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n,
            (f n).source = U e ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (U e) ∧
            (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
              ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
                (f n (ASDGeometry.endPoint G e p hp)).val =
                  Emap e (originalCylinderTimeShift (((t₀ n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
            Phys (y n) (B n) ∧
            (∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p)) ∧
          let Ω := (Set.range (Emap e) ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
            (actualCompletedHeight disk) ⁻¹' Set.Ioo (5/2) (129/32)
          let E₀ : ℝ := (15/16) * (4 * Real.pi^2)
          IsOpen Ω ∧ mid e = (fun q : P => q.val) ⁻¹' Ω ∧
          (∀ p ∈ Set.range (Emap e), actualCompletedHeight disk p ∈ Set.Icc 3 4 → p ∈ Ω) ∧
          0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
          ∃ (F' : ℕ → TF) (u : ℕ → Lp ActualReadVector 2 μ),
            (∀ n, sameNativeWeakCurvature S (y n) (F' n)) ∧
            (∀ n, (fun q => u n q) =ᵐ[μ] readOriginalFullCurvature S (F' n)) ∧
            (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ mid e → readOriginalFullCurvature S (plus (F' n)) q = 0) ∧
            (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ∀ w : Fin 2 → Tan p,
              F' n p w = originalActualAdjointTensorPullback E J e (f n)
                (fun q => (R (d n) q).toContinuousMultilinearMap) p w) ∧
            (∀ n, ∀ᵐ p ∂μ.restrict (mid e), ‖u n p‖ = ‖v (d n) (f n p)‖) ∧
            (∀ n, ∀ Q ⊆ mid e, (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤
              (∫ q in W e (t₀ n) 1, ‖v (d n) q‖ ^ 2 / 2 ∂μ)) := every_shift_past_five_carries_the_same_physical_curvature_bounds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryShiftPastFiveCarriesTheSamePhysicalCurvatureBounds
