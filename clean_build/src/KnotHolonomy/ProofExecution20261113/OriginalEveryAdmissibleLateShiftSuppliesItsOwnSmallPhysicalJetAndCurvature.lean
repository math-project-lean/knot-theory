import KnotHolonomy.ProofExecution20261113.OriginalOneLiteralShiftSuppliesAllAxisAndOrdinaryCentersOfEveryFarStrip
import KnotHolonomy.ProofExecution20261113.OriginalEveryLastRampYieldsTheFivePhysicalCurvatureInputsAndBothSmallScales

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
open OriginalOneLiteralShiftSuppliesAllAxisAndOrdinaryCentersOfEveryFarStrip
open private all_three_limits from
  KnotHolonomy.ProofExecution20261113.OriginalBothRampScalesVanishForEveryChoiceOfTheLateShift

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryAdmissibleLateShiftSuppliesItsOwnSmallPhysicalJetAndCurvature

universe u

private theorem late_strip_arithmetic (n m L j : ℕ) (hm : n ≤ m)
    (hL : m + (m + 1) + 12 + (m + 1)^6 ≤ L)
    (hj : L - (m + 1) - 3 ≤ j) :
    2 * n + 5 ≤ j ∧ L - (m + 1) - 4 ≤ j - 1 := by
  have hg : m + 1 ≤ (m + 1)^6 :=
    le_self_pow₀ (Nat.succ_pos m) (by decide)
  omega

private theorem strip_inside_tail {X : Type u} [MeasurableSpace X] {μ : Measure X}
    (h : X → ℝ) (ends : Set X) (j b : ℕ) (hb : b ≤ j - 1)
    (F : X → ℝ) (hi : Integrable F μ) (hn : ∀ᵐ p ∂μ, 0 ≤ F p) :
    (∫ p in {p | p ∈ ends ∧ ((j - 1 : ℕ) : ℝ) ≤ h p ∧ h p < ((j + 1 + 1 : ℕ) : ℝ)},
      F p ∂μ) ≤ ∫ p in {p | (b : ℝ) ≤ h p}, F p ∂μ := by
  apply setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae hn)
  exact Eventually.of_forall fun _ hp => (show (b : ℝ) ≤ ((j - 1 : ℕ) : ℝ) from Nat.cast_le.mpr hb).trans hp.2.1

set_option maxHeartbeats 1510000000 in
theorem every_admissible_late_shift_supplies_its_own_small_physical_jet_and_curvature :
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
    let _W := fun (e : Bool) (t l : ℕ) =>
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
    let _Tan := TangentSpace (𝓡 4) (M := P)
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
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ N : ℕ → ℕ, (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
        (∀ n, (∫ p in {p : P | ((N n - (n+1) - 4 : ℕ) : ℝ) ≤ h p},
          F (a n) p ∂μ) ≤ (1/4 : ℝ)^n) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
        (∀ n, N (d n) - (d n + 1) - 3 ≤ t₀ n ∧ t₀ n + 4 ≤ N (d n)) →
        ∃ D : ℝ, 0 < D ∧
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n,
            (f n).source = U e ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (U e) ∧
            (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
              ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
                (f n (ASDGeometry.endPoint G e p hp)).val =
                  Emap e (originalCylinderTimeShift (((t₀ n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
            Phys (y n) (B n) ∧
            (∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
            ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)) ∧
          Tendsto (fun n => ((d n + 1 : ℕ) : ℝ) • (y n).val) atTop (𝓝 0) ∧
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
            (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) := by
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
    A hA N hN htail e d t₀ hd ht
  have harith (n : ℕ) := late_strip_arithmetic n (d n) (N (d n)) (t₀ n)
    (hd n) (hN (d n)) (ht n).1
  have hfar (n : ℕ) : 2 * n + 5 ≤ t₀ n := (harith n).1
  have hint (z : S.Configuration) (i : Fin (k+1)) :
      Integrable (fun p : P => ‖z.val i p‖ ^ 2) μ :=
    (Lp.memLp (z.val i)).norm.integrable_sq
  have energy (z : S.Configuration) : Integrable (F z) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hint z i)
  have nonneg (z : S.Configuration) : ∀ᵐ p ∂μ, 0 ≤ F z p :=
    Eventually.of_forall fun p => Finset.sum_nonneg fun i _ => sq_nonneg ‖z.val i p‖
  have hstrip (n : ℕ) :
      (∫ p in W e (t₀ n) 1, F (a (d n)) p ∂μ) ≤ (1/4 : ℝ)^(d n) :=
    (strip_inside_tail h {p : P | p.val ∈ Set.range (Emap e)} (t₀ n)
      (N (d n) - (d n + 1) - 4) (harith n).2 (F (a (d n)))
      (energy _) (nonneg _)).trans (htail (d n))
  have hsrc (n : ℕ) :
      sameNativeWeakCurvature S ((a ∘ d) n) ((R ∘ d) n) ∧
      ((fun p => (v ∘ d) n p) =ᵐ[μ] readOriginalFullCurvature S ((R ∘ d) n)) ∧
      (ν : ℝ) * (‖(v ∘ d) n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2) :=
    hSource (d n)
  have hbound (n : ℕ) (Q : TF) (hQ : sameNativeWeakCurvature S ((a ∘ d) n) Q) :
      ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus Q) q‖ ≤ Cbound :=
    hPlus (d n) Q hQ
  have htrace (n : ℕ) : Zero ((a ∘ d) n) := hZero (d n)
  have hreal (n : ℕ) : Phys ((a ∘ d) n) ((A ∘ d) n) := hA (d n)
  obtain ⟨D, hD, translateRows⟩ :=
    one_literal_shift_supplies_all_axis_and_ordinary_centers_of_every_far_strip
      S hν hG hNormal hFlat hFrames hMeasured hk
      (a ∘ d) (R ∘ d) (v ∘ d) Cbound hsrc hbound
      Z value further BN body htable P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ htrace
  obtain ⟨f, y, B, hrow, hlocal⟩ := translateRows e t₀ (A ∘ d) hfar hreal
  have hsq (n : ℕ) : ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hnorm⟩ := hrow n
    exact hnorm.trans (mul_le_mul_of_nonneg_left (hstrip n) hD.le)
  refine ⟨D, hD, f, y, B, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨hs, _, hc, _, _, hend, _, _, hphys, hpull, _⟩ := hrow n
    rw [hs] at hc
    exact ⟨hs, hc, hend, hphys, hpull, hsq n⟩
  · exact (all_three_limits d hd (fun n => (y n).val) D hD hsq).2.1
  · obtain ⟨ho, hm, hcenter, hE, hsmall, F', u, hw, hr, he, hs, hνe, _⟩ := hlocal
    exact ⟨ho, hm, hcenter, hE, hsmall, F', u, hw, hr, he, hs, hνe⟩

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
    let _W := fun (e : Bool) (t l : ℕ) =>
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
    let _Tan := TangentSpace (𝓡 4) (M := P)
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
      ∀ A : ℕ → H, (∀ n, Phys (a n) (A n)) →
      ∀ N : ℕ → ℕ, (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
        (∀ n, (∫ p in {p : P | ((N n - (n+1) - 4 : ℕ) : ℝ) ≤ h p},
          F (a n) p ∂μ) ≤ (1/4 : ℝ)^n) →
      ∀ (e : Bool) (d t₀ : ℕ → ℕ), (∀ n, n ≤ d n) →
        (∀ n, N (d n) - (d n + 1) - 3 ≤ t₀ n ∧ t₀ n + 4 ≤ N (d n)) →
        ∃ D : ℝ, 0 < D ∧
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n,
            (f n).source = U e ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (U e) ∧
            (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
              ∀ hp : Emap e p ∉ Set.range (Completion.surfaceMap disk),
                (f n (ASDGeometry.endPoint G e p hp)).val =
                  Emap e (originalCylinderTimeShift (((t₀ n - 3 : ℕ) : ℝ)) (Nat.cast_nonneg _) p)) ∧
            Phys (y n) (B n) ∧
            (∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
            ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)) ∧
          Tendsto (fun n => ((d n + 1 : ℕ) : ℝ) • (y n).val) atTop (𝓝 0) ∧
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
            (∀ n, ∀ Q ⊆ mid e, (ν : ℝ) * (∫ q in Q, ‖u n q‖ ^ 2 / 2 ∂μ) ≤ E₀) := every_admissible_late_shift_supplies_its_own_small_physical_jet_and_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryAdmissibleLateShiftSuppliesItsOwnSmallPhysicalJetAndCurvature
