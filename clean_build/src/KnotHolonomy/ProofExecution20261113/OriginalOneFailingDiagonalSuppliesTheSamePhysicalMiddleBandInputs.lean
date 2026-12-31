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

set_option maxHeartbeats 780000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFailingDiagonalSuppliesTheSamePhysicalMiddleBandInputs

universe u

/- The cut on the original row and the lower bound on the translated index
must hold at the same members of the subsequence. -/
private theorem selectFarIndices (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
    (h : ℕ → Prop) (hh : ∀ᶠ n in atTop, h n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ n, h (σ n)) ∧
      (∀ n, 2 * n + 5 ≤ j (σ n)) ∧ (∀ n, 3 ≤ j (σ n)) := by
  have hboth (n : ℕ) : ∀ᶠ k in atTop, h k ∧ 2 * n + 5 ≤ j k :=
    hh.and (hj.eventually (eventually_ge_atTop (2 * n + 5)))
  obtain ⟨σ, hσ, hsel⟩ := Filter.extraction_forall_of_eventually
    (P := fun n k => h k ∧ 2 * n + 5 ≤ j k) hboth
  refine ⟨σ, hσ, fun n => (hsel n).1, fun n => (hsel n).2, ?_⟩
  intro n
  have hn := (hsel n).2
  omega

/- The cylinder is given as the image of times greater than one.  The
translation theorem uses the height of a point in the completed space. -/
private theorem imageEqualsHeightCut {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) :
    nativeEndRegion G e =
      {p : ASDGeometry.Complement G |
        p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
        1 < actualCompletedHeight disk p.val} := by
  ext p
  constructor
  · rintro ⟨z, hz, hzp⟩
    have heq : actualCompletedHeight disk p.val = z.2.val :=
      (congrArg (actualCompletedHeight disk) hzp).symm.trans
        (actualCompletedHeight_openEnd disk e z)
    refine ⟨⟨z, hzp⟩, ?_⟩
    rw [heq]
    exact hz
  · rintro ⟨⟨z, hzp⟩, hp⟩
    have heq : actualCompletedHeight disk p.val = z.2.val :=
      (congrArg (actualCompletedHeight disk) hzp).symm.trans
        (actualCompletedHeight_openEnd disk e z)
    refine ⟨z, ?_, hzp⟩
    change 1 < z.2.val
    rw [← heq]
    exact hp

private theorem middleWindow {K : Representative} (disk : ImmersedDisk K) (e : Bool) :
    let m := ASDGeometry.openEndMap (d := disk) e
    let height := actualCompletedHeight disk
    (Set.range m ∩ height ⁻¹' Set.Ioi 1) ∩ height ⁻¹' Set.Ioo (5 / 2) (129 / 32) =
      {q : Completion.Ambient disk | q ∈ Set.range m ∧
        5 / 2 < height q ∧ height q < 129 / 32} := by
  intro m height
  ext q
  constructor
  · rintro ⟨⟨hq, _⟩, hl, hr⟩
    exact ⟨hq, hl, hr⟩
  · rintro ⟨hq, hl, hr⟩
    have h₁ : 1 < height q := lt_trans (by norm_num : (1 : ℝ) < 5 / 2) hl
    exact ⟨⟨hq, h₁⟩, hl, hr⟩

/-- Restrict the original weak sequence and its physical tensors to a
single diagonal. The pullback on the middle band uses exactly the same
shifts as the translated curvature bounds. -/
theorem one_failing_diagonal_supplies_the_same_physical_middle_band_inputs :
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
    ∀ (e : Bool) (A : ℕ → H), (∀ n, Phys (a n) (A n)) →
    ∀ d j : ℕ → ℕ, Tendsto j atTop atTop →
    ∀ h : ℕ → Prop, (∀ᶠ n in atTop, h n) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ n, h (σ n)) ∧ (∀ n, 3 ≤ j (σ n)) ∧
      let t₀ := j ∘ σ
      let A₁ := A ∘ d ∘ σ
      let Uend := nativeEndRegion S.completion e
      let m := ASDGeometry.openEndMap (d := disk) e
      let Ω := {q : Completion.Ambient disk | q ∈ Set.range m ∧
        5 / 2 < actualCompletedHeight disk q ∧ actualCompletedHeight disk q < 129 / 32}
      let Ω₀ := {q : P | q.val ∈ Ω}
      let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
      let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
        actualCompletedHeight disk p.val < 129 / 32}
      IsOpen Ω ∧
      ∃ (y : ℕ → S.Configuration) (F : ℕ → TF)
        (f : ℕ → Lp ActualReadVector 2 μ) (E₀ : ℝ)
        (fshift : ℕ → P → P) (B : ℕ → H),
        0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
        (∀ n, sameNativeWeakCurvature S (y n) (F n)) ∧
        (∀ n, (fun q => f n q) =ᵐ[μ] readOriginalFullCurvature S (F n)) ∧
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
        (∀ n, ∀ᵐ q ∂μ, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) ∧
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
        (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fshift n) Uend) ∧
        (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
            (fshift n (ASDGeometry.endPoint S.completion e z hz)).val =
              ASDGeometry.openEndMap (d := disk) e
                (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) ∧
        (∀ n, Phys (y n) (B n)) ∧
        (∀ n, ∀ p ∈ band, B n p =
          originalActualAdjointTensorPullback S.bundle S.adjoint e (fshift n) (A₁ n) p) := by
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
  intro μ k H Phys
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
  intro TF plus hν hG hNormal hFlat hFrames hMeasured hk
    a R v Cbound hSource hPlus Z value further BN body htable
    P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero
    e A hA d j hj h hh
  obtain ⟨σ, hσ, hkeep, hfar, hthree⟩ := selectFarIndices j hj h hh
  refine ⟨σ, hσ, hkeep, hthree, ?_⟩
  intro t₀ A₁ Uend m Ω Ω₀ s band

  -- All original inputs use the common index d (σ n).  In particular the
  -- bound for every representative of the weak curvature is retained.
  let ι := d ∘ σ
  have hsrc (n : ℕ) :
      sameNativeWeakCurvature S ((a ∘ ι) n) ((R ∘ ι) n) ∧
      ((fun p => (v ∘ ι) n p) =ᵐ[μ] readOriginalFullCurvature S ((R ∘ ι) n)) ∧
      (ν : ℝ) * (‖(v ∘ ι) n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2) :=
    hSource (ι n)
  have hbound (n : ℕ) (Q : TF) (hQ : sameNativeWeakCurvature S ((a ∘ ι) n) Q) :
      ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus Q) q‖ ≤ Cbound :=
    hPlus (ι n) Q hQ
  have htrace (n : ℕ) : Zero ((a ∘ ι) n) := hZero (ι n)
  have hreal (n : ℕ) : Phys ((a ∘ ι) n) (A₁ n) := hA (ι n)
  obtain ⟨_D, _, translateRows⟩ :=
    one_literal_shift_supplies_all_axis_and_ordinary_centers_of_every_far_strip
      S hν hG hNormal hFlat hFrames hMeasured hk
      (a ∘ ι) (R ∘ ι) (v ∘ ι) Cbound hsrc hbound
      Z value further BN body htable P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ htrace
  obtain ⟨shift, y, B, hshift, hlocal⟩ := translateRows e t₀ A₁ hfar hreal
  obtain ⟨hopen, hmid, _, hE, hsmall, F, f, hweak, hread, hmass, hself,
    hweighted, _⟩ := hlocal

  -- Convert the ambient window before passing to the complement. No
  -- integral or representative is transported across a change of measure.
  let U := {p : P | p.val ∈ Set.range m ∧ 1 < actualCompletedHeight disk p.val}
  let mid := {p : P | p ∈ U ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
    actualCompletedHeight disk p.val < 129 / 32}
  have hu : Uend = U := imageEqualsHeightCut G e
  have hw : (Set.range m ∩ (actualCompletedHeight disk) ⁻¹' Set.Ioi 1) ∩
      (actualCompletedHeight disk) ⁻¹' Set.Ioo (5 / 2) (129 / 32) = Ω :=
    middleWindow disk e
  have hΩ : IsOpen Ω := by
    rw [← hw]
    exact hopen
  have hmid' : mid = Ω₀ := by
    change mid = (fun q : P => q.val) ⁻¹' Ω
    rw [← hw]
    exact hmid
  have hband : band ⊆ mid := by
    intro p hp
    have hp' : p ∈ Uend := hp.1
    rw [hu] at hp'
    exact ⟨hp', hp.2⟩
  have hsub : Ω₀ ⊆ mid := hmid'.symm.subset

  let fshift : ℕ → P → P := fun n => shift n
  have hsmooth (n : ℕ) : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fshift n) Uend := by
    obtain ⟨hsource, _, hs, _⟩ := hshift n
    have hsource' : (shift n).source = Uend := hsource.trans hu.symm
    rw [← hsource']
    exact hs
  have hpoint (n : ℕ) (z : UnitS3 × Completion.PositiveTime) (hz : 1 < z.2.val)
      (hn : m z ∉ Set.range (Completion.surfaceMap disk)) :
      (fshift n (ASDGeometry.endPoint G e z hn)).val =
        m (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z) := by
    obtain ⟨_, _, _, _, _, heval, _⟩ := hshift n
    exact heval z hz hn
  have hB (n : ℕ) : Phys (y n) (B n) := by
    obtain ⟨_, _, _, _, _, _, _, _, hphys, _⟩ := hshift n
    exact hphys
  have hpull (n : ℕ) (p : P) (hp : p ∈ band) :
      B n p = originalActualAdjointTensorPullback E J e (fshift n) (A₁ n) p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, heq, _⟩ := hshift n
    exact heq p (hband hp)
  refine ⟨hΩ, y, F, f, (15/16 : ℝ) * (4 * Real.pi^2), fshift, B,
    hE, hsmall, hweak, hread, ?_, ?_, ?_, hsmooth, hpoint, hB, hpull⟩
  · intro n Q hQ
    exact hmass n Q (hQ.trans hsub)
  · intro n
    exact (hself n).mono fun _ hq hmem => hq (hsub hmem)
  · intro n Q hQ
    exact hweighted n Q (hQ.trans hsub)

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
    ∀ (e : Bool) (A : ℕ → H), (∀ n, Phys (a n) (A n)) →
    ∀ d j : ℕ → ℕ, Tendsto j atTop atTop →
    ∀ h : ℕ → Prop, (∀ᶠ n in atTop, h n) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ n, h (σ n)) ∧ (∀ n, 3 ≤ j (σ n)) ∧
      let t₀ := j ∘ σ
      let A₁ := A ∘ d ∘ σ
      let Uend := nativeEndRegion S.completion e
      let m := ASDGeometry.openEndMap (d := disk) e
      let Ω := {q : Completion.Ambient disk | q ∈ Set.range m ∧
        5 / 2 < actualCompletedHeight disk q ∧ actualCompletedHeight disk q < 129 / 32}
      let Ω₀ := {q : P | q.val ∈ Ω}
      let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
      let band := {p : P | p ∈ Uend ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
        actualCompletedHeight disk p.val < 129 / 32}
      IsOpen Ω ∧
      ∃ (y : ℕ → S.Configuration) (F : ℕ → TF)
        (f : ℕ → Lp ActualReadVector 2 μ) (E₀ : ℝ)
        (fshift : ℕ → P → P) (B : ℕ → H),
        0 ≤ E₀ ∧ E₀ < 4 * Real.pi^2 ∧
        (∀ n, sameNativeWeakCurvature S (y n) (F n)) ∧
        (∀ n, (fun q => f n q) =ᵐ[μ] readOriginalFullCurvature S (F n)) ∧
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
        (∀ n, ∀ᵐ q ∂μ, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) ∧
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
        (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fshift n) Uend) ∧
        (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
            (fshift n (ASDGeometry.endPoint S.completion e z hz)).val =
              ASDGeometry.openEndMap (d := disk) e
                (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) ∧
        (∀ n, Phys (y n) (B n)) ∧
        (∀ n, ∀ p ∈ band, B n p =
          originalActualAdjointTensorPullback S.bundle S.adjoint e (fshift n) (A₁ n) p) := one_failing_diagonal_supplies_the_same_physical_middle_band_inputs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFailingDiagonalSuppliesTheSamePhysicalMiddleBandInputs
