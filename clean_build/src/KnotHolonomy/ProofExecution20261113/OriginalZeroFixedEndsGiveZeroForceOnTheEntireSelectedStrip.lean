import KnotHolonomy.ProofExecution20261113.OriginalEveryActualShiftPreservesTheNormOfTheChosenCurvature
import KnotHolonomy.ProofExecution20261113.OriginalSameRegaugedEscapeHasItsActualSmallEnergyAndSelfDualBound
import KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree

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
open OriginalEveryActualShiftPreservesTheNormOfTheChosenCurvature
open OriginalSameRegaugedEscapeHasItsActualSmallEnergyAndSelfDualBound
open OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsGiveZeroForceOnTheEntireSelectedStrip

universe u

-- Each source sample may have its own approximating sequence.
set_option maxHeartbeats 900000 in
private theorem tail_of_every_source_witness :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let μ := S.measure
    let TF := ASDClosedGraph.TwoForm S.bundle
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S →
    ∀ a : ℕ → S.Configuration,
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
      ∀ i H, sameNativeWeakCurvature S (a i) H →
        ∀ᵐ q ∂μ, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
          readOriginalFullCurvature S (plus H) q = 0 := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro μ TF plus hν hG hNormal hFlat hFrames
    a Z value further BN body htable P₁ V hcut hfixed
    γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero i H hH
  obtain ⟨seq, r, F, W, htrace⟩ := hZero i
  have hreads := zero_fixed_ends_kill_the_actual_weak_projection_above_three
    S hν hG hNormal hFlat hFrames Z value further BN body htable P₁ V hcut hfixed
    γ ε₁ C₁ M₁ L₁ B₁ b₁ (a i) seq r F W htrace
  exact hreads.2 H hH

-- Apply the universal comparison at the supplied curvature. The existential
-- witness of the gauge transport never replaces the field used on the strip.
set_option maxHeartbeats 900000 in
private theorem regauged_tail_of_selected_fields :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let μ := S.measure
    let TF := ASDClosedGraph.TwoForm S.bundle
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S →
    ∀ (a : ℕ → S.Configuration) (R : ℕ → TF) (v : ℕ → Lp ActualReadVector 2 μ)
      (Cbound : ℝ),
      (∀ n, sameNativeWeakCurvature S (a n) (R n) ∧
        ((fun p => v n p) =ᵐ[μ] readOriginalFullCurvature S (R n)) ∧
        (ν : ℝ) * (‖v n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∀ (n : ℕ) (H : TF), sameNativeWeakCurvature S (a n) H →
        ∀ᵐ q ∂μ, ‖readOriginalFullCurvature S (plus H) q‖ ≤ Cbound) →
      (∀ i, ∀ᵐ q ∂μ, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
        readOriginalFullCurvature S (plus (R i)) q = 0) →
      ∀ (g : ℕ → ℕ), StrictMono g →
      ∀ (z : ℕ → S.Configuration) (D : ℕ → TF),
        (∀ n, S.Equivalent (a (g n)) (z n)) →
        (∀ n, sameNativeWeakCurvature S (z n) (D n)) →
        ∀ n, ∀ᵐ q ∂μ, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
          readOriginalFullCurvature S (plus (D n)) q = 0 := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro μ TF plus hν hG hNormal hFlat hFrames
    a R v Cbound hSource hPlus htail g hg z D heq hD n
  obtain ⟨_, _, _, _, _, hcompare⟩ :=
    the_same_regauged_escape_has_its_actual_small_energy_and_uniform_self_dual_bound
      S hν hG hNormal hFlat hFrames a R v Cbound hSource hPlus
  obtain ⟨_, _, _, hchosen⟩ := (hcompare g hg z heq n).2
  have hnorm := (hchosen (D n) (hD n)).2.1
  filter_upwards [hnorm, htail (g n)] with q hq hz ha ht
  apply norm_eq_zero.mp
  exact hq.2.trans ((congrArg norm (hz ha ht)).trans norm_zero)

-- An unrestricted first sample could still have centre 3. The shifted
-- subsequence starts at index at least one, hence every centre is at least 5.
private theorem selected_centres
    (σ τ t : ℕ → ℕ) (hσ : StrictMono σ) (hτ : StrictMono τ)
    (htime : ∀ n : ℕ, 2 * τ (n+1) + 3 ≤ t (τ (n+1))) :
    StrictMono (fun n : ℕ => σ (τ (n+1))) ∧ ∀ n : ℕ, 5 ≤ t (τ (n+1)) := by
  constructor
  · intro i j hij
    exact hσ (hτ (Nat.succ_lt_succ hij))
  · intro n
    have hm : n+1 ≤ τ (n+1) := hτ.id_le (n+1)
    exact le_trans (by omega : 5 ≤ 2 * τ (n+1) + 3) (htime n)

private theorem simultaneous_scaled_zeros
    {Y V : Type*} [MeasurableSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure Y) (d : ℕ → ℝ) (F : ℕ → Y → V)
    (hz : ∀ n, ∀ᵐ p ∂μ, F n p = 0) :
    ∀ᵐ p ∂μ, ∀ n, F n p = 0 ∧ d n • F n p = 0 := by
  filter_upwards [ae_all_iff.mpr hz] with p hp
  intro n
  exact ⟨hp n, by rw [hp n, smul_zero]⟩

set_option maxHeartbeats 900000 in
theorem zero_fixed_ends_give_zero_force_on_the_entire_selected_strip :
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
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let TF := ASDClosedGraph.TwoForm E
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S →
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
      ∀ (σ τ t : ℕ → ℕ) (z : ℕ → S.Configuration) (D : ℕ → TF)
        (e : Bool) (f : ℕ → OpenPartialHomeomorph P P) (c : ℕ → ℝ),
        StrictMono σ → StrictMono τ →
        let m₀ := fun n : ℕ => τ (n+1)
        let g := fun n => σ (m₀ n)
        (∀ n, S.Equivalent (a (g n)) (z (g n)) ∧
          sameNativeWeakCurvature S (z (g n)) (D (m₀ n)) ∧
          2 * m₀ n + 3 ≤ t (m₀ n) ∧
          (f (m₀ n)).source = U e ∧ (f (m₀ n)).target ⊆ U e ∧
          (∀ q ∈ U e, ∀ (x y : TangentSpace (𝓡 4) q),
            S.metricData.metric.tensor q x y = S.metricData.metric.tensor (f (m₀ n) q)
              (mfderiv (𝓡 4) (𝓡 4) (f (m₀ n) : P → P) q x)
              (mfderiv (𝓡 4) (𝓡 4) (f (m₀ n) : P → P) q y)) ∧
          (let push : P → P := by classical exact (U e).piecewise (f (m₀ n)) id
           MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (t (m₀ n)) 1)))) →
        (∀ n, ∀ᵐ q ∂μ, ActiveEnd S q → 3 ≤ h q →
          readOriginalFullCurvature S (plus (D (m₀ n))) q = 0) ∧
        (∀ᵐ p ∂μ.restrict (W e 3 1), ∀ n,
          pull e (f (m₀ n)) (plus (D (m₀ n))) p = 0 ∧
          c (m₀ n) • pull e (f (m₀ n)) (plus (D (m₀ n))) p = 0) := by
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
  intro μ h Emap W U TF pull plus hν hG hNormal hFlat hFrames
    a R v Cbound hSource hPlus Z value further BN body htable
    P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ path Zero hZero
    σ τ t z D e f c hσ hτ m₀ g hprofile
  have hcentres := selected_centres σ τ t hσ hτ (fun n => (hprofile n).2.2.1)
  have hg : StrictMono g := hcentres.1
  have hread := tail_of_every_source_witness S hν hG hNormal hFlat hFrames
    a Z value further BN body htable P₁ V hcut hfixed γ ε₁ C₁ M₁ L₁ B₁ b₁ hZero
  have hsourceTail (i : ℕ) :
      ∀ᵐ q ∂μ, ActiveEnd S q → 3 ≤ h q →
        readOriginalFullCurvature S (plus (R i)) q = 0 :=
    hread i (R i) (hSource i).1
  have hchosen := regauged_tail_of_selected_fields S hν hG hNormal hFlat hFrames
    a R v Cbound hSource hPlus hsourceTail g hg (fun n => z (g n)) (fun n => D (m₀ n))
    (fun n => (hprofile n).1) (fun n => (hprofile n).2.1)
  refine ⟨hchosen, ?_⟩
  apply simultaneous_scaled_zeros (μ.restrict (W e 3 1)) (fun n => c (m₀ n))
    (fun n => pull e (f (m₀ n)) (plus (D (m₀ n))))
  intro n
  obtain ⟨_, _, _, hsrc, htgt, hiso, hpush⟩ := hprofile n
  have ht : 5 ≤ t (m₀ n) := hcentres.2 n
  have hshift := every_actual_shift_preserves_the_norm_of_the_chosen_curvature
    S hG e (t (m₀ n)) (f (m₀ n)) hsrc htgt hiso hpush (plus (D (m₀ n)))
  exact hshift.2 ht (hchosen n)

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
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let TF := ASDClosedGraph.TwoForm E
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
      S.BoundaryIsFlat → ActualSourceFrameReads S →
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
      ∀ (σ τ t : ℕ → ℕ) (z : ℕ → S.Configuration) (D : ℕ → TF)
        (e : Bool) (f : ℕ → OpenPartialHomeomorph P P) (c : ℕ → ℝ),
        StrictMono σ → StrictMono τ →
        let m₀ := fun n : ℕ => τ (n+1)
        let g := fun n => σ (m₀ n)
        (∀ n, S.Equivalent (a (g n)) (z (g n)) ∧
          sameNativeWeakCurvature S (z (g n)) (D (m₀ n)) ∧
          2 * m₀ n + 3 ≤ t (m₀ n) ∧
          (f (m₀ n)).source = U e ∧ (f (m₀ n)).target ⊆ U e ∧
          (∀ q ∈ U e, ∀ (x y : TangentSpace (𝓡 4) q),
            S.metricData.metric.tensor q x y = S.metricData.metric.tensor (f (m₀ n) q)
              (mfderiv (𝓡 4) (𝓡 4) (f (m₀ n) : P → P) q x)
              (mfderiv (𝓡 4) (𝓡 4) (f (m₀ n) : P → P) q y)) ∧
          (let push : P → P := by classical exact (U e).piecewise (f (m₀ n)) id
           MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e (t (m₀ n)) 1)))) →
        (∀ n, ∀ᵐ q ∂μ, ActiveEnd S q → 3 ≤ h q →
          readOriginalFullCurvature S (plus (D (m₀ n))) q = 0) ∧
        (∀ᵐ p ∂μ.restrict (W e 3 1), ∀ n,
          pull e (f (m₀ n)) (plus (D (m₀ n))) p = 0 ∧
          c (m₀ n) • pull e (f (m₀ n)) (plus (D (m₀ n))) p = 0) := zero_fixed_ends_give_zero_force_on_the_entire_selected_strip.{u}

end KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsGiveZeroForceOnTheEntireSelectedStrip
