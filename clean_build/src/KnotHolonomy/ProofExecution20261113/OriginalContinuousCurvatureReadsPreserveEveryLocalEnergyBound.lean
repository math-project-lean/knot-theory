import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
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
open scoped Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalContinuousCurvatureReadsPreserveEveryLocalEnergyBound

universe u

set_option maxHeartbeats 4500000 in
private theorem middle_is_open_in_the_completion :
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
    ∀ e : Bool, IsOpen (mid e) ∧
      ∃ O : Set (Completion.Ambient disk), IsOpen O ∧
        mid e = (fun p : P => p.val) ⁻¹' O := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P h Emap U mid e
  have hEnd : Topology.IsOpenEmbedding (Emap e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  let H := actualCompletedHeight disk
  have hH : Continuous H := actualCompletedHeight_continuous disk
  let O := (Set.range (Emap e) ∩ H ⁻¹' Set.Ioi 1) ∩ H ⁻¹' Set.Ioo (5/2) (129/32)
  have hO : IsOpen O :=
    (hEnd.isOpen_range.inter (isOpen_Ioi.preimage hH)).inter (isOpen_Ioo.preimage hH)
  have hEq : mid e = (fun p : P => p.val) ⁻¹' O := rfl
  exact ⟨hO.preimage (continuous_subtype_val : Continuous (fun p : P => p.val)),
    O, hO, hEq⟩

-- Restriction of an a.e. equality is valid even for a nonmeasurable Q.
private theorem local_energy_of_representative
    {P : Type u} [MeasurableSpace P] {μ : Measure P}
    {ν : ℕ} (hν : 0 < ν) (f : Lp ActualReadVector 2 μ)
    (R : P → ActualReadVector) (hf : (fun p => f p) =ᵐ[μ] R)
    (Q : Set P) (E₀ : ℝ)
    (hb : (ν : ℝ) * (∫ p in Q, ‖R p‖ ^ 2 / 2 ∂μ) ≤ E₀) :
    IntegrableOn (fun p => ‖f p‖ ^ 2 / 2) Q μ ∧
    IntegrableOn (fun p => ‖R p‖ ^ 2 / 2) Q μ ∧
    (∫ p in Q, ‖f p‖ ^ 2 / 2 ∂μ) = (∫ p in Q, ‖R p‖ ^ 2 / 2 ∂μ) ∧
    (ν : ℝ) * (∫ p in Q, ‖f p‖ ^ 2 / 2 ∂μ) ≤ E₀ ∧
    (∫ p in Q, ‖f p‖ ^ 2 / 2 ∂μ) ≤ E₀ ∧
    (∫ p in Q, ‖R p‖ ^ 2 / 2 ∂μ) ≤ E₀ := by
  have hi : Integrable (fun p => ‖f p‖ ^ 2 / 2) μ :=
    ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide)).div_const 2
  have hDensity : (fun p => ‖f p‖ ^ 2 / 2) =ᵐ[μ] (fun p => ‖R p‖ ^ 2 / 2) := by
    filter_upwards [hf] with p hp
    exact congrArg (fun y : ActualReadVector => ‖y‖ ^ 2 / 2) hp
  have hiR : Integrable (fun p => ‖R p‖ ^ 2 / 2) μ := hi.congr hDensity
  have hEq : (∫ p in Q, ‖f p‖ ^ 2 / 2 ∂μ) = (∫ p in Q, ‖R p‖ ^ 2 / 2 ∂μ) :=
    integral_congr_ae (ae_restrict_of_ae hDensity)
  have hpos : 0 ≤ (∫ p in Q, ‖R p‖ ^ 2 / 2 ∂μ) :=
    integral_nonneg fun p => div_nonneg (sq_nonneg _) (by norm_num)
  have hν' : (1 : ℝ) ≤ ν := by exact_mod_cast (Nat.succ_le_of_lt hν)
  have hsmall : (∫ p in Q, ‖R p‖ ^ 2 / 2 ∂μ) ≤ E₀ := by
    calc
      (∫ p in Q, ‖R p‖ ^ 2 / 2 ∂μ) = 1 * (∫ p in Q, ‖R p‖ ^ 2 / 2 ∂μ) := (one_mul _).symm
      _ ≤ (ν : ℝ) * (∫ p in Q, ‖R p‖ ^ 2 / 2 ∂μ) :=
        mul_le_mul_of_nonneg_right hν' hpos
      _ ≤ E₀ := hb
  exact ⟨hi.integrableOn, hiR.integrableOn, hEq, (mul_le_mul_of_nonneg_left hEq.le (Nat.cast_nonneg ν)).trans hb,
    hEq.le.trans hsmall, hsmall⟩

private theorem vanishing_projected_read
    {P : Type u} [MeasurableSpace P] {μ : Measure P}
    (z : Lp ActualReadVector 2 μ) (R : P → ActualReadVector)
    (Ω : Set P) (hz : (fun q => z q) =ᵐ[μ] R)
    (hzero : ∀ᵐ q ∂μ, q ∈ Ω → R q = 0) :
    (∀ᵐ q ∂μ, q ∈ Ω → z q = 0) ∧
    (MeasurableSet Ω → ∀ᵐ q ∂μ.restrict Ω, z q = 0) := by
  have hImp : ∀ᵐ q ∂μ, q ∈ Ω → z q = 0 := by
    filter_upwards [hz, hzero] with q hq hqzero
    exact fun hmem => hq.trans (hqzero hmem)
  exact ⟨hImp, fun hΩ => (ae_restrict_iff' hΩ).2 hImp⟩

set_option maxHeartbeats 4500000 in
private theorem local_inputs_under_reindexing :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let TF := ASDClosedGraph.TwoForm S.bundle
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    ∀ (x : ℕ → S.Configuration) (F : ℕ → TF) (f : ℕ → Lp ActualReadVector 2 μ)
      (Ω : Set P) (E₀ : ℝ),
      (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
      (∀ n, (fun q => f n q) =ᵐ[μ] readOriginalFullCurvature S (F n)) →
      (∀ n, ∀ Q ⊆ Ω, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) →
      (∀ n, ∀ᵐ q ∂μ, q ∈ Ω → readOriginalFullCurvature S (plus (F n)) q = 0) →
      (∀ n, ∀ Q ⊆ Ω, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) →
      ∀ (τ : ℕ → ℕ) (Ω' : Set P), Ω' ⊆ Ω →
        (∀ n, sameNativeWeakCurvature S ((x ∘ τ) n) ((F ∘ τ) n)) ∧
        (∀ n, (fun q => (f ∘ τ) n q) =ᵐ[μ] readOriginalFullCurvature S ((F ∘ τ) n)) ∧
        (∀ n, ∀ Q ⊆ Ω', (∫ q in Q, ‖(f ∘ τ) n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
        (∀ n, ∀ᵐ q ∂μ, q ∈ Ω' → readOriginalFullCurvature S (plus ((F ∘ τ) n)) q = 0) ∧
        (∀ n, ∀ Q ⊆ Ω', (ν : ℝ) * (∫ q in Q, ‖(f ∘ τ) n q‖ ^ 2 / 2 ∂μ) ≤ E₀) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  intro μ TF plus x F f Ω E₀ hx hf hsmall hself hweighted τ Ω' hΩ
  refine ⟨fun n => hx (τ n), fun n => hf (τ n), ?_, ?_, ?_⟩
  · intro n Q hQ
    exact hsmall (τ n) Q (hQ.trans hΩ)
  · intro n
    filter_upwards [hself (τ n)] with q hq
    exact fun h => hq (hΩ h)
  · intro n Q hQ
    exact hweighted (τ n) Q (hQ.trans hΩ)

set_option maxHeartbeats 4500000 in
theorem continuous_curvature_reads_preserve_every_local_energy_bound :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let μ := S.measure
    let TF := ASDClosedGraph.TwoForm S.bundle
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
    S.BoundaryIsFlat → ActualSourceFrameReads S →
    (∀ e : Bool, IsOpen (mid e) ∧
      ∃ O : Set (Completion.Ambient disk), IsOpen O ∧
        mid e = (fun p : P => p.val) ⁻¹' O) ∧
    ∃ raw proj : S.Configuration → Lp ActualReadVector 2 μ,
      Continuous raw ∧ Continuous proj ∧
      (∀ y, ∃ T, sameNativeWeakCurvature S y T) ∧
      (∀ y T, sameNativeWeakCurvature S y T →
        ((fun q => raw y q) =ᵐ[μ] readOriginalFullCurvature S T) ∧
        ((fun q => proj y q) =ᵐ[μ] readOriginalFullCurvature S (plus T))) ∧
      ∀ (x : ℕ → S.Configuration) (F : ℕ → TF) (Ω : Set P) (E₀ : ℝ),
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, ∀ᵐ q ∂μ, q ∈ Ω → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω,
          (ν : ℝ) * (∫ q in Q, ‖readOriginalFullCurvature S (F n) q‖ ^ 2 / 2 ∂μ) ≤ E₀) →
        ∃ f : ℕ → Lp ActualReadVector 2 μ,
          f = (fun n => raw (x n)) ∧
          (∀ n, (fun q => f n q) =ᵐ[μ] readOriginalFullCurvature S (F n)) ∧
          (∀ n, (fun q => proj (x n) q) =ᵐ[μ] readOriginalFullCurvature S (plus (F n))) ∧
          (∀ n, ∀ᵐ q ∂μ, q ∈ Ω → proj (x n) q = 0) ∧
          (MeasurableSet Ω → ∀ n, ∀ᵐ q ∂μ.restrict Ω, proj (x n) q = 0) ∧
          (∀ n, ∀ Q ⊆ Ω, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
          (∀ n, ∀ Q ⊆ Ω, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
          (∀ (τ : ℕ → ℕ) (Ω' : Set P), Ω' ⊆ Ω →
            (∀ n, sameNativeWeakCurvature S ((x ∘ τ) n) ((F ∘ τ) n)) ∧
            (∀ n, (fun q => (f ∘ τ) n q) =ᵐ[μ] readOriginalFullCurvature S ((F ∘ τ) n)) ∧
            (∀ n, ∀ Q ⊆ Ω', (∫ q in Q, ‖(f ∘ τ) n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ Ω' → readOriginalFullCurvature S (plus ((F ∘ τ) n)) q = 0) ∧
            (∀ n, ∀ Q ⊆ Ω', (ν : ℝ) * (∫ q in Q, ‖(f ∘ τ) n q‖ ^ 2 / 2 ∂μ) ≤ E₀)) ∧
          ∀ n, ∀ Q ⊆ Ω,
            IntegrableOn (fun q => ‖f n q‖ ^ 2 / 2) Q μ ∧
            IntegrableOn (fun q => ‖readOriginalFullCurvature S (F n) q‖ ^ 2 / 2) Q μ ∧
            (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) =
              (∫ q in Q, ‖readOriginalFullCurvature S (F n) q‖ ^ 2 / 2 ∂μ) ∧
            (∫ q in Q, ‖readOriginalFullCurvature S (F n) q‖ ^ 2 / 2 ∂μ) ≤ E₀ := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  intro h Emap U mid μ TF plus hν hG hNormal hFlat hFrames
  obtain ⟨raw, proj, hraw, hproj, hex, hrep⟩ :=
    actual_continuous_reads S hν hG hNormal hFlat hFrames
  refine ⟨middle_is_open_in_the_completion S, raw, proj, hraw, hproj, hex, hrep, ?_⟩
  intro x F Ω E₀ hF hz hQ
  let f : ℕ → Lp ActualReadVector 2 μ := fun n => raw (x n)
  have hr (n : ℕ) :
      (fun q => f n q) =ᵐ[μ] readOriginalFullCurvature S (F n) :=
    (hrep (x n) (F n) (hF n)).1
  have hp (n : ℕ) :
      (fun q => proj (x n) q) =ᵐ[μ] readOriginalFullCurvature S (plus (F n)) :=
    (hrep (x n) (F n) (hF n)).2
  have hzero (n : ℕ) :=
    vanishing_projected_read (proj (x n)) (readOriginalFullCurvature S (plus (F n)))
      Ω (hp n) (hz n)
  have hm (n : ℕ) (Q : Set P) (h : Q ⊆ Ω) :=
    local_energy_of_representative hν (f n) (readOriginalFullCurvature S (F n))
      (hr n) Q E₀ (hQ n Q h)
  have hsmall (n : ℕ) (Q : Set P) (hsub : Q ⊆ Ω) :
      (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀ :=
    (hm n Q hsub).2.2.2.2.1
  have hweighted (n : ℕ) (Q : Set P) (hsub : Q ⊆ Ω) :
      (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀ :=
    (hm n Q hsub).2.2.2.1
  have hsubsequence :=
    local_inputs_under_reindexing S x F f Ω E₀ hF hr hsmall hz hweighted
  refine ⟨f, rfl, hr, hp, fun n => (hzero n).1, fun hΩ n => (hzero n).2 hΩ,
    hsmall, hweighted, hsubsequence, ?_⟩
  intro n Q hsub
  obtain ⟨hi, hiR, heq, _, _, hR⟩ := hm n Q hsub
  exact ⟨hi, hiR, heq, hR⟩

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
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let μ := S.measure
    let TF := ASDClosedGraph.TwoForm S.bundle
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S →
    S.BoundaryIsFlat → ActualSourceFrameReads S →
    (∀ e : Bool, IsOpen (mid e) ∧
      ∃ O : Set (Completion.Ambient disk), IsOpen O ∧
        mid e = (fun p : P => p.val) ⁻¹' O) ∧
    ∃ raw proj : S.Configuration → Lp ActualReadVector 2 μ,
      Continuous raw ∧ Continuous proj ∧
      (∀ y, ∃ T, sameNativeWeakCurvature S y T) ∧
      (∀ y T, sameNativeWeakCurvature S y T →
        ((fun q => raw y q) =ᵐ[μ] readOriginalFullCurvature S T) ∧
        ((fun q => proj y q) =ᵐ[μ] readOriginalFullCurvature S (plus T))) ∧
      ∀ (x : ℕ → S.Configuration) (F : ℕ → TF) (Ω : Set P) (E₀ : ℝ),
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, ∀ᵐ q ∂μ, q ∈ Ω → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω,
          (ν : ℝ) * (∫ q in Q, ‖readOriginalFullCurvature S (F n) q‖ ^ 2 / 2 ∂μ) ≤ E₀) →
        ∃ f : ℕ → Lp ActualReadVector 2 μ,
          f = (fun n => raw (x n)) ∧
          (∀ n, (fun q => f n q) =ᵐ[μ] readOriginalFullCurvature S (F n)) ∧
          (∀ n, (fun q => proj (x n) q) =ᵐ[μ] readOriginalFullCurvature S (plus (F n))) ∧
          (∀ n, ∀ᵐ q ∂μ, q ∈ Ω → proj (x n) q = 0) ∧
          (MeasurableSet Ω → ∀ n, ∀ᵐ q ∂μ.restrict Ω, proj (x n) q = 0) ∧
          (∀ n, ∀ Q ⊆ Ω, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
          (∀ n, ∀ Q ⊆ Ω, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
          (∀ (τ : ℕ → ℕ) (Ω' : Set P), Ω' ⊆ Ω →
            (∀ n, sameNativeWeakCurvature S ((x ∘ τ) n) ((F ∘ τ) n)) ∧
            (∀ n, (fun q => (f ∘ τ) n q) =ᵐ[μ] readOriginalFullCurvature S ((F ∘ τ) n)) ∧
            (∀ n, ∀ Q ⊆ Ω', (∫ q in Q, ‖(f ∘ τ) n q‖ ^ 2 / 2 ∂μ) ≤ E₀) ∧
            (∀ n, ∀ᵐ q ∂μ, q ∈ Ω' → readOriginalFullCurvature S (plus ((F ∘ τ) n)) q = 0) ∧
            (∀ n, ∀ Q ⊆ Ω', (ν : ℝ) * (∫ q in Q, ‖(f ∘ τ) n q‖ ^ 2 / 2 ∂μ) ≤ E₀)) ∧
          ∀ n, ∀ Q ⊆ Ω,
            IntegrableOn (fun q => ‖f n q‖ ^ 2 / 2) Q μ ∧
            IntegrableOn (fun q => ‖readOriginalFullCurvature S (F n) q‖ ^ 2 / 2) Q μ ∧
            (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) =
              (∫ q in Q, ‖readOriginalFullCurvature S (F n) q‖ ^ 2 / 2 ∂μ) ∧
            (∫ q in Q, ‖readOriginalFullCurvature S (F n) q‖ ^ 2 / 2 ∂μ) ≤ E₀ := continuous_curvature_reads_preserve_every_local_energy_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalContinuousCurvatureReadsPreserveEveryLocalEnergyBound
