import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizationAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeWeightedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreShearPreservesItsActualIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalDifferenceRowsTransportTheirActualHighCoreGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighDifferenceHasItsCompactShearOnTheSameGraph

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBaselineIndexTransportsToEveryRepresentedBackground
universe u

def ExpectedWholeB2282 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let m := S.order;
  let φ := S.weight;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let _Tan := TangentSpace (𝓡 4) (M := M);
  let X := ASDLinearization.SourceSpace μ m;
  let Y := ASDLinearization.TargetSpace μ m;
  let A := S.reference;
  let AGraph := ASDLinearization.CoreGraph E J S.atlas g μ A D m φ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  let L2 := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ;
  let Y1 := ASDLinearization.TargetSpace μ 1;
  ∀ (reducible : Bool → Prop), S.EndWeightConditions reducible →
  (∀ a : M, Measurable fun q : M =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : M, Measurable fun q : M =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_hGeom : S.GeometryConditions) (_q₀ : M)
      (Q₁ : Submodule ℝ Y1) (_hQ₁ : (Q₁ : Set Y1) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1)
      (IY : L2 ≃L[ℝ] Q₁) (targetFrame : M → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
      (∀ f : L2, (fun q : M =>
        (WithLp.toLp 2 ((WithLp.ofLp (IY f : Y1)).1 0 q,
                         (WithLp.ofLp (IY f : Y1)).2 0 q) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun q => targetFrame q (f q)) →
  ∀ (u₀ u₁ : S.Configuration) (a b : Tensor 1)
    (P : Submodule ℝ X) (Q : Submodule ℝ Y) (T : P →L[ℝ] Q),
    ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₀ a →
    ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₁ b →
    ASDLinearization.Realizes E J S.atlas g μ A D m φ a P Q T →
    T.IsFredholm →
    ∃ C : P →L[ℝ] Q,
      IsCompactOperator (C : P → Q) ∧
      (∀ z : X × Y, z ∈ AGraph b ↔
        ∃ (x : P) (y : Q), ((x : X), (y : Y)) ∈ AGraph a ∧
          z = ((x : X), ((y + C x : Q) : Y))) ∧
      ASDLinearization.Realizes E J S.atlas g μ A D m φ b P Q (T + C) ∧
      (T + C).IsFredholm ∧ (T + C).index = T.index ∧
      ASDLinearization.CompletedFredholmGoal E J S.atlas g μ A D m φ u₁ ∧
      S.IndexRelation u₀ T.index ∧ S.IndexRelation u₁ T.index ∧
      ∀ i : ℤ, S.IndexRelation u₀ i ↔ S.IndexRelation u₁ i

set_option linter.style.haveILetI false

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

/-- The original represented background changes the realized graph by a compact
shear and carries the same Fredholm index. -/
theorem the_same_original_asd_actual_baseline_index_transports_to_every_represented_background :
    ExpectedWholeB2282.{u} := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor _Tan X Y A AGraph J0 J2 L2 Y1
    reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame
    u₀ u₁ a b P Q T ha hb hReal hFred
  let U := originalNativeSobolevSubmodule S 1 (m - 1)
  have hCarrier : (U : Set (ASDDomains.JetSpace μ 1 (m - 1))) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D 1 (m - 1) :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (m - 1)
  let includeConfiguration (u : S.Configuration) : U :=
    ⟨u.val, by
      change u.val ∈ (U : Set (ASDDomains.JetSpace μ 1 (m - 1)))
      rw [hCarrier]
      exact u.property⟩
  let d : U := includeConfiguration u₁ - includeConfiguration u₀
  let enc (x : U) : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 (m - 1) :=
    ⟨x.val, by
      rw [← hCarrier]
      exact x.property⟩
  let W := CovariantWeakSobolev.weightedTensor (V := ASDAdjoint.Fiber E) (p := 1)
    ASDAdjoint.AdjointModel g
    ASDDomains.coefficientBasis (fun _ => 1)
  have hA : W a =ᵐ[μ] fun q => u₀.val 0 q := by
    have h : W a =ᵐ[μ] fun q => (1 : ℝ) • u₀.val 0 q := ha
    simpa only [one_smul] using h
  have hB : W b =ᵐ[μ] fun q => u₁.val 0 q := by
    have h : W b =ᵐ[μ] fun q => (1 : ℝ) • u₁.val 0 q := hb
    simpa only [one_smul] using h
  have hWSub (q : M) : W (fun x => b x - a x) q = W b q - W a q := by
    let read := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      ASDAdjoint.AdjointModel g q
      ASDDomains.coefficientBasis (p := 1)
    have hRead (f : Tensor 1) : W f q = read (f q) := by
      ext i
      simp [W, read, CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]
    simpa only [hRead] using (map_sub read (b q) (a q))
  have hDelta : ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1)
      (fun _ => 1) (enc d) (fun q => b q - a q) := by
    change W (fun q => b q - a q) =ᵐ[μ]
      fun q => (1 : ℝ) • (u₁.val 0 - u₀.val 0) q
    simp only [one_smul]
    filter_upwards [hA, hB, Lp.coeFn_sub (u₁.val 0) (u₀.val 0)] with q hqA hqB hqSub
    change (u₁.val 0 - u₀.val 0) q = u₁.val 0 q - u₀.val 0 q at hqSub
    exact (hWSub q).trans ((congrArg₂ (· - ·) hqB hqA).trans hqSub.symm)
  obtain ⟨C, hCompact, hRows⟩ :=
    OriginalASDActualHighDifferenceHasItsCompactShearOnTheSameGraph.the_same_original_asd_actual_high_difference_has_its_compact_shear_on_the_same_graph S reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame
      P Q hReal.1 hReal.2.1
  have hShear :=
    OriginalASDPhysicalDifferenceRowsTransportTheirActualHighCoreGraph.the_original_asd_physical_difference_rows_transport_their_actual_high_core_graph
      S a b P Q (C d) hReal.1 hReal.2.1 (hRows a b d hDelta)
  refine ⟨C d, hCompact d, hShear, ?_⟩
  exact OriginalASDCompactCoreShearPreservesItsActualIndex.the_same_original_asd_compact_core_shear_preserves_its_actual_index
    S u₀ u₁ a b P Q T (C d) ha hb hReal hFred (hCompact d) hShear

end KnotHolonomy.ProofExecution20261113.OriginalASDActualBaselineIndexTransportsToEveryRepresentedBackground
