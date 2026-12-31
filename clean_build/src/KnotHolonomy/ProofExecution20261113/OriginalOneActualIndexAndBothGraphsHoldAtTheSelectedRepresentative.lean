import KnotHolonomy.ProofExecution20261113.OriginalASDIndexKeepsItsSameMeasuredBackground
import KnotHolonomy.ProofExecution20261113.OriginalASDBackgroundHasItsUniqueActualClosedGraphIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBaselineIndexTransportsToEveryRepresentedBackground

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

set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualIndexAndBothGraphsHoldAtTheSelectedRepresentative

universe u

private theorem replaceBackgroundAtEveryOrder :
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
  let A := S.reference;
  ∀ (u₀ : S.Configuration) (a β : Tensor 1),
    ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₀ a →
    ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₀ β →
  ∀ (k : ℕ) (P' : Submodule ℝ (ASDLinearization.SourceSpace μ k))
    (Q' : Submodule ℝ (ASDLinearization.TargetSpace μ k)) (L' : P' →L[ℝ] Q'),
    ASDLinearization.Realizes E J S.atlas g μ A D k φ a P' Q' L' →
    ASDLinearization.Realizes E J S.atlas g μ A D k φ β P' Q' L' := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor A u₀ a β ha hβ k P' Q' L' hL
  have hSame := OriginalASDIndexKeepsItsSameMeasuredBackground.original_asd_index_keeps_its_same_measured_background.{u} S
  have hAE := hSame.1 u₀ a β ha hβ
  have hClosed := (hSame.2.1 k φ).2 a β hAE
  rcases hL with ⟨hP, hQ, hPc, hQc, hGraph⟩
  exact ⟨hP, hQ, hPc, hQc, hGraph.trans hClosed⟩

theorem one_actual_index_and_both_graphs_hold_at_the_selected_representative :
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
  let X := ASDLinearization.SourceSpace μ m;
  let Y := ASDLinearization.TargetSpace μ m;
  let A := S.reference;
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
  ∀ (u₀ : S.Configuration) (a β : Tensor 1)
    (P : Submodule ℝ X) (Q : Submodule ℝ Y) (T : P →L[ℝ] Q),
    ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₀ a →
    ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₀ β →
    ASDLinearization.Realizes E J S.atlas g μ A D m φ a P Q T →
    T.IsFredholm →
    ASDLinearization.Realizes E J S.atlas g μ A D m φ β P Q T ∧
    (∀ (k : ℕ) (P' : Submodule ℝ (ASDLinearization.SourceSpace μ k))
    (Q' : Submodule ℝ (ASDLinearization.TargetSpace μ k)) (L' : P' →L[ℝ] Q'),
    ASDLinearization.Realizes E J S.atlas g μ A D k φ a P' Q' L' →
    ASDLinearization.Realizes E J S.atlas g μ A D k φ β P' Q' L') ∧
    S.IndexRelation u₀ T.index ∧
    (∀ u : S.Configuration,
      (∃ b, ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u b) →
      ∀ i : ℤ, S.IndexRelation u i ↔ i = T.index) ∧
    (∀ (u : S.Configuration) (i : ℤ), S.IndexRelation u i → i = T.index) ∧
    (∀ (u : S.Configuration) (b : Tensor 1),
      ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u b →
      ∃ C : P →L[ℝ] Q,
        IsCompactOperator (C : P → Q) ∧
        ASDLinearization.Realizes E J S.atlas g μ A D m φ b P Q (T + C) ∧
        (T + C).IsFredholm ∧ (T + C).index = T.index) := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor X Y A J0 J2 L2 Y1
    reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hRead
    u₀ a β P Q T ha hβ hReal hFred
  have hReplace := replaceBackgroundAtEveryOrder S u₀ a β ha hβ
  have hSelected := hReplace m P Q T hReal
  have hBase :=
    (OriginalASDBackgroundHasItsUniqueActualClosedGraphIndex.the_original_asd_background_has_its_unique_actual_closed_graph_index.{u}
      S u₀).2.2.2 β P Q T hβ hSelected hFred
  have hShear (u : S.Configuration) (b : Tensor 1)
      (hb : ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u b) :=
    OriginalASDActualBaselineIndexTransportsToEveryRepresentedBackground.the_same_original_asd_actual_baseline_index_transports_to_every_represented_background.{u}
      S reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hRead
      u₀ u β b P Q T hβ hb hSelected hFred
  have hIff (u : S.Configuration)
      (hu : ∃ b, ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u b)
      (i : ℤ) : S.IndexRelation u i ↔ i = T.index := by
    obtain ⟨b, hb⟩ := hu
    obtain ⟨_, _, _, _, _, _, _, _, _, hTransport⟩ := hShear u b hb
    exact (hTransport i).symm.trans (hBase.2 i)
  refine ⟨hSelected, hReplace, hBase.1, hIff, ?_, ?_⟩
  · intro u i hi
    exact (hIff u hi.1 i).mp hi
  · intro u b hb
    obtain ⟨C, hc, _, hR, hF, hEq, _⟩ := hShear u b hb
    exact ⟨C, hc, hR, hF, hEq⟩

private theorem checkedExpected :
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
  let X := ASDLinearization.SourceSpace μ m;
  let Y := ASDLinearization.TargetSpace μ m;
  let A := S.reference;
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
  ∀ (u₀ : S.Configuration) (a β : Tensor 1)
    (P : Submodule ℝ X) (Q : Submodule ℝ Y) (T : P →L[ℝ] Q),
    ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₀ a →
    ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u₀ β →
    ASDLinearization.Realizes E J S.atlas g μ A D m φ a P Q T →
    T.IsFredholm →
    ASDLinearization.Realizes E J S.atlas g μ A D m φ β P Q T ∧
    (∀ (k : ℕ) (P' : Submodule ℝ (ASDLinearization.SourceSpace μ k))
    (Q' : Submodule ℝ (ASDLinearization.TargetSpace μ k)) (L' : P' →L[ℝ] Q'),
    ASDLinearization.Realizes E J S.atlas g μ A D k φ a P' Q' L' →
    ASDLinearization.Realizes E J S.atlas g μ A D k φ β P' Q' L') ∧
    S.IndexRelation u₀ T.index ∧
    (∀ u : S.Configuration,
      (∃ b, ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u b) →
      ∀ i : ℤ, S.IndexRelation u i ↔ i = T.index) ∧
    (∀ (u : S.Configuration) (i : ℤ), S.IndexRelation u i → i = T.index) ∧
    (∀ (u : S.Configuration) (b : Tensor 1),
      ASDLinearization.RepresentsBackground E J S.atlas g μ A D m u b →
      ∃ C : P →L[ℝ] Q,
        IsCompactOperator (C : P → Q) ∧
        ASDLinearization.Realizes E J S.atlas g μ A D m φ b P Q (T + C) ∧
        (T + C).IsFredholm ∧ (T + C).index = T.index) := one_actual_index_and_both_graphs_hold_at_the_selected_representative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualIndexAndBothGraphsHoldAtTheSelectedRepresentative
