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

namespace KnotHolonomy.ProofExecution20261113.OriginalProjectingTheActualHighDifferenceRetainsEveryCompactSecondRow

universe u

/-- A projection preserving a dense set also preserves its closure. Here the
ambient product has its Hilbert norm, while the target has its subspace norm. -/
private theorem restrictSecond
    {A : Type u} {B : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : Set (WithLp 2 (A × B)))
    (Q : Submodule ℝ (WithLp 2 (A × B)))
    (hQ : (Q : Set (WithLp 2 (A × B))) = closure T)
    (hT : ∀ y ∈ T, WithLp.toLp 2 ((0 : A), (WithLp.ofLp y).2) ∈ T) :
    ∃ π₂ : Q →L[ℝ] Q,
      (∀ y : Q, (π₂ y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
      (∀ y : Q, π₂ (π₂ y) = π₂ y) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ A B
  let cut : (A × B) →L[ℝ] (A × B) :=
    (0 : (A × B) →L[ℝ] A).prod (ContinuousLinearMap.snd ℝ A B)
  let L : WithLp 2 (A × B) →L[ℝ] WithLp 2 (A × B) :=
    e.symm.toContinuousLinearMap.comp (cut.comp e.toContinuousLinearMap)
  have hL : Set.MapsTo L T T := fun y hy => hT y hy
  have hImage : Set.MapsTo L (Q : Set (WithLp 2 (A × B))) Q := by
    rw [hQ]
    exact hL.closure L.continuous
  let π₂ : Q →L[ℝ] Q :=
    (L.comp Q.subtypeL).codRestrict Q (fun y => hImage y.property)
  refine ⟨π₂, fun _ => rfl, ?_⟩
  intro y
  exact Subtype.ext (by rfl)

/-- Reuse the self-dual form itself. Only the scalar slot needs a new smooth
representative, obtained from zero in the range of the scalar jet map. -/
private theorem secondOnTarget :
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
  let Y := ASDLinearization.TargetSpace μ m;
  ∀ (Q : Submodule ℝ Y),
    (Q : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    ∃ π₂ : Q →L[ℝ] Q,
      (∀ y : Q, (π₂ y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
      (∀ y : Q, π₂ (π₂ y) = π₂ y) := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m Y Q hQ
  apply restrictSecond (ASDLinearization.TargetCoreSet E J S.atlas g μ S.reference D m) Q hQ
  intro y hy
  obtain ⟨b₀, b₂, F, hpair, hF⟩ := hy
  obtain ⟨z, hz⟩ := AdjointCoreSubspace.jetRange_zero E J S.atlas g μ
    S.reference.val.val D 0 (m-1)
  refine ⟨z, b₂, F, ?_, hF⟩
  subst y
  exact congrArg (fun t => WithLp.toLp 2 (t,
    ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 2 (m-1) b₂)) hz.symm

theorem projecting_the_actual_high_difference_retains_every_compact_second_row :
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
  let Tan := TangentSpace (𝓡 4) (M := M);
  let X := ASDLinearization.SourceSpace μ m;
  let Y := ASDLinearization.TargetSpace μ m;
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let cod := ASDLinearization.negativeCodifferentialAction E J g S.reference D;
  let dv := ASDLinearization.covariantAction E J g S.reference D;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let Phys := fun (p : ℕ) (u : Sob p) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D p (m-1) φ u a;
  let U := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S 1 (m-1);
  let enc := fun (x : U) =>
    (⟨x.val, by
      rw [← OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (m-1)]
      exact x.property⟩ : Sob 1);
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
  ∀ (P : Submodule ℝ X) (Q : Submodule ℝ Y),
    (P : Set X) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (Q : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    ∃ π₂ : Q →L[ℝ] Q,
      (∀ y : Q, (π₂ y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
      (∀ y : Q, π₂ (π₂ y) = π₂ y) ∧
    ∃ C : U →L[ℝ] P →L[ℝ] Q,
      ((∀ d : U, IsCompactOperator (C d : P → Q)) ∧
      ∀ (a b : Tensor 1) (d : U),
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1)
          (fun _ => 1) (enc d) (fun q => b q - a q) →
        ∀ (v : Core) (x : P), x.val = jet v →
      ∃ (u₀ : Sob 0) (u₂ : Sob 2) (r₀ : Tensor 0) (F : ASDClosedGraph.TwoForm E),
        ((C d x : Q) : Y) = WithLp.toLp 2 (u₀.val,u₂.val) ∧
        Phys 0 u₀ r₀ ∧ Phys 2 u₂ (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
        (∀ᵐ q ∂μ, ∀ s : E.Fiber q,
          ASDAdjoint.AdjointFiber.toEnd _ (r₀ q (fun i => Fin.elim0 i)) s =
            cod b (var v) q s - cod a (var v) q s) ∧
        (∀ᵐ q ∂μ, ∀ (e f : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (F q ![e,f]) s =
            (dv b (var v) q e f s - dv b (var v) q f e s) -
            (dv a (var v) q e f s - dv a (var v) q f e s))) ∧
      ∃ D₂ : U →L[ℝ] P →L[ℝ] Q,
        (∀ d x, D₂ d x = π₂ (C d x)) ∧
        (∀ d : U, IsCompactOperator (D₂ d : P → Q)) ∧
        (∀ d x, (WithLp.ofLp (D₂ d x).val).1 = 0 ∧
          (WithLp.ofLp (D₂ d x).val).2 = (WithLp.ofLp (C d x).val).2) := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor Tan X Y Core jet var cod dv Sob Phys U enc J0 J2 L2 Y1
    reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame P Q hP hQ
  obtain ⟨π₂, hπ, hidem⟩ := secondOnTarget S Q hQ
  obtain ⟨C, hC⟩ :=
    OriginalASDActualHighDifferenceHasItsCompactShearOnTheSameGraph.the_same_original_asd_actual_high_difference_has_its_compact_shear_on_the_same_graph
      S reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame P Q hP hQ
  let post : (P →L[ℝ] Q) →L[ℝ] P →L[ℝ] Q := ContinuousLinearMap.compL ℝ P Q Q π₂
  let D₂ : U →L[ℝ] P →L[ℝ] Q := post.comp C
  refine ⟨π₂, hπ, hidem, C, hC, D₂, fun _ _ => rfl, ?_, ?_⟩
  · intro d
    exact (hC.1 d).clm_comp π₂
  · intro d x
    have hval : (D₂ d x).val = WithLp.toLp 2 (0, (WithLp.ofLp (C d x).val).2) :=
      hπ (C d x)
    rw [hval]
    exact ⟨rfl, rfl⟩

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
  let Tan := TangentSpace (𝓡 4) (M := M);
  let X := ASDLinearization.SourceSpace μ m;
  let Y := ASDLinearization.TargetSpace μ m;
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let cod := ASDLinearization.negativeCodifferentialAction E J g S.reference D;
  let dv := ASDLinearization.covariantAction E J g S.reference D;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let Phys := fun (p : ℕ) (u : Sob p) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D p (m-1) φ u a;
  let U := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S 1 (m-1);
  let enc := fun (x : U) =>
    (⟨x.val, by
      rw [← OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 (m-1)]
      exact x.property⟩ : Sob 1);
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
  ∀ (P : Submodule ℝ X) (Q : Submodule ℝ Y),
    (P : Set X) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (Q : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    ∃ π₂ : Q →L[ℝ] Q,
      (∀ y : Q, (π₂ y).val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)) ∧
      (∀ y : Q, π₂ (π₂ y) = π₂ y) ∧
    ∃ C : U →L[ℝ] P →L[ℝ] Q,
      ((∀ d : U, IsCompactOperator (C d : P → Q)) ∧
      ∀ (a b : Tensor 1) (d : U),
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1)
          (fun _ => 1) (enc d) (fun q => b q - a q) →
        ∀ (v : Core) (x : P), x.val = jet v →
      ∃ (u₀ : Sob 0) (u₂ : Sob 2) (r₀ : Tensor 0) (F : ASDClosedGraph.TwoForm E),
        ((C d x : Q) : Y) = WithLp.toLp 2 (u₀.val,u₂.val) ∧
        Phys 0 u₀ r₀ ∧ Phys 2 u₂ (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
        (∀ᵐ q ∂μ, ∀ s : E.Fiber q,
          ASDAdjoint.AdjointFiber.toEnd _ (r₀ q (fun i => Fin.elim0 i)) s =
            cod b (var v) q s - cod a (var v) q s) ∧
        (∀ᵐ q ∂μ, ∀ (e f : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (F q ![e,f]) s =
            (dv b (var v) q e f s - dv b (var v) q f e s) -
            (dv a (var v) q e f s - dv a (var v) q f e s))) ∧
      ∃ D₂ : U →L[ℝ] P →L[ℝ] Q,
        (∀ d x, D₂ d x = π₂ (C d x)) ∧
        (∀ d : U, IsCompactOperator (D₂ d : P → Q)) ∧
        (∀ d x, (WithLp.ofLp (D₂ d x).val).1 = 0 ∧
          (WithLp.ofLp (D₂ d x).val).2 = (WithLp.ofLp (C d x).val).2) := projecting_the_actual_high_difference_retains_every_compact_second_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalProjectingTheActualHighDifferenceRetainsEveryCompactSecondRow
