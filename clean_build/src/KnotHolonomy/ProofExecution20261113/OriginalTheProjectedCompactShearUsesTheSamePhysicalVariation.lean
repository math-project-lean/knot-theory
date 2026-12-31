import KnotHolonomy.ProofExecution20261113.OriginalProjectingTheActualHighDifferenceRetainsEveryCompactSecondRow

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheProjectedCompactShearUsesTheSamePhysicalVariation

universe u

private theorem cancelCommonJet {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A B W : V →L[ℂ] V) (s j : V) :
    (j + B (W s) - W (B s)) - (j + A (W s) - W (A s)) =
      (B - A) (W s) - W ((B - A) s) := by
  simp only [sub_apply, map_sub]
  abel

theorem the_projected_compact_shear_uses_the_same_physical_variation :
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
    ∀ d : P →L[ℝ] U,
    ∃ B : P →L[ℝ] P →L[ℝ] Q,
      (∀ p : P, IsCompactOperator (B p : P → Q)) ∧
      (∀ p x : P, (WithLp.ofLp (B p x).val).1 = 0) ∧
      ∀ (a b : Tensor 1) (p : P),
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1)
          (fun _ => 1) (enc (d p)) (fun q => b q - a q) →
        ∀ (v : Core) (x : P), x.val = jet v →
      ∃ (u₂ : Sob 2) (F : ASDClosedGraph.TwoForm E),
        (WithLp.ofLp (B p x).val).2 = u₂.val ∧
        Phys 2 u₂ (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
        (∀ᵐ q ∂μ, ∀ (e f : Tan q) (s : E.Fiber q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
          op (F q ![e,f]) s =
            (op ((b q - a q) ![e]) (op (var v q ![f]) s) -
              op (var v q ![f]) (op ((b q - a q) ![e]) s)) -
            (op ((b q - a q) ![f]) (op (var v q ![e]) s) -
              op (var v q ![e]) (op ((b q - a q) ![f]) s))) := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor Tan X Y Core jet var Sob Phys U enc J0 J2 L2 Y1
    reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame P Q hP hQ d
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := fun q => E.normedFiber q
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := fun q => E.realNormedFiber q
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => E.scalarTower q
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  obtain ⟨_, _, _, C, hC, D₂, _, hcompact, hrows⟩ :=
    OriginalProjectingTheActualHighDifferenceRetainsEveryCompactSecondRow.projecting_the_actual_high_difference_retains_every_compact_second_row
      S reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame P Q hP hQ
  let B : P →L[ℝ] P →L[ℝ] Q := D₂.comp d
  refine ⟨B, fun p => hcompact (d p), fun p x => (hrows (d p) x).1, ?_⟩
  intro a b p hp v x hx
  obtain ⟨u₀, u₂, _, F, hpair, _, hphys, _, hF⟩ :=
    hC.2 a b (d p) hp v x hx
  refine ⟨u₂, F, ?_, hphys, ?_⟩
  · exact (hrows (d p) x).2.trans
      (congrArg (fun y : Y => (WithLp.ofLp y).2) hpair)
  · filter_upwards [hF] with q hq
    intro e f s op
    let dv := ASDLinearization.covariantAction E J g S.reference D
    have hdiff (i j : Tan q) :
        dv b (var v) q i j s - dv a (var v) q i j s =
          op ((b q - a q) ![i]) (op (var v q ![j]) s) -
            op (var v q ![j]) (op ((b q - a q) ![i]) s) := by
      exact cancelCommonJet (op (a q ![i])) (op (b q ![i])) (op (var v q ![j])) s
        (op (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (var v) 1 q ![i,j]) s)
    exact (hq e f s).trans ((sub_sub_sub_comm _ _ _ _).trans
      (congrArg₂ (· - ·) (hdiff e f) (hdiff f e)))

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
    ∀ d : P →L[ℝ] U,
    ∃ B : P →L[ℝ] P →L[ℝ] Q,
      (∀ p : P, IsCompactOperator (B p : P → Q)) ∧
      (∀ p x : P, (WithLp.ofLp (B p x).val).1 = 0) ∧
      ∀ (a b : Tensor 1) (p : P),
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1)
          (fun _ => 1) (enc (d p)) (fun q => b q - a q) →
        ∀ (v : Core) (x : P), x.val = jet v →
      ∃ (u₂ : Sob 2) (F : ASDClosedGraph.TwoForm E),
        (WithLp.ofLp (B p x).val).2 = u₂.val ∧
        Phys 2 u₂ (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
        (∀ᵐ q ∂μ, ∀ (e f : Tan q) (s : E.Fiber q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
          op (F q ![e,f]) s =
            (op ((b q - a q) ![e]) (op (var v q ![f]) s) -
              op (var v q ![f]) (op ((b q - a q) ![e]) s)) -
            (op ((b q - a q) ![f]) (op (var v q ![e]) s) -
              op (var v q ![e]) (op ((b q - a q) ![f]) s))) := the_projected_compact_shear_uses_the_same_physical_variation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheProjectedCompactShearUsesTheSamePhysicalVariation
