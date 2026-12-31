import KnotHolonomy.ProofExecution20261113.OriginalTheActualAffineInclusionDeterminesTheContinuousUnweightedDisplacement
import KnotHolonomy.ProofExecution20261113.OriginalTheProjectedCompactShearUsesTheSamePhysicalVariation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualDisplacementFeedsTheSameCompactSecondRow

universe u

theorem the_actual_displacement_feeds_the_same_compact_second_row :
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
  ∀ (Q : Submodule ℝ Y),
    (Q : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    let Xall := originalNativeSobolevSubmodule S;
    let P := Xall 1 m;
    let encP (p : P) : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m :=
      ⟨p.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
        exact p.property⟩;
    let PhysOne := fun (p : P) (v : Tensor 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 m (fun _ => 1) (encP p) v;
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1) (fun _ => 1);
    ∀ (β : Tensor 1) (incl : P → S.Configuration),
    Continuous incl → Function.Injective incl → read (incl 0) β →
    (∀ (p : P) (v : Tensor 1), PhysOne p v → read (incl p) (fun q => β q + φ q • v q)) →
    ∃ d : P →L[ℝ] U, Function.Injective d ∧
      (∀ p : P, (d p).val = (incl p).val - (incl 0).val) ∧
      (∀ (p : P) (v : Tensor 1), PhysOne p v → read (enc (d p)) (fun q => φ q • v q)) ∧
      (∀ (p z : P) (v w : Tensor 1), PhysOne p v → PhysOne z w →
        read (enc (d p - d z)) (fun q => φ q • (v q - w q))) ∧
    ∃ B : P →L[ℝ] P →L[ℝ] Q,
      (∀ p : P, IsCompactOperator (B p : P → Q)) ∧
      (∀ p x : P, (WithLp.ofLp (B p x).val).1 = 0) ∧
      ∀ (p : P) (w : Tensor 1), PhysOne p w →
        ∀ (v : Core) (x : P), x.val = jet v →
      ∃ (u₂ : Sob 2) (F : ASDClosedGraph.TwoForm E),
        (WithLp.ofLp (B p x).val).2 = u₂.val ∧
        Phys 2 u₂ (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
        (∀ᵐ q ∂μ, ∀ (e f : Tan q) (s : E.Fiber q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
          op (F q ![e,f]) s =
            (op ((φ q • w q) ![e]) (op (var v q ![f]) s) -
              op (var v q ![f]) (op ((φ q • w q) ![e]) s)) -
            (op ((φ q • w q) ![f]) (op (var v q ![e]) s) -
              op (var v q ![e]) (op ((φ q • w q) ![f]) s))) := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor Tan Y Core jet var Sob Phys U enc J0 J2 L2 Y1
    reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame Q hQ
    Xall P encP PhysOne read β incl hc hi hb ha
  obtain ⟨d, hd, hval, hread, hdiff⟩ :=
    OriginalTheActualAffineInclusionDeterminesTheContinuousUnweightedDisplacement.the_actual_affine_inclusion_determines_the_continuous_unweighted_displacement
      S hGeom β incl hc hi hb ha
  have hP : (P : Set (ASDLinearization.SourceSpace μ m)) =
      ASDLinearization.SourceSet E J S.atlas g μ S.reference D m :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m
  obtain ⟨B, hcompact, hzero, hrow⟩ :=
    OriginalTheProjectedCompactShearUsesTheSamePhysicalVariation.the_projected_compact_shear_uses_the_same_physical_variation
      S reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame P Q hP hQ d
  refine ⟨d, hd, hval, hread, hdiff, B, hcompact, hzero, ?_⟩
  intro p w hw v x hx
  let a : Tensor 1 := fun _ => 0
  let b : Tensor 1 := fun q => φ q • w q
  have hba (q : M) : b q - a q = φ q • w q := sub_zero _
  have hphys : read (enc (d p)) (fun q => b q - a q) := by
    rw [show (fun q => b q - a q) = b from funext hba]
    exact hread p w hw
  obtain ⟨u₂, F, hsame, hphys₂, heq⟩ := hrow a b p hphys v x hx
  refine ⟨u₂, F, hsame, hphys₂, ?_⟩
  filter_upwards [heq] with q hq
  intro e f s
  have h := hq e f s
  rw [hba q] at h
  exact h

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
  ∀ (Q : Submodule ℝ Y),
    (Q : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    let Xall := originalNativeSobolevSubmodule S;
    let P := Xall 1 m;
    let encP (p : P) : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m :=
      ⟨p.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
        exact p.property⟩;
    let PhysOne := fun (p : P) (v : Tensor 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 m (fun _ => 1) (encP p) v;
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 (m-1) (fun _ => 1);
    ∀ (β : Tensor 1) (incl : P → S.Configuration),
    Continuous incl → Function.Injective incl → read (incl 0) β →
    (∀ (p : P) (v : Tensor 1), PhysOne p v → read (incl p) (fun q => β q + φ q • v q)) →
    ∃ d : P →L[ℝ] U, Function.Injective d ∧
      (∀ p : P, (d p).val = (incl p).val - (incl 0).val) ∧
      (∀ (p : P) (v : Tensor 1), PhysOne p v → read (enc (d p)) (fun q => φ q • v q)) ∧
      (∀ (p z : P) (v w : Tensor 1), PhysOne p v → PhysOne z w →
        read (enc (d p - d z)) (fun q => φ q • (v q - w q))) ∧
    ∃ B : P →L[ℝ] P →L[ℝ] Q,
      (∀ p : P, IsCompactOperator (B p : P → Q)) ∧
      (∀ p x : P, (WithLp.ofLp (B p x).val).1 = 0) ∧
      ∀ (p : P) (w : Tensor 1), PhysOne p w →
        ∀ (v : Core) (x : P), x.val = jet v →
      ∃ (u₂ : Sob 2) (F : ASDClosedGraph.TwoForm E),
        (WithLp.ofLp (B p x).val).2 = u₂.val ∧
        Phys 2 u₂ (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
        (∀ᵐ q ∂μ, ∀ (e f : Tan q) (s : E.Fiber q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
          op (F q ![e,f]) s =
            (op ((φ q • w q) ![e]) (op (var v q ![f]) s) -
              op (var v q ![f]) (op ((φ q • w q) ![e]) s)) -
            (op ((φ q • w q) ![f]) (op (var v q ![e]) s) -
              op (var v q ![e]) (op ((φ q • w q) ![f]) s))) := the_actual_displacement_feeds_the_same_compact_second_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualDisplacementFeedsTheSameCompactSecondRow
