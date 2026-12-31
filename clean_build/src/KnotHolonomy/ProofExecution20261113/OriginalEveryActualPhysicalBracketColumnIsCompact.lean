import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalBracketAndWeightedCompactShearCoincideOnEverySmoothColumn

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

open CFCMetricReadout
open private pointTensorOfReadout readout_pointTensor from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualPhysicalBracketColumnIsCompact

universe u

theorem every_actual_physical_bracket_column_is_compact :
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
  let Y := ASDLinearization.TargetSpace μ m;
  let _Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let _jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let _var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let _Phys := fun (p : ℕ) (u : Sob p) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D p (m-1) φ u a;
  let U := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S 1 (m-1);
  let _enc := fun (x : U) =>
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
    (∀ q : M, 0 < φ q) →
    ∀ (Aall : Q →L[ℝ] L2) (B : P →L[ℝ] P →L[ℝ] Q), Function.Injective Aall →
      (∀ y : Q, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : P) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : WithLp 2 (J0 × J2))
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
    ∀ p : P, IsCompactOperator (B p : P → Q) ∧
      ∀ z : P, (WithLp.ofLp (B p z).val).1 = 0 := by
  intro K disk ν omega S G M
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace M := borel M
  intro E J g D μ m φ Tensor Tan Y Core jet var Sob Phys U enc J0 J2 L2 Y1
    reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame Q hQ
    Xall P encP PhysOne read β incl hc hi hb ha hpos Aall B hinj hslots hbr
  obtain ⟨C, hcompact, hzero, hsame⟩ :=
    OriginalThePhysicalBracketAndWeightedCompactShearCoincideOnEverySmoothColumn.the_physical_bracket_and_weighted_compact_shear_coincide_on_every_smooth_column
      S reducible hWeight hAdj hTan hGeom q₀ Q₁ hQ₁ IY targetFrame hFrame Q hQ β incl hc hi hb ha
      hpos Aall B hinj hslots hbr
  classical
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let R (q : M) := originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b
  let src (x : P) : Lp Z 2 μ := x.val.ofLp 0
  have unitRead (x : P) (v : Tensor 1) :
      PhysOne x v ↔ ((fun q => R q (v q)) =ᵐ[μ] ⇑(src x)) := by
    have coeff (q : M) :
        CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) v q = R q (v q) := by
      apply PiLp.ext
      intro i
      simp only [CovariantWeakSobolev.weightedTensor, R, originalTensorReadout_full_value, one_mul]
    change ((fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) v q) =ᵐ[μ]
      (fun q => (1 : ℝ) • src x q)) ↔ _
    simp only [coeff, one_smul]
    exact Iff.rfl
  have supply (x : P) : ∃ v : Tensor 1, PhysOne x v := by
    refine ⟨fun q => pointTensorOfReadout E J g q 1 (src x q), (unitRead x _).mpr ?_⟩
    exact Filter.Eventually.of_forall fun q => readout_pointTensor E J g q 1 (src x q)
  have zeroRead (v : Core) (q : M) :
      CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) v.val.val 0 q =
        R q (v.val.val q) := by
    have he : CovariantSobolev.jetAt ad g D.val v.val.val 0 q =
        fun x => v.val.val q x := by
      funext x
      simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self]
      rfl
    apply PiLp.ext
    intro i
    simp only [CovariantSobolev.weightedJet, he, R, originalTensorReadout_full_value, one_mul]
    rfl
  let X := ASDLinearization.SourceSpace μ m
  have carrier : (P : Set X) = closure (Set.range jet) :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m
  let place (v : Core) : P := ⟨jet v, by
    have h : jet v ∈ closure (Set.range jet) := subset_closure (Set.mem_range_self v)
    rw [← carrier] at h
    exact h⟩
  have physical (v : Core) : PhysOne (place v) v.val.val := by
    apply (unitRead _ _).mpr
    have hrepr : ⇑(src (place v)) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) v.val.val 0 :=
      (v.val.property.2 0).coeFn_toLp
    filter_upwards [hrepr] with q hq
    exact (zeroRead v q).symm.trans hq.symm
  have dense : DenseRange place := by
    intro x
    apply closure_subtype.mpr
    have imageEq : ((Subtype.val : P → X) '' Set.range place) = Set.range jet := by
      ext y
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨place v, Set.mem_range_self v, rfl⟩
    rw [imageEq, ← carrier]
    exact x.property
  intro p
  obtain ⟨w, hw⟩ := supply p
  have eqOn : Set.range place ⊆ {z : P | B p z = C p z} := by
    rintro _ ⟨v, rfl⟩
    exact hsame p (place v) w hw v rfl (physical v)
  have closed : IsClosed {z : P | B p z = C p z} :=
    isClosed_eq (B p).continuous (C p).continuous
  have hcol : B p = C p := by
    apply ContinuousLinearMap.ext
    intro z
    exact closure_minimal eqOn closed (dense z)
  rw [hcol]
  exact ⟨hcompact p, hzero p⟩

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
  let _Tan := TangentSpace (𝓡 4) (M := M);
  let Y := ASDLinearization.TargetSpace μ m;
  let _Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let _jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let _var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let _Phys := fun (p : ℕ) (u : Sob p) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D p (m-1) φ u a;
  let U := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S 1 (m-1);
  let _enc := fun (x : U) =>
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
    (∀ q : M, 0 < φ q) →
    ∀ (Aall : Q →L[ℝ] L2) (B : P →L[ℝ] P →L[ℝ] Q), Function.Injective Aall →
      (∀ y : Q, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : P) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : WithLp 2 (J0 × J2))
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
    ∀ p : P, IsCompactOperator (B p : P → Q) ∧
      ∀ z : P, (WithLp.ofLp (B p z).val).1 = 0 := every_actual_physical_bracket_column_is_compact.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualPhysicalBracketColumnIsCompact
