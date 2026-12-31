import KnotHolonomy.ProofExecution20261113.OriginalTheOneActualHigherBracketReturnsToItsOwnFaithfulTarget
import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedGraphHasTheExactRangeDetectedByAnyActualTwoSlotRead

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
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualGraphAndThePolarizedBracketHaveTheSameHighTarget

universe u

private theorem recoverLowMap {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃L[ℝ] Z) (Q : X →L[ℝ] Y) :
    e.symm.toContinuousLinearMap.comp (e.toContinuousLinearMap.comp Q) = Q := by
  apply ContinuousLinearMap.ext
  intro x
  exact e.symm_apply_apply (Q x)

theorem one_actual_graph_and_the_polarized_bracket_have_the_same_high_target :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (A : S.Solution) (hGeom : S.GeometryConditions),
    ActualSourceFrameReads S → S.BoundaryIsFlat →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let isR : Bool → Prop := fun _ => True;
  ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
    (isR e → S.delta e < ηEnd e / 2)) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let g := S.metricData.metric;
  let E := S.bundle;
  let D := S.nativeAdjoint;
  let J := S.adjoint;
  let φ := S.weight;
  let m := S.order;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let lowX (x : XT m) : XT 1 :=
    WithLp.toLp 2 (fun j : Fin (1 + 1) =>
      x (Fin.castLE (by
        have h := hGeom.order_admissible
        change 1 + 1 ≤ S.order + 1
        omega : 1 + 1 ≤ m + 1) j));
  ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m),
    (∀ᵐ q ∂μ,
      ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val D 1 (m-1) A.val q =
        φ q • ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val D 1 m aHigher q) →
  let F := EuclideanSpace ℝ (Fin 12);
  let N := EuclideanSpace ℝ (Fin 12);
  let H := Lp F 2 μ;
  let Y := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  ∀ (signedR : P → ℝ), Measurable signedR → (∀ p, 0 < φ p) →
  ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e, ∀ p ∈ endRegion e, signedR p = ASDGeometry.endTimeSign e * r e p) → Disjoint (endRegion false) (endRegion true) →
    (∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
  let SXm := originalNativeSobolevSubmodule S 1 m;
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (TYm : Submodule ℝ (YT m))
    (IY : Y ≃L[ℝ] TY₁)
    (value : SX₁ →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : SX₁, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
  ∀ (_q₀ : P) (Pref : SX₁ →L[ℝ] TY₁),
    ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ 0 SX₁ TY₁ Pref →
  ∀ Yplus : Submodule ℝ (YT (m+1)),
    (Yplus : Set (YT (m+1))) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D (m+1) →
  let enc := fun x : SXm =>
    (⟨x.val, by
      rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
      exact x.property⟩ : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m);
  let PhysOne := fun (x : SXm) (U : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 m (fun _ => 1) (enc x) U;
    ∃ a : ASDAdjoint.CovariantTensor E 1,
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 (m-1) (fun _ => 1) A.val a ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 m φ aHigher a ∧
      (∀ t : ASDAdjoint.CovariantTensor E 1,
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
          1 (m-1) (fun _ => 1) A.val t → ∀ᵐ q ∂μ, a q = t q) ∧
    ∃ (Pa : SX₁ →L[ℝ] TY₁) (T : SXm →L[ℝ] TYm)
      (Aall : TYm →L[ℝ] Y) (B : SXm →L[ℝ] SXm →L[ℝ] TYm),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁ Pa ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm T ∧
      (∀ y : TYm, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) ∧
          (∀ (p z : SXm) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) ∧
          Function.Injective Aall ∧
          (∀ x z, B x z = B z x) ∧
      let Q₀ := IY.symm.toContinuousLinearMap.comp Pa;
      Q₀.IsFredholm ∧ T.range = Q₀.range.comap Aall.toLinearMap ∧
      T.IsFredholm ∧ T.index = Q₀.index ∧
      ASDLinearization.IndexRelation E J S.atlas g μ S.reference D m φ a Q₀.index ∧
      ∃ iX : SXm →L[ℝ] SX₁,
        (∀ x : SXm, (iX x : XT 1) = lowX (x : XT m)) ∧
        Function.Injective iX ∧ T.ker.map iX.toLinearMap = Q₀.ker ∧
        DenseRange Aall ∧ Aall.comp T = Q₀.comp iX := by
  intro K disk ν omega S A hGeom hFrame hFlat hRegular
    isR hν zEnd ηEnd EndK EndH EndT hSpectral
    P μ g E D J φ m XT YT lowX
    aHigher hZero F N H Y J0 J2 signedR hSigned hφ endRegion r hOpen hSignedAt hDisjoint hEnd hR
    SXm SX₁ TY₁ TYm IY value sourceIndex targetFrame
    hSX₁ hTY₁ hTYm hInj hValue hTarget q₀ Pref hPref Yplus hYplus enc PhysOne
  let _ : MeasurableSpace P := borel P
  have hSXm : (SXm : Set (XT m)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m
  have hGraph :=
    OriginalTheSelectedGraphHasTheExactRangeDetectedByAnyActualTwoSlotRead.the_selected_graph_has_the_exact_range_detected_by_any_actual_two_slot_read.{u}
      S A hGeom hFrame hFlat hRegular hν zEnd ηEnd hSpectral
      aHigher hZero signedR hSigned hφ endRegion r hOpen hSignedAt hDisjoint hEnd hR
      SX₁ TY₁ SXm TYm IY value sourceIndex targetFrame hSX₁ hTY₁ hSXm hTYm hInj hValue hTarget
  refine Exists.elim hGraph (fun a ha => ?_)
  refine Exists.intro a (And.intro ha.1 (And.intro ha.2.1 (And.intro ha.2.2.1 ?_)))
  refine Exists.elim ha.2.2.2 (fun Q hT => ?_)
  refine Exists.elim hT (fun T hiX => ?_)
  refine Exists.elim hiX (fun iX hMaps => ?_)
  refine Exists.intro (IY.toContinuousLinearMap.comp Q) (Exists.intro T ?_)
  have hRef :=
    OriginalTheOneActualHigherBracketReturnsToItsOwnFaithfulTarget.the_one_actual_higher_bracket_returns_to_its_own_faithful_target.{u}
      S hGeom q₀ isR hRegular endRegion hOpen hEnd TY₁ hTY₁ IY targetFrame hTarget
      SX₁ Pref hPref hGeom.order_admissible TYm hTYm Yplus hYplus
  refine Exists.elim hRef (fun _ hC => ?_)
  refine Exists.elim hC (fun _ hM => ?_)
  refine Exists.elim hM (fun _ hData => ?_)
  refine Exists.elim hData.2.2.2 (fun _ hA => ?_)
  refine Exists.elim hA (fun Aall hRead => ?_)
  refine Exists.elim hRead.2.2.2.2.2 (fun B hB => ?_)
  refine Exists.intro Aall (Exists.intro B ?_)
  refine And.intro hMaps.1 (And.intro hMaps.2.1 ?_)
  refine And.intro hRead.2.2.2.1 (And.intro hB.2.2.2 ?_)
  refine And.intro hRead.2.1 (And.intro hB.2.1 ?_)
  intro Q₀
  have hRestore : Q₀ = Q := recoverLowMap IY Q
  rw [hRestore]
  have hLow := hMaps.2.2
  have hFred := hLow.2.2.2
  have hLink := hFred.2.2.2.2 Aall hRead.2.2.2.1
  exact ⟨hFred.1, hLink.2.2.2.1, hFred.2.1, hFred.2.2.1, hFred.2.2.2.1,
    iX, hLow.1, hLow.2.1, hLow.2.2.1, hLink.2.1, hLink.2.2.1⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (A : S.Solution) (hGeom : S.GeometryConditions),
    ActualSourceFrameReads S → S.BoundaryIsFlat →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let isR : Bool → Prop := fun _ => True;
  ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
    (isR e → S.delta e < ηEnd e / 2)) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let g := S.metricData.metric;
  let E := S.bundle;
  let D := S.nativeAdjoint;
  let J := S.adjoint;
  let φ := S.weight;
  let m := S.order;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let lowX (x : XT m) : XT 1 :=
    WithLp.toLp 2 (fun j : Fin (1 + 1) =>
      x (Fin.castLE (by
        have h := hGeom.order_admissible
        change 1 + 1 ≤ S.order + 1
        omega : 1 + 1 ≤ m + 1) j));
  ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m),
    (∀ᵐ q ∂μ,
      ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val D 1 (m-1) A.val q =
        φ q • ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val D 1 m aHigher q) →
  let F := EuclideanSpace ℝ (Fin 12);
  let N := EuclideanSpace ℝ (Fin 12);
  let H := Lp F 2 μ;
  let Y := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  ∀ (signedR : P → ℝ), Measurable signedR → (∀ p, 0 < φ p) →
  ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e, ∀ p ∈ endRegion e, signedR p = ASDGeometry.endTimeSign e * r e p) → Disjoint (endRegion false) (endRegion true) →
    (∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
  let SXm := originalNativeSobolevSubmodule S 1 m;
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (TYm : Submodule ℝ (YT m))
    (IY : Y ≃L[ℝ] TY₁)
    (value : SX₁ →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : SX₁, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
  ∀ (_q₀ : P) (Pref : SX₁ →L[ℝ] TY₁),
    ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ 0 SX₁ TY₁ Pref →
  ∀ Yplus : Submodule ℝ (YT (m+1)),
    (Yplus : Set (YT (m+1))) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D (m+1) →
  let enc := fun x : SXm =>
    (⟨x.val, by
      rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
      exact x.property⟩ : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m);
  let PhysOne := fun (x : SXm) (U : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 m (fun _ => 1) (enc x) U;
    ∃ a : ASDAdjoint.CovariantTensor E 1,
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 (m-1) (fun _ => 1) A.val a ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 m φ aHigher a ∧
      (∀ t : ASDAdjoint.CovariantTensor E 1,
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
          1 (m-1) (fun _ => 1) A.val t → ∀ᵐ q ∂μ, a q = t q) ∧
    ∃ (Pa : SX₁ →L[ℝ] TY₁) (T : SXm →L[ℝ] TYm)
      (Aall : TYm →L[ℝ] Y) (B : SXm →L[ℝ] SXm →L[ℝ] TYm),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁ Pa ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm T ∧
      (∀ y : TYm, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) ∧
          (∀ (p z : SXm) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) ∧
          Function.Injective Aall ∧
          (∀ x z, B x z = B z x) ∧
      let Q₀ := IY.symm.toContinuousLinearMap.comp Pa;
      Q₀.IsFredholm ∧ T.range = Q₀.range.comap Aall.toLinearMap ∧
      T.IsFredholm ∧ T.index = Q₀.index ∧
      ASDLinearization.IndexRelation E J S.atlas g μ S.reference D m φ a Q₀.index ∧
      ∃ iX : SXm →L[ℝ] SX₁,
        (∀ x : SXm, (iX x : XT 1) = lowX (x : XT m)) ∧
        Function.Injective iX ∧ T.ker.map iX.toLinearMap = Q₀.ker ∧
        DenseRange Aall ∧ Aall.comp T = Q₀.comp iX := one_actual_graph_and_the_polarized_bracket_have_the_same_high_target.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualGraphAndThePolarizedBracketHaveTheSameHighTarget
