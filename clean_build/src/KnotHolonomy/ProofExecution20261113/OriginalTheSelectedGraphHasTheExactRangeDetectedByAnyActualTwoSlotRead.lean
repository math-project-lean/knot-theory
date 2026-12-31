import KnotHolonomy.ProofExecution20261113.OriginalOneWeightedZeroJetFixesBothActualGraphCarriersAndTheirCompression

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames

set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedGraphHasTheExactRangeDetectedByAnyActualTwoSlotRead

universe u

theorem the_selected_graph_has_the_exact_range_detected_by_any_actual_two_slot_read :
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
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m))
    (IY : Y ≃L[ℝ] TY₁)
    (value : SX₁ →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (SXm : Set (XT m)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : SX₁, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    ∃ a : ASDAdjoint.CovariantTensor E 1,
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 (m-1) (fun _ => 1) A.val a ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 m φ aHigher a ∧
      (∀ t : ASDAdjoint.CovariantTensor E 1,
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
          1 (m-1) (fun _ => 1) A.val t → ∀ᵐ q ∂μ, a q = t q) ∧
    ∃ (Q : SX₁ →L[ℝ] Y) (Pam : SXm →L[ℝ] TYm) (iX : SXm →L[ℝ] SX₁),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp Q) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm Pam ∧
      (∀ x : SXm, (iX x : XT 1) = lowX (x : XT m)) ∧
      Function.Injective iX ∧ (Pam.ker.map iX.toLinearMap = Q.ker) ∧
      Q.IsFredholm ∧ Pam.IsFredholm ∧ Pam.index = Q.index ∧
      ASDLinearization.IndexRelation E J S.atlas g μ S.reference D m φ a Q.index ∧
      ∀ Aall : TYm →L[ℝ] Y,
        (∀ z : TYm, ∀ᵐ p ∂μ, targetFrame p (Aall z p) =
          WithLp.toLp 2 ((WithLp.ofLp (z : YT m)).1 0 p,
            (WithLp.ofLp (z : YT m)).2 0 p)) →
        Function.Injective Aall ∧ DenseRange Aall ∧ Aall.comp Pam = Q.comp iX ∧
        (Pam.range = Q.range.comap Aall.toLinearMap) ∧
        ∀ y : TYm, y ∈ Pam.range ↔
          ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (πTest : Y →L[ℝ] W),
            (∀ x, πTest (Q x) = 0) → πTest (Aall y) = 0 := by
  intro K disk ν omega S A hGeom hFrame hFlat hRegular
    isR hν zEnd ηEnd EndK EndH EndT hSpectral
    P μ g E D J φ m XT YT lowX
    aHigher hZero F N H Y J0 J2 signedR hSigned hφ endRegion r hOpen hSignedAt hDisjoint hEnd hR
    SX₁ TY₁ SXm TYm IY value sourceIndex targetFrame
    hSX₁ hTY₁ hSXm hTYm hInj hValue hTarget
  let _ : MeasurableSpace P := borel P
  obtain ⟨a, ha, haw, hUnique, Q, Pam, iX, iY, hPa, hPam, hLow, _, hRead,
      hiX, hiY, hdense, hSquare, hKer, hRange, hQ, hFred, hIndex, hRel⟩ :=
    OriginalOneWeightedZeroJetFixesBothActualGraphCarriersAndTheirCompression.one_weighted_zero_jet_fixes_both_actual_graph_carriers_and_their_compression.{u}
      S A hGeom hFrame hFlat hRegular hν zEnd ηEnd hSpectral
      aHigher hZero signedR hSigned hφ endRegion r hOpen hSignedAt hDisjoint hEnd hR
      SX₁ TY₁ SXm TYm IY value sourceIndex targetFrame hSX₁ hTY₁ hSXm hTYm hInj hValue hTarget
  refine ⟨a, ha, haw, hUnique, Q, Pam, iX, hPa, hPam, hLow, hiX, hKer, hQ,
    hFred, hIndex, hRel, ?_⟩
  intro Aall hA
  have heq : Aall = iY := ContinuousLinearMap.ext (hRead Aall hA)
  subst Aall
  refine ⟨hiY, hdense, hSquare, hRange, ?_⟩
  intro y
  rw [hRange]
  change iY y ∈ Q.range ↔ _
  constructor
  · rintro ⟨x, hx⟩ W _ _ πTest hπTest
    rw [← hx]
    exact hπTest x
  · intro h
    let _ : IsClosed (Q.range : Set Y) := hQ.isClosed_range
    have hzero : ∀ v : Y, Q.range.mkQL v = 0 ↔ v ∈ Q.range := by
      intro v
      rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hzero _).mp (h (Y ⧸ Q.range) Q.range.mkQL (fun x => (hzero _).mpr ⟨x, rfl⟩))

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
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m))
    (IY : Y ≃L[ℝ] TY₁)
    (value : SX₁ →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (SXm : Set (XT m)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : SX₁, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    ∃ a : ASDAdjoint.CovariantTensor E 1,
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 (m-1) (fun _ => 1) A.val a ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 m φ aHigher a ∧
      (∀ t : ASDAdjoint.CovariantTensor E 1,
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
          1 (m-1) (fun _ => 1) A.val t → ∀ᵐ q ∂μ, a q = t q) ∧
    ∃ (Q : SX₁ →L[ℝ] Y) (Pam : SXm →L[ℝ] TYm) (iX : SXm →L[ℝ] SX₁),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp Q) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm Pam ∧
      (∀ x : SXm, (iX x : XT 1) = lowX (x : XT m)) ∧
      Function.Injective iX ∧ (Pam.ker.map iX.toLinearMap = Q.ker) ∧
      Q.IsFredholm ∧ Pam.IsFredholm ∧ Pam.index = Q.index ∧
      ASDLinearization.IndexRelation E J S.atlas g μ S.reference D m φ a Q.index ∧
      ∀ Aall : TYm →L[ℝ] Y,
        (∀ z : TYm, ∀ᵐ p ∂μ, targetFrame p (Aall z p) =
          WithLp.toLp 2 ((WithLp.ofLp (z : YT m)).1 0 p,
            (WithLp.ofLp (z : YT m)).2 0 p)) →
        Function.Injective Aall ∧ DenseRange Aall ∧ Aall.comp Pam = Q.comp iX ∧
        (Pam.range = Q.range.comap Aall.toLinearMap) ∧
        ∀ y : TYm, y ∈ Pam.range ↔
          ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (πTest : Y →L[ℝ] W),
            (∀ x, πTest (Q x) = 0) → πTest (Aall y) = 0 := the_selected_graph_has_the_exact_range_detected_by_any_actual_two_slot_read.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedGraphHasTheExactRangeDetectedByAnyActualTwoSlotRead
