import KnotHolonomy.ProofExecution20261113.OriginalTheGraphCompressionIsTheIdenticalHighTwoSlotRead
import KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroJetHasItsExactPhysicalRepresentative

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneWeightedZeroJetFixesBothActualGraphCarriersAndTheirCompression

universe u

set_option maxHeartbeats 2000000 in
private theorem selectedPhysicalPair :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (A : S.Solution),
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
  ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m),
    (∀ᵐ q ∂μ,
      ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val D 1 (m-1) A.val q =
        φ q • ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val D 1 m aHigher q) →
    ∃ a : ASDAdjoint.CovariantTensor E 1,
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 (m-1) (fun _ => 1) A.val a ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 m φ aHigher a ∧
      (∀ t : ASDAdjoint.CovariantTensor E 1,
        ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
          1 (m-1) (fun _ => 1) A.val t → ∀ᵐ q ∂μ, a q = t q) := by
  intro K disk ν omega S A P μ g E D J φ m aHigher hZero
  let _ : MeasurableSpace P := borel P
  have hJet :=
    OriginalASDZeroJetHasItsExactPhysicalRepresentative.the_original_asd_zero_jet_has_its_exact_physical_representative.{u} S
  obtain ⟨a, hPhys⟩ :=
    (hJet.2.2 (m - 1) m (fun _ => 1) φ A.val aHigher).2
      (hZero.mono fun q hq =>
        (one_smul ℝ (ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val D
          1 (m-1) A.val q)).trans hq)
  refine ⟨a, hPhys.1, hPhys.2, ?_⟩
  obtain ⟨_, hb⟩ := hJet.2.1 A.val
  intro t ht
  exact ((hb.2 a hPhys.1).and (hb.2 t ht)).mono fun _ h => h.1.symm.trans h.2

set_option maxHeartbeats 2000000 in
private theorem completeOnEqualCarrier
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U W : Submodule ℝ V} (e : U = W) (h : CompleteSpace ↥W) : CompleteSpace ↥U := by
  subst W
  exact h

set_option maxHeartbeats 2000000 in
private theorem selectedCompleteAndLower :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference;
  let D := S.nativeAdjoint;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  (∀ (k : ℕ) (SX : Submodule ℝ (XT k)) (TY : Submodule ℝ (YT k)),
    (SX : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
    (TY : Set (YT k)) = ASDLinearization.TargetSet E J S.atlas g μ A D k →
    CompleteSpace ↥SX ∧ CompleteSpace ↥TY) ∧
  (∀ (m k : ℕ) (_hk : 1 ≤ k), k < m →
    ∃ SXk : Submodule ℝ (XT k),
      (SXk : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ A D k ∧
      (0 : YT (k + 1)) ∈ ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1)) := by
  intro K disk ν omega S G E J g μ A D XT YT
  have hClosed :=
    OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers.the_original_asd_source_and_self_dual_target_have_their_exact_closed_carriers.{u} S
  refine ⟨?_, hClosed.2⟩
  intro k SX TY hSX hTY
  obtain ⟨_, _, h⟩ := hClosed.1 k
  have c := h.2.2.2.2.2.2
  have e := c.2.2 SX TY hSX hTY
  exact ⟨completeOnEqualCarrier e.1 c.1, completeOnEqualCarrier e.2 c.2.1⟩

set_option maxHeartbeats 2000000 in
private theorem specializeGraphOnCarriers
    {U V W Z H Y : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (SX₁ : Submodule ℝ U) (SXm : Submodule ℝ V) (TYm : Submodule ℝ W)
    [CompleteSpace ↥SX₁] [CompleteSpace ↥SXm] [CompleteSpace ↥TYm]
    (IY : Y ≃L[ℝ] Z) (value : SX₁ →L[ℝ] H)
    (read : SX₁ → H → Prop) (test : (TYm →L[ℝ] Y) → Prop)
    (rowX : SX₁ → SXm → Prop) (rowY : Y → TYm → Prop)
    (R : (SX₁ →L[ℝ] Z) → Prop) (T : (SXm →L[ℝ] TYm) → Prop) (idx : ℤ → Prop)
    (hinj : Function.Injective value) (hread : ∀ x : SX₁, read x (value x))
    (graph : ∀ (X Xm Ym : Type)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Xm] [InnerProductSpace ℝ Xm] [CompleteSpace Xm]
      [NormedAddCommGroup Ym] [InnerProductSpace ℝ Ym] [CompleteSpace Ym]
      (IX : X ≃L[ℝ] SX₁) (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
      (v : X →L[ℝ] H), Function.Injective v → (∀ x : X, read (IX x) (v x)) →
      ∃ (Q : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym) (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y),
        R (IY.toContinuousLinearMap.comp (Q.comp IX.symm.toContinuousLinearMap)) ∧
        T (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
        (∀ x : Xm, rowX (IX (iX x)) (IXm x)) ∧
        (∀ y : Ym, rowY (iY y) (IYm y)) ∧
        (∀ Aall : TYm →L[ℝ] Y, test Aall → ∀ y : Ym, Aall (IYm y) = iY y) ∧
        Function.Injective iX ∧ Function.Injective iY ∧ DenseRange iY ∧
        iY.comp Pam = Q.comp iX ∧
        (Pam.ker.map iX.toLinearMap = Q.ker) ∧
        (Pam.range = Q.range.comap iY.toLinearMap) ∧
        Q.IsFredholm ∧ Pam.IsFredholm ∧ Pam.index = Q.index ∧ idx Q.index) :
    ∃ (Q : SX₁ →L[ℝ] Y) (Pam : SXm →L[ℝ] TYm) (iX : SXm →L[ℝ] SX₁) (iY : TYm →L[ℝ] Y),
      R (IY.toContinuousLinearMap.comp Q) ∧ T Pam ∧
      (∀ x : SXm, rowX (iX x) x) ∧
      (∀ y : TYm, rowY (iY y) y) ∧
      (∀ Aall : TYm →L[ℝ] Y, test Aall → ∀ y : TYm, Aall y = iY y) ∧
      Function.Injective iX ∧ Function.Injective iY ∧ DenseRange iY ∧
      iY.comp Pam = Q.comp iX ∧
      (Pam.ker.map iX.toLinearMap = Q.ker) ∧
      (Pam.range = Q.range.comap iY.toLinearMap) ∧
      Q.IsFredholm ∧ Pam.IsFredholm ∧ Pam.index = Q.index ∧ idx Q.index := by
  exact graph ↥SX₁ ↥SXm ↥TYm
    (ContinuousLinearEquiv.refl ℝ ↥SX₁)
    (ContinuousLinearEquiv.refl ℝ ↥SXm)
    (ContinuousLinearEquiv.refl ℝ ↥TYm) value hinj hread

set_option maxHeartbeats 2400000 in
theorem one_weighted_zero_jet_fixes_both_actual_graph_carriers_and_their_compression :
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
  let lowY (y : YT m) : YT 1 :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)),
       WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)));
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
    ∃ (Q : SX₁ →L[ℝ] Y) (Pam : SXm →L[ℝ] TYm) (iX : SXm →L[ℝ] SX₁) (iY : TYm →L[ℝ] Y),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp Q) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm Pam ∧
      (∀ x : SXm, (iX x : XT 1) = lowX (x : XT m)) ∧
      (∀ y : TYm, (IY (iY y) : YT 1) = lowY (y : YT m)) ∧
      (∀ Aall : TYm →L[ℝ] Y,
        (∀ z : TYm, ∀ᵐ p ∂μ, targetFrame p (Aall z p) =
          WithLp.toLp 2 ((WithLp.ofLp (z : YT m)).1 0 p,
            (WithLp.ofLp (z : YT m)).2 0 p)) →
        ∀ y : TYm, Aall y = iY y) ∧
      Function.Injective iX ∧ Function.Injective iY ∧ DenseRange iY ∧
      iY.comp Pam = Q.comp iX ∧
      (Pam.ker.map iX.toLinearMap = Q.ker) ∧
      (Pam.range = Q.range.comap iY.toLinearMap) ∧
      Q.IsFredholm ∧ Pam.IsFredholm ∧ Pam.index = Q.index ∧
      ASDLinearization.IndexRelation E J S.atlas g μ S.reference D m φ a Q.index := by
  intro K disk ν omega S A hGeom hFrame hFlat hRegular
    isR hν zEnd ηEnd EndK EndH EndT hSpectral
    P μ g E D J φ m XT YT lowX lowY
    aHigher hZero F N H Y J0 J2 signedR hSigned hφ endRegion r hOpen hSignedAt hDisjoint hEnd hR
    SX₁ TY₁ SXm TYm IY value sourceIndex targetFrame
    hSX₁ hTY₁ hSXm hTYm hInj hValue hTarget
  let _ : MeasurableSpace P := borel P
  obtain ⟨a, ha, haw, hu⟩ := selectedPhysicalPair.{u} S A aHigher hZero
  refine ⟨a, ha, haw, hu, ?_⟩
  have hc := selectedCompleteAndLower.{u} S
  have cm := hc.1 m SXm TYm hSXm hTYm
  let _ : CompleteSpace ↥SX₁ := (hc.1 1 SX₁ TY₁ hSX₁ hTY₁).1
  let _ : CompleteSpace ↥SXm := cm.1
  let _ : CompleteSpace ↥TYm := cm.2
  refine specializeGraphOnCarriers (U := XT 1) (V := XT m) (W := YT m)
    (Z := ↥TY₁) (H := H) (Y := Y) SX₁ SXm TYm IY value
    (fun x v => (fun p : P => v p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((x : XT 1) 0 p) (sourceIndex.symm j)) : F))
    (fun Aall => ∀ z : TYm, ∀ᵐ p ∂μ, targetFrame p (Aall z p) =
      WithLp.toLp 2 ((WithLp.ofLp (z : YT m)).1 0 p, (WithLp.ofLp (z : YT m)).2 0 p))
    (fun v x => (v : XT 1) = lowX (x : XT m))
    (fun v y => (IY v : YT 1) = lowY (y : YT m))
    (ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁)
    (ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm)
    (ASDLinearization.IndexRelation E J S.atlas g μ S.reference D m φ a)
    hInj hValue ?_
  intro X Xm Ym _ _ _ _ _ _ _ _ _ IX IXm IYm v hv hr
  exact OriginalTheGraphCompressionIsTheIdenticalHighTwoSlotRead.the_graph_compression_is_the_identical_high_two_slot_read.{u,0}
    S A hGeom hFrame hFlat hRegular hν zEnd ηEnd hSpectral
    a ha aHigher haw X Xm Ym signedR hSigned hφ endRegion r
    hOpen hSignedAt hDisjoint hEnd hR SX₁ TY₁ SXm TYm IX IY IXm IYm
    v sourceIndex targetFrame hSX₁ hTY₁ hSXm hTYm hv hr hTarget (hc.2 m)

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
  let lowY (y : YT m) : YT 1 :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)),
       WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)));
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
    ∃ (Q : SX₁ →L[ℝ] Y) (Pam : SXm →L[ℝ] TYm) (iX : SXm →L[ℝ] SX₁) (iY : TYm →L[ℝ] Y),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp Q) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm Pam ∧
      (∀ x : SXm, (iX x : XT 1) = lowX (x : XT m)) ∧
      (∀ y : TYm, (IY (iY y) : YT 1) = lowY (y : YT m)) ∧
      (∀ Aall : TYm →L[ℝ] Y,
        (∀ z : TYm, ∀ᵐ p ∂μ, targetFrame p (Aall z p) =
          WithLp.toLp 2 ((WithLp.ofLp (z : YT m)).1 0 p,
            (WithLp.ofLp (z : YT m)).2 0 p)) →
        ∀ y : TYm, Aall y = iY y) ∧
      Function.Injective iX ∧ Function.Injective iY ∧ DenseRange iY ∧
      iY.comp Pam = Q.comp iX ∧
      (Pam.ker.map iX.toLinearMap = Q.ker) ∧
      (Pam.range = Q.range.comap iY.toLinearMap) ∧
      Q.IsFredholm ∧ Pam.IsFredholm ∧ Pam.index = Q.index ∧
      ASDLinearization.IndexRelation E J S.atlas g μ S.reference D m φ a Q.index := one_weighted_zero_jet_fixes_both_actual_graph_carriers_and_their_compression.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneWeightedZeroJetFixesBothActualGraphCarriersAndTheirCompression
