import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTheUnperturbedGraphRetainsTheMeasuredLowSlotsOnBothCarriers

universe u v

theorem the_unperturbed_graph_retains_the_measured_low_slots_on_both_carriers :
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
  ∀ (a : ASDAdjoint.CovariantTensor E 1),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 (m-1) (fun _ => 1) A.val a →
  ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 m φ aHigher a →
  ∀ (X Xm Ym : Type v)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Xm] [InnerProductSpace ℝ Xm] [CompleteSpace Xm]
    [NormedAddCommGroup Ym] [InnerProductSpace ℝ Ym] [CompleteSpace Ym],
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
    (IX : X ≃L[ℝ] SX₁) (IY : Y ≃L[ℝ] TY₁)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (value : X →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (SXm : Set (XT m)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : X, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    (∀ (k : ℕ) (_hk : 1 ≤ k), k < m →
      ∃ SXk : Submodule ℝ (XT k),
        (SXk : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D k ∧
        (0 : YT (k + 1)) ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1)) →
    ∃ (Q : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym) (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp (Q.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm
        (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
      (∀ x : Xm, (IX (iX x) : XT 1) = lowX (IXm x : XT m)) ∧
      (∀ y : Ym, (IY (iY y) : YT 1) = lowY (IYm y : YT m)) ∧
      Function.Injective iX ∧ Function.Injective iY ∧ DenseRange iY ∧
      iY.comp Pam = Q.comp iX ∧
      (Pam.ker.map iX.toLinearMap = Q.ker) ∧
      (Pam.range = Q.range.comap iY.toLinearMap) ∧
      Q.IsFredholm ∧ Pam.IsFredholm ∧ Pam.index = Q.index ∧
      ASDLinearization.IndexRelation E J S.atlas g μ S.reference D m φ a Q.index := by
  intro K disk ν omega S A hGeom hFrame hFlat hRegular
    isR hν zEnd ηEnd EndK EndH EndT hSpectral
    P μ g E D J φ m XT YT lowX lowY
    a ha aHigher haHigher X Xm Ym _ _ _ _ _ _ _ _ _
    F N H Y J0 J2 signedR hSigned hφ endRegion r hOpen hSignedAt hDisjoint hEnd hR
    SX₁ TY₁ SXm TYm IX IY IXm IYm value sourceIndex targetFrame
    hSX₁ hTY₁ hSXm hTYm hInj hValue hTarget hLower
  let _ : MeasurableSpace P := borel P
  have hIYzero : (IY (0 : Y) : YT 1) = 0 :=
    congrArg (fun f : TY₁ => (f : YT 1)) IY.toContinuousLinearMap.map_zero
  have hIYmzero : (IYm (0 : Ym) : YT m) = 0 :=
    congrArg (fun f : TYm => (f : YT m)) IYm.toContinuousLinearMap.map_zero
  have hZeroFunction {ι : Type} {Z : ι → Type} [∀ j, Zero (Z j)] :
      (fun j : ι => (0 : Z j)) = 0 := by
    funext j
    simp only [Pi.zero_apply]
  have hOutput :=
    OriginalASDMeasuredRegularSourceFredholm.regular_source_asd_weak_graph_supplies_the_same_higher_range_and_fredholm_index.{u,v}
      S hFrame A hGeom hFlat isR trivial hRegular
      hν zEnd ηEnd hSpectral a ha aHigher haHigher X Xm Ym
      (0 : Measure ℝ) (∅ : Set P) (∅ : Set P) (fun _ _ p => p)
      (fun _ _ _ => 0) 0 0 0
      MeasurableSet.empty MeasurableSet.empty (by simp) (by simp) (by infer_instance)
      1 1 (fun _ => 0) (fun _ => 0) zero_lt_one zero_lt_one
      (by simp) (by simp) (by simp) (by simp)
      (fun _ => measurable_snd) (fun _ => aestronglyMeasurable_const)
      (by simp) (by simp)
      signedR (fun _ => 0) hSigned tendsto_const_nhds (by simp)
      hφ endRegion r hOpen hSignedAt hDisjoint hEnd hR
      SX₁ TY₁ SXm TYm IX IY IXm IYm value sourceIndex targetFrame
      hSX₁ hTY₁ hSXm hTYm hInj hValue hTarget (by
      intro k hk hkm
      obtain ⟨SXk, hSXk, hZero⟩ := hLower k hk hkm
      refine ⟨SXk, hSXk, 0, 0, ?_, ?_⟩
      · intro z
        simpa only [zero_apply] using And.intro hZero hZero
      · intro z w _
        refine ⟨?_, 0, ?_, ?_⟩
        · simp only [zero_apply, hIYzero]
          simp
          exact ⟨hZeroFunction, hZeroFunction⟩
        · simp only [zero_apply, hIYzero]
          simp
          exact ⟨hZeroFunction, hZeroFunction⟩
        · filter_upwards [Lp.coeFn_zero N 2 μ] with p hp
          simpa only [Set.mem_empty_iff_false, ite_false, tsum_zero, Pi.zero_apply] using hp) (by
      intro x
      simp) (by
      intro x w _
      refine ⟨?_, 0, ?_, ?_⟩
      · simp only [zero_apply, hIYzero]
        simp
        exact ⟨hZeroFunction, hZeroFunction⟩
      · simp only [zero_apply, hIYzero]
        simp
        exact ⟨hZeroFunction, hZeroFunction⟩
      · filter_upwards [Lp.coeFn_zero N 2 μ] with p hp
        simpa only [Set.mem_empty_iff_false, ite_false, tsum_zero, Pi.zero_apply] using hp)
  obtain ⟨_, _, _, _, _, _, _, _, _, Pa, Pam, _, hPa, hPam, hCore⟩ := hOutput
  obtain ⟨_, _, _, _, _, _, _, Omega, _, hOmega, _, hCompact⟩ := hCore
  obtain ⟨_, _, Tmh, hTmh, hLocal⟩ := hCompact
  have hOmegaZero (j : ℕ) : Omega j = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [zero_apply]
    apply Lp.ext
    have hRead : (fun p : P => Omega j x p) =ᵐ[μ] (fun _ => (0 : N)) := by
      simpa only [Set.mem_empty_iff_false, ite_false] using hOmega j x
    exact hRead.trans (Lp.coeFn_zero N 2 μ).symm
  have hTmhZero : Tmh = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply IYm.injective
    apply Subtype.ext
    simpa only [zero_apply, hIYmzero, add_zero] using hTmh x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hLocalSpaces⟩ := hLocal
  obtain ⟨_, _, _, _, _, _, hLocalOperators⟩ := hLocalSpaces
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hParametrix⟩ := hLocalOperators
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAfterPartition⟩ := hParametrix
  obtain ⟨_, _, _, _, _, _, _, hQ, hWeighted⟩ := hAfterPartition
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHigher⟩ := hWeighted
  obtain ⟨iX, iY, hiX, hiY, hx, hy, hd, hComm, _, hKer, hRange, hQm, hIndex, _⟩ := hHigher
  simp only [ContinuousLinearMap.zero_comp, hOmegaZero, tsum_zero, hTmhZero, add_zero]
    at hQ hComm hKer hRange hQm hIndex
  refine ⟨Pa, Pam, iX, iY, hPa, hPam, hiX, hiY, hx, hy, hd,
    hComm, hKer, hRange, hQ, hQm, hIndex, ?_⟩
  refine ⟨SXm, TYm, IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap),
    hPam, IYm.isFredholm.comp (hQm.comp IXm.symm.isFredholm), ?_⟩
  rw [IYm.isFredholm.index_comp (hQm.comp IXm.symm.isFredholm),
    hQm.index_comp IXm.symm.isFredholm,
    show IYm.toContinuousLinearMap.index = 0 from LinearMap.index_of_bijective IYm.bijective,
    show IXm.symm.toContinuousLinearMap.index = 0 from LinearMap.index_of_bijective IXm.symm.bijective,
    zero_add, add_zero, hIndex]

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
  ∀ (a : ASDAdjoint.CovariantTensor E 1),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 (m-1) (fun _ => 1) A.val a →
  ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 m φ aHigher a →
  ∀ (X Xm Ym : Type v)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Xm] [InnerProductSpace ℝ Xm] [CompleteSpace Xm]
    [NormedAddCommGroup Ym] [InnerProductSpace ℝ Ym] [CompleteSpace Ym],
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
    (IX : X ≃L[ℝ] SX₁) (IY : Y ≃L[ℝ] TY₁)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (value : X →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (SXm : Set (XT m)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : X, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    (∀ (k : ℕ) (_hk : 1 ≤ k), k < m →
      ∃ SXk : Submodule ℝ (XT k),
        (SXk : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D k ∧
        (0 : YT (k + 1)) ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1)) →
    ∃ (Q : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym) (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp (Q.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm
        (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
      (∀ x : Xm, (IX (iX x) : XT 1) = lowX (IXm x : XT m)) ∧
      (∀ y : Ym, (IY (iY y) : YT 1) = lowY (IYm y : YT m)) ∧
      Function.Injective iX ∧ Function.Injective iY ∧ DenseRange iY ∧
      iY.comp Pam = Q.comp iX ∧
      (Pam.ker.map iX.toLinearMap = Q.ker) ∧
      (Pam.range = Q.range.comap iY.toLinearMap) ∧
      Q.IsFredholm ∧ Pam.IsFredholm ∧ Pam.index = Q.index ∧
      ASDLinearization.IndexRelation E J S.atlas g μ S.reference D m φ a Q.index := the_unperturbed_graph_retains_the_measured_low_slots_on_both_carriers.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheUnperturbedGraphRetainsTheMeasuredLowSlotsOnBothCarriers
