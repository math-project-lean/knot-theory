import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisWeightHasAllItsExactNormalizedCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1503:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_fa37fef26e65_B1503_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

section Locality

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem covariant_germ_zero
    (A : CovariantDerivative (𝓡 n) F V) (σ : (x : M) → V x) {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, σ y = 0) : A σ x = 0 := by
  have hd₀ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) (Bundle.zeroSection F V) x :=
    Bundle.mdifferentiableAt_zeroSection (IB := 𝓡 n) ℝ V
  have hsec : (fun y => (⟨y,σ y⟩ : TotalSpace F V)) =ᶠ[𝓝 x] Bundle.zeroSection F V := by
    filter_upwards [hσ] with y hy
    change (⟨y,σ y⟩ : TotalSpace F V) = ⟨y,0⟩
    rw [hy]
  have hd := hd₀.congr_of_eventuallyEq hsec
  have ha := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hd₀
    (Filter.univ_mem : Set.univ ∈ 𝓝 x) hσ
  change A σ x = A (0 : (y : M) → V y) x at ha
  rw [ha,CovariantDerivative.zero,Pi.zero_apply]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem zero_iterated_step
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    {O : Set M} (hO : IsOpen O) (k : ℕ)
    (hk : ∀ (X : Fin (CovariantSobolev.tensorRank p k) →
      CovariantSobolev.VectorField (n := n) (M := M)) (x : M), x ∈ O →
        CovariantSobolev.iteratedCovariantJet F g A T k X x = 0)
    (X : Fin (CovariantSobolev.tensorRank p (k+1)) →
      CovariantSobolev.VectorField (n := n) (M := M)) (x : M) (hx : x ∈ O) :
    CovariantSobolev.iteratedCovariantJet F g A T (k+1) X x = 0 := by
  let Y := fun i : Fin (CovariantSobolev.tensorRank p k) => X i.succ
  let σ := CovariantSobolev.iteratedCovariantJet F g A T k Y
  have hσ : ∀ᶠ y in 𝓝 x, σ y = 0 :=
    Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => hk Y y hy
  have ha := covariant_germ_zero A σ hσ
  let z₀ : Fin (CovariantSobolev.tensorRank p (k+1)) := (0 : Fin (CovariantSobolev.tensorRank p k+1))
  change A σ x (X z₀ x) - (∑ i,
    CovariantSobolev.iteratedCovariantJet F g A T k
      (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X z₀))) x) = 0
  rw [ha,zero_apply,Finset.sum_eq_zero (fun _ _ => hk _ x hx),sub_zero]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem iterated_zero
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    {O : Set M} (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) :
    ∀ (k : ℕ) (X : Fin (CovariantSobolev.tensorRank p k) →
      CovariantSobolev.VectorField (n := n) (M := M)) (x : M), x ∈ O →
        CovariantSobolev.iteratedCovariantJet F g A T k X x = 0 := by
  intro k
  induction k with
  | zero =>
    intro X x hx
    simp [CovariantSobolev.iteratedCovariantJet,hT x hx]
  | succ k ih =>
    exact zero_iterated_step g A T hO k ih
end Locality

private theorem l2_energy {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure P} (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ q : P, ‖f q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq f,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let Time := Completion.PositiveTime;
  let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
  let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
  let Am := fun e m => em e '' {z : UnitS3 × Time | z.2.val ∈ A m};
  let Bm := fun e m => em e '' {z : UnitS3 × Time | z.2.val ∈ B m};
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ) (reducible : Bool → Prop),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Time)
      (hz : em e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e q, readTime e q = height q.val) →
    (∀ e, Continuous (readTime e)) →
    (∀ e, ∃ z : UnitS3 × Time, em e z ∉ Set.range (Completion.surfaceMap disk)) →
    (∀ e m, IsCompact (Am e m) ∧ IsOpen (Bm e m) ∧ Am e m ⊆ Bm e m) →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let physical := fun (v : Tensor) (q : P) => S.weight q • v q;
    let coeff := fun (v : Tensor) (j : ℕ) =>
      CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) v j;
    ∀ (k : ℕ) (X : Submodule ℝ (Jet k)), (X : Set (Jet k)) = Native k →
      Dense {x : X | ∃ (a : Core k) (H : ℝ),
        x.val = coreJet k a ∧
        (∀ q : P, q.val ∉ originalCompletionCompactBody disk H → a.val.val q = 0) ∧
        CovariantSobolev.SmoothTensor ad (physical a.val.val) ∧
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (physical a.val.val) ∧
        ∀ j : ℕ, MemLp (coeff (physical a.val.val) j) ∞ μ} := by
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad hGeom Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan
    μ Core Native Jet coreJet em height Time A B Am Bm region readTime reducible
    hOpen hDis hRegion hReadTime hContTime hOffPoint hStrips hRegular Tensor physical coeff k X hX
  let Good : Set X := {x | ∃ (a : Core k) (H : ℝ),
    x.val = coreJet k a ∧
    (∀ q : P, q.val ∉ originalCompletionCompactBody disk H → a.val.val q = 0) ∧
    CovariantSobolev.SmoothTensor ad (physical a.val.val) ∧
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (physical a.val.val) ∧
    ∀ j : ℕ, MemLp (coeff (physical a.val.val) j) ∞ μ}
  change Dense Good
  let Compact : Set X := {x | ∃ (a : Core k) (H : ℝ),
    x.val = coreJet k a ∧ (∀ q : P, q.val ∉ originalCompletionCompactBody disk H → a.val.val q = 0)}
  let slot (x : X) := x.val.ofLp (0 : Fin (k+1))
  let ofCore (a : Core k) : X :=
    ⟨coreJet k a,by
      change coreJet k a ∈ (X : Set (Jet k))
      rw [hX]
      exact subset_closure (mem_range_self a)⟩
  let Y (m : ℕ) : Submodule ℝ (Jet m) :=
    AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref 0 m
  have hY (m : ℕ) : (Y m : Set (Jet m)) = Native m :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref 0 m
  obtain ⟨restrict,hRestr,hRestrInj,_⟩ :=
    OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain.the_same_original_completed_scalar_jet_has_a_bounded_faithful_order_restriction
      S hGeom Y hY
  let toY (x : X) : Y k := ⟨x.val, by
    change x.val ∈ (Y k : Set (Jet k))
    rw [hY k,← hX]
    exact x.property⟩
  have hInj : Function.Injective slot := by
    intro x y hxy
    have hEq : restrict 0 k (Nat.zero_le k) (toY x) = restrict 0 k (Nat.zero_le k) (toY y) := by
      apply Subtype.ext
      apply PiLp.ext
      intro i
      obtain rfl : i = 0 := Fin.eq_zero i
      exact (hRestr 0 k (Nat.zero_le k) (toY x) 0).trans
        (hxy.trans (hRestr 0 k (Nat.zero_le k) (toY y) 0).symm)
    exact Subtype.ext (congrArg (fun a : Y k => a.val) (hRestrInj 0 k (Nat.zero_le k) hEq))
  have hCoreRead (a : Core k) : (slot (ofCore a) : P → _) =ᵐ[μ] coeff a.val.val 0 :=
    (a.val.property.2 (0 : Fin (k+1))).coeFn_toLp
  have coreEq (x : X) (a : Core k) (h : (slot x : P → _) =ᵐ[μ] coeff a.val.val 0) :
      x.val = coreJet k a :=
    congrArg Subtype.val (hInj (Lp.ext (h.trans (hCoreRead a).symm)))
  let Read (q : P) := CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj)
    ad g q ASDDomains.coefficientBasis
  have hReadZero (T : Tensor) (q : P) : coeff T 0 q = Read q (T q) := by
    apply WithLp.ofLp_injective 2
    funext i
    let b := ASDDomains.coefficientBasis
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val T 0 q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (T q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change T q _ = T q _
    exact congrArg (T q) (Subsingleton.elim _ _)
  have hScale (φ : P → ℝ) (T : Tensor) (q : P) :
      coeff (fun p => φ p • T p) 0 q = φ q • coeff T 0 q := by
    rw [hReadZero,hReadZero]
    exact map_smul (Read q) (φ q) (T q)
  have hAdd (T U : Tensor) (q : P) : coeff (T+U) 0 q = coeff T 0 q + coeff U 0 q := by
    rw [hReadZero,hReadZero,hReadZero]
    exact map_add (Read q) (T q) (U q)
  have hHeight (q : P) (H : ℝ) (hH : 0 ≤ H)
      (hq : q.val ∉ originalCompletionCompactBody disk H) : H < height q.val := by
    obtain ⟨e,z,ht,he⟩ := original_completion_outside_compact_body_on_original_open_end G H hH q hq
    have hh : height (em e z) = z.2.val := actualCompletedHeight_openEnd disk e z
    exact ht.trans_eq (hh.symm.trans (congrArg height he))
  have hCptMono {h H : ℝ} (hle : h ≤ H) :
      originalCompletionCompactBody disk h ⊆ originalCompletionCompactBody disk H := by
    apply Set.union_subset_union_right
    exact Set.image_mono (Set.prod_mono le_rfl (fun x hx => le_trans hx hle))
  have hMeas (T : Tensor) (hs : CovariantSobolev.SmoothTensor ad T) (j : ℕ) :
      AEStronglyMeasurable (coeff T j) μ := by
    let Value := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
    letI : MeasurableSpace Value := borel Value
    letI : BorelSpace Value := ⟨rfl⟩
    have h : @Measurable P Value (borel P) (borel Value) (coeff T j) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 T hs (fun _ => 1) measurable_const j
    exact h.aestronglyMeasurable
  have hCptJets (T : Tensor) (hs : CovariantSobolev.SmoothTensor ad T)
      (ho : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T) (H : ℝ)
      (hSupp : ∀ q : P, q.val ∉ originalCompletionCompactBody disk H → T q = 0) (j : ℕ) :
      MemLp (coeff T j) 2 μ ∧ MemLp (coeff T j) ∞ μ := by
    let C : Set P := {q | q.val ∈ originalCompletionCompactBody disk H}
    have hc : IsClosed C :=
      (original_completion_compact_body_isCompact disk H).isClosed.preimage
        (continuous_subtype_val : Continuous (Subtype.val : P → M))
    have hFinite : μ C < ⊤ :=
      OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume.the_actual_original_measure_is_finite_on_each_completed_compact_body
        S hGeom H
    obtain ⟨D,hD,hBound⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hGeom 0 T hs ho H j
    have hOut (q : P) (hq : q ∉ C) : coeff T j q = 0 := by
      apply WithLp.ofLp_injective 2
      funext i
      have hz : CovariantSobolev.jetAt ad g Dref.val T j q (fun l => CovariantSobolev.metricFrame g q (i.1 l)) = 0 :=
        iterated_zero g Dref.val T hc.isOpen_compl hSupp j _ q hq
      simp [coeff,CovariantSobolev.weightedJet,hz]
    have hPoint (q : P) : ‖coeff T j q‖ ≤ D := by
      by_cases hq : q ∈ C
      · exact (hBound q hq).1
      · rw [hOut q hq,norm_zero]
        exact hD.le
    have hInf := memLp_top_of_bound (hMeas T hs j) D (ae_of_all _ hPoint)
    have hTwo : MemLp (coeff T j) 2 (μ.restrict C) := by
      letI : IsFiniteMeasure (μ.restrict C) := ⟨by simpa only [Measure.restrict_apply_univ] using hFinite⟩
      exact MemLp.of_bound (hMeas T hs j).restrict D (ae_of_all _ hPoint)
    have hInd : C.indicator (coeff T j) = coeff T j := by
      funext q
      by_cases hq : q ∈ C
      · exact indicator_of_mem hq _
      · exact (indicator_of_notMem hq _).trans (hOut q hq).symm
    exact ⟨hInd ▸ (memLp_indicator_iff_restrict hc.measurableSet).mpr hTwo,hInf⟩
  let coreOf (T : Tensor) (hs : CovariantSobolev.SmoothTensor ad T)
      (ho : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T) (H : ℝ)
      (hSupp : ∀ q : P, q.val ∉ originalCompletionCompactBody disk H → T q = 0) : Core k :=
    ⟨⟨T,hs,fun i => (hCptJets T hs ho H hSupp i.val).1⟩,ho⟩
  let HasScalarLift (φ : P → ℝ) : Prop := ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s
    ∃ w : V → ℝ, ContDiffOn ℝ ∞ w (ASDGeometry.uniformizingSource G ν C.chart) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        w z.val = φ (ASDAdjoint.coverPoint ν C.chart z)
  have hProduct (φ : P → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
      (hLift : HasScalarLift φ) (T : Tensor) (hs : CovariantSobolev.SmoothTensor ad T)
      (ho : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T) :
      CovariantSobolev.SmoothTensor ad (fun q => φ q • T q) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (fun q => φ q • T q) := by
    let a := originalRealScalarTensor φ
    -- B1490 uses this exact rank-zero product in its higher-order rule.
    obtain ⟨c,hcs,hco,hVal,_⟩ :=
      OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule.the_actual_real_adjoint_tensor_product_has_native_smoothness_and_exact_first_leibniz_rule
        S hGeom 0 0 a T (original_real_scalar_tensor_smooth φ hφ) hs
    have he : c = (fun q : P => φ q • T q) := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      let z : Fin 0 → Tan q := 0
      have hv : (Fin.append z z : Fin 0 → Tan q) = v := by
        funext i
        exact Fin.elim0 i
      change c q v = φ q • T q v
      exact (congrArg (fun w : Fin 0 → Tan q => c q w) hv.symm).trans
        ((hVal q z z).trans (congrArg (fun w => φ q • T q w) (Subsingleton.elim z v)))
    have hco' : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 c := by
      apply hco _ ho
      intro s
      obtain ⟨w,hw,hwRead⟩ := hLift s
      let pack := (continuousMultilinearCurryFin0 ℝ V ℝ).symm
      refine ⟨fun x => pack (w x),pack.toContinuousLinearEquiv.contDiff.comp_contDiffOn hw,?_⟩
      intro z v
      exact hwRead z
    exact ⟨he ▸ hcs,he ▸ hco'⟩
  obtain ⟨_,hWeight,_,hWeightCovers⟩ :=
    OriginalASDFullAxisWeightHasAllItsExactNormalizedCovariantJets.the_same_positive_full_axis_weight_and_reciprocal_have_exact_normalized_covariant_jets
      S hGeom reducible hRegular
  have hWeightLift : HasScalarLift S.weight := by
    intro s
    obtain ⟨w,hs,hr,_⟩ := hWeightCovers s
    exact ⟨w,hs,hr⟩
  have hCompactGood : Compact ⊆ Good := by
    rintro x ⟨a,H,ha,hSpt⟩
    obtain ⟨hs,ho⟩ := hProduct S.weight hWeight hWeightLift a.val.val a.val.property.1 a.property
    have hP (q : P) (hq : q.val ∉ originalCompletionCompactBody disk H) :
        physical a.val.val q = 0 := by
      change S.weight q • a.val.val q = 0
      rw [hSpt q hq,smul_zero]
    exact ⟨a,H,ha,hSpt,hs,ho,fun j => (hCptJets (physical a.val.val) hs ho H hP j).2⟩
  run_tac liftM (recordBoundary "SAME_ACTUAL_AMBIENT_COMPACT_CORES_HAVE_ALL_PHYSICAL_JETS_BOUNDED")
  have hCompactAdd {x y : X} (hx : x ∈ Compact) (hy : y ∈ Compact) : x + y ∈ Compact := by
    obtain ⟨a,H,ha,hSa⟩ := hx
    obtain ⟨b,L,hb,hSb⟩ := hy
    let T := a.val.val + b.val.val
    have hTs : CovariantSobolev.SmoothTensor ad T := by
      intro q index
      apply ((a.val.property.1 q index).add (b.val.property.1 q index)).congr
      intro z hz
      exact ((trivializationAt ad Adj q).linear ℝ hz.2).1 _ _
    have hTo : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T := by
      intro s
      obtain ⟨f,hf,hfp,hfd⟩ := a.property s
      obtain ⟨l,hl,hlp,hld⟩ := b.property s
      refine ⟨f+l,hf.add hl,?_,?_⟩
      · intro z v
        simp only [T,Pi.add_apply,add_apply,map_add,hfp,hlp]
      · intro r z hz v
        simp only [Pi.add_apply,add_apply,map_add,hfd r z hz v,hld r z hz v]
    have hSupp (q : P) (hq : q.val ∉ originalCompletionCompactBody disk (max H L)) : T q = 0 := by
      change a.val.val q + b.val.val q = 0
      rw [hSa q (fun h => hq (hCptMono (le_max_left _ _) h)),
        hSb q (fun h => hq (hCptMono (le_max_right _ _) h)),zero_add]
    let c := coreOf T hTs hTo (max H L) hSupp
    have ha0 : slot x = slot (ofCore a) := congrArg (fun z : Jet k => z.ofLp (0 : Fin (k+1))) ha
    have hb0 : slot y = slot (ofCore b) := congrArg (fun z : Jet k => z.ofLp (0 : Fin (k+1))) hb
    refine ⟨c,max H L,coreEq _ c ?_,hSupp⟩
    change ((slot x + slot y : Lp _ 2 μ) : P → _) =ᵐ[μ] coeff T 0
    rw [ha0,hb0]
    filter_upwards [Lp.coeFn_add (slot (ofCore a)) (slot (ofCore b)),hCoreRead a,hCoreRead b]
      with q hadd har hbr
    exact hadd.trans ((congrArg₂ (· + ·) har hbr).trans (hAdd a.val.val b.val.val q).symm)
  obtain ⟨_,_,_,_,_,_,_,_,_,ends,body,_,_,_,_,_,hProfiles,hExterior,hPart,_,_,hOps⟩ :=
    OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.the_same_original_end_and_body_square_cutoffs_preserve_every_native_scalar_jet_domain
      S hGeom hAdj hTan
  obtain ⟨endCut,bodyCut,_,_,_,_,hOpPart,_,_,hOpsCore⟩ := hOps k X hX
  let bodySq := bodyCut.comp bodyCut
  let endSq := fun e => (endCut e).comp (endCut e)
  obtain ⟨_,ends64,_,cuts,_,_,_,hProfiles64,hExterior64,hLocal64,hPointSum,_,hOps64⟩ :=
    OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.the_actual_end_strip_cutoffs_give_uniform_supported_native_multipliers_at_every_order
      S hGeom region hOpen hRegion hOffPoint hAdj hTan
  obtain ⟨D,Cut,hD,hCut⟩ := hOps64 k X hX
  let piece (e : Bool) (m : ℕ) (x : X) := Cut e (1 : Fin 2) m x
  have hSameEnd (e : Bool) (z : M) : ends64 e z = ends e z := by
    by_cases hz : z ∈ Set.range (em false) ∪ Set.range (em true)
    · rcases hz with ⟨x,rfl⟩ | ⟨x,rfl⟩
      · cases e
        · exact (hProfiles64 false x).1.trans (hProfiles false x).1.symm
        · exact (hProfiles64 false x).2.1.trans (hProfiles false x).2.1.symm
      · cases e
        · exact (hProfiles64 true x).2.1.trans (hProfiles true x).2.1.symm
        · exact (hProfiles64 true x).1.trans (hProfiles true x).1.symm
    · exact ((hExterior64 z hz).2 e).trans ((hExterior z hz).2 e).symm
  obtain ⟨_,_,_,cuts81,_,_,_,_,_,hLocal81,_,_,_,_,hCov81⟩ :=
    OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets.the_same_original_end_strip_cutoffs_have_supported_uniform_full_axis_covariant_jets
      S hGeom
  have hSameCut (e : Bool) (m : ℕ) (q : M) :
      cuts81 e (1 : Fin 2) m q = cuts e (1 : Fin 2) m q := by
    obtain ⟨_,_,_,_,hRead64,hZero64⟩ := hLocal64 e (1 : Fin 2) m
    obtain ⟨_,_,_,_,hRead81,hZero81⟩ := hLocal81 e (1 : Fin 2) m
    by_cases hq : q ∈ Am e m
    · obtain ⟨z,hz,rfl⟩ := hq
      exact (hRead81 z).trans (hRead64 z).symm
    · exact (hZero81 q hq).trans (hZero64 q hq).symm
  let φ (e : Bool) (m : ℕ) (q : P) := cuts e (1 : Fin 2) m q.val
  have hCutSmooth (e : Bool) (m : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (φ e m) :=
    (hLocal64 e (1 : Fin 2) m).1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hCutLift (e : Bool) (m : ℕ) : HasScalarLift (φ e m) := by
    intro s
    let C := S.atlas.charts s
    let cover := ASDGeometry.uniformizingMap G ν C.chart
    obtain ⟨gc,hgc⟩ := hCov81 s e
    refine ⟨(cuts81 e (1 : Fin 2) m) ∘ cover,(hgc.2 (1 : Fin 2) m).1, ?_⟩
    intro z
    exact hSameCut e m (cover z.val)
  have hCutSupp (e : Bool) (m : ℕ) (T : Tensor) (q : P)
      (hq : q.val ∉ originalCompletionCompactBody disk (3 + m)) : φ e m q • T q = 0 := by
    have hNot : q.val ∉ Am e m := by
      rintro ⟨z,hz,hzq⟩
      have he : height q.val = z.2.val := (congrArg height hzq).symm.trans (actualCompletedHeight_openEnd disk e z)
      exact (not_le_of_gt (hHeight q (3 + m) (by positivity) hq)) (he.trans_le hz.2)
    obtain ⟨_,_,_,_,_,hZero⟩ := hLocal64 e (1 : Fin 2) m
    apply ContinuousMultilinearMap.ext
    intro v
    change cuts e (1 : Fin 2) m q.val • T q v = (0 : Adj q)
    exact (congrArg (fun t : ℝ => t • T q v) (hZero q.val hNot)).trans (zero_smul ℝ _)
  have hPieces (a : Core k) (e : Bool) (m : ℕ) : piece e m (ofCore a) ∈ Compact := by
    let T := a.val.val
    let U : Tensor := fun q => φ e m q • T q
    obtain ⟨hUs,hUo⟩ := hProduct (φ e m) (hCutSmooth e m) (hCutLift e m)
      T a.val.property.1 a.property
    have hSupport : ∀ q : P, q.val ∉ originalCompletionCompactBody disk (3 + m) → U q = 0 :=
      hCutSupp e m T
    let b := coreOf U hUs hUo (3+m) hSupport
    refine ⟨b,3+m,coreEq _ b ?_,hSupport⟩
    have hRead := ((hCut e (1 : Fin 2) m).2 (ofCore a)).1
    filter_upwards [hRead,hCoreRead a] with q hq hr
    exact hq.trans ((congrArg (fun z => φ e m q • z) hr).trans (hScale (φ e m) T q).symm)
  run_tac liftM (recordBoundary "SAME_ORIGINAL_BODY_AND_END_CUTS_WITH_ACTUAL_COMPACT_STRIP_CORES")
  let strip (s : Bool × ℕ) := {q : P | q ∈ region s.1 ∧ readTime s.1 q ∈ B s.2}
  obtain ⟨hStripM,hOverlap,hRestrEnergy⟩ :=
    OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound.the_actual_two_end_strips_have_overlap_two_and_square_summable_native_jet_reads
      S region readTime hOpen hDis hRegion hReadTime hContTime
  have hAmSub (e : Bool) (m : ℕ) : {q : P | q.val ∈ Am e m} ⊆ strip (e,m) := by
    intro q hq
    obtain ⟨z,hz,hzq⟩ := (hStrips e m).2.2 hq
    have hzTime : 1 < z.2.val := by
      have h := hz.1
      change (5/4 : ℝ) + (m : ℝ) < z.2.val at h
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hOff : em e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hzq]
      exact q.property
    refine ⟨(hRegion e q).mpr ⟨z,hOff,hzTime,Subtype.ext hzq⟩,?_⟩
    change readTime e q ∈ B m
    have hh : height (em e z) = z.2.val := actualCompletedHeight_openEnd disk e z
    rw [hReadTime e q,← hzq,hh]
    exact hz
  have hPiecesSum (x : X) (e : Bool) :
      ∃ y : X, HasSum (fun m => piece e m x) y ∧
        (slot y : P → _) =ᵐ[μ] fun q => ∑' m, slot (piece e m x) q := by
    choose energy hEnergyRead hEnergyFinite hEnergySummable hEnergyLimit using
      (fun j : Fin (k+1) => hRestrEnergy 0 k j (x.val.ofLp j))
    have hIntegral (m : ℕ) (j : Fin (k+1)) :
        (∫ q in {q : P | q.val ∈ Am e m}, ‖x.val.ofLp j q‖^2 ∂μ) ≤ ‖energy j (e,m)‖^2 := by
      have hInt : Integrable (fun q : P => ‖x.val.ofLp j q‖^2) μ := by
        simpa only [real_inner_self_eq_norm_sq] using
          (L2.integrable_inner (𝕜 := ℝ) (x.val.ofLp j) (x.val.ofLp j))
      calc
        _ ≤ ∫ q in strip (e,m), ‖x.val.ofLp j q‖^2 ∂μ :=
          integral_mono_measure (Measure.restrict_mono_set μ (hAmSub e m))
            (ae_of_all _ fun _ => sq_nonneg _) hInt.restrict
        _ = ‖energy j (e,m)‖^2 := by
          rw [l2_energy]
          exact integral_congr_ae ((hEnergyRead j (e,m)).symm.mono
            (fun q h => congrArg (fun v => ‖v‖^2) h))
    have hControl : Summable (fun m : ℕ => D^2 * ∑ j : Fin (k+1), ‖energy j (e,m)‖^2) := by
      apply Summable.mul_left
      apply summable_sum
      intro j hj
      exact (hEnergySummable j).comp_injective (fun _ _ h => congrArg Prod.snd h)
    have hSummable : Summable (fun m : ℕ => ‖piece e m x‖^2) :=
      hControl.of_nonneg_of_le (fun m => sq_nonneg _) (fun m =>
        (((hCut e (1 : Fin 2) m).2 x).2.2).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hIntegral m j)) (sq_nonneg D)))
    have hCount (q : P) (I : Finset ℕ) (hI : ∀ m ∈ I, q ∈ strip (e,m)) : I.card ≤ 2 := by
      let f : ℕ → Bool × ℕ := fun n => (e,n)
      have hf : Injective f := fun a b h => congrArg Prod.snd h
      have hh := hOverlap q (I.image f) (by
        intro s hs
        obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hs
        exact hI m hm)
      simpa only [Finset.card_image_of_injective I hf] using hh
    have hZero (m : ℕ) (j : Fin (k+1)) : ∀ᵐ q ∂μ,
        q ∉ strip (e,m) → (piece e m x).val.ofLp j q = 0 := by
      filter_upwards [((hCut e (1 : Fin 2) m).2 x).2.1 j] with q hq hqn
      exact hq (fun ha => hqn (hAmSub e m ha))
    obtain ⟨_,y,hy,_,hRead⟩ :=
      OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain.the_actual_bounded_overlap_native_jet_patches_sum_to_the_same_global_completed_tensor
        S hGeom 0 k X hX (fun m => strip (e,m)) (fun m => hStripM (e,m))
        2 hCount (fun m => piece e m x) hZero hSummable
    exact ⟨y,hy,hRead 0⟩
  run_tac liftM (recordBoundary "ACTUAL_STRIP_ENERGY_CONTROLS_BOTH_NATIVE_SERIES")
  have hEndSum (a : Core k) (e : Bool) :
      HasSum (fun m => piece e m (ofCore a)) (endSq e (ofCore a)) := by
    let x := ofCore a
    obtain ⟨y,hy,hRead⟩ := hPiecesSum x e
    obtain ⟨_,b,_,hT,_,hb,_,_⟩ := (hOpsCore a x rfl).1 e
    have hb0 : slot (endSq e x) = slot (ofCore b) :=
      congrArg (fun v : Jet k => v.ofLp (0 : Fin (k+1))) hb
    have hbRead : (slot (endSq e x) : P → _) =ᵐ[μ] coeff b.val.val 0 := by
      rw [hb0]
      exact hCoreRead b
    have hEach : ∀ᵐ q ∂μ, ∀ m, slot (piece e m x) q = cuts e (1 : Fin 2) m q.val • slot x q :=
      ae_all_iff.mpr (fun m => ((hCut e (1 : Fin 2) m).2 x).1)
    have hCompare : slot y = slot (endSq e x) := by
      apply Lp.ext
      filter_upwards [hRead,hbRead,hEach,hCoreRead a] with q hyq hbq hEq hxq
      have hbVal : coeff b.val.val 0 q = (ends e q.val)^2 • coeff a.val.val 0 q := by
        rw [hT]
        exact hScale (fun p : P => (ends e p.val)^2) a.val.val q
      calc
        slot y q = ∑' m, slot (piece e m x) q := hyq
        _ = ∑' m, cuts e (1 : Fin 2) m q.val • slot x q := tsum_congr hEq
        _ = (ends64 e q.val)^2 • slot x q := ((hPointSum e (1 : Fin 2) q.val).smul_const _).tsum_eq
        _ = (ends e q.val)^2 • coeff a.val.val 0 q := by rw [hSameEnd e q.val,hxq]
        _ = slot (endSq e x) q := (hbq.trans hbVal).symm
    exact hInj hCompare ▸ hy
  have hBodyCpt (a : Core k) : bodySq (ofCore a) ∈ Compact := by
    obtain ⟨_,_,b,_,_,_,hb,hSupp⟩ := hOpsCore a (ofCore a) rfl
    refine ⟨b,3,hb,?_⟩
    intro q hq
    exact (hSupp q (hHeight q 3 (by norm_num) hq)).2
  have hDenseCore : Dense (Set.range ofCore : Set X) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx : x.val ∈ closure (Set.range (coreJet k)) := by
      change x.val ∈ Native k
      rw [← hX]
      exact x.property
    obtain ⟨z,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨ofCore a,mem_range_self _,ha⟩
  have hCoreClose : Set.range ofCore ⊆ closure Good := by
    rintro _ ⟨a,rfl⟩
    let x := ofCore a
    let partialSum (n : ℕ) :=
      bodySq x + (∑ m ∈ Finset.range n, piece false m x) + (∑ m ∈ Finset.range n, piece true m x)
    have hNext (n : ℕ) : partialSum (n+1) = (partialSum n + piece false n x) + piece true n x := by
      simp only [partialSum,Finset.sum_range_succ]
      abel
    have hPartial (n : ℕ) : partialSum n ∈ Compact := by
      induction n with
      | zero =>
        simpa only [partialSum,Finset.range_zero,Finset.sum_empty,add_zero] using hBodyCpt a
      | succ n ih =>
        rw [hNext]
        exact hCompactAdd (hCompactAdd ih (hPieces a false n)) (hPieces a true n)
    have ht : Tendsto partialSum atTop (𝓝 (bodySq x + endSq false x + endSq true x)) :=
      (tendsto_const_nhds.add (hEndSum a false).tendsto_sum_nat).add (hEndSum a true).tendsto_sum_nat
    have hid : bodySq x + endSq false x + endSq true x = x := DFunLike.congr_fun hOpPart x
    rw [hid] at ht
    exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall (fun n =>
      subset_closure (hCompactGood (hPartial n))))
  intro x
  exact closure_minimal hCoreClose isClosed_closure (hDenseCore x)

run_cmd recordBoundary "FINITE_NATIVE_BODY_AND_STRIP_SUMS_ARE_DENSE_IN_THE_SAME_CLOSED_DOMAIN"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
