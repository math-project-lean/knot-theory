import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceOperatorsHaveTheSamePointwisePhysicalCoreAndClosedDomains

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1409:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6bb741a70f6a_B1409_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


private theorem dependent_piLp_selection_norm_le {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (F : J → Type*) [∀ j, SeminormedAddCommGroup (F j)]
    (x : PiLp 2 F) :
    ‖(WithLp.toLp 2 (fun i => x.ofLp (e i)) : PiLp 2 (fun i => F (e i)))‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  change (∑ i : I, ‖x.ofLp (e i)‖ ^ 2) ≤ ∑ j : J, ‖x.ofLp j‖ ^ 2
  calc
    (∑ i : I, ‖x.ofLp (e i)‖ ^ 2) =
        (∑ j ∈ (Finset.univ : Finset I).map e, ‖x.ofLp j‖ ^ 2) :=
      (Finset.sum_map _ e (fun j => ‖x.ofLp j‖ ^ 2)).symm
    _ ≤ ∑ j : J, ‖x.ofLp j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg ‖x.ofLp j‖

private def dependentPiLpSelection {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (F : J → Type*) [∀ j, SeminormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] :
    PiLp 2 F →L[ℝ] PiLp 2 (fun i => F (e i)) := by
  let L : PiLp 2 F →ₗ[ℝ] PiLp 2 (fun i => F (e i)) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x.ofLp (e i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact dependent_piLp_selection_norm_le e F x)

run_cmd recordBoundary "DEPENDENT_FINITE_PILP_COORDINATE_CONTRACTION"

set_option linter.style.haveILetI false in
theorem the_same_original_completed_scalar_jet_has_a_bounded_faithful_order_restriction :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  S.GeometryConditions →
    let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
    let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
    let Core := fun k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
    let coreJet := fun (k : ℕ) (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    ∀ (X : (k : ℕ) → Submodule ℝ (Jet k))
      (hX : ∀ k, (X k : Set (Jet k)) = Native k),
      let phys := fun (k : ℕ) (x : X k) (T : Tensor) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k S.weight
          ⟨x.val, by
            change x.val ∈ Native k
            rw [← hX k]
            exact x.property⟩ T;
      ∃ restrict : ∀ (m k : ℕ), m ≤ k → X k →L[ℝ] X m,
        (∀ m k (h : m ≤ k) (x : X k) (i : Fin (m + 1)),
          (restrict m k h x).val.ofLp i =
            x.val.ofLp (Fin.castLE (Nat.succ_le_succ h) i)) ∧
        (∀ m k (h : m ≤ k), Function.Injective (restrict m k h)) ∧
        (∀ m k (h : m ≤ k) (x : X k), ‖restrict m k h x‖ ≤ ‖x‖) ∧
        (∀ k, restrict k k (le_refl k) = ContinuousLinearMap.id ℝ (X k)) ∧
        (∀ l m k (h₁ : l ≤ m) (h₂ : m ≤ k),
          (restrict l m h₁).comp (restrict m k h₂) = restrict l k (le_trans h₁ h₂)) ∧
        (∀ m k (h : m ≤ k) (a : Core k) (x : X k), x.val = coreJet k a →
          ∃ b : Core m, b.val.val = a.val.val ∧ (restrict m k h x).val = coreJet m b) ∧
        ∀ m k (h : m ≤ k) (x : X k) (T : Tensor), phys m (restrict m k h x) T ↔ phys k x T := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  intro E J g Aref Dref b ad μ hGeom Jet Native Core coreJet Tensor X hX phys
  let slot (j : ℕ) := Lp (CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 j) 2 μ
  let subIndex (m k : ℕ) (h : m ≤ k) : Fin (m + 1) ↪ Fin (k + 1) :=
    ⟨Fin.castLE (Nat.succ_le_succ h), Fin.castLE_injective (Nat.succ_le_succ h)⟩
  let read (m k : ℕ) (h : m ≤ k) : Jet k →L[ℝ] Jet m :=
    dependentPiLpSelection (subIndex m k h) (fun j : Fin (k + 1) => slot j.val)
  let core (m k : ℕ) (h : m ≤ k) (a : Core k) : Core m :=
    ⟨⟨a.val.val,a.val.property.1,fun i => a.val.property.2 (Fin.castLE (Nat.succ_le_succ h) i)⟩,
      a.property⟩
  have hCore (m k : ℕ) (h : m ≤ k) (a : Core k) :
      read m k h (coreJet k a) = coreJet m (core m k h a) := by
    apply PiLp.ext
    intro i
    rfl
  have hMaps (m k : ℕ) (h : m ≤ k) (x : X k) : read m k h x.val ∈ X m := by
    have hx : x.val ∈ closure (range (coreJet k)) := by
      change x.val ∈ Native k
      rw [← hX k]
      exact x.property
    change read m k h x.val ∈ (X m : Set (Jet m))
    rw [hX m]
    change x.val ∈ (read m k h) ⁻¹' closure (range (coreJet m))
    have hRange : range (coreJet k) ⊆ (read m k h) ⁻¹' closure (range (coreJet m)) := by
      rintro _ ⟨a,rfl⟩
      change read m k h (coreJet k a) ∈ closure (range (coreJet m))
      rw [hCore m k h a]
      exact subset_closure (mem_range_self _)
    exact closure_minimal hRange (isClosed_closure.preimage (read m k h).continuous) hx
  let restrict (m k : ℕ) (h : m ≤ k) : X k →L[ℝ] X m :=
    ((read m k h).domRestrict (X k)).codRestrict (X m) (hMaps m k h)
  have hRead (m k : ℕ) (h : m ≤ k) (x : X k) (i : Fin (m+1)) :
      (restrict m k h x).val.ofLp i = x.val.ofLp (Fin.castLE (Nat.succ_le_succ h) i) := rfl
  have hZero (m k : ℕ) (h : m ≤ k) (x : X k) :
      (restrict m k h x).val.ofLp 0 = x.val.ofLp 0 := rfl
  run_tac liftM (recordBoundary "SAME_ORBIFOLD_CORE_AND_CLOSED_PHYSICAL_SUBMODULE")
  refine ⟨restrict,hRead,?_,?_,?_,?_,?_,?_⟩
  · intro m k h x y hEq
    have hZeroEq : x.val.ofLp 0 = y.val.ofLp 0 := by
      rw [← hZero m k h x, ← hZero m k h y,hEq]
    have hAE : (fun p : P => x.val.ofLp 0 p) =ᵐ[μ.restrict univ]
        (fun p : P => y.val.ofLp 0 p) := by
      rw [hZeroEq]
    have hLocality :=
      (OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree
        S hGeom k (X k) (hX k)).1
    apply Subtype.ext
    apply PiLp.ext
    intro i
    apply Lp.ext
    simpa only [Measure.restrict_univ] using hLocality univ isOpen_univ x y hAE i
  · intro m k h x
    exact dependent_piLp_selection_norm_le (subIndex m k h) (fun j => slot j.val) x.val
  · intro k
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (restrict k k (le_refl k) x).val.ofLp i = x.val.ofLp i
    rfl
  · intro l m k h₁ h₂
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change (restrict l m h₁ (restrict m k h₂ x)).val.ofLp i =
      (restrict l k (le_trans h₁ h₂) x).val.ofLp i
    rfl
  · intro m k h a x hx
    refine ⟨core m k h a,rfl,?_⟩
    change read m k h x.val = coreJet m (core m k h a)
    rw [hx,hCore m k h a]
  · intro m k h x T
    change
      ((fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q) =ᵐ[μ]
        (fun q => S.weight q • (restrict m k h x).val.ofLp 0 q)) ↔
      ((fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q) =ᵐ[μ]
        (fun q => S.weight q • x.val.ofLp 0 q))
    rw [hZero m k h x]
    exact Iff.rfl

run_cmd recordBoundary "FAITHFUL_RESTRICTION_COMPOSITION_AND_SAME_PHYSICAL_ZERO_READ"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
