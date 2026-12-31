import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1479:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_35b2f761a26c_B1479_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113

section NativeSlotProofs
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

private abbrev rank := CovariantSobolev.tensorRank

private theorem rank_add (p j m : ℕ) : rank (rank p j) m = rank p (j+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change rank (rank p j) m + 1 = rank p (j+m) + 1
    exact congrArg (fun n : ℕ => n+1) ih

private theorem indexed_step_reindex
    {P : Type*} {V A : P → Type*} (T : ℕ → Type*)
    (read : ∀ d, T d → (q : P) → (Fin d → V q) → A q)
    (hRead : ∀ d, Function.Injective (read d))
    (step : ∀ d, T d → (q : P) → (Fin (d+1) → V q) → A q)
    {d₁ d₂ : ℕ} (h : d₁ = d₂) (U₁ : T d₁) (U₂ : T d₂)
    (he : ∀ q v, read d₁ U₁ q v = read d₂ U₂ q (fun i => v (Fin.cast h.symm i))) :
    ∀ q v, step d₁ U₁ q v = step d₂ U₂ q (fun i => v (Fin.cast (congrArg (fun n : ℕ => n+1) h).symm i)) := by
  cases h
  have hh : U₁ = U₂ := hRead _ (funext fun q => funext fun v => he q v)
  cases hh
  intro q v
  rfl

run_cmd recordBoundary "PURE_FINITE_TUPLE_REINDEX_FOR_ONE_SUCCESSOR"

set_option linter.unusedTactic false in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
private theorem firstTensor_reindex
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (d₁ d₂ : ℕ) (hd : d₁ = d₂)
      (T₁ : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) d₁) (T₂ : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) d₂)
      (h₁ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T₁)
      (h₂ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T₂),
      (∀ (q : ASDGeometry.Complement G) (v : Fin d₁ → TangentSpace (𝓡 4) (M := ASDGeometry.Complement G) q),
        T₁ q v = T₂ q (fun i => v (Fin.cast hd.symm i))) →
      ∀ (q : ASDGeometry.Complement G) (v : Fin (d₁+1) → TangentSpace (𝓡 4) (M := ASDGeometry.Complement G) q),
        AdjointFirstCovariantTensor.firstTensor E J g D.val (p := d₁) T₁ h₁ q v =
          AdjointFirstCovariantTensor.firstTensor E J g D.val (p := d₂) T₂ h₂ q
            (fun i => v (Fin.cast (congrArg (fun n : ℕ => n+1) hd).symm i)) := by
  run_tac liftM (recordBoundary "NATIVE_FIRST_STEP_EXACT_TYPE")
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D d₁ d₂ hd T₁ T₂ h₁ h₂ h
  let P := ASDGeometry.Complement G
  let C := fun d => {T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) d // CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T}
  let read (d : ℕ) (T : C d) (q : P) (v : Fin d → TangentSpace (𝓡 4) (M := ASDGeometry.Complement G) q) :
      ASDAdjoint.Fiber E q := T.val q v
  run_tac liftM (recordBoundary "NATIVE_FIRST_STEP_TENSOR_CARRIER_AND_VALUE_READ")
  have hRead (d : ℕ) : Function.Injective (read d) := by
    intro X Y he
    have hval (q : P) : X.val q = Y.val q :=
      ContinuousMultilinearMap.ext (fun v => congrFun (congrFun he q) v)
    exact Subtype.ext (funext hval)
  run_tac liftM (recordBoundary "NATIVE_FIRST_STEP_POINTWISE_READ_INJECTIVE")
  let step (d : ℕ) (T : C d) (q : P) (v : Fin (d+1) → TangentSpace (𝓡 4) (M := ASDGeometry.Complement G) q) :
      ASDAdjoint.Fiber E q := AdjointFirstCovariantTensor.firstTensor E J g D.val (p := d) T.val T.property q v
  run_tac liftM (recordBoundary "NATIVE_FIRST_STEP_EXACT_DERIVATIVE_MAP")
  exact indexed_step_reindex (P := P) (V := fun q : P => TangentSpace (𝓡 4) (M := ASDGeometry.Complement G) q)
    (A := ASDAdjoint.Fiber E) C read hRead step hd ⟨T₁,h₁⟩ ⟨T₂,h₂⟩ h

run_cmd recordBoundary "ACTUAL_FIRST_NATIVE_TENSOR_STEP_RESPECTS_ONLY_THE_SLOT_CAST"

set_option linter.unusedTactic false in
set_option maxHeartbeats 1500000 in
private theorem nestedJetTensor_same
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ),
      let U := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j
      let hU := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j
      ∀ (m : ℕ) (q : ASDGeometry.Complement G) (v : Fin (rank (rank p j) m) → TangentSpace (𝓡 4) (M := ASDGeometry.Complement G) q),
        AdjointHigherCovariantJets.smoothJetTensor E J g A D U hU m q v =
          AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT (j+m) q
            (fun i => v (Fin.cast (rank_add p j m).symm i)) := by
  run_tac liftM (recordBoundary "NATIVE_NESTED_TENSOR_EXACT_TYPE")
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT j U hU m
  induction m with
  | zero =>
    intro q v
    rfl
  | succ m ih =>
    intro q v
    let Uₘ := AdjointHigherCovariantJets.smoothJetTensor E J g A D U hU m
    let Tⱼₘ := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT (j+m)
    have hUₘ := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D U hU m
    have hTⱼₘ := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT (j+m)
    change AdjointHigherCovariantJets.smoothJetTensor E J g A D U hU (m+1) q v =
      AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT (j+m+1) q
        (fun i => v (Fin.cast (rank_add p j (m+1)).symm i))
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ E J g A D U hU m,
      AdjointHigherCovariantJets.smoothJetTensor_succ E J g A D T hT (j+m)]
    exact firstTensor_reindex E J g A D _ _ (rank_add p j m) Uₘ Tⱼₘ hUₘ hTⱼₘ ih q v

run_cmd recordBoundary "THE_SAME_J_TH_TENSOR_RETURNS_ALL_NATIVE_ORDERED_NESTED_SLOTS"

set_option linter.unusedTactic false in
set_option maxHeartbeats 1500000 in
private theorem nestedJetAt_same
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ),
      let U := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j
      ∀ (m : ℕ) (q : ASDGeometry.Complement G) (v : Fin (rank (rank p j) m) → TangentSpace (𝓡 4) (M := ASDGeometry.Complement G) q),
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U m q v =
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T (j+m) q
            (fun i => v (Fin.cast (rank_add p j m).symm i)) := by
  run_tac liftM (recordBoundary "NATIVE_NESTED_POINTWISE_EXACT_TYPE")
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT j U m q v
  let hU := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j
  let w := fun i => v (Fin.cast (rank_add p j m).symm i)
  have hFirst := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D U hU m q) v
  have hSecond := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT (j+m) q) w
  exact hFirst.symm.trans ((nestedJetTensor_same E J g A D p T hT j m q v).trans hSecond)

run_cmd recordBoundary "SAME_ORDERED_NATIVE_TANGENT_VALUES_VIA_FULL_VALUE"

end NativeSlotProofs

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_original_higher_covariant_tensor_is_orbifold_smooth_and_its_nested_jets_are_the_same_original_slots :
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let R := CovariantSobolev.tensorRank;
  let rankEq : ∀ p j m : ℕ, R (R p j) m = R p (j+m) := by
    intro p j m
    induction m with
    | zero => simp [R,CovariantSobolev.tensorRank]
    | succ m ih =>
      change R (R p j) m + 1 = R p (j + m) + 1
      rw [ih];
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (hT : CovariantSobolev.SmoothTensor ad T),
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas p T →
    ∀ j : ℕ,
      let U := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT j;
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas (R p j) U ∧
      ∀ (m : ℕ) (q : P) (i : CovariantSobolev.JetIndex (n := 4) (r := r) (R p j) m),
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) U m q i =
          CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T (j+m) q
            ((fun k => i.1 (Fin.cast (rankEq p j m).symm k)),i.2)
:= by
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
  intro E J g Aref Dref ad hGeom R rankEq b r p T hT hOrbital j U
  constructor
  · intro s
    obtain ⟨F,hSmooth,hRead,_⟩ := hOrbital s
    obtain ⟨B,gc,_,_,hCoverFamily⟩ :=
      same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
    obtain ⟨hJetsSmooth,hJetsRead⟩ := hCoverFamily p T hT F hSmooth hRead
    let Fj := originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) j
    exact original_smooth_native_tensor_lift_is_orbifold E (S.atlas.charts s) (R p j)
      U Fj (hJetsSmooth j) (hJetsRead j)
  run_tac liftM (recordBoundary "ORIGINAL_SMOOTH_COVER_JET_AND_ITS_ACTUAL_FULL_AXIS_DECK_LAW")
  intro m q i
  let v := fun t : Fin (R (R p j) m) => CovariantSobolev.metricFrame g q (i.1 t)
  have hj := nestedJetAt_same E J g Aref Dref p T hT j m q v
  exact congrArg (fun x => (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q x i.2) hj

run_cmd recordBoundary "ORIGINAL_ORBIFOLD_TENSOR_AND_ALL_NESTED_WEIGHTED_JET_SLOTS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets
