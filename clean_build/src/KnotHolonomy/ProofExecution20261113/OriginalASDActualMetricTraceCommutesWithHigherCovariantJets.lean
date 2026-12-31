import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
open private tail_append head_append update_append_left update_append_right evaluate_append lastSlots lastSlots_apply trace_frame_change skew_trace_slots negative_trace_balance from KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1492:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6250a71e85c5_B1492_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private def castSlots {A : ℕ → Type*} {p q : ℕ} (h : p = q) (T : A p) : A q :=
  h ▸ T

private theorem castSlots_preserves {A : ℕ → Type*} (S : ∀ p, A p → Prop)
    {p q : ℕ} (h : p = q) {T : A p} (hT : S p T) : S q (castSlots h T) := by
  cases h
  exact hT

private theorem castSlots_successor {A : ℕ → Type*} (S : ∀ p, A p → Prop)
    (d : ∀ p (T : A p), S p T → A (p+1))
    {p q : ℕ} (h : p = q) (T : A p) (hT : S p T) :
    castSlots (congrArg (fun n : ℕ => n+1) h) (d p T hT) =
      d q (castSlots h T) (castSlots_preserves S h hT) := by
  cases h
  rfl

private theorem castSlots_eval {A : ℕ → Type*} {M : Type*} {V W : M → Type*}
    (eval : ∀ p, A p → (x : M) → (Fin p → V x) → W x)
    {p q : ℕ} (h : p = q) (T : A p) (x : M) (v : Fin q → V x) :
    eval q (castSlots h T) x v = eval p T x (fun i => v (Fin.cast h i)) := by
  cases h
  rfl

run_cmd recordBoundary "FINITE_SLOT_CASTS_COMMUTE_WITH_THE_NATIVE_SUCCESSOR"

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem metric_trace_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (originalScalarMetricTrace E g T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g T hT
  let ad := ASDAdjoint.AdjointModel
  let P := ASDGeometry.Complement G
  apply original_scalar_smooth_tensor_of_section E J (originalScalarMetricTrace E g T)
  intro q
  let U := (extChartAt (𝓡 4) q).source
  have hU : IsOpen U := isOpen_extChartAt_source (I := 𝓡 4) q
  have hq : q ∈ U := mem_extChartAt_source (I := 𝓡 4) q
  let F := LocalMetricFrame.frameField g q
  have hF (i : Fin 4) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun p => (⟨p,T p (fun _ : Fin 2 => F i p)⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U :=
    AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT U hU
      (fun _ : Fin 2 => F i) (fun _ => LocalMetricFrame.frameField_contMDiffOn g q i)
  have hSum : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
      (fun p => (⟨p,∑ i : Fin 4, T p (fun _ : Fin 2 => F i p)⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U :=
    ContMDiffOn.sum_section (fun i _ => hF i)
  have hTrace (p : P) (hp : p ∈ U) :
      originalScalarMetricTrace E g T p 0 = -(∑ i : Fin 4, T p (fun _ : Fin 2 => F i p)) := by
    change -(∑ i : Fin 4, T p ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i]) = _
    apply congrArg Neg.neg
    refine (original_metric_trace_equals_smooth_local_frame g q p hp (T p)).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (T p)
    funext l
    fin_cases l <;> rfl
  exact (hSum.neg_section.congr (fun p hp => congrArg
    (fun v => (⟨p,v⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (hTrace p hp))).contMDiffAt (hU.mem_nhds hq)

run_cmd recordBoundary "SAME_NATIVE_NEGATIVE_METRIC_TRACE_IS_SMOOTH_IN_ACTUAL_LOCAL_FRAMES"

set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_metric_trace_of_a_native_two_tensor_commutes_with_every_covariant_jet :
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
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Tr := originalScalarMetricTrace E g;
  let R := CovariantSobolev.tensorRank;
  let rk : ∀ j : ℕ, R 2 j = R 0 j + 2 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change R 2 j + 1 = (R 0 j + 1) + 2
      simpa only [ih];
  let f := CovariantSobolev.metricFrame g;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let I := fun j : ℕ => CovariantSobolev.JetIndex (n := 4) (r := r) 0 j;
  ∀ T : Tensor 2, CovariantSobolev.SmoothTensor ad T →
    CovariantSobolev.SmoothTensor ad (Tr T) ∧
    (ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 T →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Tr T)) ∧
    (∀ (j : ℕ) (q : P) (v : Fin (R 0 j) → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ad g Dref.val (Tr T) j q v =
        -(∑ i : Fin 4, CovariantSobolev.jetAt ad g Dref.val T j q
          (fun l => Fin.append (m := R 0 j) (n := 2) v (fun _ : Fin 2 => f q i) (Fin.cast (rk j) l)))) ∧
    ∀ (j : ℕ) (q : P) (s : I j),
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) (Tr T) j q s =
        -(∑ i : Fin 4, CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j q
          ((fun l => Fin.append (m := R 0 j) (n := 2) s.1 (fun _ : Fin 2 => i) (Fin.cast (rk j) l)),s.2))
:= by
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
  intro E J g Dref ad hGeom Tensor Tr R rk f b r I T hT
  let Aref := S.reference.val.val
  have hTr : CovariantSobolev.SmoothTensor ad (Tr T) := metric_trace_smooth E J g T hT
  have hOrb (h : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 T) :
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Tr T) :=
    same_original_raw_scalar_metric_trace_orbifold S hGeom T h
  refine ⟨hTr,hOrb,?_⟩
  run_tac liftM (recordBoundary "SAME_TRACE_TENSOR_HAS_ITS_ORIGINAL_SMOOTH_AND_ORBIFOLD_LIFTS")
  let rank := R 0
  let Family := fun p => CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p
  let smooth (p : ℕ) (Q : Family p) := CovariantSobolev.SmoothTensor ad Q
  let step (p : ℕ) (Q : Family p) (hQ : smooth p Q) : Family (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val Q hQ q
  let high := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT
  have hHigh (j : ℕ) : smooth (R 2 j) (high j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT j
  let H (j : ℕ) : Family (rank j+2) := castSlots (rk j) (high j)
  have hH (j : ℕ) : smooth (rank j+2) (H j) := castSlots_preserves smooth (rk j) (hHigh j)
  have hHighStep (j : ℕ) : H (j+1) = step (rank j+2) (H j) (hH j) := by
    have h := AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref T hT j
    have hc := congrArg (castSlots (A := Family) (congrArg (fun n : ℕ => n+1) (rk j))) h
    exact hc.trans (castSlots_successor smooth step (rk j) (high j) (hHigh j))
  let L := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref (Tr T) hTr
  have hL (j : ℕ) : CovariantSobolev.SmoothTensor ad (L j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref (Tr T) hTr j
  let field := CovariantSobolev.VectorField (n := 4) (M := P)
  have derivativeStep (j : ℕ) (q : P) (X : Fin (rank j+2+1) → field)
      (hX : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q) :
      H (j+1) q (fun i => X i q) =
        CovariantSobolev.covariantStep ad g Dref.val (rank j+2)
          (fun Z p => H j p (fun i => Z i p)) X q := by
    calc
      _ = step (rank j+2) (H j) (hH j) q (fun i => X i q) :=
        congrArg (fun Q : Family (rank j+2+1) => Q q (fun i => X i q)) (hHighStep j)
      _ = _ := (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J
        g Dref.val (H j) (hH j) q X hX).symm
  run_tac liftM (recordBoundary "NATIVE_HIGHER_JETS_CAST_ONLY_THE_ORDERED_SLOTS")
  have deltaStep (j : ℕ) (q : P) (X : Fin (rank j + 1) → field)
      (hX : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q) :
      L (j+1) q (fun i => X i q) =
        CovariantSobolev.covariantStep ad g Dref.val (rank j)
          (fun Z p => L j p (fun i => Z i p)) X q := by
    calc
      _ = AdjointFirstCovariantTensor.firstTensor E J g Dref.val (L j) (hL j) q
          (fun i => X i q) := by
        exact congrArg (fun Z : CovariantSobolev.Tensor (n := 4)
          (V := ASDAdjoint.Fiber E) (rank j + 1) => Z q (fun i => X i q))
          (AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref (Tr T) hTr j)
      _ = _ := (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J
        g Dref.val (L j) (hL j) q X hX).symm
  have htrace (j : ℕ) : ∀ (q : P) (v : Fin (rank j) → TangentSpace (𝓡 4) q),
      L j q v = -(∑ i : Fin 4, H j q
        (Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i))) := by
    induction j with
    | zero =>
      intro q v
      have h := congrFun (AdjointHigherCovariantJets.smoothJetTensor_zero E J g Aref Dref (Tr T) hTr) q
      change L 0 q = Tr T q at h
      have hHigh0 : high 0 = T :=
        AdjointHigherCovariantJets.smoothJetTensor_zero E J g Aref Dref T hT
      have hH0 : H 0 = T := (show H 0 = high 0 from rfl).trans hHigh0
      rw [h, hH0]
      change -(∑ i : Fin 4, T q ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) = _
      apply congrArg Neg.neg
      refine Finset.sum_congr rfl ?_
      intro i _
      apply congrArg (T q)
      funext l
      fin_cases l <;> rfl
    | succ j ih =>
      intro q v
      let k := rank j
      let X : Fin (k+1) → field := fun i => FiberBundle.extend (Model 4) (v i)
      have hXs (i : Fin (k+1)) := FiberBundle.exists_contMDiffOn_extend
        (I := 𝓡 4) (k := ∞) (Model 4) (v i)
      choose s hs hXs using hXs
      let C := (extChartAt (𝓡 4) q).source
      have hCn : C ∈ 𝓝 q :=
        (isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds (mem_extChartAt_source q)
      have hSn : (⋂ i, s i) ∈ 𝓝 q := Filter.iInter_mem.mpr hs
      obtain ⟨U,hUsub,hU,hqU⟩ := mem_nhds_iff.mp (inter_mem hCn hSn)
      have hUC : U ⊆ C := fun p hp => (hUsub hp).1
      have hX (i : Fin (k+1)) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) U :=
        (hXs i).mono (fun p hp => Set.mem_iInter.mp (hUsub hp).2 i)
      have hXm (i : Fin (k+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q :=
        ((hX i q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
      have hXq : (fun i : Fin (k+1) => X i q) = v :=
        funext fun i => FiberBundle.extend_apply_self _ _
      let Y : Fin k → field := fun l => X l.succ
      let F : Fin 4 → field := LocalMetricFrame.frameField g q
      let pair : Fin 4 → Fin 2 → field := fun i _ => F i
      let full : Fin 4 → Fin (k+1+2) → field := fun i => Fin.append X (pair i)
      let vn := X 0 q
      have hY (l : Fin k) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,Y l p⟩ : TangentBundle (𝓡 4) P)) U := hX l.succ
      have hF (i : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,F i p⟩ : TangentBundle (𝓡 4) P)) U :=
        (LocalMetricFrame.frameField_contMDiffOn g q i).mono hUC
      have hFm (i : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun p => (⟨p,F i p⟩ : TangentBundle (𝓡 4) P)) q :=
        ((hF i q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
      have hFullM (i : Fin 4) (l : Fin (k+1+2)) :
          MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun p => (⟨p,full i l p⟩ : TangentBundle (𝓡 4) P)) q := by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) l
        · simpa only [full, Fin.append_left] using hXm j
        · simpa only [full, Fin.append_right, pair] using hFm i
      have hTail (i : Fin 4) :
          (fun l : Fin (k+2) => full i l.succ) = Fin.append Y (pair i) :=
        tail_append X (pair i)
      have hHead (i : Fin 4) : full i 0 = X 0 := head_append X (pair i)
      let σ : Fin 4 → (p : P) → ASDAdjoint.Fiber E p :=
        fun i p => H j p (fun l => Fin.append Y (pair i) l p)
      let τ : (p : P) → ASDAdjoint.Fiber E p := fun p => L j p (fun l => Y l p)
      have hσ (i : Fin 4) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (fun p => (⟨p,σ i p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U := by
        have hsmooth (l : Fin (k+2)) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun p => (⟨p,Fin.append Y (pair i) l p⟩ : TangentBundle (𝓡 4) P)) U := by
          refine Fin.addCases (m := k) (n := 2) (fun m => ?_) (fun m => ?_) l
          · simpa only [Fin.append_left] using hY m
          · simpa only [Fin.append_right, pair] using hF i
        exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J (H j) (hH j)
          U hU (Fin.append (m := k) (n := 2) Y (pair i)) hsmooth
      have hτ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J (L j) (hL j) U hU Y hY
      have hsum (z : Finset (Fin 4)) : ContMDiffOn (𝓡 4)
          ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun p => (⟨p, (∑ i ∈ z, σ i) p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U := by
        simp only [Finset.sum_apply]
        exact ContMDiffOn.sum_section (fun i hi => hσ i)
      have hlin (z : Finset (Fin 4)) :
          Dref.val (∑ i ∈ z, σ i) q = ∑ i ∈ z, Dref.val (σ i) q := by
        induction z using Finset.induction_on with
        | empty =>
          simpa only [Finset.sum_empty] using Dref.val.isCovariantDerivativeOnUniv.zero (x := q)
        | insert i s hi ihs =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ihs]
          exact Dref.val.isCovariantDerivativeOnUniv.add
            (((hσ i q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
            (((hsum s q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
      have htr (p : P) (hp : p ∈ U) (Z : Fin k → field) :
          L j p (fun l => Z l p) = -(∑ i : Fin 4,
            H j p (fun l => Fin.append Z (pair i) l p)) := by
        exact (ih p (fun l => Z l p)).trans (congrArg Neg.neg (calc
          _ = ∑ i : Fin 4, H j p (Fin.append (m := k) (n := 2) (fun l => Z l p)
              (fun _ : Fin 2 => F i p)) :=
            trace_frame_change (k := k) g q p (hUC hp) (H j p) (fun l => Z l p)
          _ = _ := Finset.sum_congr rfl (fun i hi =>
            congrArg (H j p) (evaluate_append (fun X : field => X p) Z (pair i)).symm)))
      have hτEq : ∀ᶠ p in 𝓝 q, τ p = (-(∑ i : Fin 4, σ i)) p := by
        filter_upwards [hU.mem_nhds hqU] with p hp
        simpa only [Pi.neg_apply, Finset.sum_apply, τ, σ] using htr p hp Y
      have hτD : Dref.val τ q vn = -(∑ i : Fin 4, Dref.val (σ i) q vn) := by
        have hsmooth := hsum Finset.univ
        have hneg := hsmooth.neg_section
        have hnegMd := ((hneg q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
        have hsMd := ((hsmooth q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
        rw [Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (((hτ q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
          hnegMd Filter.univ_mem hτEq]
        have hNegLinear := Dref.val.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hsMd
        simp only [neg_smul, one_smul] at hNegLinear
        rw [hNegLinear, hlin]
        change (-1 : ℝ) • ((∑ i : Fin 4, Dref.val (σ i) q) vn) = _
        have hEval : (∑ i : Fin 4, Dref.val (σ i) q) vn =
            ∑ i : Fin 4, Dref.val (σ i) q vn := by
          apply _root_.sum_apply
        calc
          _ = (-1 : ℝ) • (∑ i : Fin 4, Dref.val (σ i) q vn) :=
            congrArg ((-1 : ℝ) • ·) hEval
          _ = _ := neg_one_smul ℝ _
      let DY : Fin k → field := fun l => CovariantSobolev.leviCivitaFormula g (Y l) (X 0)
      let DF : Fin 4 → field := fun i => CovariantSobolev.leviCivitaFormula g (F i) (X 0)
      let correction : Fin 4 → Fin k → ASDAdjoint.Fiber E q := fun i l =>
        H j q (fun m => Fin.append (Function.update Y l (DY l)) (pair i) m q)
      let endCorrection : Fin 4 → Fin 2 → ASDAdjoint.Fiber E q := fun i l =>
        H j q (fun m => Fin.append Y (Function.update (pair i) l (DF i)) m q)
      have hdelta :
          L (j+1) q v = -(∑ i : Fin 4, Dref.val (σ i) q vn) -
            ∑ l : Fin k, -(∑ i : Fin 4, correction i l) := by
        rw [← hXq]
        refine (deltaStep j q X hXm).trans ?_
        change Dref.val τ q vn -
          (∑ l : Fin k, L j q (fun m => Function.update Y l (DY l) m q)) = _
        rw [hτD]
        congr 1
        exact Finset.sum_congr rfl (fun l hl => htr q hqU (Function.update Y l (DY l)))
      have hlocal (i : Fin 4) :
          H (j+1) q (Fin.append (m := k+1) (n := 2) v (fun _ : Fin 2 => F i q)) =
            Dref.val (σ i) q vn -
              ((∑ l : Fin k, correction i l) + ∑ l : Fin 2, endCorrection i l) := by
        have hfullq : (fun l : Fin (k+1+2) => full i l q) =
            Fin.append (m := k+1) (n := 2) v (fun _ : Fin 2 => F i q) := by
          rw [← hXq]
          exact evaluate_append (fun X : field => X q) X (pair i)
        rw [← hfullq]
        change H (j+1) q (fun l : Fin (rank j+2+1) => full i l q) = _
        refine (derivativeStep j q (full i) (hFullM i)).trans ?_
        let tail : Fin (k+2) → field := fun l => full i l.succ
        change Dref.val (fun p => H j p (fun l => tail l p)) q (full i 0 q) -
          (∑ l : Fin (k+2), H j q (fun m =>
            Function.update tail l (CovariantSobolev.leviCivitaFormula g (tail l) (full i 0)) m q)) = _
        have ht : tail = Fin.append Y (pair i) := hTail i
        rw [ht, hHead i]
        change Dref.val (σ i) q vn - (∑ l : Fin (k+2), _) = _
        rw [Fin.sum_univ_add]
        congr 2
        · apply Finset.sum_congr rfl
          intro l hl
          simp only [Fin.append_left, update_append_left, correction, DY]
        · apply Finset.sum_congr rfl
          intro l hl
          simp only [Fin.append_right, update_append_right, endCorrection, pair, DF]
      let f := fun i : Fin 4 => F i q
      let df := fun i : Fin 4 => DF i q
      let c := fun i l : Fin 4 => g.tensor q (df i) (f l)
      have hdf (i : Fin 4) : df i = ∑ l, c i l • f l :=
        LocalMetricFrame.frameField_expansion g q q (hUC hqU) (df i)
      have hc (i l : Fin 4) : c i l + c l i = 0 := by
        have hpair : (fun p => g.tensor p (F i p) (F l p)) =ᶠ[𝓝 q]
            fun _ => if i = l then (1 : ℝ) else 0 := by
          filter_upwards [hU.mem_nhds hqU] with p hp
          exact LocalMetricFrame.frameField_pair g q p (hUC hp) i l
        have h0 : mvfderiv (𝓡 4) (fun p => g.tensor p (F i p) (F l p)) q vn = 0 := by
          unfold mvfderiv
          rw [hpair.mfderiv_eq]
          simp
        have h := LeviCivitaKoszul.metric_compatible g q (X 0) (F i) (F l)
          (hXm 0) (hFm i) (hFm l)
        change _ = c i l + g.tensor q (f i) (df l) at h
        rw [g.symmetric q (f i) (df l)] at h
        exact h.symm.trans h0
      have hCorr (i : Fin 4) (l : Fin 2) :
          endCorrection i l = lastSlots (H j q) (fun m => Y m q)
            (Function.update (fun _ => f i) l (df i)) := by
        refine Eq.trans ?_
          (lastSlots_apply (k := k) (H j q) (fun m => Y m q)
            (Function.update (fun _ => f i) l (df i))).symm
        have hup : (fun m : Fin 2 => Function.update (pair i) l (DF i) m q) =
            Function.update (fun _ => f i) l (df i) := by
          funext m
          by_cases hm : m = l
          · subst m
            simp [df]
          · simp [Function.update_of_ne hm, pair, f]
        exact congrArg (H j q) ((evaluate_append (fun Z : field => Z q)
          Y (Function.update (pair i) l (DF i))).trans
            (congrArg (Fin.append (fun m => Y m q)) hup))
      have hVan : (∑ i : Fin 4, ∑ l : Fin 2, endCorrection i l) = 0 := by
        simp_rw [hCorr, Fin.sum_univ_two]
        rw [Finset.sum_add_distrib]
        exact skew_trace_slots (lastSlots (H j q) (fun m => Y m q)).toMultilinearMap
          f df c hdf hc
      refine Eq.trans ?_ (congrArg Neg.neg
        (trace_frame_change (k := k+1) g q q (hUC hqU) (H (j+1) q) v)).symm
      exact hdelta.trans ((negative_trace_balance
        (fun i => Dref.val (σ i) q vn) correction endCorrection hVan).trans
          (congrArg Neg.neg (Finset.sum_congr rfl (fun i hi => (hlocal i).symm))))
  run_tac liftM (recordBoundary "ALL_ORDERS_PURE_TRACE_CANCELLATION_WITH_THE_ACTUAL_METRIC")
  have hJetTrace (j : ℕ) (q : P) (v : Fin (rank j) → TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ad g Dref.val (Tr T) j q v =
        -(∑ i : Fin 4, CovariantSobolev.jetAt ad g Dref.val T j q
          (fun l => Fin.append (m := rank j) (n := 2) v
            (fun _ : Fin 2 => f q i) (Fin.cast (rk j) l))) := by
    have hLo := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref (Tr T) hTr j q
    have hHi := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT j q
    rw [← congrFun hLo v]
    change L j q v = _
    rw [htrace]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    let w := Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => f q i)
    exact (castSlots_eval (A := Family) (M := P) (V := TangentSpace (𝓡 4))
      (W := ASDAdjoint.Fiber E) (fun _ Q p u => Q p u) (rk j) (high j) q w).trans
        (congrFun hHi (fun l => w (Fin.cast (rk j) l)))
  refine ⟨hJetTrace,?_⟩
  intro j q s
  let C := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
  let v := fun i : Fin (rank j) => f q (s.1 i)
  simp only [CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
  change C (CovariantSobolev.jetAt ad g Dref.val (Tr T) j q v) s.2 =
    -(∑ i : Fin 4, C (CovariantSobolev.jetAt ad g Dref.val T j q
      (fun l => f q (Fin.append s.1 (fun _ : Fin 2 => i) (Fin.cast (rk j) l)))) s.2)
  rw [hJetTrace, map_neg, map_sum]
  change -((∑ i : Fin 4, C (CovariantSobolev.jetAt ad g Dref.val T j q
    (fun l => Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => f q i) (Fin.cast (rk j) l)))) s.2) = _
  apply congrArg Neg.neg
  let z (i : Fin 4) := C (CovariantSobolev.jetAt ad g Dref.val T j q
    (fun l => Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => f q i) (Fin.cast (rk j) l)))
  calc
    ((∑ i : Fin 4, z i) : EuclideanSpace ℝ (Fin r)) s.2 = ∑ i : Fin 4, z i s.2 :=
      map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) s.2) z Finset.univ
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun w => C (CovariantSobolev.jetAt ad g Dref.val T j q w) s.2)
      funext l
      exact (congrFun (evaluate_append (f q) s.1 (fun _ : Fin 2 => i)) (Fin.cast (rk j) l)).symm

run_cmd recordBoundary "ORIGINAL_METRIC_TRACE_COMMUTES_WITH_ALL_POINTWISE_AND_CFC_JET_VALUES"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets
