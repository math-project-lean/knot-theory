import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisInverseHasItsUniformHigherForcingStep
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
import KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1474:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f7cb0736705c_B1474_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"

section TensorSlotAlgebra

private theorem tail_append {W : Type*} {k : ℕ}
    (X : Fin (k + 1) → W) (Y : Fin 2 → W) :
    (fun i : Fin (k + 2) => Fin.append X Y i.succ) =
      Fin.append (fun i : Fin k => X i.succ) Y := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · have he : (Fin.castAdd 2 l).succ = Fin.castAdd 2 l.succ := by
      apply Fin.ext
      rfl
    rw [he, Fin.append_left, Fin.append_left]
  · have he : (Fin.natAdd k l).succ = Fin.natAdd (k + 1) l := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_natAdd]
      omega
    rw [he, Fin.append_right, Fin.append_right]

private theorem head_append {W : Type*} {k : ℕ}
    (X : Fin (k + 1) → W) (Y : Fin 2 → W) :
    Fin.append X Y (0 : Fin (k + 1 + 2)) = X 0 := by
  change Fin.append X Y (Fin.castAdd 2 0) = _
  simp only [Fin.append_left]

private theorem update_append_left {W : Type*} {k : ℕ}
    (X : Fin k → W) (Y : Fin 2 → W) (i : Fin k) (v : W) :
    Function.update (Fin.append X Y) (Fin.castAdd 2 i) v =
      Fin.append (Function.update X i v) Y := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · by_cases he : l = i
    · subst l
      simp [Fin.append_left]
    · have hne : Fin.castAdd 2 l ≠ Fin.castAdd 2 i := fun h =>
        he (Fin.ext (congrArg (fun x : Fin (k+2) => x.val) h))
      simp [Function.update_of_ne he, Function.update_of_ne hne, Fin.append_left]
  · have hne : Fin.natAdd k l ≠ Fin.castAdd 2 i := by
      intro h
      have hh := congrArg Fin.val h
      change k + l.val = i.val at hh
      omega
    simp [Function.update_of_ne hne, Fin.append_right]

private theorem update_append_right {W : Type*} {k : ℕ}
    (X : Fin k → W) (Y : Fin 2 → W) (i : Fin 2) (v : W) :
    Function.update (Fin.append X Y) (Fin.natAdd k i) v =
      Fin.append X (Function.update Y i v) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · have hne : Fin.castAdd 2 l ≠ Fin.natAdd k i := by
      intro h
      have hh := congrArg Fin.val h
      change l.val = k + i.val at hh
      omega
    simp [Function.update_of_ne hne, Fin.append_left]
  · by_cases he : l = i
    · subst l
      simp [Fin.append_right]
    · have hne : Fin.natAdd k l ≠ Fin.natAdd k i := by
        intro h
        apply he
        apply Fin.ext
        have hh := congrArg Fin.val h
        change k + l.val = k + i.val at hh
        omega
      simp [Function.update_of_ne he, Function.update_of_ne hne, Fin.append_right]

private theorem evaluate_append {V W : Type*} {k : ℕ}
    (ev : V → W) (x : Fin k → V) (y : Fin 2 → V) :
    (fun i : Fin (k + 2) => ev (Fin.append x y i)) =
      Fin.append (fun i => ev (x i)) (fun i => ev (y i)) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

private def lastSlots {V W : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W] {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 2) => V) W)
    (x : Fin k → V) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) W where
  toMultilinearMap := (T.toMultilinearMap.domDomCongr
    (finSumFinEquiv (m := k) (n := 2)).symm).currySum x
  cont := by
    change Continuous (fun y : Fin 2 → V =>
      T (fun i => Sum.elim x y ((finSumFinEquiv (m := k) (n := 2)).symm i)))
    apply T.cont.comp
    apply continuous_pi
    intro i
    cases (finSumFinEquiv (m := k) (n := 2)).symm i with
    | inl l => exact continuous_const
    | inr r => exact continuous_apply r

private theorem lastSlots_apply {V W : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W] {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 2) => V) W)
    (x : Fin k → V) (y : Fin 2 → V) :
    lastSlots T x y = T (Fin.append x y) := by
  change T (fun i => Sum.elim x y ((finSumFinEquiv (m := k) (n := 2)).symm i)) = _
  congr 1
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp
  · simp

private theorem trace_frame_change {M W : Type*}
    [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    (g : SmoothMetric (n := 4) M) (center q : M)
    (hq : q ∈ (extChartAt (𝓡 4) center).source)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 2) => TangentSpace (𝓡 4) q) W)
    (x : Fin k → TangentSpace (𝓡 4) q) :
    (∑ i : Fin 4, T (Fin.append x (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i))) =
      ∑ i : Fin 4, T (Fin.append x (fun _ : Fin 2 => LocalMetricFrame.frameField g center i q)) := by
  have h := original_metric_trace_equals_smooth_local_frame g center q hq (lastSlots T x)
  simp only [lastSlots_apply] at h
  have he (v : TangentSpace (𝓡 4) q) : ![v,v] = (fun _ : Fin 2 => v) := by
    funext j
    fin_cases j <;> rfl
  simpa only [he] using h

private theorem skew_trace_slots {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (T : MultilinearMap ℝ (fun _ : Fin 2 => V) W)
    (e d : Fin 4 → V) (c : Fin 4 → Fin 4 → ℝ)
    (hd : ∀ i, d i = ∑ l, c i l • e l)
    (hc : ∀ i l, c i l + c l i = 0) :
    (∑ i, T (Function.update (fun _ => e i) 0 (d i))) +
      (∑ i, T (Function.update (fun _ => e i) 1 (d i))) = 0 := by
  classical
  have h0 (i : Fin 4) :
      T (Function.update (fun _ => e i) 0 (d i)) =
        ∑ l, c i l • T ![e l,e i] := by
    rw [hd, T.map_update_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [show T (Function.update (fun _ => e i) 0 (c i l • e l)) =
      c i l • T (Function.update (fun _ => e i) 0 (e l)) from
        T.map_update_smul _ _ _ _]
    congr 2
    funext j
    fin_cases j <;> simp
  have h1 (i : Fin 4) :
      T (Function.update (fun _ => e i) 1 (d i)) =
        ∑ l, c i l • T ![e i,e l] := by
    rw [hd, T.map_update_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [show T (Function.update (fun _ => e i) 1 (c i l • e l)) =
      c i l • T (Function.update (fun _ => e i) 1 (e l)) from
        T.map_update_smul _ _ _ _]
    congr 2
    funext j
    fin_cases j <;> simp
  simp only [h0,h1]
  rw [Finset.sum_comm (f := fun i l : Fin 4 => c i l • T ![e l,e i]),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro l hl
  rw [← add_smul, hc, zero_smul]

private theorem negative_trace_balance {W : Type*} [AddCommGroup W] {k : ℕ}
    (d : Fin 4 → W) (c : Fin 4 → Fin k → W) (e : Fin 4 → Fin 2 → W)
    (he : (∑ i, ∑ l, e i l) = 0) :
    -(∑ i, d i) - (∑ l, -(∑ i, c i l)) =
      -(∑ i, (d i - ((∑ l, c i l) + ∑ l, e i l))) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, he, add_zero,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun l i => c i l)]
  abel

end TensorSlotAlgebra

run_cmd recordBoundary "TWO_SLOT_FRAME_ALGEBRA"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_actual_unweighted_reference_laplacian_has_the_covariant_negative_trace_at_every_order :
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
  let scalar := ASDAdjoint.CovariantTensor E 0;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let r := ASDDomains.coefficientDimension;
  let b := ASDDomains.coefficientBasis;
  let idx := fun j : ℕ => CovariantSobolev.JetIndex (n := 4) (r := r) 0 j;
  let value := fun (a : scalar) (j : ℕ) (q : P) =>
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a j q;
  ∀ a : scalar, CovariantSobolev.SmoothTensor ad a →
    CovariantSobolev.SmoothTensor ad (Δ a) ∧
    (ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 a →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Δ a)) ∧
    ∀ (j : ℕ) (q : P) (s : idx j),
      value (Δ a) j q s =
        -(∑ i : Fin 4, value a (j+2) q (Fin.addCases (m := CovariantSobolev.tensorRank 0 j) (n := 2) s.1 (fun _ : Fin 2 => i), s.2)) := by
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
  intro E J g Aref Dref ad hGeom scalar Δ r b idx value a ha
  have hΔ : CovariantSobolev.SmoothTensor ad (Δ a) :=
    original_scalar_native_delta_core_smooth E J g Aref Dref a ha
  have hOrb (h : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 a) :
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Δ a) :=
    (same_original_raw_literal_scalar_delta_orbifold S hGeom a ha h).2
  refine ⟨hΔ, hOrb, ?_⟩
  let rank := CovariantSobolev.tensorRank 0
  let T := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha
  let L := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref (Δ a) hΔ
  have hT (j : ℕ) : CovariantSobolev.SmoothTensor ad (T j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref a ha j
  have hL (j : ℕ) : CovariantSobolev.SmoothTensor ad (L j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref (Δ a) hΔ j
  let field := CovariantSobolev.VectorField (n := 4) (M := P)
  have derivativeStep (j : ℕ) (q : P) (X : Fin (rank j + 1) → field)
      (hX : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q) :
      T (j+1) q (fun i => X i q) =
        CovariantSobolev.covariantStep ad g Dref.val (rank j)
          (fun Z p => T j p (fun i => Z i p)) X q := by
    calc
      _ = AdjointFirstCovariantTensor.firstTensor E J g Dref.val (T j) (hT j) q
          (fun i => X i q) := by
        exact congrArg (fun Z : CovariantSobolev.Tensor (n := 4)
          (V := ASDAdjoint.Fiber E) (rank j + 1) => Z q (fun i => X i q))
          (AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref a ha j)
      _ = _ := (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J
        g Dref.val (T j) (hT j) q X hX).symm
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
          (AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref (Δ a) hΔ j)
      _ = _ := (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J
        g Dref.val (L j) (hL j) q X hX).symm
  have htrace (j : ℕ) : ∀ (q : P) (v : Fin (rank j) → TangentSpace (𝓡 4) q),
      L j q v = -(∑ i : Fin 4, T (j+2) q
        (Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i))) := by
    induction j with
    | zero =>
      intro q v
      have h := congrFun
        (AdjointHigherCovariantJets.smoothJetTensor_zero E J g Aref Dref (Δ a) hΔ) q
      change L 0 q = Δ a q at h
      rw [h]
      have hbase := original_scalar_native_delta_core_eq_metric_trace E J g Aref Dref a ha
      change Δ a = originalScalarMetricTrace E g (T 2) at hbase
      rw [hbase]
      change -(∑ i : Fin 4, T 2 q ![CovariantSobolev.metricFrame g q i,
          CovariantSobolev.metricFrame g q i]) = _
      rfl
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
        fun i p => T (j+2) p (fun l => Fin.append Y (pair i) l p)
      let τ : (p : P) → ASDAdjoint.Fiber E p := fun p => L j p (fun l => Y l p)
      have hσ (i : Fin 4) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (fun p => (⟨p,σ i p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U := by
        have hsmooth (l : Fin (k+2)) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun p => (⟨p,Fin.append Y (pair i) l p⟩ : TangentBundle (𝓡 4) P)) U := by
          refine Fin.addCases (m := k) (n := 2) (fun m => ?_) (fun m => ?_) l
          · simpa only [Fin.append_left] using hY m
          · simpa only [Fin.append_right, pair] using hF i
        exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J (T (j+2)) (hT (j+2))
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
            T (j+2) p (fun l => Fin.append Z (pair i) l p)) := by
        exact (ih p (fun l => Z l p)).trans (congrArg Neg.neg (calc
          _ = ∑ i : Fin 4, T (j+2) p (Fin.append (m := k) (n := 2) (fun l => Z l p)
              (fun _ : Fin 2 => F i p)) :=
            trace_frame_change (k := k) g q p (hUC hp) (T (j+2) p) (fun l => Z l p)
          _ = _ := Finset.sum_congr rfl (fun i hi =>
            congrArg (T (j+2) p) (evaluate_append (fun X : field => X p) Z (pair i)).symm)))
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
        T (j+2) q (fun m => Fin.append (Function.update Y l (DY l)) (pair i) m q)
      let endCorrection : Fin 4 → Fin 2 → ASDAdjoint.Fiber E q := fun i l =>
        T (j+2) q (fun m => Fin.append Y (Function.update (pair i) l (DF i)) m q)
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
          T (j+1+2) q (Fin.append (m := k+1) (n := 2) v (fun _ : Fin 2 => F i q)) =
            Dref.val (σ i) q vn -
              ((∑ l : Fin k, correction i l) + ∑ l : Fin 2, endCorrection i l) := by
        have hfullq : (fun l : Fin (k+1+2) => full i l q) =
            Fin.append (m := k+1) (n := 2) v (fun _ : Fin 2 => F i q) := by
          rw [← hXq]
          exact evaluate_append (fun X : field => X q) X (pair i)
        rw [← hfullq]
        change T ((j+2)+1) q (fun l : Fin (rank (j+2)+1) => full i l q) = _
        refine (derivativeStep (j+2) q (full i) (hFullM i)).trans ?_
        let tail : Fin (k+2) → field := fun l => full i l.succ
        change Dref.val (fun p => T (j+2) p (fun l => tail l p)) q (full i 0 q) -
          (∑ l : Fin (k+2), T (j+2) q (fun m =>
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
          endCorrection i l = lastSlots (T (j+2) q) (fun m => Y m q)
            (Function.update (fun _ => f i) l (df i)) := by
        refine Eq.trans ?_
          (lastSlots_apply (k := k) (T (j+2) q) (fun m => Y m q)
            (Function.update (fun _ => f i) l (df i))).symm
        have hup : (fun m : Fin 2 => Function.update (pair i) l (DF i) m q) =
            Function.update (fun _ => f i) l (df i) := by
          funext m
          by_cases hm : m = l
          · subst m
            simp [df]
          · simp [Function.update_of_ne hm, pair, f]
        exact congrArg (T (j+2) q) ((evaluate_append (fun Z : field => Z q)
          Y (Function.update (pair i) l (DF i))).trans
            (congrArg (Fin.append (fun m => Y m q)) hup))
      have hVan : (∑ i : Fin 4, ∑ l : Fin 2, endCorrection i l) = 0 := by
        simp_rw [hCorr, Fin.sum_univ_two]
        rw [Finset.sum_add_distrib]
        exact skew_trace_slots (lastSlots (T (j+2) q) (fun m => Y m q)).toMultilinearMap
          f df c hdf hc
      refine Eq.trans ?_ (congrArg Neg.neg
        (trace_frame_change (k := k+1) g q q (hUC hqU) (T (j+1+2) q) v)).symm
      exact hdelta.trans ((negative_trace_balance
        (fun i => Dref.val (σ i) q vn) correction endCorrection hVan).trans
          (congrArg Neg.neg (Finset.sum_congr rfl (fun i hi => (hlocal i).symm))))
  have hB1474_same_final_two_slots : ∀ (j : ℕ) (q : P)
      (v : Fin (rank j) → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ad g Dref.val (Δ a) j q v =
        -(∑ i : Fin 4, CovariantSobolev.jetAt ad g Dref.val a (j+2) q
          (Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i))) := by
    intro j q v
    have hLo := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref (Δ a) hΔ j q
    have hHi := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref a ha (j+2) q
    rw [← congrFun hLo v]
    change L j q v = _
    rw [htrace]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact congrFun hHi _
  intro j q s
  let C := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
  let v := fun i : Fin (rank j) => CovariantSobolev.metricFrame g q (s.1 i)
  simp only [value, CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
  change C (CovariantSobolev.jetAt ad g Dref.val (Δ a) j q v) s.2 =
    -(∑ i : Fin 4, C (CovariantSobolev.jetAt ad g Dref.val a (j+2) q
      (fun l => CovariantSobolev.metricFrame g q
        (Fin.append s.1 (fun _ : Fin 2 => i) l))) s.2)
  rw [hB1474_same_final_two_slots, map_neg, map_sum]
  change -((∑ i : Fin 4, C (CovariantSobolev.jetAt ad g Dref.val a (j+2) q
    (Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i)))) s.2) = _
  congr 1
  let z (i : Fin 4) := C (CovariantSobolev.jetAt ad g Dref.val a (j+2) q
    (Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i)))
  calc
    ((∑ i : Fin 4, z i) : EuclideanSpace ℝ (Fin r)) s.2 = ∑ i : Fin 4, z i s.2 :=
      map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) s.2) z Finset.univ
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun w => C (CovariantSobolev.jetAt ad g Dref.val a (j+2) q w) s.2)
        (evaluate_append (CovariantSobolev.metricFrame g q) s.1 (fun _ : Fin 2 => i)).symm

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_unweighted_reference_laplacian_has_the_covariant_negative_trace_at_every_order

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace
