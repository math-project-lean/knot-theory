import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.Dots.Development.GaugeGeometry

open private OrderedSplit pack pack_zero pack_cons split_packed splitNil splits putLeft putRight leftDirections rightDirections left_branches right_branches parts list_splits mergedSlots merged_read pair_map_sum list_get_eval from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private nestedJetAt_same from KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets
open private smooth_add jetAt_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz

universe u

set_option backward.isDefEq.respectTransparency false

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1490:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2190e3249d9d_B1490_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"

open private OrderedSplit.left OrderedSplit.right from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

private abbrev Rank := CovariantSobolev.tensorRank

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets :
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let RealTensor := CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ);
  let Dr := trivialNativeCovariantDerivative (𝓡 4) ℝ;
  let LiftReal := fun (p : ℕ) (a : RealTensor p) =>
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ,
        ContDiffOn ℝ ∞ F U ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
          F z.val v = a (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i));
  let R := CovariantSobolev.tensorRank;
  let parts := fun q : P =>
    List.rec (motive := fun _ : List (Tan q) => List (List (Tan q) × List (Tan q)))
      [([], [])] (fun v _ acc =>
        acc.flatMap (fun ab => [(v :: ab.1, ab.2), (ab.1, v :: ab.2)]));
  let rk : ∀ p j, R p j = j + p := by
    intro p j
    induction j with
    | zero => simp [CovariantSobolev.tensorRank, R]
    | succ n ih =>
      have h : R p (n+1) = R p n + 1 := rfl
      rw [h, ih]
      omega;
  let append := fun (q : P) (p j : ℕ) (d : Fin j → Tan q) (v : Fin p → Tan q) =>
    fun i : Fin (R p j) => Fin.append d v (Fin.cast (rk p j) i);
  ∀ (p r : ℕ) (a : RealTensor p) (b : Tensor r),
    CovariantSobolev.SmoothTensor ℝ a →
    CovariantSobolev.SmoothTensor ad b →
    ∃ c : Tensor (p+r),
      CovariantSobolev.SmoothTensor ad c ∧
      (LiftReal p a → ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) c) ∧
      ∀ (q : P) (j : ℕ) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        CovariantSobolev.jetAt ad g Dref.val c j q (append q (p+r) j d (Fin.append v w)) =
          ((parts q (List.ofFn d)).map (fun ab =>
            (CovariantSobolev.jetAt ℝ g Dr a ab.1.length q
                (append q p ab.1.length ab.1.get v)) •
              (CovariantSobolev.jetAt ad g Dref.val b ab.2.length q
                (append q r ab.2.length ab.2.get w)))).sum := by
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
  intro E g Dref ad hGeom Tan Tensor RealTensor Dr LiftReal R parts0 rk append p r a b ha hb
  let J := S.adjoint
  let Aref := S.reference.val.val
  have product := OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule.the_actual_real_adjoint_tensor_product_has_native_smoothness_and_exact_first_leibniz_rule S hGeom
  obtain ⟨c,hc,hOrb,hC,_⟩ := product p r a b ha hb
  refine ⟨c,hc,hOrb,?_⟩
  let Jet {m : ℕ} (T : Tensor m) (j : ℕ) (q : P) :
      (Fin (Rank m j) → Tan q) → ASDAdjoint.Fiber E q :=
    CovariantSobolev.jetAt ad g Dref.val T j q
  let TS {m : ℕ} (T : Tensor m) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ) :
      Tensor (Rank m j) := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT j
  have hTS {m : ℕ} (T : Tensor m) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ) :
      CovariantSobolev.SmoothTensor ad (TS T hT j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT j
  have hTSVal {m : ℕ} (T : Tensor m) (hT : CovariantSobolev.SmoothTensor ad T) (j : ℕ)
      (q : P) (v : Fin (Rank m j) → Tan q) : TS T hT j q v = Jet T j q v :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT j q) v
  have hBase {m : ℕ} (T : Tensor m) (q : P) (v : Fin m → Tan q) :
      Jet T 0 q v = T q v := by
    change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
    exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have hNext {m : ℕ} (T : Tensor m) (hT : CovariantSobolev.SmoothTensor ad T)
      (j : ℕ) (q : P) (t : Tan q) (d : Fin j → Tan q) (v : Fin m → Tan q) :
      Jet (TS T hT j) 1 q (Fin.cons t (pack m j d v)) =
        Jet T (j+1) q (pack m (j+1) (Fin.cons t d) v) := by
    have h := nestedJetAt_same E J g Aref Dref m T hT j 1 q (Fin.cons t (pack m j d v))
    exact h.trans (congrArg (Jet T (j+1) q) (pack_cons m j t d v).symm)
  let realJet {m : ℕ} (T : RealTensor m) (j : ℕ) (q : P) :
      (Fin (Rank m j) → Tan q) → ℝ :=
    CovariantSobolev.jetAt ℝ g Dr T j q
  have hDr (U : Set P) (hU : IsOpen U) :
      ContMDiffCovariantDerivativeOn (F := ℝ) ∞ Dr.toFun U :=
    original_real_trivial_covariant_derivative_smooth_on U hU
  let RS {m : ℕ} (T : RealTensor m) (hT : CovariantSobolev.SmoothTensor ℝ T) (j : ℕ) :
      RealTensor (Rank m j) := OriginalRealHigherJets.smoothJetTensor ℝ g Dr T hT hDr j
  have hRS {m : ℕ} (T : RealTensor m) (hT : CovariantSobolev.SmoothTensor ℝ T) (j : ℕ) :
      CovariantSobolev.SmoothTensor ℝ (RS T hT j) :=
    OriginalRealHigherJets.smoothJetTensor_smooth ℝ g Dr T hT hDr j
  have hRSVal {m : ℕ} (T : RealTensor m) (hT : CovariantSobolev.SmoothTensor ℝ T) (j : ℕ)
      (q : P) (v : Fin (Rank m j) → Tan q) : RS T hT j q v = realJet T j q v :=
    congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr T hT hDr j q) v
  have hRealBase {m : ℕ} (T : RealTensor m) (q : P) (v : Fin m → Tan q) :
      realJet T 0 q v = T q v := by
    change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
    exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have hRealNext {m : ℕ} (T : RealTensor m) (hT : CovariantSobolev.SmoothTensor ℝ T)
      (j : ℕ) (q : P) (t : Tan q) (d : Fin j → Tan q) (v : Fin m → Tan q) :
      realJet (RS T hT j) 1 q (Fin.cons t (pack m j d v)) =
        realJet T (j+1) q (pack m (j+1) (Fin.cons t d) v) := by
    let vec := Fin.cons (α := fun _ : Fin (Rank m j+1) => Tan q) t (pack m j d v)
    let Q := RS T hT j
    have hstep := congrFun (FirstCovariantTensor.firstTensor_full_value ℝ g Dr Q (hRS T hT j) q) vec
    have hs := congrArg (fun F : RealTensor (Rank m (j+1)) => F q vec)
      (OriginalRealHigherJets.smoothJetTensor_succ ℝ g Dr T hT hDr j)
    calc
      _ = FirstCovariantTensor.firstTensor ℝ g Dr Q (hRS T hT j) q vec := hstep.symm
      _ = RS T hT (j+1) q vec := hs.symm
      _ = realJet T (j+1) q vec := hRSVal T hT (j+1) q vec
      _ = _ := congrArg (realJet T (j+1) q) (pack_cons m j t d v).symm
  run_tac liftM (recordBoundary "SAME_REAL_TRIVIAL_AND_ADJOINT_FIRST_STEPS")
  let reindex {k m : ℕ} (T : Tensor k) (e : Fin k ≃ Fin m) : Tensor m :=
    fun q => (T q).domDomCongr e
  have hResmooth {k m : ℕ} (T : Tensor k)
      (hT : CovariantSobolev.SmoothTensor ad T) (e : Fin k ≃ Fin m) :
      CovariantSobolev.SmoothTensor ad (reindex T e) := by
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
    intro U hU X hX
    exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT U hU
      (fun i => X (e i)) (fun i => hX (e i))
  have hReFirst {k m : ℕ} (T : Tensor k) (e : Fin k ≃ Fin m)
      (q : P) (t : Tan q) (v : Fin m → Tan q) :
      Jet (reindex T e) 1 q (Fin.cons t v) = Jet T 1 q (Fin.cons t (fun i => v (e i))) := by
    let field := CovariantSobolev.VectorField (n := 4) (M := P)
    let X : Fin m → field := fun i => FiberBundle.extend (Model 4) (v i)
    let τ : field := FiberBundle.extend (Model 4) t
    let Y : Fin k → field := fun i => X (e i)
    let corrX (i : Fin m) := Function.update X i (CovariantSobolev.leviCivitaFormula g (X i) τ)
    let corrY (i : Fin k) := Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) τ)
    change Dref.val (fun x => T x (fun i => Y i x)) q (τ q) -
      (∑ i : Fin m, T q (fun l => corrX i (e l) q)) =
      Dref.val (fun x => T x (fun i => Y i x)) q (τ q) -
      (∑ i : Fin k, T q (fun l => corrY i l q))
    apply congrArg (fun a => Dref.val (fun x => T x (fun i => Y i x)) q (τ q) - a)
    symm
    apply Fintype.sum_equiv e
    intro i
    apply congrArg (T q)
    funext l
    exact congrArg (fun v : field => v q)
      ((Function.update_apply_equiv_apply X e (e i)
        (CovariantSobolev.leviCivitaFormula g (X (e i)) τ) l).trans
          (by rw [e.symm_apply_apply]; rfl)).symm
  have hSmoothZero (m : ℕ) : CovariantSobolev.SmoothTensor ad (0 : Tensor m) := by
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
    intro U hU Y hY
    change ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
      (Bundle.zeroSection ad (ASDAdjoint.Fiber E)) U
    exact (Bundle.contMDiff_zeroSection ℝ (ASDAdjoint.Fiber E)).contMDiffOn
  have hZero (m : ℕ) (q : P) (v : Fin (m+1) → Tan q) :
      Jet (0 : Tensor m) 1 q v = 0 := by
    have hZeroD := Dref.val.isCovariantDerivativeOnUniv.zero (x := q)
    change Dref.val (0 : (x : P) → ASDAdjoint.Fiber E x) q
      (FiberBundle.extend (Model 4) (v 0) q) - (∑ i : Fin m, (0 : ASDAdjoint.Fiber E q)) = 0
    rw [hZeroD]
    simp
  have hSmoothSum (m : ℕ) (ts : List (Tensor m))
      (hs : ∀ T ∈ ts, CovariantSobolev.SmoothTensor ad T) :
      CovariantSobolev.SmoothTensor ad ts.sum := by
    induction ts with
    | nil => exact hSmoothZero m
    | cons T ts ih =>
      exact smooth_add E J T ts.sum (hs T (by simp)) (ih (fun U hU => hs U (by simp [hU])))
  have hJetSum (m : ℕ) (ts : List (Tensor m))
      (hs : ∀ T ∈ ts, CovariantSobolev.SmoothTensor ad T) (q : P) (v : Fin (m+1) → Tan q) :
      Jet ts.sum 1 q v = (ts.map (fun T => Jet T 1 q v)).sum := by
    induction ts with
    | nil => exact hZero m q v
    | cons T ts ih =>
      have hTail : ∀ U ∈ ts, CovariantSobolev.SmoothTensor ad U :=
        fun U hU => hs U (by simp [hU])
      exact (jetAt_add E J g Aref Dref T ts.sum
        (hs T (by simp)) (hSmoothSum m ts hTail) 1 q v).trans
          (congrArg (Jet T 1 q v + ·) (ih hTail))
  have hEvalSum (m : ℕ) (ts : List (Tensor m)) (q : P) (v : Fin m → Tan q) :
      ts.sum q v = (ts.map (fun T => T q v)).sum := by
    induction ts with
    | nil => rfl
    | cons T ts ih =>
      change T q v + ts.sum q v = T q v + (ts.map (fun T => T q v)).sum
      exact congrArg (T q v + ·) ih
  let TL (n : ℕ) := RS a ha n
  let TR (n : ℕ) := TS b hb n
  let productAt {j : ℕ} (s : OrderedSplit j) :=
    product (Rank p (OrderedSplit.left s)) (Rank r (OrderedSplit.right s)) (TL (OrderedSplit.left s)) (TR (OrderedSplit.right s))
      (hRS a ha _) (hTS b hb _)
  let C₀ {j : ℕ} (s : OrderedSplit j) : Tensor (Rank p (OrderedSplit.left s) + Rank r (OrderedSplit.right s)) :=
    (productAt s).choose
  let term {j : ℕ} (s : OrderedSplit j) : Tensor (Rank (p+r) j) :=
    reindex (C₀ s) (mergedSlots p r s)
  have hTermSmooth {j : ℕ} (s : OrderedSplit j) : CovariantSobolev.SmoothTensor ad (term s) :=
    hResmooth (C₀ s) (productAt s).choose_spec.1 (mergedSlots p r s)
  let value {j : ℕ} (s : OrderedSplit j) (q : P)
      (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :=
    (realJet a (OrderedSplit.left s) q (pack p (OrderedSplit.left s) (leftDirections s d) v)) •
      (Jet b (OrderedSplit.right s) q (pack r (OrderedSplit.right s) (rightDirections s d) w))
  have hTerm {j : ℕ} (s : OrderedSplit j) (q : P)
      (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :
      term s q (pack (p+r) j d (Fin.append v w)) = value s q d v w := by
    exact (congrArg (C₀ s q) (merged_read p r s d v w)).trans
      (((productAt s).choose_spec.2.2.1 q _ _).trans
        (congrArg₂ ((· • ·) : ℝ → ASDAdjoint.Fiber E q → ASDAdjoint.Fiber E q)
          (hRSVal a ha _ q _) (hTSVal b hb _ q _)))
  have hTermNext {j : ℕ} (s : OrderedSplit j) (q : P)
      (t : Tan q) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :
      Jet (term s) 1 q (Fin.cons t (pack (p+r) j d (Fin.append v w))) =
        term (putLeft s) q (pack (p+r) (j+1) (Fin.cons t d) (Fin.append v w)) +
        term (putRight s) q (pack (p+r) (j+1) (Fin.cons t d) (Fin.append v w)) := by
    let dl := leftDirections s d
    let dr := rightDirections s d
    let vl := pack p (OrderedSplit.left s) dl v
    let vr := pack r (OrderedSplit.right s) dr w
    let dd := Fin.cons (α := fun _ : Fin (j+1) => Tan q) t d
    have hslot := merged_read p r s d v w
    have hReadL : leftDirections (putLeft s) dd = Fin.cons t dl ∧
        rightDirections (putLeft s) dd = dr := left_branches s dd
    have hReadR : leftDirections (putRight s) dd = dl ∧
        rightDirections (putRight s) dd = Fin.cons t dr := right_branches s dd
    calc
      _ = Jet (C₀ s) 1 q (Fin.cons t (Fin.append vl vr)) :=
        (hReFirst (C₀ s) (mergedSlots p r s) q t _).trans
          (congrArg (fun x => Jet (C₀ s) 1 q (Fin.cons t x)) hslot)
      _ = (realJet (TL (OrderedSplit.left s)) 1 q (Fin.cons t vl)) • (TR (OrderedSplit.right s) q vr) +
          (TL (OrderedSplit.left s) q vl) • (Jet (TR (OrderedSplit.right s)) 1 q (Fin.cons t vr)) :=
        (productAt s).choose_spec.2.2.2 q t vl vr
      _ = (realJet a ((OrderedSplit.left s)+1) q (pack p ((OrderedSplit.left s)+1) (Fin.cons t dl) v)) • (Jet b (OrderedSplit.right s) q vr) +
          (realJet a (OrderedSplit.left s) q vl) • (Jet b ((OrderedSplit.right s)+1) q (pack r ((OrderedSplit.right s)+1) (Fin.cons t dr) w)) :=
        congrArg₂ (· + ·)
          (congrArg₂ ((· • ·) : ℝ → ASDAdjoint.Fiber E q → ASDAdjoint.Fiber E q)
            (hRealNext a ha _ q t dl v) (hTSVal b hb _ q vr))
          (congrArg₂ ((· • ·) : ℝ → ASDAdjoint.Fiber E q → ASDAdjoint.Fiber E q)
            (hRSVal a ha _ q vl) (hNext b hb _ q t dr w))
      _ = _ := by
        rw [hTerm (putLeft s), hTerm (putRight s)]
        change _ = value (putLeft s) q dd v w + value (putRight s) q dd v w
        simp only [value, hReadL.1, hReadL.2, hReadR.1, hReadR.2, vl, vr]
        rfl
  run_tac liftM (recordBoundary "ACTUAL_B1487_PRODUCT_AT_EVERY_ORDERED_SPLIT")
  have expansion (j : ℕ) : ∀ (q : P) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
      Jet c j q (pack (p+r) j d (Fin.append v w)) =
        ((splits j).map (fun s => term s q (pack (p+r) j d (Fin.append v w)))).sum := by
    induction j with
    | zero =>
      intro q d v w
      rw [pack_zero, hBase, hC]
      change _ = term splitNil q (Fin.append v w) + 0
      rw [add_zero, ← pack_zero (p+r) d (Fin.append v w), hTerm]
      change a q v • b q w =
        (realJet a 0 q (pack p 0 (leftDirections splitNil d) v)) •
          (Jet b 0 q (pack r 0 (rightDirections splitNil d) w))
      rw [pack_zero, pack_zero, hRealBase, hBase]
    | succ j ih =>
      intro q d v w
      let ts := (splits j).map (fun s => term s)
      have hts : ∀ T ∈ ts, CovariantSobolev.SmoothTensor ad T := by
        intro T hT
        obtain ⟨s,hs,hsT⟩ := List.mem_map.mp hT
        rw [← hsT]
        exact hTermSmooth s
      have hEq : TS c hc j = ts.sum := by
        funext x
        apply ContinuousMultilinearMap.ext
        intro zv
        obtain ⟨dx,vx,wx,hx⟩ := split_packed p r j zv
        rw [← hx]
        let packed := pack (p+r) j dx (Fin.append vx wx)
        have hw := hEvalSum (Rank (p+r) j) ts x packed
        have hMap : (ts.map (fun T => T x packed)).sum =
            ((splits j).map (fun s => term s x packed)).sum :=
          congrArg List.sum List.map_map
        exact (hTSVal c hc j x packed).trans ((ih x dx vx wx).trans (hw.trans hMap).symm)
      let t := d 0
      let d' (i : Fin j) := d i.succ
      have hd : Fin.cons t d' = d := by
        funext i
        refine Fin.cases ?_ (fun l => ?_) i <;> rfl
      let atOld := Fin.cons (α := fun _ : Fin (Rank (p+r) j+1) => Tan q)
        t (pack (p+r) j d' (Fin.append v w))
      let atNew := pack (p+r) (j+1) d (Fin.append v w)
      have hstep (s : OrderedSplit j) :
          Jet (term s) 1 q atOld = term (putLeft s) q atNew + term (putRight s) q atNew := by
        simpa only [hd, atOld, atNew] using hTermNext s q t d' v w
      have hlin : Jet ts.sum 1 q atOld =
          ((splits j).map (fun s => Jet (term s) 1 q atOld)).sum := by
        exact (hJetSum _ ts hts q atOld).trans (congrArg List.sum List.map_map)
      calc
        _ = Jet (TS c hc j) 1 q atOld := by
          exact (congrArg (fun x => Jet c (j+1) q (pack (p+r) (j+1) x (Fin.append v w)))
            hd.symm).trans (hNext c hc j q t d' (Fin.append v w)).symm
        _ = Jet ts.sum 1 q atOld := congrArg (fun T => Jet T 1 q atOld) hEq
        _ = ((splits j).map (fun s => Jet (term s) 1 q atOld)).sum := hlin
        _ = ((splits j).map (fun s => term (putLeft s) q atNew + term (putRight s) q atNew)).sum :=
          congrArg List.sum (List.map_congr_left (fun s _ => hstep s))
        _ = _ := pair_map_sum (fun s : OrderedSplit (j+1) => term s q atNew) putLeft putRight (splits j)
  intro q j d v w
  change Jet c j q (pack (p+r) j d (Fin.append v w)) =
    ((parts (List.ofFn d)).map (fun ab =>
      (realJet a ab.1.length q (pack p ab.1.length ab.1.get v)) •
        (Jet b ab.2.length q (pack r ab.2.length ab.2.get w)))).sum
  rw [← list_splits j d, List.map_map]
  refine (expansion j q d v w).trans (congrArg List.sum ?_)
  apply List.map_congr_left
  intro s hs
  exact (hTerm s q d v w).trans (congrArg₂ ((· • ·) : ℝ → ASDAdjoint.Fiber E q → ASDAdjoint.Fiber E q)
    (list_get_eval (fun k => realJet a k q) (leftDirections s d) v).symm
    (list_get_eval (fun k => Jet b k q) (rightDirections s d) w).symm)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
