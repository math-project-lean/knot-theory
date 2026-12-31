import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open private nestedJetAt_same from KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets
open private blockProduct_append from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

universe u

open private smooth_add jetAt_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

set_option backward.isDefEq.respectTransparency false

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1488:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f803a994be87_B1488_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"

private abbrev Rank := CovariantSobolev.tensorRank

private theorem rank_normal (p j : ℕ) : Rank p j = j+p := by
  induction j with
  | zero => simp [Rank, CovariantSobolev.tensorRank]
  | succ j ih =>
    change Rank p j + 1 = j+1+p
    omega

private def pack {V : Type*} (p j : ℕ) (d : Fin j → V) (v : Fin p → V) :
    Fin (Rank p j) → V := fun i => Fin.append d v (Fin.cast (rank_normal p j) i)

private theorem pack_zero {V : Type*} (p : ℕ) (d : Fin 0 → V) (v : Fin p → V) :
    pack p 0 d v = v := by
  funext i
  have hi : Fin.cast (rank_normal p 0) i = Fin.natAdd 0 i := by
    apply Fin.ext
    simp
  change Fin.append d v (Fin.cast (rank_normal p 0) i) = v i
  rw [hi, Fin.append_right]

private theorem append_cons_slots {V : Type*} {j p : ℕ}
    (t : V) (d : Fin j → V) (v : Fin p → V) :
    (fun i : Fin (j+p+1) =>
      Fin.append (Fin.cons (α := fun _ : Fin (j+1) => V) t d) v
        (Fin.cast (by omega : j+p+1 = j+1+p) i)) =
      Fin.cons (α := fun _ : Fin (j+p+1) => V) t (Fin.append d v) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · rw [Fin.cons_zero]
    have h : Fin.cast (by omega : j+p+1 = j+1+p) 0 = Fin.castAdd p 0 := Fin.ext rfl
    rw [h, Fin.append_left, Fin.cons_zero]
  · rw [Fin.cons_succ]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · have h : Fin.cast (by omega : j+p+1 = j+1+p) (Fin.castAdd p a).succ =
          Fin.castAdd p a.succ := Fin.ext rfl
      rw [h, Fin.append_left, Fin.append_left, Fin.cons_succ]
    · have h : Fin.cast (by omega : j+p+1 = j+1+p) (Fin.natAdd j b).succ =
          Fin.natAdd (j+1) b := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
        omega
      rw [h, Fin.append_right, Fin.append_right]

private theorem cast_cons_slots {V : Type*} {j k : ℕ} (h : j = k)
    (t : V) (d : Fin k → V) :
    (fun i : Fin (j+1) => Fin.cons (α := fun _ : Fin (k+1) => V) t d
      (Fin.cast (congrArg (·+1) h) i)) =
      Fin.cons (α := fun _ : Fin (j+1) => V) t (fun i => d (Fin.cast h i)) := by
  subst k
  rfl

private theorem pack_cons {V : Type*} (p j : ℕ) (t : V)
    (d : Fin j → V) (v : Fin p → V) :
    pack p (j+1) (Fin.cons (α := fun _ : Fin (j+1) => V) t d) v =
      Fin.cons (α := fun _ : Fin (Rank p j+1) => V) t (pack p j d v) := by
  calc
    _ = fun i : Fin (Rank p j+1) =>
        (fun a : Fin (j+p+1) =>
          Fin.append (Fin.cons (α := fun _ : Fin (j+1) => V) t d) v
            (Fin.cast (by omega : j+p+1 = j+1+p) a))
          (Fin.cast (congrArg (·+1) (rank_normal p j)) i) := rfl
    _ = fun i : Fin (Rank p j+1) =>
        Fin.cons (α := fun _ : Fin (j+p+1) => V) t (Fin.append d v)
          (Fin.cast (congrArg (·+1) (rank_normal p j)) i) :=
      congrArg (fun f => fun i : Fin (Rank p j+1) =>
        f (Fin.cast (congrArg (·+1) (rank_normal p j)) i)) (append_cons_slots t d v)
    _ = _ := cast_cons_slots (rank_normal p j) t (Fin.append d v)

private theorem split_packed {V : Type*} (p r j : ℕ) (z : Fin (Rank (p+r) j) → V) :
    ∃ (d : Fin j → V) (v : Fin p → V) (w : Fin r → V),
      pack (p+r) j d (Fin.append v w) = z := by
  let f : Fin (j+(p+r)) → V := fun i => z (Fin.cast (rank_normal (p+r) j).symm i)
  let d (i : Fin j) := f (Fin.castAdd (p+r) i)
  let vv (i : Fin (p+r)) := f (Fin.natAdd j i)
  let v (i : Fin p) := vv (Fin.castAdd r i)
  let w (i : Fin r) := vv (Fin.natAdd p i)
  have hvv : Fin.append v w = vv := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp [v]
    · simp [w]
  have hf : Fin.append d vv = f := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp [d]
    · simp [vv]
  refine ⟨d,v,w,?_⟩
  rw [hvv]
  funext i
  exact congrFun hf (Fin.cast (rank_normal (p+r) j) i)

private def front (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp] private theorem front_left {n : ℕ} (i : Fin 1) :
    front n (Sum.inl i) = 0 := by
  apply Fin.ext
  exact i.val_eq_zero

@[simp] private theorem front_right {n : ℕ} (i : Fin n) :
    front n (Sum.inr i) = i.succ := by
  apply Fin.ext
  change 1 + i.val = i.val + 1
  omega

@[simp] private theorem front_symm_zero (n : ℕ) :
    (front n).symm 0 = Sum.inl 0 := (front n).symm_apply_eq.mpr (front_left 0).symm

@[simp] private theorem front_symm_succ {n : ℕ} (i : Fin n) :
    (front n).symm i.succ = Sum.inr i := (front n).symm_apply_eq.mpr (front_right i).symm

private structure OrderedSplit (j : ℕ) where
  left : ℕ
  right : ℕ
  order : Fin left ⊕ Fin right ≃ Fin j

private def splitNil : OrderedSplit 0 := ⟨0,0,finSumFinEquiv⟩

private def putLeft {j : ℕ} (s : OrderedSplit j) : OrderedSplit (j+1) :=
  ⟨s.left+1,s.right,
    (((front s.left).symm.sumCongr (Equiv.refl (Fin s.right))).trans
      (Equiv.sumAssoc (Fin 1) (Fin s.left) (Fin s.right))).trans
      (((Equiv.refl (Fin 1)).sumCongr s.order).trans (front j))⟩

private def flipSplit {j : ℕ} (s : OrderedSplit j) : OrderedSplit j :=
  ⟨s.right,s.left,(Equiv.sumComm _ _).trans s.order⟩

private def putRight {j : ℕ} (s : OrderedSplit j) : OrderedSplit (j+1) :=
  flipSplit (putLeft (flipSplit s))

@[simp] private theorem putLeft_zero {j : ℕ} (s : OrderedSplit j) :
    (putLeft s).order (Sum.inl (0 : Fin (s.left+1))) = 0 := by simp [putLeft]

@[simp] private theorem putLeft_succ {j : ℕ} (s : OrderedSplit j) (i : Fin s.left) :
    (putLeft s).order (Sum.inl i.succ) = (s.order (Sum.inl i)).succ := by simp [putLeft]

@[simp] private theorem putLeft_right {j : ℕ} (s : OrderedSplit j) (i : Fin s.right) :
    (putLeft s).order (Sum.inr i) = (s.order (Sum.inr i)).succ := by simp [putLeft]

@[simp] private theorem putRight_zero {j : ℕ} (s : OrderedSplit j) :
    (putRight s).order (Sum.inr (0 : Fin (s.right+1))) = 0 := by simp [putRight, flipSplit, putLeft]

@[simp] private theorem putRight_succ {j : ℕ} (s : OrderedSplit j) (i : Fin s.right) :
    (putRight s).order (Sum.inr i.succ) = (s.order (Sum.inr i)).succ := by
  simp [putRight, flipSplit, putLeft]

@[simp] private theorem putRight_left {j : ℕ} (s : OrderedSplit j) (i : Fin s.left) :
    (putRight s).order (Sum.inl i) = (s.order (Sum.inl i)).succ := by
  simp [putRight, flipSplit, putLeft]

private def splits : (j : ℕ) → List (OrderedSplit j)
  | 0 => [splitNil]
  | j+1 => (splits j).flatMap (fun s => [putLeft s,putRight s])

private def leftDirections {V : Type*} {j : ℕ} (s : OrderedSplit j) (d : Fin j → V) :
    Fin s.left → V := fun i => d (s.order (Sum.inl i))

private def rightDirections {V : Type*} {j : ℕ} (s : OrderedSplit j) (d : Fin j → V) :
    Fin s.right → V := fun i => d (s.order (Sum.inr i))

private theorem left_branches {V : Type*} {j : ℕ} (s : OrderedSplit j) (d : Fin (j+1) → V) :
    leftDirections (putLeft s) d =
      Fin.cons (α := fun _ : Fin (s.left+1) => V) (d 0) (leftDirections s (fun i => d i.succ)) ∧
    rightDirections (putLeft s) d = rightDirections s (fun i => d i.succ) := by
  constructor
  · funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [leftDirections]
  · funext i
    simp [rightDirections]

private theorem right_branches {V : Type*} {j : ℕ} (s : OrderedSplit j) (d : Fin (j+1) → V) :
    leftDirections (putRight s) d = leftDirections s (fun i => d i.succ) ∧
    rightDirections (putRight s) d =
      Fin.cons (α := fun _ : Fin (s.right+1) => V) (d 0) (rightDirections s (fun i => d i.succ)) := by
  constructor
  · funext i
    simp [leftDirections]
  · funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [rightDirections]

private def parts {V : Type*} (xs : List V) : List (List V × List V) :=
  List.rec (motive := fun _ : List V => List (List V × List V))
      [([], [])] (fun v _ acc =>
        acc.flatMap (fun ab => [(v :: ab.1, ab.2), (ab.1, v :: ab.2)])) xs

private theorem list_splits {V : Type*} (j : ℕ) (d : Fin j → V) :
    (splits j).map (fun s => (List.ofFn (leftDirections s d), List.ofFn (rightDirections s d))) =
      parts (List.ofFn d) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.ofFn_succ]
    change ((splits j).flatMap (fun s => [putLeft s,putRight s])).map _ =
      (parts (List.ofFn (fun i : Fin j => d i.succ))).flatMap
        (fun ab => [(d 0 :: ab.1,ab.2),(ab.1,d 0 :: ab.2)])
    rw [← ih (fun i => d i.succ), List.map_flatMap, List.flatMap_map]
    apply congrArg (fun f => (splits j).flatMap f)
    funext s
    obtain ⟨hl,hr⟩ := left_branches s d
    obtain ⟨hl',hr'⟩ := right_branches s d
    simp [hl, hr, hl', hr']

private def mergedSlots {j : ℕ} (p r : ℕ) (s : OrderedSplit j) :
    Fin (Rank p s.left + Rank r s.right) ≃ Fin (Rank (p+r) j) :=
  (finSumFinEquiv.symm.trans
    (((finCongr (rank_normal p s.left)).trans finSumFinEquiv.symm).sumCongr
      ((finCongr (rank_normal r s.right)).trans finSumFinEquiv.symm))).trans
  ((Equiv.sumSumSumComm (Fin s.left) (Fin p) (Fin s.right) (Fin r)).trans
    ((s.order.sumCongr finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (rank_normal (p+r) j).symm))))

private theorem merged_read {V : Type*} {j : ℕ} (p r : ℕ) (s : OrderedSplit j)
    (d : Fin j → V) (v : Fin p → V) (w : Fin r → V) :
    (fun i => pack (p+r) j d (Fin.append v w) (mergedSlots p r s i)) =
      Fin.append (pack p s.left (leftDirections s d) v)
        (pack r s.right (rightDirections s d) w) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun r' => ?_) i
  · simp only [Fin.append_left, mergedSlots, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, finCongr_apply, pack]
    generalize h : Fin.cast (rank_normal p s.left) l = w'
    refine Fin.addCases (fun l' => ?_) (fun p' => ?_) w' <;>
      simp [leftDirections, Equiv.sumSumSumComm]
  · simp only [Fin.append_right, mergedSlots, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, finCongr_apply, pack]
    generalize h : Fin.cast (rank_normal r s.right) r' = w'
    refine Fin.addCases (fun r' => ?_) (fun p' => ?_) w' <;>
      simp [rightDirections, Equiv.sumSumSumComm]

private theorem pair_map_sum {X Y A : Type*} [AddMonoid A] (f : Y → A)
    (l r : X → Y) (xs : List X) :
    (xs.map (fun x => f (l x) + f (r x))).sum =
      ((xs.flatMap (fun x => [l x,r x])).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ih, add_assoc]

private theorem list_get_eval {V W : Type*} {p j : ℕ}
    (T : ∀ k : ℕ, (Fin (Rank p k) → V) → W) (d : Fin j → V) (v : Fin p → V) :
    T (List.ofFn d).length (pack p (List.ofFn d).length (List.ofFn d).get v) =
      T j (pack p j d v) := by
  have fixed (l : List V) (h : l.length = j)
      (hd : ∀ i : Fin l.length, l.get i = d (Fin.cast h i)) :
      T l.length (pack p l.length l.get v) = T j (pack p j d v) := by
    cases h
    have ht : l.get = d := funext hd
    rw [ht]
  exact fixed (List.ofFn d) List.length_ofFn (List.get_ofFn d)

run_cmd recordBoundary "ORDERED_SPLITS_AND_ORIGINAL_SLOT_REINDEX"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_native_bracket_has_the_literal_ordered_covariant_Leibniz_expansion :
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
  let R := CovariantSobolev.tensorRank;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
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
  ∀ (p r : ℕ) (a : Tensor p) (b : Tensor r),
    CovariantSobolev.SmoothTensor ad a →
    CovariantSobolev.SmoothTensor ad b →
    ∃ c : Tensor (p+r),
      CovariantSobolev.SmoothTensor ad c ∧
      (ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) c) ∧
      ∀ (q : P) (j : ℕ) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        CovariantSobolev.jetAt ad g Dref.val c j q (append q (p+r) j d (Fin.append v w)) =
          ((parts q (List.ofFn d)).map (fun ab =>
            Br q
              (CovariantSobolev.jetAt ad g Dref.val a ab.1.length q
                (append q p ab.1.length ab.1.get v))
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
  intro E g Dref ad hGeom Tan Tensor R Br parts0 rk append p r a b ha hb
  let J := S.adjoint
  let Aref := S.reference.val.val
  have bracket := OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule.the_actual_native_bracket_tensor_is_orbifold_smooth_and_has_the_exact_first_leibniz_rule S hGeom
  obtain ⟨c,hc,hOrb,hC,_⟩ := bracket p r a b ha hb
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
  let TL (n : ℕ) := TS a ha n
  let TR (n : ℕ) := TS b hb n
  let bracketAt {j : ℕ} (s : OrderedSplit j) :=
    bracket (Rank p s.left) (Rank r s.right) (TL s.left) (TR s.right)
      (hTS a ha _) (hTS b hb _)
  let C₀ {j : ℕ} (s : OrderedSplit j) : Tensor (Rank p s.left + Rank r s.right) :=
    (bracketAt s).choose
  let term {j : ℕ} (s : OrderedSplit j) : Tensor (Rank (p+r) j) :=
    reindex (C₀ s) (mergedSlots p r s)
  have hTermSmooth {j : ℕ} (s : OrderedSplit j) : CovariantSobolev.SmoothTensor ad (term s) :=
    hResmooth (C₀ s) (bracketAt s).choose_spec.1 (mergedSlots p r s)
  let value {j : ℕ} (s : OrderedSplit j) (q : P)
      (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :=
    Br q (Jet a s.left q (pack p s.left (leftDirections s d) v))
      (Jet b s.right q (pack r s.right (rightDirections s d) w))
  have hTerm {j : ℕ} (s : OrderedSplit j) (q : P)
      (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :
      term s q (pack (p+r) j d (Fin.append v w)) = value s q d v w := by
    exact (congrArg (C₀ s q) (merged_read p r s d v w)).trans
      (((bracketAt s).choose_spec.2.2.1 q _ _).trans
        (congrArg₂ (Br q) (hTSVal a ha _ q _) (hTSVal b hb _ q _)))
  have hTermNext {j : ℕ} (s : OrderedSplit j) (q : P)
      (t : Tan q) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q) :
      Jet (term s) 1 q (Fin.cons t (pack (p+r) j d (Fin.append v w))) =
        term (putLeft s) q (pack (p+r) (j+1) (Fin.cons t d) (Fin.append v w)) +
        term (putRight s) q (pack (p+r) (j+1) (Fin.cons t d) (Fin.append v w)) := by
    let dl := leftDirections s d
    let dr := rightDirections s d
    let vl := pack p s.left dl v
    let vr := pack r s.right dr w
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
      _ = Br q (Jet (TL s.left) 1 q (Fin.cons t vl)) (TR s.right q vr) +
          Br q (TL s.left q vl) (Jet (TR s.right) 1 q (Fin.cons t vr)) :=
        (bracketAt s).choose_spec.2.2.2 q t vl vr
      _ = Br q (Jet a (s.left+1) q (pack p (s.left+1) (Fin.cons t dl) v)) (Jet b s.right q vr) +
          Br q (Jet a s.left q vl) (Jet b (s.right+1) q (pack r (s.right+1) (Fin.cons t dr) w)) :=
        congrArg₂ (· + ·)
          (congrArg₂ (Br q) (hNext a ha _ q t dl v) (hTSVal b hb _ q vr))
          (congrArg₂ (Br q) (hTSVal a ha _ q vl) (hNext b hb _ q t dr w))
      _ = _ := by
        rw [hTerm (putLeft s), hTerm (putRight s)]
        change _ = value (putLeft s) q dd v w + value (putRight s) q dd v w
        simp only [value, hReadL.1, hReadL.2, hReadR.1, hReadR.2, vl, vr]
        rfl
  have expansion (j : ℕ) : ∀ (q : P) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
      Jet c j q (pack (p+r) j d (Fin.append v w)) =
        ((splits j).map (fun s => term s q (pack (p+r) j d (Fin.append v w)))).sum := by
    induction j with
    | zero =>
      intro q d v w
      rw [pack_zero, hBase, hC]
      change _ = term splitNil q (Fin.append v w) + 0
      rw [add_zero, ← pack_zero (p+r) d (Fin.append v w), hTerm]
      simp only [value, splitNil, pack_zero, hBase, Br]
      rfl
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
      Br q (Jet a ab.1.length q (pack p ab.1.length ab.1.get v))
        (Jet b ab.2.length q (pack r ab.2.length ab.2.get w)))).sum
  rw [← list_splits j d, List.map_map]
  refine (expansion j q d v w).trans (congrArg List.sum ?_)
  apply List.map_congr_left
  intro s hs
  exact (hTerm s q d v w).trans (congrArg₂ (Br q)
    (list_get_eval (fun k => Jet a k q) (leftDirections s d) v).symm
    (list_get_eval (fun k => Jet b k q) (rightDirections s d) w).symm)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_native_bracket_has_the_literal_ordered_covariant_Leibniz_expansion

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
