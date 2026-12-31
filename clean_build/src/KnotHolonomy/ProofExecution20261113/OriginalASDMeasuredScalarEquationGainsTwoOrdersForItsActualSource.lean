import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasItsPhysicalInnerH2
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource
import KnotHolonomy.ProofExecution20261113.OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredScalarEquationGainsTwoOrdersForItsActualSource

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1406:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1406_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_1c725b9d6bf1_B1406_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


set_option linter.unusedSectionVars false

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Word := List (Fin 4)
private abbrev idX (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private abbrev der {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : X → F) (x : X) := fderiv ℝ f x (idX i)
private abbrev volX := (volume : Measure X)
private abbrev m (S : Set X) := volX.restrict S

private abbrev Test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set X) (v : X → F) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ S

elab "comm1406% " name:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource
  let root := Lean.Name.num ((Lean.Name.str Lean.Name.anonymous "_private").append mod) 0
  Lean.Meta.mkConstWithFreshMVarLevels (root.append (mod.str name.getString))

elab "prior1406% " k:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet
  let root := Lean.Name.num ((Lean.Name.str Lean.Name.anonymous "_private").append mod) 0
  Lean.Meta.mkConstWithFreshMVarLevels (root.append (mod ++ k.getString.toName))

section WeakLaws
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private abbrev End (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := F →L[ℝ] F
private abbrev Lop := (X → F) → X → F

private def pairing (μ : Measure X) (f p : X → F) : ℝ := ∫ x, inner ℝ (f x) (p x) ∂μ

private abbrev Weak (S : Set X) (i : Fin 4) (f df : X → F) : Prop :=
  ∀ v, Test S v → pairing (m S) df v = -pairing (m S) f (der i v)

private abbrev Equation (S : Set X) (P : Lop (F := F)) (f g : X → F) : Prop :=
  ∀ v, Test S v → pairing (m S) f (P v) = pairing (m S) g v

private abbrev Local2 (μ : Measure X) (f : X → F) :=
  ∀ K : Set X, IsCompact K → MemLp f 2 (μ.restrict K)

private theorem local2_of_mem {μ : Measure X} {f : X → F} (hf : MemLp f 2 μ) :
    Local2 μ f := fun K _ => hf.restrict K

private theorem pair_add {μ : Measure X} {S : Set X} {f g v : X → F}
    [IsFiniteMeasureOnCompacts μ] (hf : Local2 μ f) (hg : Local2 μ g) (hv : Test S v) :
    pairing μ (fun x => f x + g x) v = pairing μ f v + pairing μ g v :=
  (comm1406% "pair_add_left") hf hg hv

private theorem pair_sub {μ : Measure X} {S : Set X} {f g v : X → F}
    [IsFiniteMeasureOnCompacts μ] (hf : Local2 μ f) (hg : Local2 μ g) (hv : Test S v) :
    pairing μ (fun x => f x - g x) v = pairing μ f v - pairing μ g v :=
  (comm1406% "pair_sub_left") hf hg hv

private theorem pair_sum {μ : Measure X} {S : Set X} {v : X → F}
    [IsFiniteMeasureOnCompacts μ] (f : Fin 4 → X → F) (hf : ∀ i, Local2 μ (f i)) (hv : Test S v) :
    pairing μ (fun x => ∑ i, f i x) v = ∑ i, pairing μ (f i) v :=
  (comm1406% "pair_sum_left") f hf hv

private theorem pair_ae {μ : Measure X} {f g : X → F} (h : f =ᵐ[μ] g) (v : X → F) :
    pairing μ f v = pairing μ g v :=
  integral_congr_ae (h.mono fun _ hx => congrArg (fun a => inner ℝ a _) hx)

private theorem pair_restrict {S T : Set X} (hST : S ⊆ T) (hS : MeasurableSet S)
    (f v : X → F) (hv : Test S v) : pairing (m T) f v = pairing (m S) f v :=
  (prior1406% "pair_restrict") hST hS f v hv

private theorem restrict_weak {S T : Set X} (hST : S ⊆ T) (hS : MeasurableSet S)
    {i : Fin 4} {f df : X → F} (h : Weak T i f df) : Weak S i f df :=
  (prior1406% "restrict_weak") hST hS h

private theorem weak_congr {S : Set X} {i : Fin 4} {f g df dg : X → F}
    (hf : f =ᵐ[m S] g) (hdf : df =ᵐ[m S] dg) (h : Weak S i f df) : Weak S i g dg :=
  (prior1406% "weak_congr") hf hdf h

private theorem eqn_congr {S : Set X} {P : Lop (F := F)} {f g f' g' : X → F}
    (hf : f =ᵐ[m S] f') (hg : g =ᵐ[m S] g') (h : Equation S P f g) :
    Equation S P f' g' :=
  (prior1406% "eqn_congr") hf hg h

private theorem equation_operator_eq {S : Set X} (hS : MeasurableSet S)
    {P Q : Lop (F := F)} {f g : X → F} (hPQ : ∀ v, Set.EqOn (P v) (Q v) S)
    (h : Equation S P f g) : Equation S Q f g :=
  (prior1406% "equation_operator_eq") hS hPQ h

private theorem eqn_restrict {S T : Set X} (hST : S ⊆ T) (hS : MeasurableSet S)
    {P : Lop (F := F)} (hP : ∀ v, Test S v → Test S (P v))
    {f g : X → F} (h : Equation T P f g) : Equation S P f g :=
  (prior1406% "eqn_restrict") hST hS hP h

private theorem unique_weak_value {S : Set X} (hS : IsOpen S) {f g : X → F}
    (hf : MemLp f 2 (m S)) (hg : MemLp g 2 (m S))
    (h : ∀ v, Test S v → pairing (m S) f v = pairing (m S) g v) :
    f =ᵐ[m S] g :=
  (prior1406% "unique_weak_value") hS hf hg h

end WeakLaws

run_cmd recordBoundary "ACTUAL_WEAK_RESTRICTION_AND_COMPACT_TEST_UNIQUENESS"

section SmoothSources
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A finite expression in ordered weak jets, with actual smooth endomorphism coefficients. -/
private inductive Source (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  | zero
  | atom (a : X → End F) (ha : ContDiff ℝ ∞ a) (w : Word)
  | add (a b : Source F)
  | sub (a b : Source F)
  | sum4 (terms : Fin 4 → Source F)

private def Source.eval (J : Word → X → F) (x : X) : Source F → F
  | .zero => 0
  | .atom a _ w => a x (J w x)
  | .add a b => a.eval J x + b.eval J x
  | .sub a b => a.eval J x - b.eval J x
  | .sum4 terms => ∑ j : Fin 4, (terms j).eval J x

private def Source.Bound (n : ℕ) : Source F → Prop
  | .zero => True
  | .atom _ _ w => w.length ≤ n
  | .add a b => a.Bound n ∧ b.Bound n
  | .sub a b => a.Bound n ∧ b.Bound n
  | .sum4 terms => ∀ j, (terms j).Bound n

private theorem deriv_smooth {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : X → H} (ha : ContDiff ℝ ∞ a) (i : Fin 4) : ContDiff ℝ ∞ (der i a) :=
  (comm1406% "partial_smooth") ha i

private def Source.derive (i : Fin 4) : Source F → Source F
  | .zero => .zero
  | .atom a ha w => .add (.atom (der i a) (deriv_smooth ha i) w) (.atom a ha (i :: w))
  | .add a b => .add (a.derive i) (b.derive i)
  | .sub a b => .sub (a.derive i) (b.derive i)
  | .sum4 terms => .sum4 (fun j => (terms j).derive i)

private theorem Source.derive_bound {n : ℕ} (i : Fin 4) (a : Source F)
    (ha : a.Bound n) : (a.derive i).Bound (n+1) := by
  induction a with
  | zero => trivial
  | atom a h w =>
      exact ⟨Nat.le_succ_of_le ha,Nat.succ_le_succ ha⟩
  | add a b ih₁ ih₂ => exact ⟨ih₁ ha.1,ih₂ ha.2⟩
  | sub a b ih₁ ih₂ => exact ⟨ih₁ ha.1,ih₂ ha.2⟩
  | sum4 terms ih => exact fun j => ih j (ha j)

private theorem Source.eval_congr {J J' : Word → X → F} {n : ℕ} (a : Source F)
    (ha : a.Bound n) (h : ∀ w, w.length ≤ n → J w = J' w) :
    (fun x => a.eval J x) = fun x => a.eval J' x := by
  induction a with
  | zero => rfl
  | atom a hA w =>
      funext x
      exact congrArg (a x) (congrFun (h w ha) x)
  | add a b ih₁ ih₂ =>
      funext x
      exact congrArg₂ (· + ·) (congrFun (ih₁ ha.1) x) (congrFun (ih₂ ha.2) x)
  | sub a b ih₁ ih₂ =>
      funext x
      exact congrArg₂ (· - ·) (congrFun (ih₁ ha.1) x) (congrFun (ih₂ ha.2) x)
  | sum4 terms ih =>
      funext x
      exact Finset.sum_congr rfl fun j _ => congrFun (ih j (ha j)) x

private theorem Source.memLp_eval {S K : Set X} (hSK : S ⊆ K) (hK : IsCompact K)
    {J : Word → X → F} (hJ : ∀ w, MemLp (J w) 2 (m S)) (a : Source F) :
    MemLp (fun x => a.eval J x) 2 (m S) := by
  induction a with
  | zero => exact MemLp.zero
  | atom a ha w =>
      have h := (comm1406% "local_apply") (local2_of_mem (hJ w)) ha.continuous K hK
      have hMeas := hK.isClosed.measurableSet
      rw [Measure.restrict_restrict hMeas,inter_eq_right.mpr hSK] at h
      exact h
  | add a b ih₁ ih₂ => exact ih₁.add ih₂
  | sub a b ih₁ ih₂ => exact ih₁.sub ih₂
  | sum4 terms ih => exact memLp_finsetSum (s := Finset.univ) (fun j _ => ih j)

private abbrev adjCLM : End F →L[ℝ] End F :=
  ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap

private theorem smooth_adjoint {a : X → End F} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x => (a x).adjoint) := by
  let L : End F →L[ℝ] End F := adjCLM
  exact L.contDiff.comp ha

private theorem weak_of_application {S K : Set X} (hSK : S ⊆ K) (hK : IsCompact K)
    {f df : X → F} (hf : MemLp f 2 (m S)) (hdf : MemLp df 2 (m S)) {i : Fin 4}
    (hw : Weak S i f df) {a : X → End F} (ha : ContDiff ℝ ∞ a) :
    Weak S i (fun x => a x (f x)) (fun x => der i a x (f x) + a x (df x)) := by
  intro v hv
  have hA (x : X) : der i (fun y => (a y).adjoint) x = (der i a x).adjoint :=
    (comm1406% "partial_comp") adjCLM ha i x
  have h := (comm1406% "operator_ibp") (local2_of_mem hf) hw hv (smooth_adjoint ha)
  have hL : pairing (m S) f (fun x => (a x).adjoint (der i v x)) =
      pairing (m S) (fun x => a x (f x)) (der i v) := by
    have hp : pairing (m S) f (fun x => (a x).adjoint (der i v x)) =
        pairing (m S) (fun x => (a x).adjoint.adjoint (f x)) (der i v) :=
      (comm1406% "pair_adjoint") (m S) (fun x => (a x).adjoint) f (der i v)
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hp
  have hD : pairing (m S) (fun x => (der i (fun y => (a y).adjoint) x).adjoint (f x)) v =
      pairing (m S) (fun x => der i a x (f x)) v := by
    simp only [hA,ContinuousLinearMap.adjoint_adjoint]
  have hL₂ : MemLp (fun x => der i a x (f x)) 2 (m S) := (Source.atom (der i a) (deriv_smooth ha i) []).memLp_eval hSK hK
    (J := fun _ => f) (fun _ => hf)
  have hR₂ : MemLp (fun x => a x (df x)) 2 (m S) := (Source.atom a ha []).memLp_eval hSK hK (J := fun _ => df) (fun _ => hdf)
  change pairing (m S) f (fun x => (a x).adjoint (der i v x)) =
    -(pairing (m S) (fun x => (a x).adjoint.adjoint (df x)) v +
      pairing (m S) (fun x => (der i (fun y => (a y).adjoint) x).adjoint (f x)) v) at h
  rw [hL,hD] at h
  simp only [ContinuousLinearMap.adjoint_adjoint] at h
  rw [pair_add (local2_of_mem hL₂) (local2_of_mem hR₂) hv]
  linarith

private theorem Source.eval_weak {S K : Set X} (hSK : S ⊆ K) (hK : IsCompact K)
    {J : Word → X → F} (hJ : ∀ w, MemLp (J w) 2 (m S)) {n : ℕ} (i : Fin 4)
    (hW : ∀ (w : Word) (j : Fin 4), w.length ≤ n → Weak S j (J w) (J (j :: w)))
    (a : Source F) (ha : a.Bound n) :
    Weak S i (fun x => a.eval J x) (fun x => (a.derive i).eval J x) := by
  induction a with
  | zero =>
      intro v _
      simp [pairing,Source.eval,Source.derive]
  | atom a hA w => exact weak_of_application hSK hK (hJ w) (hJ (i :: w)) (hW w i ha) hA
  | add a b ih₁ ih₂ =>
      intro v hv
      have hd := (comm1406% "test_partial") hv i
      change pairing (m S) (fun x => (a.derive i).eval J x + (b.derive i).eval J x) v =
        -pairing (m S) (fun x => a.eval J x + b.eval J x) (der i v)
      rw [pair_add (local2_of_mem ((a.derive i).memLp_eval hSK hK hJ))
          (local2_of_mem ((b.derive i).memLp_eval hSK hK hJ)) hv,
        pair_add (local2_of_mem (a.memLp_eval hSK hK hJ))
          (local2_of_mem (b.memLp_eval hSK hK hJ)) hd,ih₁ ha.1 v hv,ih₂ ha.2 v hv]
      ring
  | sub a b ih₁ ih₂ =>
      intro v hv
      have hd := (comm1406% "test_partial") hv i
      change pairing (m S) (fun x => (a.derive i).eval J x - (b.derive i).eval J x) v =
        -pairing (m S) (fun x => a.eval J x - b.eval J x) (der i v)
      rw [pair_sub (local2_of_mem ((a.derive i).memLp_eval hSK hK hJ))
          (local2_of_mem ((b.derive i).memLp_eval hSK hK hJ)) hv,
        pair_sub (local2_of_mem (a.memLp_eval hSK hK hJ))
          (local2_of_mem (b.memLp_eval hSK hK hJ)) hd,ih₁ ha.1 v hv,ih₂ ha.2 v hv]
      ring
  | sum4 terms ih =>
      intro v hv
      have hd := (comm1406% "test_partial") hv i
      change pairing (m S) (fun x => ∑ j : Fin 4, ((terms j).derive i).eval J x) v =
        -pairing (m S) (fun x => ∑ j : Fin 4, (terms j).eval J x) (der i v)
      rw [pair_sum (fun j x => ((terms j).derive i).eval J x)
          (fun j => local2_of_mem (((terms j).derive i).memLp_eval hSK hK hJ)) hv,
        pair_sum (fun j x => (terms j).eval J x)
          (fun j => local2_of_mem ((terms j).memLp_eval hSK hK hJ)) hd,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => ih j (ha j) v hv

end SmoothSources

run_cmd recordBoundary "EXACT_SMOOTH_COEFFICIENT_COMMUTATOR_EXPRESSIONS"

section Commutator
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private structure Coefficients (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  a : Fin 4 → Fin 4 → X → ℝ
  b : Fin 4 → X → End F
  c : X → End F
  smoothA : ∀ j k, ContDiff ℝ ∞ (a j k)
  smoothB : ∀ j, ContDiff ℝ ∞ (b j)
  smoothC : ContDiff ℝ ∞ c

private def Coefficients.op (C : Coefficients F) : Lop (F := F) := fun v x =>
  (∑ j : Fin 4, ∑ k : Fin 4, C.a j k x • der j (der k v) x) +
    (∑ j : Fin 4, C.b j x (der j v x)) + C.c x (v x)

private theorem Coefficients.test_op (C : Coefficients F) {S : Set X} {v : X → F}
    (hv : Test S v) : Test S (C.op v) :=
  (comm1406% "operator_test") hv C.smoothA C.smoothB C.smoothC

private def scalarAtom (a : X → ℝ) (ha : ContDiff ℝ ∞ a) (w : Word) : Source F :=
  .atom (fun x => a x • ContinuousLinearMap.id ℝ F) (ha.smul contDiff_const) w

private def Coefficients.adjointDiff (C : Coefficients F) (i : Fin 4) (w : Word) : Source F :=
  let A := fun j k => der i (C.a j k)
  let hA := fun j k => deriv_smooth (C.smoothA j k) i
  let B := fun j => der i (C.b j)
  let hB := fun j => deriv_smooth (C.smoothB j) i
  .add
    (.sub
      (.sum4 fun j => .sum4 fun k =>
        .add
          (.add
            (scalarAtom (der k (der j (A j k))) (deriv_smooth (deriv_smooth (hA j k) j) k) w)
            (scalarAtom (der j (A j k)) (deriv_smooth (hA j k) j) (k :: w)))
          (.add
            (scalarAtom (der k (A j k)) (deriv_smooth (hA j k) k) (j :: w))
            (scalarAtom (A j k) (hA j k) (k :: j :: w))))
      (.sum4 fun j => .add
        (.atom (fun x => (der j (B j) x).adjoint) (smooth_adjoint (deriv_smooth (hB j) j)) w)
        (.atom (fun x => (B j x).adjoint) (smooth_adjoint (hB j)) (j :: w))))
    (.atom (fun x => (der i C.c x).adjoint) (smooth_adjoint (deriv_smooth C.smoothC i)) w)

private theorem Coefficients.adjointDiff_bound (C : Coefficients F) (i : Fin 4) (w : Word) :
    (C.adjointDiff i w).Bound (w.length + 2) := by
  simp only [Coefficients.adjointDiff,scalarAtom,Source.Bound,List.length_cons]
  exact ⟨⟨fun _ _ => ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,
    fun _ => ⟨by omega,by omega⟩⟩,by omega⟩

private theorem Coefficients.derive_source_equation (C : Coefficients F)
    {S K : Set X} (hS : IsOpen S) (hSK : S ⊆ K) (hK : IsCompact K)
    {J : Word → X → F} (hM : ∀ w, MemLp (J w) 2 (m S))
    {n : ℕ} (hW : ∀ w i, w.length ≤ n+1 → Weak S i (J w) (J (i :: w)))
    (w : Word) (hw : w.length ≤ n) (e : Source F) (he : e.Bound (n+1))
    (z : X → F) (dz : Fin 4 → X → F) (hz : MemLp z 2 (m S))
    (hDz : ∀ j, MemLp (dz j) 2 (m S)) (hZ : ∀ j, Weak S j z (dz j))
    (hEq : Equation S C.op (J w) (fun x => z x + e.eval J x)) (i : Fin 4) :
    Equation S C.op (J (i :: w))
      (fun x => dz i x + (Source.sub (e.derive i) (C.adjointDiff i w)).eval J x) := by
  let L := Lp F 2 (m S)
  let q (v : Word) : L := (hM v).toLp (J v)
  have hq (v : Word) : (fun x => q v x) =ᵐ[m S] J v := (hM v).coeFn_toLp
  let rhs : X → F := fun x => z x + e.eval J x
  have hRhsM : MemLp rhs 2 (m S) := hz.add (e.memLp_eval hSK hK hM)
  let g : L := hRhsM.toLp rhs
  have hg : (fun x => g x) =ᵐ[m S] rhs := hRhsM.coeFn_toLp
  let drhs (j : Fin 4) : X → F := fun x => dz j x + (e.derive j).eval J x
  have hDrhsM (j : Fin 4) : MemLp (drhs j) 2 (m S) :=
    (hDz j).add ((e.derive j).memLp_eval hSK hK hM)
  let dg (j : Fin 4) : L := (hDrhsM j).toLp (drhs j)
  have hdg (j : Fin 4) : (fun x => dg j x) =ᵐ[m S] drhs j := (hDrhsM j).coeFn_toLp
  have hEq' : Equation S C.op (fun x => q w x) (fun x => g x) :=
    eqn_congr (hq w).symm hg.symm hEq
  have hDu (j : Fin 4) : Weak S j (fun x => q w x) (fun x => q (j :: w) x) :=
    weak_congr (hq w).symm (hq (j :: w)).symm (hW w j (by omega))
  have hDdu (j k : Fin 4) : Weak S j (fun x => q (k :: w) x) (fun x => q (j :: k :: w) x) :=
    weak_congr (hq (k :: w)).symm (hq (j :: k :: w)).symm (hW (k :: w) j (by simp; omega))
  have hDg (j : Fin 4) : Weak S j (fun x => g x) (fun x => dg j x) := by
    apply weak_congr hg.symm (hdg j).symm
    intro v hv
    have hd := (comm1406% "test_partial") hv j
    change pairing (m S) (fun x => dz j x + (e.derive j).eval J x) v =
      -pairing (m S) (fun x => z x + e.eval J x) (der j v)
    rw [pair_add (local2_of_mem (hDz j))
          (local2_of_mem ((e.derive j).memLp_eval hSK hK hM)) hv,
      pair_add (local2_of_mem hz) (local2_of_mem (e.memLp_eval hSK hK hM)) hd,
      hZ j v hv, e.eval_weak hSK hK hM j hW he v hv]
    ring
  obtain ⟨_, hComm⟩ :=
    OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource.the_same_local_weak_reciprocal_derivatives_have_the_exact_differentiated_coefficient_source
      F S hS C.a C.b C.c C.smoothA C.smoothB C.smoothC
      (q w) g (fun j => q (j :: w)) dg (fun j k => q (j :: k :: w)) hEq' hDu hDdu hDg
  intro v hv
  rw [← pair_ae (hq (i :: w))]
  refine ((hComm i v hv).2.2).trans ?_
  apply integral_congr_ae
  have hqAll : ∀ᵐ x ∂m S, ∀ w, q w x = J w x := ae_all_iff.mpr hq
  filter_upwards [hqAll,hdg i] with x hq' hdg'
  apply congrArg (fun y => inner ℝ y (v x))
  simp only [Coefficients.adjointDiff,Source.eval,scalarAtom,smul_apply,
    ContinuousLinearMap.id_apply,hq',hdg',drhs]
  abel

end Commutator

section Bootstrap
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private abbrev ball (x₀ : X) (s : ℝ) : Set X := Metric.ball x₀ s

private def InnerGain (C : Coefficients F) (x₀ : X) (R : ℝ) : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t < R → ∀ u g : X → F,
    MemLp u 2 (m (ball x₀ t)) → MemLp g 2 (m (ball x₀ t)) →
    Equation (ball x₀ t) C.op u g →
    ∃ (du : Fin 4 → Lp F 2 (m (ball x₀ s))) (ddu : Fin 4 → Fin 4 → Lp F 2 (m (ball x₀ s))),
      (∀ i, Weak (ball x₀ s) i u (du i)) ∧
      ∀ i j, Weak (ball x₀ s) i (du j) (ddu i j)

private structure Stage (C : Coefficients F) (S : Set X) (u : X → F) (z : Word → X → F) (n : ℕ) where
  J : Word → X → F
  memJ : ∀ w, MemLp (J w) 2 (m S)
  root : J [] = u
  weakJ : ∀ w i, w.length ≤ n → Weak S i (J w) (J (i :: w))
  rhs : Word → Source F
  rhsBound : ∀ w, w.length ≤ n → (rhs w).Bound (w.length+1)
  equation : ∀ w, w.length ≤ n → Equation S C.op (J w) (fun x => z w x + (rhs w).eval J x)

private theorem initialStage {C : Coefficients F} {S : Set X} {u : X → F}
    {z : Word → X → F} (hu : MemLp u 2 (m S)) (he : Equation S C.op u (z []))
    (du : Fin 4 → Lp F 2 (m S)) (hd : ∀ i, Weak S i u (du i)) :
    Nonempty (Stage C S u z 0) := by
  let J : Word → X → F
    | [] => u
    | [i] => du i
    | _ :: _ :: _ => 0
  have hm : ∀ w, MemLp (J w) 2 (m S)
    | [] => hu
    | [i] => Lp.memLp (du i)
    | _ :: _ :: _ => MemLp.zero
  refine ⟨⟨J,hm,rfl,?_,fun _ => .zero,?_,?_⟩⟩
  · intro w i hw
    have hw' : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact hd i
  · intro _ _
    trivial
  · intro w hw
    have hw' : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    simpa only [Source.eval, add_zero] using he

private theorem advance_values {C : Coefficients F} {x₀ : X} {R s t : ℝ}
    (gain : InnerGain C x₀ R) (hs : 0 < s) (hst : s < t) (ht : t < R)
    {K : Set X} (hK : IsCompact K) (hTK : ball x₀ t ⊆ K)
    {u : X → F} {z : Word → X → F} {n : ℕ} (old : Stage C (ball x₀ t) u z n)
    (hZm : ∀ w, MemLp (z w) 2 (m (ball x₀ t))) :
    ∃ J' : Word → X → F, (∀ w, MemLp (J' w) 2 (m (ball x₀ s))) ∧
      (∀ w i, w.length ≤ n+1 → Weak (ball x₀ s) i (J' w) (J' (i :: w))) ∧
      (∀ w, w.length ≤ n+1 → J' w = old.J w) := by
  classical
  let S := ball x₀ s
  let T := ball x₀ t
  have hS : IsOpen S := Metric.isOpen_ball
  have hST : S ⊆ T := Metric.ball_subset_ball hst.le
  have hSK : S ⊆ K := hST.trans hTK
  let J := old.J
  have hJm (w : Word) : MemLp (J w) 2 (m S) :=
    (old.memJ w).mono_measure (Measure.restrict_mono_set _ hST)
  have hWeak (w : Word) (i : Fin 4) (hw : w.length ≤ n) :
      Weak S i (J w) (J (i :: w)) := restrict_weak hST hS.measurableSet (old.weakJ w i hw)
  have hDdu (w : Word) (hw : w.length ≤ n) :
      ∃ dd : Fin 4 → Fin 4 → Lp F 2 (m S), ∀ i j, Weak S i (J (j :: w)) (dd i j) := by
    let e := old.rhs w
    obtain ⟨du,dd,hDu,hDd⟩ := gain s t hs hst ht (J w) (fun x => z w x + e.eval J x) (old.memJ w)
      ((hZm w).add (e.memLp_eval hTK hK old.memJ)) (old.equation w hw)
    have hSame (j : Fin 4) : (fun x => du j x) =ᵐ[m S] J (j :: w) := by
      apply unique_weak_value hS (Lp.memLp _) (hJm _)
      intro v hv
      exact (hDu j v hv).trans ((hWeak w j hw) v hv).symm
    exact ⟨dd,fun i j => weak_congr (hSame j) (EventuallyEq.rfl) (hDd i j)⟩
  let dd (w : Word) : Fin 4 → Fin 4 → Lp F 2 (m S) :=
    if h : w.length ≤ n then Classical.choose (hDdu w h) else 0
  have hdd (w : Word) (hw : w.length ≤ n) (i j : Fin 4) :
      Weak S i (J (j :: w)) (dd w i j) := by
    simpa only [dd,dite_eq_left hw] using Classical.choose_spec (hDdu w hw) i j
  let J' (w : Word) : X → F :=
    if w.length ≤ n+1 then J w else
      match w with
      | i :: j :: q => dd q i j
      | _ => 0
  have oldValue (w : Word) (hw : w.length ≤ n+1) : J' w = J w := by
    simp only [J',ite_eq_left hw]
  have newValue (i j : Fin 4) (w : Word) (hw : w.length = n) : J' (i :: j :: w) = dd w i j := by
    have hn : ¬(i :: j :: w).length ≤ n+1 := by simp only [List.length_cons,hw]; omega
    simp only [J',ite_eq_right hn]
  have hm (w : Word) : MemLp (J' w) 2 (m S) := by
    by_cases hw : w.length ≤ n+1
    · rw [oldValue w hw]
      exact hJm w
    · cases w with
      | nil => simp at hw
      | cons i w =>
          cases w with
          | nil => simp at hw
          | cons j w =>
              simp only [J',ite_eq_right hw]
              exact Lp.memLp _
  have hNewWeak (w : Word) (i : Fin 4) (hw : w.length ≤ n+1) :
      Weak S i (J' w) (J' (i :: w)) := by
    by_cases hw' : w.length ≤ n
    · have hi : (i :: w).length ≤ n+1 := Nat.succ_le_succ hw'
      rw [oldValue w hw,oldValue (i :: w) hi]
      exact hWeak w i hw'
    · have hl : w.length = n+1 := by omega
      cases w with
      | nil => simp at hl
      | cons j r =>
          have hr : r.length = n := by simp only [List.length_cons] at hl; omega
          rw [oldValue (j :: r) hw,newValue i j r hr]
          exact hdd r hr.le i j
  exact ⟨J',hm,hNewWeak,oldValue⟩

private theorem advance_stage {C : Coefficients F} {x₀ : X} {R s t : ℝ}
    (gain : InnerGain C x₀ R) (hs : 0 < s) (hst : s < t) (ht : t < R)
    {K : Set X} (hK : IsCompact K) (hTK : ball x₀ t ⊆ K)
    {u : X → F} {z : Word → X → F} {n : ℕ} (old : Stage C (ball x₀ t) u z n)
    (hZm : ∀ w, MemLp (z w) 2 (m (ball x₀ t)))
    (hZw : ∀ w i, w.length ≤ n → Weak (ball x₀ t) i (z w) (z (i :: w))) :
    Nonempty (Stage C (ball x₀ s) u z (n+1)) := by
  let S := ball x₀ s
  let T := ball x₀ t
  have hS : IsOpen S := Metric.isOpen_ball
  have hST : S ⊆ T := Metric.ball_subset_ball hst.le
  have hSK : S ⊆ K := hST.trans hTK
  have hZSmall (w : Word) : MemLp (z w) 2 (m S) :=
    (hZm w).mono_measure (Measure.restrict_mono_set _ hST)
  obtain ⟨J',hm,hNewWeak,oldValue⟩ := advance_values gain hs hst ht hK hTK old hZm
  have hOldEq (w : Word) (hw : w.length ≤ n) :
      Equation S C.op (J' w) (fun x => z w x + (old.rhs w).eval J' x) := by
    have hw' : w.length ≤ n+1 := by omega
    have he := (old.rhs w).eval_congr (old.rhsBound w hw)
      (fun q hq => (oldValue q (by omega)).symm)
    have heSum := congrArg (fun f : X → F => fun x => z w x + f x) he
    rw [oldValue w hw',← heSum]
    exact eqn_restrict hST hS.measurableSet (fun _ hv => C.test_op hv) (old.equation w hw)
  let rhs' (w : Word) : Source F :=
    if w.length ≤ n then old.rhs w else
      match w with
      | i :: q => .sub ((old.rhs q).derive i) (C.adjointDiff i q)
      | [] => .zero
  have hRoot : J' [] = u := (oldValue [] (by simp)).trans old.root
  refine ⟨⟨J',hm,hRoot,hNewWeak,rhs',?_,?_⟩⟩
  · intro w hw
    by_cases h : w.length ≤ n
    · simpa only [rhs',ite_eq_left h] using old.rhsBound w h
    · cases w with
      | nil => simp at h
      | cons i q =>
          have hq : q.length ≤ n := by simp only [List.length_cons] at hw; omega
          simp only [rhs',ite_eq_right h,Source.Bound,List.length_cons]
          exact ⟨(old.rhs q).derive_bound i (old.rhsBound q hq), C.adjointDiff_bound i q⟩
  · intro w hw
    by_cases h : w.length ≤ n
    · simpa only [rhs',ite_eq_left h] using hOldEq w h
    · cases w with
      | nil => simp at h
      | cons i q =>
          have hq : q.length = n := by simp only [List.length_cons] at h hw; omega
          have hBound : (old.rhs q).Bound (n+1) := by
            simpa only [hq] using old.rhsBound q hq.le
          simpa only [rhs',ite_eq_right h] using
            C.derive_source_equation hS hSK hK hm hNewWeak q hq.le (old.rhs q) hBound
              (z q) (fun j => z (j :: q)) (hZSmall q) (fun j => hZSmall (j :: q))
              (fun j => restrict_weak hST hS.measurableSet (hZw q j hq.le)) (hOldEq q hq.le) i
end Bootstrap

elab "density1406%" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasItsPhysicalInnerH2
  let root := Lean.Name.num ((Lean.Name.str Lean.Name.anonymous "_private").append mod) 0
  Lean.Meta.mkConstWithFreshMVarLevels (root.append (mod.str "density_conversion"))

run_cmd recordBoundary "ACTUAL_INHOMOGENEOUS_ORDERED_STAGE_READY"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
private theorem actual_ordered_gain_with_prescribed_source :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let EndA := A →L[ℝ] A;
  let G := Matrix (Fin 4) (Fin 4) ℝ;
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U → U ⊆ openBox →
    ∀ (gram : E → G) (lower : Fin 4 → E → EndA) (zero : E → EndA) (ρ : E → ℝ),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, (gram x).PosDef) → gram x₀ = 1 →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
      let P := fun (v : E → A) (x : E) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            δ (fun y => δ v j y) i x) +
          (∑ i : Fin 4, lower i x (δ v i x)) + zero x (v x);
      ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ U ∧
        ∀ Rout : ℝ, 0 < Rout → Rout < R →
        let outerBall := Metric.ball x₀ Rout;
        let innerBall := Metric.ball x₀ (Rout / 2);
        let phys := (vol.restrict outerBall).withDensity (fun x => ENNReal.ofReal (ρ x));
        let flat := vol.restrict innerBall;
        let outerFlat := vol.restrict outerBall;
        ∃ coeff : Coefficients A, (∀ v, EqOn (coeff.op v) (P v) outerBall) ∧
        ∀ n : ℕ,
        ∀ (u g : Lp A 2 phys),
          (∀ v, Test outerBall v →
            (∫ x : E, inner ℝ (u x) (P v x) ∂phys) =
              ∫ x : E, inner ℝ (g x) (v x) ∂phys) →
        ∀ sourceJets : List (Fin 4) → Lp A 2 outerFlat,
          (fun x : E => sourceJets [] x) =ᵐ[outerFlat] (fun x => ρ x • g x) →
          (∀ (word : List (Fin 4)) (i : Fin 4), word.length < n →
            ∀ v, Test outerBall v →
              (∫ x : E, inner ℝ (sourceJets (i :: word) x) (v x) ∂outerFlat) =
                -(∫ x : E, inner ℝ (sourceJets word x) (δ v i x) ∂outerFlat)) →
          ∃ W : Lp A 2 flat,
            (fun x : E => W x) =ᵐ[flat] (fun x => ρ x • u x) ∧
            (∀ v, Test innerBall v →
              (∫ x : E, inner ℝ (W x) (P v x) ∂flat) =
                ∫ x : E, inner ℝ (ρ x • g x) (v x) ∂flat) ∧
            ∃ jets : List (Fin 4) → Lp A 2 flat,
              jets [] = W ∧
              (∀ (word : List (Fin 4)) (i : Fin 4), word.length < n + 2 →
                ∀ v, Test innerBall v →
                  (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                    -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂flat))
:= by
  classical
  intro r E A EndA G openBox vol d δ Tst U x₀ hU hx₀ hBox
    gram lower zero ρ hg hPos hCenter hl hz hρ hρPos P
  obtain ⟨Rρ,hRρ,_,hDensity⟩ :=
    OriginalASDMeasuredReciprocalLocalEquationHasItsPhysicalInnerH2.the_same_normalized_local_reciprocal_equation_supplies_actual_measured_inner_h2
      r U x₀ hU hx₀ hBox gram lower zero ρ hg hPos hCenter hl hz hρ hρPos
  obtain ⟨R₁,hR₁,_,hFlat⟩ :=
    OriginalASDMeasuredReciprocalLocalEquationHasItsPhysicalInnerH2.the_same_normalized_local_reciprocal_equation_supplies_actual_measured_inner_h2
      r U x₀ hU hx₀ hBox gram lower zero (fun _ => 1) hg hPos hCenter hl hz
      contDiffOn_const (fun _ _ => by norm_num)
  obtain ⟨V,hV,hxV,_,hVU,_,hCoeffs⟩ :=
    OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers.actual_normalized_chart_supplies_the_same_periodic_primal_and_adjoint_multipliers
      r U x₀ hU hx₀ hBox gram lower zero hg hPos hCenter hl hz (1/32) (by norm_num) (by norm_num)
  obtain ⟨t₀,ht₀,hBall⟩ := Metric.isOpen_iff.mp hV x₀ hxV
  let R := min (min Rρ R₁) (t₀/2)
  have hR : 0 < R := lt_min (lt_min hRρ hR₁) (half_pos ht₀)
  have hRleρ : R ≤ Rρ := (min_le_left _ _).trans (min_le_left _ _)
  have hRle₁ : R ≤ R₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hRt : R < t₀ := (min_le_right _ _).trans_lt (half_lt_self ht₀)
  let K := Metric.closedBall x₀ R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKV : K ⊆ V := (Metric.closedBall_subset_ball hRt).trans hBall
  have hKU : K ⊆ U := hKV.trans (subset_closure.trans hVU)
  obtain ⟨_,_,_,_,_,_,a,b,c,ha,hb,hc,_,_,_,_,hRead,_⟩ := hCoeffs K hK hKV
  let C : Coefficients A :=
    ⟨fun j k x => a j k x - (if j = k then 1 else 0),
      b,c,fun j k => (ha j k).sub contDiff_const,hb,hc⟩
  have hOp (v : E → A) : Set.EqOn (C.op v) (P v) K := by
    intro x hx
    have hDiag (j : Fin 4) :
        (∑ k : Fin 4, (if j = k then (1 : ℝ) else 0) • der j (der k v) x) =
          der j (der j v) x := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Ne.symm hkj]
      · simp
    have hCalc :
        (∑ j : Fin 4, ∑ k : Fin 4, (a j k x - (if j = k then 1 else 0)) • der j (der k v) x) =
          -(∑ j : Fin 4, der j (der j v) x) +
            ∑ j : Fin 4, ∑ k : Fin 4, a j k x • der j (der k v) x := by
      simp only [sub_smul,Finset.sum_sub_distrib,hDiag]
      abel
    change (∑ j : Fin 4, ∑ k : Fin 4, (a j k x - (if j = k then 1 else 0)) • der j (der k v) x) +
      (∑ j : Fin 4, b j x (der j v x)) + c x (v x) = P v x
    rw [hCalc]
    exact hRead v x hx
  have hKBall (s : ℝ) (hs : s ≤ R) : ball x₀ s ⊆ K :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hs)
  have hGain : InnerGain C x₀ R := by
    intro s t hs hst ht f g hf hG hEq
    have hKsub := hKBall t ht.le
    have heq (v : E → A) : Set.EqOn (C.op v) (P v) (ball x₀ t) :=
      fun x hx => hOp v (hKsub hx)
    have hEq' : Equation (ball x₀ t) P f g :=
      equation_operator_eq Metric.isOpen_ball.measurableSet heq hEq
    let T := ball x₀ t
    let S := ball x₀ s
    have hOne : (m T).withDensity (fun _ : X => ENNReal.ofReal (1 : ℝ)) = m T := by
      rw [show (fun _ : X => ENNReal.ofReal (1 : ℝ)) = 1 from funext (fun _ => ENNReal.ofReal_one),
        withDensity_one]
    let GainAt (μ : Measure X) : Prop :=
      ∀ U G : Lp A 2 μ,
        (∀ v, Test T v → pairing μ (fun x => U x) (P v) = pairing μ (fun x => G x) v) →
        ∃ (du : Fin 4 → Lp A 2 (m S)) (dd : Fin 4 → Fin 4 → Lp A 2 (m S)),
          (∀ i, Weak S i (fun x => U x) (du i)) ∧ ∀ i j, Weak S i (du j) (dd i j)
    have hActual : GainAt ((m T).withDensity (fun _ : X => ENNReal.ofReal (1 : ℝ))) := by
      intro U G hWeak
      obtain ⟨_,_,_,du,dd,hDu,hDd⟩ :=
        hFlat s t hs hst (ht.trans_le hRle₁) U G hWeak
      refine ⟨du,dd,?_,hDd⟩
      intro i v hv
      simpa only [one_smul, pairing] using hDu i v hv
    have hh : GainAt (m T) := hOne ▸ hActual
    let Fp := hf.toLp f
    let Gp := hG.toLp g
    have hEp : Equation T P (fun x => Fp x) (fun x => Gp x) :=
      eqn_congr hf.coeFn_toLp.symm hG.coeFn_toLp.symm hEq'
    obtain ⟨du,dd,hDu,hDd⟩ := hh Fp Gp hEp
    have hAF : (fun x => Fp x) =ᵐ[m S] f :=
      ae_mono (Measure.restrict_mono_set volX (Metric.ball_subset_ball hst.le)) hf.coeFn_toLp
    exact ⟨du,dd,fun i => weak_congr hAF EventuallyEq.rfl (hDu i),hDd⟩
  refine ⟨R,hR,hKU,?_⟩
  intro Rout hRout hRoutR outer innerBall phys flat outerFlat
  have hOuterK : outer ⊆ K := hKBall Rout hRoutR.le
  refine ⟨C,fun v x hx => hOp v (hOuterK hx),?_⟩
  intro n u g hu sourceJets hSource0 hSourceDerivative
  let w : X → A := fun x => ρ x • u x
  let z : Word → X → A := fun q x => sourceJets q x
  have hMeasOuter : IsOpen outer := Metric.isOpen_ball
  obtain ⟨_,hDensityPair⟩ := (density1406%) (r := r) K outer hK
    ⟨x₀,Metric.mem_closedBall_self hR.le⟩ hMeasOuter hOuterK ρ
    (hρ.continuousOn.mono hKU) (fun x hx => hρPos x (hKU hx))
  have hOutP : Equation outer P w (z []) := by
    intro v hv
    calc
      pairing (m outer) w (P v) = pairing phys (fun x => u x) (P v) :=
        (hDensityPair u (P v)).symm
      _ = pairing phys (fun x => g x) v := hu v hv
      _ = pairing (m outer) (fun x => ρ x • g x) v := hDensityPair g v
      _ = pairing (m outer) (z []) v := (pair_ae hSource0 v).symm
  have hOut : Equation outer C.op w (z []) :=
    equation_operator_eq hMeasOuter.measurableSet
      (fun v x hx => (hOp v (hOuterK hx)).symm) hOutP
  have hOuterSmall (s : ℝ) (hs : s ≤ Rout) : ball x₀ s ⊆ outer := Metric.ball_subset_ball hs
  have hEqSmall (s : ℝ) (hs : s ≤ Rout) : Equation (ball x₀ s) C.op w (z []) :=
    eqn_restrict (hOuterSmall s hs) Metric.isOpen_ball.measurableSet
      (fun _ hv => C.test_op hv) hOut
  have hSmallMeasure (s : ℝ) (hs : s ≤ Rout) : m (ball x₀ s) ≤ m outer :=
    Measure.restrict_mono_set _ (hOuterSmall s hs)
  have hZMem (s : ℝ) (hs : s ≤ Rout) (q : Word) : MemLp (z q) 2 (m (ball x₀ s)) :=
    (Lp.memLp (sourceJets q)).mono_measure (hSmallMeasure s hs)
  have hZWeak (s : ℝ) (hs : s ≤ Rout) (q : Word) (i : Fin 4) (hq : q.length < n) :
      Weak (ball x₀ s) i (z q) (z (i :: q)) :=
    restrict_weak (hOuterSmall s hs) Metric.isOpen_ball.measurableSet (hSourceDerivative q i hq)
  let floor := Rout/2
  have hFloor : 0 < floor := half_pos hRout
  have hFloorLt : floor < Rout := half_lt_self hRout
  have hStages : ∀ k ≤ n, ∀ s, floor ≤ s → s < Rout → Nonempty (Stage C (ball x₀ s) w z k) := by
    intro k
    induction k with
    | zero =>
        intro _ s hfs hsR
        obtain ⟨hm,_,_,du,_,hd,_⟩ := hDensity s Rout (hFloor.trans_le hfs) hsR
          (hRoutR.trans_le hRleρ) u g hu
        exact initialStage hm (hEqSmall s hsR.le) du hd
    | succ k ih =>
        intro hkn s hfs hsR
        let t := (s+Rout)/2
        have hst : s < t := by dsimp [t]; linarith
        have htR : t < Rout := by dsimp [t]; linarith
        obtain ⟨old⟩ := ih (Nat.le_of_succ_le hkn) t (hfs.trans hst.le) htR
        exact advance_stage hGain (hFloor.trans_le hfs) hst (htR.trans hRoutR)
          hK (hKBall t (htR.trans hRoutR).le) old (hZMem t htR.le)
          (fun q i hq => hZWeak t htR.le q i (hq.trans_lt (Nat.succ_le_iff.mp hkn)))
  let t := (floor+Rout)/2
  have hft : floor < t := by dsimp [t]; linarith
  have htR : t < Rout := by dsimp [t]; linarith
  obtain ⟨old⟩ := hStages n le_rfl t hft.le htR
  obtain ⟨J,hJm,hJw,hJold⟩ :=
    advance_values hGain hFloor hft (htR.trans hRoutR)
      hK (hKBall t (htR.trans hRoutR).le) old (hZMem t htR.le)
  let jets (q : Word) : Lp A 2 flat := (hJm q).toLp (J q)
  have hj (q : Word) : (fun x => jets q x) =ᵐ[flat] J q := (hJm q).coeFn_toLp
  have hJ0 : J [] = w := (hJold [] (by simp)).trans old.root
  have hWA : (fun x => jets [] x) =ᵐ[flat] w := (hj []).trans (EventuallyEq.of_eq hJ0)
  refine ⟨jets [],hWA,?_,jets,rfl,?_⟩
  · have hPsmall : Equation innerBall P w (z []) := equation_operator_eq Metric.isOpen_ball.measurableSet
      (fun v x hx => hOp v (hKBall floor (hFloorLt.trans hRoutR).le hx)) (hEqSmall floor hFloorLt.le)
    intro v hv
    have hs : z [] =ᵐ[flat] (fun x => ρ x • g x) := ae_mono (hSmallMeasure floor hFloorLt.le) hSource0
    exact eqn_congr hWA.symm hs hPsmall v hv
  · intro q i hq v hv
    have hq' : q.length ≤ n+1 := by omega
    exact weak_congr (hj q).symm (hj (i :: q)).symm (hJw q i hq') v hv

run_cmd recordBoundary "ACTUAL_SOLUTION_GAINS_TWO_ORDERS_WITH_THE_GIVEN_SOURCE"

section ContinuousRead

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private abbrev Jets (F : Type) [NormedAddCommGroup F] (μ : Measure X) (n : ℕ) :=
  (k : Fin (n+1)) → (Fin k.val → Fin 4) → Lp F 2 μ

private def wordCoord {μ : Measure X} {n : ℕ} (w : Word) (h : w.length ≤ n) :
    Jets F μ n →L[ℝ] Lp F 2 μ := by
  let k : Fin (n+1) := ⟨w.length,Nat.lt_succ_of_le h⟩
  let words : Jets F μ n →L[ℝ] ((Fin k.val → Fin 4) → Lp F 2 μ) :=
    ContinuousLinearMap.proj k
  let atWord : ((Fin k.val → Fin 4) → Lp F 2 μ) →L[ℝ] Lp F 2 μ :=
    ContinuousLinearMap.proj w.get
  exact atWord.comp words

private theorem wordCoord_ofFn {μ : Measure X} {n : ℕ}
    (q : Jets F μ n) (k : Fin (n+1)) (j : Fin k.val → Fin 4)
    (h : (List.ofFn j).length ≤ n) :
    wordCoord (List.ofFn j) h q = q k j := by
  let w := List.ofFn j
  let k' : Fin (n+1) := ⟨w.length,Nat.lt_succ_of_le h⟩
  have he : w.length = k.val := List.length_ofFn
  have hk : k' = k := Fin.ext he
  have hj : HEq w.get j := by
    apply (Fin.heq_fun_iff he).mpr
    intro i
    have hi : w.get i = j (Fin.cast he i) := List.get_ofFn j i
    exact hi.trans (congrArg j (Fin.ext rfl))
  have dep (a b : Fin (n+1)) (hh : a = b)
      (s : Fin a.val → Fin 4) (t : Fin b.val → Fin 4) (ht : HEq s t) : q a s = q b t := by
    subst b
    cases ht
    rfl
  exact dep k' k hk w.get j hj

private theorem wordCoord_pack {μ : Measure X} {n : ℕ}
    (q : Word → Lp F 2 μ) (w : Word) (h : w.length ≤ n) :
    wordCoord w h (fun _ i => q (List.ofFn i)) = q w :=
  congrArg q (List.ofFn_get w)

private def tupleValues {μ : Measure X} {n : ℕ} (q : Jets F μ n) (w : Word) : Lp F 2 μ :=
  if h : w.length ≤ n then wordCoord w h q else 0

private theorem tupleValues_eq {μ : Measure X} {n : ℕ}
    (q : Jets F μ n) (w : Word) (h : w.length ≤ n) :
    tupleValues q w = wordCoord w h q := dite_eq_left h

private theorem tupleValues_injective {μ : Measure X} {n : ℕ} {q q' : Jets F μ n}
    (h : ∀ w, w.length ≤ n → tupleValues q w = tupleValues q' w) : q = q' := by
  funext k j
  have hk : (List.ofFn j).length ≤ n := List.length_ofFn.trans_le (Nat.le_of_lt_succ k.isLt)
  simpa only [tupleValues_eq _ _ hk,wordCoord_ofFn _ k j hk] using h (List.ofFn j) hk

private def pairMap {μ : Measure X} {v : X → F} (hv : MemLp v 2 μ) :
    Lp F 2 μ →L[ℝ] ℝ := innerSL ℝ (hv.toLp v)

private theorem pairMap_apply {μ : Measure X} {v : X → F} (hv : MemLp v 2 μ) (f : Lp F 2 μ) :
    pairMap hv f = pairing μ (fun x => f x) v := by
  rw [pairMap,innerSL_apply_apply,real_inner_comm,MeasureTheory.L2.inner_def]
  exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx => congrArg (inner ℝ (f x)) hx)

private theorem test_memLp {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {S : Set X} {v : X → F} (h : Test S v) : MemLp v 2 μ :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

end ContinuousRead

section ClosedLinearRelations

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private def commonKernel {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ι : Type} (forms : ι → B →L[ℝ] ℝ) : Submodule ℝ B :=
  ⨅ i, (forms i).ker

private theorem mem_commonKernel {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ι : Type} {forms : ι → B →L[ℝ] ℝ} {x : B} :
    x ∈ commonKernel forms ↔ ∀ i, forms i x = 0 := by
  rw [commonKernel,Submodule.mem_iInf]
  rfl

private theorem commonKernel_closed {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ι : Type} (forms : ι → B →L[ℝ] ℝ) :
    IsClosed ((commonKernel forms : Submodule ℝ B) : Set B) := by
  have h : (↑(commonKernel forms) : Set B) = ⋂ i, ((forms i).ker : Set B) := by
    ext x
    simp only [commonKernel,Submodule.coe_iInf,Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun i => (forms i).isClosed_ker

set_option linter.style.haveILetI false in
private theorem estimate_from_closed_linear_relation
    (D : Submodule ℝ V) (L : Submodule ℝ (V × W))
    (hD : IsClosed (D : Set V)) (hL : IsClosed (L : Set (V × W)))
    (exists_read : ∀ x ∈ D, ∃ y, (x,y) ∈ L)
    (unique_read : ∀ x y z, (x,y) ∈ L → (x,z) ∈ L → y = z) :
    ∃ C > (0 : ℝ), ∀ x ∈ D, ∀ y, (x,y) ∈ L → ‖y‖ ≤ C * ‖x‖ := by
  classical
  letI : IsClosed (D : Set V) := hD
  letI : CompleteSpace D := IsClosed.completeSpace_coe
  let f₀ (x : D) := Classical.choose (exists_read (x : V) x.property)
  have hf (x : D) : ((x : V),f₀ x) ∈ L :=
    Classical.choose_spec (exists_read (x : V) x.property)
  let f : D →ₗ[ℝ] W :=
    { toFun := f₀
      map_add' := fun a b => unique_read _ _ _ (hf (a+b)) (L.add_mem (hf a) (hf b))
      map_smul' := fun t a => unique_read _ _ _ (hf (t • a)) (L.smul_mem t (hf a)) }
  let incl : D × W → V × W := fun a => ((a.1 : V),a.2)
  have hc : Continuous incl :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hGraph : (f.graph : Set (D × W)) = incl ⁻¹' (L : Set (V × W)) := by
    ext p
    change p ∈ f.graph ↔ (((p.1 : D) : V),p.2) ∈ L
    rw [LinearMap.mem_graph_iff]
    change p.2 = f₀ p.1 ↔ (((p.1 : D) : V),p.2) ∈ L
    constructor
    · intro h
      rw [h]
      exact hf p.1
    · intro h
      exact (unique_read _ _ _ (hf p.1) h).symm
  let fc : D →L[ℝ] W := ⟨f,f.continuous_of_isClosed_graph (hGraph.symm ▸ hL.preimage hc)⟩
  refine ⟨‖fc‖+1,by positivity,?_⟩
  intro x hx y hy
  let z : D := ⟨x,hx⟩
  have he : fc z = y := unique_read _ _ _ (hf z) hy
  change ‖y‖ ≤ (‖fc‖+1)*‖z‖
  rw [← he]
  exact (fc.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))

end ClosedLinearRelations

run_cmd recordBoundary "ACTUAL_L2_TEST_PAIRINGS_AND_CLOSED_GRAPH_ESTIMATE"

section QuantitativeRead

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem bounded_prescribed_jets
    (outer innerBall : Set X) (hOuter : IsOpen outer) (hInner : IsOpen innerBall)
    (hsub : innerBall ⊆ outer) (phys : Measure X) [IsFiniteMeasureOnCompacts phys]
    (H : Lop (F := F)) (hH : ∀ v, Test outer v → Test outer (H v)) (ρ : X → ℝ)
    (hMemρ : ∀ f : Lp F 2 phys, MemLp (fun x => ρ x • f x) 2 (m outer))
    (hPairρ : ∀ (f : Lp F 2 phys) (v : X → F),
      pairing phys (fun x => f x) v = pairing (m outer) (fun x => ρ x • f x) v)
    (n : ℕ)
    (hLift : ∀ u g : Lp F 2 phys,
      (∀ v, Test outer v → pairing phys (fun x => u x) (H v) = pairing phys (fun x => g x) v) →
      ∀ z : Word → Lp F 2 (m outer),
        (fun x => z [] x) =ᵐ[m outer] (fun x => ρ x • g x) →
        (∀ w i, w.length < n → Weak outer i (z w) (z (i :: w))) →
        ∃ J : Word → Lp F 2 (m innerBall),
          (fun x => J [] x) =ᵐ[m innerBall] (fun x => ρ x • u x) ∧
          ∀ w i, w.length < n+2 → Weak innerBall i (J w) (J (i :: w))) :
    ∃ C > (0 : ℝ), ∀ (u g : Lp F 2 phys) (z : Word → Lp F 2 (m outer)),
      (∀ v, Test outer v → pairing phys (fun x => u x) (H v) = pairing phys (fun x => g x) v) →
      (fun x => z [] x) =ᵐ[m outer] (fun x => ρ x • g x) →
      (∀ w i, w.length < n → Weak outer i (z w) (z (i :: w))) →
      ∀ J : Word → Lp F 2 (m innerBall),
        (fun x => J [] x) =ᵐ[m innerBall] (fun x => ρ x • u x) →
        (∀ w i, w.length < n+2 → Weak innerBall i (J w) (J (i :: w))) →
        ∀ (k : ℕ) (j : Fin k → Fin 4), k ≤ n+2 →
          ‖J (List.ofFn j)‖ ≤ C * (‖u‖ + ‖g‖ +
            ∑ k : Fin (n+1), ∑ j : Fin k.val → Fin 4, ‖z (List.ofFn j)‖) := by
  classical
  let I := Lp F 2 phys × Lp F 2 phys × Jets F (m outer) n
  let O := Jets F (m innerBall) (n+2)
  let InTest := {v : X → F // Test outer v}
  let OutTest := {v : X → F // Test innerBall v}
  let StepIn := {w : Word // w.length < n} × (Fin 4 × InTest)
  let StepOut := {w : Word // w.length < n+2} × (Fin 4 × OutTest)
  let Iu : I →L[ℝ] Lp F 2 phys := ContinuousLinearMap.fst ℝ _ _
  let Ig : I →L[ℝ] Lp F 2 phys :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let Iz : I →L[ℝ] Jets F (m outer) n :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let pre : I × O →L[ℝ] I := ContinuousLinearMap.fst ℝ _ _
  let out : I × O →L[ℝ] O := ContinuousLinearMap.snd ℝ _ _
  let inEq (v : InTest) : I →L[ℝ] ℝ :=
    (pairMap (test_memLp (μ := phys) (hH v.val v.property))).comp Iu -
      (pairMap (test_memLp (μ := phys) v.property)).comp Ig
  let inZero (v : InTest) : I →L[ℝ] ℝ :=
    (pairMap (test_memLp (μ := m outer) v.property)).comp
      ((wordCoord ([] : Word) (by simp)).comp Iz) -
      (pairMap (test_memLp (μ := phys) v.property)).comp Ig
  let inStep (a : StepIn) : I →L[ℝ] ℝ :=
    let w := a.1.val
    let i := a.2.1
    let v := a.2.2
    (pairMap (test_memLp (μ := m outer) v.property)).comp
      ((wordCoord (i :: w) (Nat.succ_le_of_lt a.1.property)).comp Iz) +
      (pairMap (test_memLp (μ := m outer) ((comm1406% "test_partial") v.property i))).comp
        ((wordCoord w a.1.property.le).comp Iz)
  let outZero (v : OutTest) : I × O →L[ℝ] ℝ :=
    (pairMap (test_memLp (μ := m innerBall) v.property)).comp
      ((wordCoord ([] : Word) (by simp)).comp out) -
      (pairMap (test_memLp (μ := phys) v.property)).comp (Iu.comp pre)
  let outStep (a : StepOut) : I × O →L[ℝ] ℝ :=
    let w := a.1.val
    let i := a.2.1
    let v := a.2.2
    (pairMap (test_memLp (μ := m innerBall) v.property)).comp
      ((wordCoord (i :: w) (Nat.succ_le_of_lt a.1.property)).comp out) +
      (pairMap (test_memLp (μ := m innerBall) ((comm1406% "test_partial") v.property i))).comp
        ((wordCoord w a.1.property.le).comp out)
  let D := commonKernel inEq ⊓ commonKernel inZero ⊓ commonKernel inStep
  let L := commonKernel outZero ⊓ commonKernel outStep
  have hD : IsClosed (D : Set I) :=
    ((commonKernel_closed inEq).inter (commonKernel_closed inZero)).inter
      (commonKernel_closed inStep)
  have hL : IsClosed (L : Set (I × O)) :=
    (commonKernel_closed outZero).inter (commonKernel_closed outStep)
  have inLaw (x : I) :
      x ∈ D ↔
        ((∀ v, Test outer v → pairing phys (fun a => x.1 a) (H v) =
            pairing phys (fun a => x.2.1 a) v) ∧
          (∀ v, Test outer v → pairing (m outer) (fun a => tupleValues x.2.2 [] a) v =
            pairing phys (fun a => x.2.1 a) v)) ∧
        ∀ w i, w.length < n → Weak outer i (tupleValues x.2.2 w) (tupleValues x.2.2 (i :: w)) := by
    simp only [D, Submodule.mem_inf, mem_commonKernel, inEq,inZero,inStep,
      sub_apply,add_apply,ContinuousLinearMap.comp_apply,
      Iu,Ig,Iz,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',sub_eq_zero,
      pairMap_apply,← tupleValues_eq,add_eq_zero_iff_eq_neg]
    refine and_congr (and_congr ?_ ?_) ?_
    · exact ⟨fun h v hv => h ⟨v,hv⟩,fun h v => h v.val v.property⟩
    · exact ⟨fun h v hv => h ⟨v,hv⟩,fun h v => h v.val v.property⟩
    · exact ⟨fun h w i hw v hv => h (⟨w,hw⟩,i,⟨v,hv⟩),
        fun h a => h a.1.val a.2.1 a.1.property a.2.2.val a.2.2.property⟩
  have outLaw (x : I) (y : O) :
      (x,y) ∈ L ↔
        (∀ v, Test innerBall v → pairing (m innerBall) (fun a => tupleValues y [] a) v =
          pairing phys (fun a => x.1 a) v) ∧
        ∀ w i, w.length < n+2 → Weak innerBall i (tupleValues y w) (tupleValues y (i :: w)) := by
    simp only [L,Submodule.mem_inf,mem_commonKernel,outZero,outStep, pre,out,
      sub_apply,add_apply,ContinuousLinearMap.comp_apply,
      Iu,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',sub_eq_zero,
      pairMap_apply,← tupleValues_eq,add_eq_zero_iff_eq_neg]
    refine and_congr ?_ ?_
    · exact ⟨fun h v hv => h ⟨v,hv⟩,fun h v => h v.val v.property⟩
    · exact ⟨fun h w i hw v hv => h (⟨w,hw⟩,i,⟨v,hv⟩),
        fun h a => h a.1.val a.2.1 a.1.property a.2.2.val a.2.2.property⟩
  have hPairInner (u : Lp F 2 phys) (v : X → F) (hv : Test innerBall v) :
      pairing phys (fun x => u x) v = pairing (m innerBall) (fun x => ρ x • u x) v :=
    (hPairρ u v).trans (pair_restrict hsub hInner.measurableSet _ _ hv)
  have hPack {μ : Measure X} {k : ℕ} (z : Word → Lp F 2 μ) (w : Word) (h : w.length ≤ k) :
      tupleValues (n := k) (fun _ i => z (List.ofFn i)) w = z w :=
    (tupleValues_eq _ _ h).trans (wordCoord_pack z w h)
  have hExists (x : I) (hx : x ∈ D) : ∃ y, (x,y) ∈ L := by
    obtain ⟨⟨hP,h₀⟩,hd⟩ := (inLaw x).mp hx
    let z := tupleValues x.2.2
    have hSource0 : (fun a => z [] a) =ᵐ[m outer] (fun a => ρ a • x.2.1 a) := by
      apply unique_weak_value hOuter (Lp.memLp (z [])) (hMemρ x.2.1)
      exact fun v hv => (h₀ v hv).trans (hPairρ _ _)
    obtain ⟨J,hJ0,hJd⟩ := hLift x.1 x.2.1 hP z hSource0 hd
    let y : O := fun _ i => J (List.ofFn i)
    refine ⟨y,(outLaw x y).mpr ⟨?_,?_⟩⟩
    · intro v hv
      rw [show tupleValues y [] = J [] from hPack J [] (by simp)]
      exact (pair_ae hJ0 v).trans (hPairInner x.1 v hv).symm
    · intro w i hw
      rw [show tupleValues y w = J w from hPack J w hw.le,
        show tupleValues y (i :: w) = J (i :: w) from hPack J _ (Nat.succ_le_of_lt hw)]
      exact hJd w i hw
  have hUnique (x : I) (y z : O) (hy : (x,y) ∈ L) (hz : (x,z) ∈ L) : y = z := by
    obtain ⟨hy0,hyD⟩ := (outLaw x y).mp hy
    obtain ⟨hz0,hzD⟩ := (outLaw x z).mp hz
    apply tupleValues_injective
    intro w
    induction w with
    | nil =>
        intro _
        apply Lp.ext
        exact unique_weak_value hInner (Lp.memLp _) (Lp.memLp _)
          (fun v hv => (hy0 v hv).trans (hz0 v hv).symm)
    | cons i w ih =>
        intro hw
        have h : w.length < n+2 := Nat.lt_of_succ_le hw
        have hBase := ih h.le
        apply Lp.ext
        apply unique_weak_value hInner (Lp.memLp _) (Lp.memLp _)
        intro v hv
        rw [hyD w i h v hv,hzD w i h v hv,hBase]
  obtain ⟨C,hC,hBound⟩ := estimate_from_closed_linear_relation D L hD hL hExists hUnique
  refine ⟨C,hC,?_⟩
  intro u g z hu hz hd J hJ0 hJd k j hk
  let x : I := (u,g,fun _ i => z (List.ofFn i))
  let y : O := fun _ i => J (List.ofFn i)
  have hx : x ∈ D := by
    refine (inLaw x).mpr ⟨⟨hu,?_⟩,?_⟩
    · intro v hv
      rw [show tupleValues x.2.2 [] = z [] from hPack z [] (by simp)]
      exact (pair_ae hz v).trans (hPairρ g v).symm
    · intro w i hw
      rw [show tupleValues x.2.2 w = z w from hPack z w hw.le,
        show tupleValues x.2.2 (i :: w) = z (i :: w) from hPack z _ (Nat.succ_le_of_lt hw)]
      exact hd w i hw
  have hy : (x,y) ∈ L := by
    refine (outLaw x y).mpr ⟨?_,?_⟩
    · intro v hv
      rw [show tupleValues y [] = J [] from hPack J [] (by simp)]
      exact (pair_ae hJ0 v).trans (hPairInner u v hv).symm
    · intro w i hw
      rw [show tupleValues y w = J w from hPack J w hw.le,
        show tupleValues y (i :: w) = J (i :: w) from hPack J _ (Nat.succ_le_of_lt hw)]
      exact hJd w i hw
  let t : Fin (n+3) := ⟨k,Nat.lt_succ_of_le hk⟩
  have hcoord : ‖J (List.ofFn j)‖ ≤ ‖y‖ :=
    (norm_le_pi_norm (y t) j).trans (norm_le_pi_norm y t)
  let sum : ℝ := ∑ k : Fin (n+1), ∑ j : Fin k.val → Fin 4, ‖z (List.ofFn j)‖
  have hSum : 0 ≤ sum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hzNorm : ‖x.2.2‖ ≤ sum := by
    apply (pi_norm_le_iff_of_nonneg hSum).2
    intro q
    apply (pi_norm_le_iff_of_nonneg hSum).2
    intro i
    refine (Finset.single_le_sum (f := fun j : Fin q.val → Fin 4 => ‖z (List.ofFn j)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans ?_
    exact Finset.single_le_sum (f := fun l : Fin (n+1) => ∑ j : Fin l.val → Fin 4,
      ‖z (List.ofFn j)‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ q)
  have hxNorm : ‖x‖ ≤ ‖u‖ + ‖g‖ + sum := by
    change max ‖u‖ (max ‖g‖ ‖x.2.2‖) ≤ ‖u‖ + ‖g‖ + sum
    exact max_le (by linarith [norm_nonneg g]) (max_le (by linarith [norm_nonneg u])
      (hzNorm.trans (by linarith [norm_nonneg u,norm_nonneg g])))
  exact (hcoord.trans (hBound x hx y hy)).trans (mul_le_mul_of_nonneg_left hxNorm hC.le)

end QuantitativeRead

run_cmd recordBoundary "ONE_FIXED_ESTIMATE_ON_THE_ACTUAL_FINITE_WEAK_JET_DOMAIN"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_local_scalar_equation_gains_two_ordered_weak_orders_with_a_bounded_read :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let EndA := A →L[ℝ] A;
  let G := Matrix (Fin 4) (Fin 4) ℝ;
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U → U ⊆ openBox →
    ∀ (gram : E → G) (lower : Fin 4 → E → EndA) (zero : E → EndA) (ρ : E → ℝ),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, (gram x).PosDef) → gram x₀ = 1 →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
      let P := fun (v : E → A) (x : E) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            δ (fun y => δ v j y) i x) +
          (∑ i : Fin 4, lower i x (δ v i x)) + zero x (v x);
      ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ U ∧
        ∀ Rout : ℝ, 0 < Rout → Rout < R →
        let outerBall := Metric.ball x₀ Rout;
        let innerBall := Metric.ball x₀ (Rout / 2);
        let phys := (vol.restrict outerBall).withDensity (fun x => ENNReal.ofReal (ρ x));
        let flat := vol.restrict innerBall;
        let outerFlat := vol.restrict outerBall;
        ∀ n : ℕ, ∃ C > (0 : ℝ),
        ∀ (u g : Lp A 2 phys),
          (∀ v, Test outerBall v →
            (∫ x : E, inner ℝ (u x) (P v x) ∂phys) =
              ∫ x : E, inner ℝ (g x) (v x) ∂phys) →
        ∀ sourceJets : List (Fin 4) → Lp A 2 outerFlat,
          (fun x : E => sourceJets [] x) =ᵐ[outerFlat] (fun x => ρ x • g x) →
          (∀ (word : List (Fin 4)) (i : Fin 4), word.length < n →
            ∀ v, Test outerBall v →
              (∫ x : E, inner ℝ (sourceJets (i :: word) x) (v x) ∂outerFlat) =
                -(∫ x : E, inner ℝ (sourceJets word x) (δ v i x) ∂outerFlat)) →
          ∃ W : Lp A 2 flat,
            (fun x : E => W x) =ᵐ[flat] (fun x => ρ x • u x) ∧
            (∀ v, Test innerBall v →
              (∫ x : E, inner ℝ (W x) (P v x) ∂flat) =
                ∫ x : E, inner ℝ (ρ x • g x) (v x) ∂flat) ∧
            ∃ jets : List (Fin 4) → Lp A 2 flat,
              jets [] = W ∧
              (∀ (word : List (Fin 4)) (i : Fin 4), word.length < n + 2 →
                ∀ v, Test innerBall v →
                  (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                    -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂flat)) ∧
              ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ n + 2 →
                ‖jets (List.ofFn i)‖ ≤ C * (‖u‖ + ‖g‖ +
                  ∑ k : Fin (n + 1), ∑ j : Fin k.val → Fin 4, ‖sourceJets (List.ofFn j)‖)
:= by
  classical
  intro r E A EndA G openBox vol d δ Tst U x₀ hU hx₀ hBox
    gram lower zero ρ hg hPos hCenter hl hz hρ hρPos P
  obtain ⟨R,hR,hRU,hLocal⟩ := actual_ordered_gain_with_prescribed_source r U x₀ hU hx₀ hBox
    gram lower zero ρ hg hPos hCenter hl hz hρ hρPos
  refine ⟨R,hR,hRU,?_⟩
  intro Rout hRout hRoutR outer innerBall phys flat outerFlat n
  obtain ⟨coeff,hCoef,hQual⟩ := hLocal Rout hRout hRoutR
  let Q := Metric.closedBall x₀ R
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hOuter : IsOpen outer := Metric.isOpen_ball
  have hInner : IsOpen innerBall := Metric.isOpen_ball
  have hsub : innerBall ⊆ outer := Metric.ball_subset_ball (half_lt_self hRout).le
  have hOQ : outer ⊆ Q := Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hRoutR.le)
  have hρQ : ContinuousOn ρ Q := hρ.continuousOn.mono hRU
  obtain ⟨hMemρ,hPairρ⟩ := (density1406%) (r := r) Q outer hQ ⟨x₀,Metric.mem_closedBall_self hR.le⟩
    hOuter hOQ ρ hρQ (fun x hx => hρPos x (hRU hx))
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn hρQ
  have hDom : phys ≤ ENNReal.ofReal M • m outer := by
    change (m outer).withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ _
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := volX) hOuter.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x (hOQ hx)))
  letI : IsFiniteMeasure (m outer) := isFiniteMeasure_restrict.2 (measure_ball_lt_top (μ := volX)).ne
  letI : IsFiniteMeasure phys := by
    refine ⟨(hDom Set.univ).trans_lt ?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (m outer) Set.univ)
  have heqOp (u : Lp A 2 phys) (v : X → A) :
      pairing phys (fun x => u x) (coeff.op v) = pairing phys (fun x => u x) (P v) := by
    apply integral_congr_ae
    have hSupport : ∀ᵐ x ∂phys, x ∈ outer := by
      have hac : phys ≪ m outer := withDensity_absolutelyContinuous _ _
      exact hac.ae_le (ae_restrict_mem (μ := volX) hOuter.measurableSet)
    filter_upwards [hSupport] with x hx
    exact congrArg (inner ℝ (u x)) (hCoef v hx)
  have hLift (u g : Lp A 2 phys)
      (hu : ∀ v, Test outer v →
        pairing phys (fun x => u x) (coeff.op v) = pairing phys (fun x => g x) v)
      (z : Word → Lp A 2 outerFlat)
      (h0 : (fun x => z [] x) =ᵐ[outerFlat] (fun x => ρ x • g x))
      (hd : ∀ w i, w.length < n → Weak outer i (z w) (z (i :: w))) :
      ∃ J : Word → Lp A 2 flat,
        (fun x => J [] x) =ᵐ[flat] (fun x => ρ x • u x) ∧
          ∀ w i, w.length < n+2 → Weak innerBall i (J w) (J (i :: w)) := by
    have hp (v : X → A) (hv : Test outer v) :
        pairing phys (fun x => u x) (P v) = pairing phys (fun x => g x) v :=
      (heqOp u v).symm.trans (hu v hv)
    obtain ⟨W,hW,_,J,hJ,hJd⟩ := hQual n u g hp z h0 hd
    refine ⟨J,?_,hJd⟩
    rw [hJ]
    exact hW
  obtain ⟨C,hC,hEstimate⟩ := bounded_prescribed_jets outer innerBall hOuter hInner hsub phys
    coeff.op (fun _ hv => coeff.test_op hv) ρ hMemρ hPairρ n hLift
  refine ⟨C,hC,?_⟩
  intro u g hu sourceJets h0 hd
  obtain ⟨W,hW,hWEquation,J,hJ,hJd⟩ := hQual n u g hu sourceJets h0 hd
  have hu' (v : X → A) (hv : Test outer v) :
      pairing phys (fun x => u x) (coeff.op v) = pairing phys (fun x => g x) v :=
    (heqOp u v).trans (hu v hv)
  have hJ0 : (fun x => J [] x) =ᵐ[flat] (fun x => ρ x • u x) := by
    rw [hJ]
    exact hW
  exact ⟨W,hW,hWEquation,J,hJ,hJd,hEstimate u g sourceJets hu' h0 hd J hJ0 hJd⟩

run_cmd recordBoundary "SAME_PHYSICAL_SOLUTION_AND_SOURCE_WITH_THE_FIXED_TWO_ORDER_ESTIMATE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredScalarEquationGainsTwoOrdersForItsActualSource
