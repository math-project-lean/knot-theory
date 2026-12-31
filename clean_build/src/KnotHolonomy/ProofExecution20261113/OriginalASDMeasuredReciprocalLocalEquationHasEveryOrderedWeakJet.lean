import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasItsPhysicalInnerH2
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource
import KnotHolonomy.ProofExecution20261113.OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1386:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1386_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_f8322fd665b6_B1386_BOUNDARIES.log" else none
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

elab "pair1386% " name:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource
  let root := Lean.Name.num ((Lean.Name.str Lean.Name.anonymous "_private").append mod) 0
  Lean.Meta.mkConstWithFreshMVarLevels (root.append (mod.str name.getString))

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
  (pair1386% "pair_add_left") hf hg hv

private theorem pair_sub {μ : Measure X} {S : Set X} {f g v : X → F}
    [IsFiniteMeasureOnCompacts μ] (hf : Local2 μ f) (hg : Local2 μ g) (hv : Test S v) :
    pairing μ (fun x => f x - g x) v = pairing μ f v - pairing μ g v :=
  (pair1386% "pair_sub_left") hf hg hv

private theorem pair_sum {μ : Measure X} {S : Set X} {v : X → F}
    [IsFiniteMeasureOnCompacts μ] (f : Fin 4 → X → F) (hf : ∀ i, Local2 μ (f i)) (hv : Test S v) :
    pairing μ (fun x => ∑ i, f i x) v = ∑ i, pairing μ (f i) v :=
  (pair1386% "pair_sum_left") f hf hv

private theorem pair_ae {μ : Measure X} {f g : X → F} (h : f =ᵐ[μ] g) (v : X → F) :
    pairing μ f v = pairing μ g v :=
  integral_congr_ae (h.mono fun _ hx => congrArg (fun a => inner ℝ a _) hx)

private theorem test_zero {S : Set X} {v : X → F} (hv : Test S v)
    {x : X} (hx : x ∉ S) : v x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hh => hx (hv.2.2 hh))

private theorem pair_restrict {S T : Set X} (hST : S ⊆ T) (hS : MeasurableSet S)
    (f v : X → F) (hv : Test S v) : pairing (m T) f v = pairing (m S) f v := by
  have he : S.indicator (fun x => inner ℝ (f x) (v x)) = fun x => inner ℝ (f x) (v x) := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,test_zero hv hx,inner_zero_right]
  unfold pairing m
  rw [← Measure.restrict_restrict_of_subset hST,← integral_indicator hS,he]

private theorem restrict_weak {S T : Set X} (hST : S ⊆ T) (hS : MeasurableSet S)
    {i : Fin 4} {f df : X → F} (h : Weak T i f df) : Weak S i f df := by
  intro v hv
  have hd : Test S (der i v) := (pair1386% "test_partial") hv i
  rw [← pair_restrict hST hS df v hv,← pair_restrict hST hS f (der i v) hd]
  exact h v ⟨hv.1,hv.2.1,hv.2.2.trans hST⟩

private theorem weak_congr {S : Set X} {i : Fin 4} {f g df dg : X → F}
    (hf : f =ᵐ[m S] g) (hdf : df =ᵐ[m S] dg) (h : Weak S i f df) : Weak S i g dg := by
  intro v hv
  rw [← pair_ae hdf,← pair_ae hf]
  exact h v hv

private theorem eqn_congr {S : Set X} {P : Lop (F := F)} {f g f' g' : X → F}
    (hf : f =ᵐ[m S] f') (hg : g =ᵐ[m S] g') (h : Equation S P f g) :
    Equation S P f' g' := by
  intro v hv
  rw [← pair_ae hf,← pair_ae hg]
  exact h v hv

private theorem equation_operator_eq {S : Set X} (hS : MeasurableSet S)
    {P Q : Lop (F := F)} {f g : X → F} (hPQ : ∀ v, Set.EqOn (P v) (Q v) S)
    (h : Equation S P f g) : Equation S Q f g := by
  intro v hv
  refine (integral_congr_ae ?_).trans (h v hv)
  filter_upwards [ae_restrict_mem (μ := volX) hS] with x hx
  exact congrArg (inner ℝ (f x)) ((hPQ v hx).symm)

private theorem eqn_restrict {S T : Set X} (hST : S ⊆ T) (hS : MeasurableSet S)
    {P : Lop (F := F)} (hP : ∀ v, Test S v → Test S (P v))
    {f g : X → F} (h : Equation T P f g) : Equation S P f g := by
  intro v hv
  rw [← pair_restrict hST hS f (P v) (hP v hv),← pair_restrict hST hS g v hv]
  exact h v ⟨hv.1,hv.2.1,hv.2.2.trans hST⟩

private theorem unique_weak_value {S : Set X} (hS : IsOpen S) {f g : X → F}
    (hf : MemLp f 2 (m S)) (hg : MemLp g 2 (m S))
    (h : ∀ v, Test S v → pairing (m S) f v = pairing (m S) g v) :
    f =ᵐ[m S] g := by
  let k : X → F := fun x => f x - g x
  have hLoc : LocallyIntegrable k (m S) := (hf.sub hg).locallyIntegrable (by norm_num)
  have hTest (ψ : X → ℝ) (hp : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
      (hs : tsupport ψ ⊆ S) : (∫ x, ψ x • k x ∂volX) = 0 := by
    have he : S.indicator (fun x => ψ x • k x) = fun x => ψ x • k x := by
      funext x
      by_cases hx : x ∈ S
      · exact indicator_of_mem hx _
      · have hz := image_eq_zero_of_notMem_tsupport (f := ψ) (fun hy => hx (hs hy))
        rw [indicator_of_notMem hx,hz,zero_smul]
    rw [← he,integral_indicator hS.measurableSet]
    let I : F := ∫ x, ψ x • k x ∂(m S)
    change I = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    let L : F →L[ℝ] ℝ := innerSL ℝ I
    have hInt := hLoc.integrable_smul_left_of_hasCompactSupport hp.continuous hc
    change L I = 0
    rw [show L I = ∫ x, L (ψ x • k x) ∂(m S) from (L.integral_comp_comm hInt).symm]
    let v : X → F := fun x => ψ x • I
    have hv : Test S v := ⟨hp.smul contDiff_const,hc.smul_right,
      (tsupport_smul_subset_left ψ (fun _ : X => I)).trans hs⟩
    have hPoint (x : X) : L (ψ x • k x) = inner ℝ (k x) (v x) := by
      change inner ℝ I (ψ x • k x) = inner ℝ (k x) (ψ x • I)
      rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm I]
    simp_rw [hPoint]
    change pairing (m S) k v = 0
    change pairing (m S) (fun x => f x - g x) v = 0
    rw [pair_sub (local2_of_mem hf) (local2_of_mem hg) hv,h v hv,sub_self]
  have hZero := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_of_locallyIntegrable_restrict hLoc) hTest
  apply (ae_restrict_iff' hS.measurableSet).mpr
  filter_upwards [hZero] with x hx hxS
  exact sub_eq_zero.mp (hx hxS)

end WeakLaws

run_cmd recordBoundary "EXACT_WEAK_RESTRICTION_AND_UNIQUENESS"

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
  (pair1386% "partial_smooth") ha i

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
      have h := (pair1386% "local_apply") (local2_of_mem (hJ w)) ha.continuous K hK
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
    (pair1386% "partial_comp") adjCLM ha i x
  have h := (pair1386% "operator_ibp") (local2_of_mem hf) hw hv (smooth_adjoint ha)
  have hL : pairing (m S) f (fun x => (a x).adjoint (der i v x)) =
      pairing (m S) (fun x => a x (f x)) (der i v) := by
    have hp : pairing (m S) f (fun x => (a x).adjoint (der i v x)) =
        pairing (m S) (fun x => (a x).adjoint.adjoint (f x)) (der i v) :=
      (pair1386% "pair_adjoint") (m S) (fun x => (a x).adjoint) f (der i v)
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
      have hd := (pair1386% "test_partial") hv i
      change pairing (m S) (fun x => (a.derive i).eval J x + (b.derive i).eval J x) v =
        -pairing (m S) (fun x => a.eval J x + b.eval J x) (der i v)
      rw [pair_add (local2_of_mem ((a.derive i).memLp_eval hSK hK hJ))
          (local2_of_mem ((b.derive i).memLp_eval hSK hK hJ)) hv,
        pair_add (local2_of_mem (a.memLp_eval hSK hK hJ))
          (local2_of_mem (b.memLp_eval hSK hK hJ)) hd,ih₁ ha.1 v hv,ih₂ ha.2 v hv]
      ring
  | sub a b ih₁ ih₂ =>
      intro v hv
      have hd := (pair1386% "test_partial") hv i
      change pairing (m S) (fun x => (a.derive i).eval J x - (b.derive i).eval J x) v =
        -pairing (m S) (fun x => a.eval J x - b.eval J x) (der i v)
      rw [pair_sub (local2_of_mem ((a.derive i).memLp_eval hSK hK hJ))
          (local2_of_mem ((b.derive i).memLp_eval hSK hK hJ)) hv,
        pair_sub (local2_of_mem (a.memLp_eval hSK hK hJ))
          (local2_of_mem (b.memLp_eval hSK hK hJ)) hd,ih₁ ha.1 v hv,ih₂ ha.2 v hv]
      ring
  | sum4 terms ih =>
      intro v hv
      have hd := (pair1386% "test_partial") hv i
      change pairing (m S) (fun x => ∑ j : Fin 4, ((terms j).derive i).eval J x) v =
        -pairing (m S) (fun x => ∑ j : Fin 4, (terms j).eval J x) (der i v)
      rw [pair_sum (fun j x => ((terms j).derive i).eval J x)
          (fun j => local2_of_mem (((terms j).derive i).memLp_eval hSK hK hJ)) hv,
        pair_sum (fun j x => (terms j).eval J x)
          (fun j => local2_of_mem ((terms j).memLp_eval hSK hK hJ)) hd,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => ih j (ha j) v hv

end SmoothSources

run_cmd recordBoundary "ORDINARY_SMOOTH_COEFFICIENT_SOURCES"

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
  (pair1386% "operator_test") hv C.smoothA C.smoothB C.smoothC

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

private theorem Coefficients.derive_equation (C : Coefficients F)
    {S K : Set X} (hS : IsOpen S) (hSK : S ⊆ K) (hK : IsCompact K)
    {J : Word → X → F} (hM : ∀ w, MemLp (J w) 2 (m S))
    {n : ℕ} (hW : ∀ w i, w.length ≤ n+1 → Weak S i (J w) (J (i :: w)))
    (w : Word) (hw : w.length ≤ n) (e : Source F) (he : e.Bound (n+1))
    (hEq : Equation S C.op (J w) (fun x => e.eval J x)) (i : Fin 4) :
    Equation S C.op (J (i :: w)) (fun x => (Source.sub (e.derive i) (C.adjointDiff i w)).eval J x) := by
  let L := Lp F 2 (m S)
  let q (v : Word) : L := (hM v).toLp (J v)
  have hq (v : Word) : (fun x => q v x) =ᵐ[m S] J v := (hM v).coeFn_toLp
  let rhs : X → F := fun x => e.eval J x
  have hRhsM : MemLp rhs 2 (m S) := e.memLp_eval hSK hK hM
  let g : L := hRhsM.toLp rhs
  have hg : (fun x => g x) =ᵐ[m S] rhs := hRhsM.coeFn_toLp
  let drhs (j : Fin 4) : X → F := fun x => (e.derive j).eval J x
  have hDrhsM (j : Fin 4) : MemLp (drhs j) 2 (m S) := (e.derive j).memLp_eval hSK hK hM
  let dg (j : Fin 4) : L := (hDrhsM j).toLp (drhs j)
  have hdg (j : Fin 4) : (fun x => dg j x) =ᵐ[m S] drhs j := (hDrhsM j).coeFn_toLp
  have hEq' : Equation S C.op (fun x => q w x) (fun x => g x) :=
    eqn_congr (hq w).symm hg.symm hEq
  have hDu (j : Fin 4) : Weak S j (fun x => q w x) (fun x => q (j :: w) x) :=
    weak_congr (hq w).symm (hq (j :: w)).symm (hW w j (by omega))
  have hDdu (j k : Fin 4) : Weak S j (fun x => q (k :: w) x) (fun x => q (j :: k :: w) x) :=
    weak_congr (hq (k :: w)).symm (hq (j :: k :: w)).symm (hW (k :: w) j (by simp; omega))
  have hDg (j : Fin 4) : Weak S j (fun x => g x) (fun x => dg j x) :=
    weak_congr hg.symm (hdg j).symm (e.eval_weak hSK hK hM j hW he)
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

private structure Stage (C : Coefficients F) (S : Set X) (u : X → F) (n : ℕ) where
  J : Word → X → F
  memJ : ∀ w, MemLp (J w) 2 (m S)
  root : J [] = u
  weakJ : ∀ w i, w.length ≤ n → Weak S i (J w) (J (i :: w))
  rhs : Word → Source F
  rhsBound : ∀ w, w.length ≤ n → (rhs w).Bound (w.length+1)
  equation : ∀ w, w.length ≤ n → Equation S C.op (J w) (fun x => (rhs w).eval J x)

private theorem initialStage {C : Coefficients F} {S : Set X} {u : X → F}
    (hu : MemLp u 2 (m S)) (he : Equation S C.op u 0)
    (du : Fin 4 → Lp F 2 (m S)) (hd : ∀ i, Weak S i u (du i)) :
    Nonempty (Stage C S u 0) := by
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
    exact he

private theorem advance_stage {C : Coefficients F} {x₀ : X} {R s t : ℝ}
    (gain : InnerGain C x₀ R) (hs : 0 < s) (hst : s < t) (ht : t < R)
    {K : Set X} (hK : IsCompact K) (hTK : ball x₀ t ⊆ K)
    {u : X → F} {n : ℕ} (old : Stage C (ball x₀ t) u n) :
    Nonempty (Stage C (ball x₀ s) u (n+1)) := by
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
    obtain ⟨du,dd,hDu,hDd⟩ := gain s t hs hst ht (J w) (fun x => e.eval J x) (old.memJ w)
      (e.memLp_eval hTK hK old.memJ) (old.equation w hw)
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
  have hOldEq (w : Word) (hw : w.length ≤ n) :
      Equation S C.op (J' w) (fun x => (old.rhs w).eval J' x) := by
    have hw' : w.length ≤ n+1 := by omega
    have he := (old.rhs w).eval_congr (old.rhsBound w hw)
      (fun q hq => (oldValue q (by omega)).symm)
    rw [oldValue w hw',← he]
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
            C.derive_equation hS hSK hK hm hNewWeak q hq.le (old.rhs q) hBound (hOldEq q hq.le) i
end Bootstrap

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_measured_reciprocal_equation_supplies_all_weak_orders_on_one_physical_ball :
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
        ∀ (u : Lp A 2 phys),
          (∀ v, Test outerBall v → (∫ x : E, inner ℝ (u x) (P v x) ∂phys) = 0) →
          let w := fun x : E => ρ x • u x;
          ∃ W : Lp A 2 flat,
            (fun x : E => W x) =ᵐ[flat] w ∧
            (∀ v, Test innerBall v → (∫ x : E, inner ℝ (W x) (P v x) ∂flat) = 0) ∧
            ∀ n : ℕ, ∃ jets : List (Fin 4) → Lp A 2 flat,
              jets [] = W ∧
              ∀ (word : List (Fin 4)) (i : Fin 4), word.length < n →
                ∀ v, Test innerBall v →
                  (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                    -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂flat) := by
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
  intro Rout hRout hRoutR outer innerBall phys flat u hu w
  have hOuterK : outer ⊆ K := hKBall Rout hRoutR.le
  have hOuterU : outer ⊆ U := hOuterK.trans hKU
  have hMeasρ : AEMeasurable ρ (m outer) :=
    (hρ.continuousOn.mono hOuterU).aemeasurable Metric.isOpen_ball.measurableSet
  have hOut : Equation outer C.op w 0 := by
    have hOutP : Equation outer P w 0 := by
      intro v hv
      have hWeight :
          (∫ x, inner ℝ (u x) (P v x) ∂phys) = ∫ x, inner ℝ (w x) (P v x) ∂(m outer) := by
        change (∫ x, inner ℝ (u x) (P v x) ∂((m outer).withDensity (fun x => ENNReal.ofReal (ρ x)))) = _
        rw [integral_withDensity_eq_integral_toReal_smul₀ hMeasρ.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volX) (show MeasurableSet outer from Metric.isOpen_ball.measurableSet)] with x hx
        rw [ENNReal.toReal_ofReal (hρPos x (hOuterU hx)).le]
        change (ρ x) • inner ℝ (u x) (P v x) = inner ℝ (ρ x • u x) (P v x)
        rw [real_inner_smul_left,smul_eq_mul]
      change (∫ x, inner ℝ (w x) (P v x) ∂(m outer)) = _
      rw [← hWeight,hu v hv]
      simp [pairing]
    exact equation_operator_eq Metric.isOpen_ball.measurableSet
      (fun v x hx => (hOp v (hOuterK hx)).symm) hOutP
  have hOrigL2 (s : ℝ) (hs : 0 < s) (hsR : s < Rout) :
      ∃ du : Fin 4 → Lp A 2 (m (ball x₀ s)), MemLp w 2 (m (ball x₀ s)) ∧
        ∀ i, Weak (ball x₀ s) i w (du i) := by
    have hHz (v : E → A) :
        pairing phys (fun x => (0 : Lp A 2 phys) x) v = 0 :=
      (pair_ae (Lp.coeFn_zero (E := A) (p := 2) (μ := phys)) v).trans (by simp [pairing])
    have hEq (v : E → A) (hv : Test outer v) :
        pairing phys (fun x => u x) (P v) = pairing phys (fun x => (0 : Lp A 2 phys) x) v :=
      (hu v hv).trans (hHz v).symm
    obtain ⟨hMem,_,_,du,_,hDu,_⟩ := hDensity s Rout hs hsR
      (hRoutR.trans_le hRleρ) u (0 : Lp A 2 phys) hEq
    exact ⟨du,hMem,hDu⟩
  have hEqSmall (s : ℝ) (hs : s ≤ Rout) : Equation (ball x₀ s) C.op w 0 :=
    eqn_restrict (Metric.ball_subset_ball hs) Metric.isOpen_ball.measurableSet
      (fun _ hv => C.test_op hv) hOut
  let floor := Rout/2
  have hFloor : 0 < floor := half_pos hRout
  have hFloorLt : floor < Rout := half_lt_self hRout
  have hStages : ∀ n s, floor ≤ s → s < Rout → Nonempty (Stage C (ball x₀ s) w n) := by
    intro n
    induction n with
    | zero =>
        intro s hfs hsR
        obtain ⟨du,hm,hd⟩ := hOrigL2 s (hFloor.trans_le hfs) hsR
        exact initialStage hm (hEqSmall s hsR.le) du hd
    | succ n ih =>
        intro s hfs hsR
        let t := (s + Rout)/2
        have hst : s < t := by dsimp [t]; linarith
        have htR : t < Rout := by dsimp [t]; linarith
        obtain ⟨old⟩ := ih t (hfs.trans hst.le) htR
        exact advance_stage hGain (hFloor.trans_le hfs) hst (htR.trans hRoutR)
          hK (hKBall t (htR.trans hRoutR).le) old
  obtain ⟨_,hWMem,_⟩ := hOrigL2 floor hFloor hFloorLt
  let W := hWMem.toLp w
  have hWA : (fun x => W x) =ᵐ[flat] w := hWMem.coeFn_toLp
  refine ⟨W,hWA,?_,?_⟩
  · have hPsmall : Equation innerBall P w 0 := equation_operator_eq Metric.isOpen_ball.measurableSet
      (fun v x hx => hOp v (hKBall floor (hFloorLt.trans hRoutR).le hx)) (hEqSmall floor hFloorLt.le)
    intro v hv
    change pairing flat (fun x => W x) (P v) = 0
    rw [pair_ae hWA]
    simpa [pairing] using hPsmall v hv
  · intro n
    obtain ⟨st⟩ := hStages n floor le_rfl hFloorLt
    let jets (w' : Word) := (st.memJ w').toLp (st.J w')
    have hj (w' : Word) : (fun x => jets w' x) =ᵐ[flat] st.J w' := (st.memJ w').coeFn_toLp
    refine ⟨jets,?_,?_⟩
    · apply Lp.ext
      exact (hj []).trans ((EventuallyEq.of_eq st.root).trans hWA.symm)
    · intro w' i hw v hv
      exact weak_congr (hj w').symm (hj (i :: w')).symm (st.weakJ w' i hw.le) v hv

run_cmd recordBoundary "ALL_ORDERED_WEAK_JETS_ON_FIXED_BALL"

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet
