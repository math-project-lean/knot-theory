import P029AbsoluteRows

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Set Function CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Absolute
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02ActualRelativeHorizontal
open DR02ActualOrdinaryWeighted DR02ActualOrdinaryHorizontal
open DR02ActualRelativeSignedSquares

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "C" => AbsFamily x d n hn raw
local instance : LinearOrder L := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq L :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b

local instance : ∀ q, AddCommGroup (C q) := fun _ => inferInstance
local instance : ∀ q, Module ℂ (C q) := fun _ => inferInstance

abbrev All := ∀ q, C q
local notation "A" => All x d n hn raw

def Delta : Module.End ℂ A := LinearMap.pi fun q =>
  (absDelta x d n hn raw q).comp (LinearMap.proj q)
def Vert : Module.End ℂ A := LinearMap.pi fun q => match q with
  | 0 => 0
  | q+1 => (absV x d n hn raw q).comp (LinearMap.proj q)
def HH : Module.End ℂ A := LinearMap.pi fun q =>
  (absH x d n hn raw q).comp (LinearMap.proj q)
def D : Module.End ℂ A := Delta x d n hn raw + Vert x d n hn raw

@[simp] theorem Delta_apply (a : A) (q : ℕ) :
    Delta x d n hn raw a q = absDelta x d n hn raw q (a q) := rfl
@[simp] theorem Vert_zero (a : A) : Vert x d n hn raw a 0 = 0 := rfl
@[simp] theorem Vert_succ (a : A) (q : ℕ) :
    Vert x d n hn raw a (q+1) = absV x d n hn raw q (a q) := rfl
@[simp] theorem HH_apply (a : A) (q : ℕ) :
    HH x d n hn raw a q = absH x d n hn raw q (a q) := rfl
@[simp] theorem D_zero (a : A) :
    D x d n hn raw a 0 = absDelta x d n hn raw 0 (a 0) := by
  change absDelta x d n hn raw 0 (a 0) + 0 = _
  rw [add_zero]
@[simp] theorem D_succ (a : A) (q : ℕ) :
    D x d n hn raw a (q+1) = absDelta x d n hn raw (q+1) (a (q+1)) +
      absV x d n hn raw q (a q) := rfl

theorem Delta_sq : (Delta x d n hn raw).comp (Delta x d n hn raw) = 0 := by
  apply LinearMap.ext
  intro a
  funext q
  exact LinearMap.congr_fun (delta_sq x d n hn raw q) (a q)
theorem Vert_sq : (Vert x d n hn raw).comp (Vert x d n hn raw) = 0 := by
  apply LinearMap.ext
  intro a
  funext q
  cases q with
  | zero => rfl
  | succ q =>
    cases q with
    | zero => exact map_zero (absV x d n hn raw 0)
    | succ q => exact LinearMap.congr_fun (absV_sq x d n hn raw q) (a q)
theorem Delta_Vert_anti :
    (Delta x d n hn raw).comp (Vert x d n hn raw) +
      (Vert x d n hn raw).comp (Delta x d n hn raw) = 0 := by
  apply LinearMap.ext
  intro a
  funext q
  cases q with
  | zero =>
    change absDelta x d n hn raw 0 0 + 0 = 0
    rw [map_zero, add_zero]
  | succ q => exact LinearMap.congr_fun (delta_absV_anti x d n hn raw q) (a q)
theorem D_sq : (D x d n hn raw).comp (D x d n hn raw) = 0 := by
  rw [D, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
    Delta_sq, Vert_sq, zero_add, add_zero]
  exact Delta_Vert_anti x d n hn raw

def Pure (t : ℕ) (a : A) : Prop := ∀ q s, q+s.card ≠ t → a q s = 0

def pureSubmodule (t : ℕ) : Submodule ℂ A where
  carrier := Pure x d n hn raw t
  zero_mem' := by intro q s h; rfl
  add_mem' := by
    intro a b ha hb q s h
    change a q s + b q s = 0
    rw [ha q s h, hb q s h, add_zero]
  smul_mem' := by
    intro c a ha q s h
    change c • a q s = 0
    rw [ha q s h, smul_zero]

theorem pure_zero (t : ℕ) : Pure x d n hn raw t 0 := (pureSubmodule x d n hn raw t).zero_mem
theorem pure_add {t : ℕ} {a b : A} (ha : Pure x d n hn raw t a)
    (hb : Pure x d n hn raw t b) : Pure x d n hn raw t (a+b) :=
  (pureSubmodule x d n hn raw t).add_mem ha hb
theorem pure_sub {t : ℕ} {a b : A} (ha : Pure x d n hn raw t a)
    (hb : Pure x d n hn raw t b) : Pure x d n hn raw t (a-b) :=
  (pureSubmodule x d n hn raw t).sub_mem ha hb

theorem absDelta_apply (q : ℕ) (a : C q) (s : Finset L) :
    absDelta x d n hn raw q a s = ∑ i, absUpward x d n hn raw q i a s := by
  simp only [absDelta, LinearMap.sum_apply, Finset.sum_apply]
theorem absH_apply (q : ℕ) (a : C q) (s : Finset L) :
    absH x d n hn raw q a s = ∑ i, absDownward x d n hn raw q i a s := by
  simp only [absH, LinearMap.sum_apply, Finset.sum_apply]
theorem downward_yes (q : ℕ) (i : L) (s : Finset L) (hi : i ∈ s) (a : C q) :
    absDownward x d n hn raw q i a s = 0 := by
  simp only [absDownward, LinearMap.pi_apply, if_pos hi, LinearMap.zero_apply]
theorem downward_no (q : ℕ) (i : L) (s : Finset L) (hi : i ∉ s) (a : C q) :
    absDownward x d n hn raw q i a s = (slotSign s i : ℂ) •
      ordinaryOneCell x d n hn raw i s q (a (insert i s)) := by
  simp only [absDownward, LinearMap.pi_apply, if_neg hi,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem Delta_raises {t : ℕ} {a : A} (ha : Pure x d n hn raw t a) :
    Pure x d n hn raw (t+1) (Delta x d n hn raw a) := by
  intro q s h
  rw [Delta_apply, absDelta_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · rw [upward_yes x d n hn raw q i s hi]
    have hc := Finset.card_erase_of_mem hi
    have hne : q + (s.erase i).card ≠ t := by
      have hpos := Finset.card_pos.mpr ⟨i,hi⟩
      omega
    rw [ha q (s.erase i) hne, map_zero, smul_zero]
  · exact upward_no x d n hn raw q i s hi _

theorem Vert_raises {t : ℕ} {a : A} (ha : Pure x d n hn raw t a) :
    Pure x d n hn raw (t+1) (Vert x d n hn raw a) := by
  intro q s h
  cases q with
  | zero => rfl
  | succ q =>
    rw [Vert_succ, absV_apply, ha q s (by omega), map_zero, smul_zero]

theorem D_raises {t : ℕ} {a : A} (ha : Pure x d n hn raw t a) :
    Pure x d n hn raw (t+1) (D x d n hn raw a) :=
  pure_add x d n hn raw (Delta_raises x d n hn raw ha) (Vert_raises x d n hn raw ha)

theorem HH_lowers {t : ℕ} {a : A} (ha : Pure x d n hn raw (t+1) a) :
    Pure x d n hn raw t (HH x d n hn raw a) := by
  intro q s h
  rw [HH_apply, absH_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · exact downward_yes x d n hn raw q i s hi _
  · rw [downward_no x d n hn raw q i s hi]
    have hc := Finset.card_insert_of_notMem hi
    rw [ha q (insert i s) (by omega), map_zero, smul_zero]

theorem HH_pure_zero {a : A} (ha : Pure x d n hn raw 0 a) :
    HH x d n hn raw a = 0 := by
  funext q s
  rw [HH_apply, absH_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · exact downward_yes x d n hn raw q i s hi _
  · rw [downward_no x d n hn raw q i s hi]
    have hc := Finset.card_insert_of_notMem hi
    rw [ha q (insert i s) (by omega), map_zero, smul_zero]

/-- The finite original ordinary partition row is the horizontal contracting row. -/
theorem row_contraction (q : ℕ) (a : C q) :
    absDelta x d n hn raw q (absH x d n hn raw q a) +
      absH x d n hn raw q (absDelta x d n hn raw q a) = a :=
  LinearMap.congr_fun ((actualDR02Data x d n hn raw).partitionRow.ordinary q) a

def cut (p : ℕ) : Module.End ℂ A :=
  (LinearMap.single ℂ (fun q => C q) p).comp (LinearMap.proj p)
@[simp] theorem cut_same (p : ℕ) (a : A) : cut x d n hn raw p a p = a p := by
  simp [cut]
theorem cut_ne (p q : ℕ) (hq : q ≠ p) (a : A) : cut x d n hn raw p a q = 0 := by
  simp [cut, hq]
theorem cut_pure {p t : ℕ} {a : A} (ha : Pure x d n hn raw t a) :
    Pure x d n hn raw t (cut x d n hn raw p a) := by
  intro q s h
  by_cases hq : q = p
  · subst q
    rw [cut_same, ha p s h]
  · rw [cut_ne x d n hn raw p q hq a]
    rfl

theorem D_cut_same (p : ℕ) (a : A) :
    D x d n hn raw (cut x d n hn raw p a) p = absDelta x d n hn raw p (a p) := by
  cases p with
  | zero => rw [D_zero, cut_same]
  | succ p => rw [D_succ, cut_same, cut_ne x d n hn raw (p+1) p (by omega), map_zero, add_zero]
theorem D_cut_below (p q : ℕ) (hq : q < p) (a : A) :
    D x d n hn raw (cut x d n hn raw p a) q = 0 := by
  cases q with
  | zero => rw [D_zero, cut_ne x d n hn raw p 0 (by omega), map_zero]
  | succ q => rw [D_succ, cut_ne x d n hn raw p (q+1) (by omega),
      cut_ne x d n hn raw p q (by omega), map_zero, map_zero, add_zero]

theorem leading_row_closed (p : ℕ) (a : A) (hc : D x d n hn raw a = 0)
    (hb : ∀ q, q<p → a q = 0) : absDelta x d n hn raw p (a p) = 0 := by
  have h := congrFun hc p
  cases p with
  | zero => simpa only [D_zero, Pi.zero_apply] using h
  | succ p => simpa only [D_succ, hb p (by omega), map_zero, add_zero, Pi.zero_apply] using h

/-- Genuine finite elimination in the original signed absolute augmented total.
The source primitive has one lower total degree, and uses the fixed ordinary
partition contraction. No global de Rham assumption is used. -/
theorem augmented_primitive (N : ℕ) (b : A) (hb : Pure x d n hn raw (N+1) b)
    (hc : D x d n hn raw b = 0) :
    ∃ a : A, Pure x d n hn raw N a ∧ D x d n hn raw a = b := by
  have elimination : ∀ p : ℕ, ∃ a : A, Pure x d n hn raw N a ∧
      ∀ q, q<p → (b - D x d n hn raw a) q = 0 := by
    intro p
    induction p with
    | zero => exact ⟨0,pure_zero x d n hn raw N,by intro q hq; omega⟩
    | succ p ih =>
      obtain ⟨a,ha,hl⟩ := ih
      let r : A := b - D x d n hn raw a
      have hr : Pure x d n hn raw (N+1) r :=
        pure_sub x d n hn raw hb (D_raises x d n hn raw ha)
      have hrc : D x d n hn raw r = 0 := by
        change D x d n hn raw (b - D x d n hn raw a) = 0
        rw [map_sub, hc, ←LinearMap.comp_apply, D_sq, LinearMap.zero_apply, sub_self]
      have hrow := leading_row_closed x d n hn raw p r hrc hl
      let w : A := cut x d n hn raw p (HH x d n hn raw r)
      have hw : Pure x d n hn raw N w := cut_pure x d n hn raw (HH_lowers x d n hn raw hr)
      have hcur : D x d n hn raw w p = r p := by
        rw [D_cut_same, HH_apply]
        have hh := row_contraction x d n hn raw p (r p)
        rwa [hrow, map_zero, add_zero] at hh
      refine ⟨a+w,pure_add x d n hn raw ha hw,?_⟩
      intro q hq
      have heq : b - D x d n hn raw (a+w) = r - D x d n hn raw w := by
        dsimp [r]
        rw [map_add]
        abel
      rw [heq]
      change r q - D x d n hn raw w q = 0
      by_cases hqp : q=p
      · subst q
        rw [hcur, sub_self]
      · have hrq : r q = 0 := hl q (by omega)
        rw [hrq, D_cut_below x d n hn raw p q (by omega), sub_self]
  obtain ⟨a,ha,he⟩ := elimination (N+2)
  refine ⟨a,ha,?_⟩
  have hz : b - D x d n hn raw a = 0 := by
    funext q s
    by_cases hq : q < N+2
    · exact congrFun (he q hq) s
    · exact pure_sub x d n hn raw hb (D_raises x d n hn raw ha) q s (by omega)
  exact (sub_eq_zero.mp hz).symm

theorem augmented_zero (b : A) (hb : Pure x d n hn raw 0 b)
    (hc : D x d n hn raw b = 0) : b = 0 := by
  funext q s
  cases q with
  | zero =>
    have hrow := leading_row_closed x d n hn raw 0 b hc (by intro q hq; omega)
    have hh := row_contraction x d n hn raw 0 (b 0)
    have hH : absH x d n hn raw 0 (b 0) = 0 := congrFun (HH_pure_zero x d n hn raw hb) 0
    rw [hrow, hH, map_zero, map_zero, add_zero] at hh
    exact congrFun hh.symm s
  | succ q => exact hb (q+1) s (by omega)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Absolute
