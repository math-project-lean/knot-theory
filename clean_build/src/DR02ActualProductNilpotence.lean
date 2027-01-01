import DR02ActualRelativeSignedSquares

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Finset
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualProductNilpotence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualRelativeHorizontal DR02ActualRelativeSignedSquares

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "P" => (rawSelected x d n hn raw)

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
local instance : LinearOrder ↥((P).partition.labels) := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq ↥((P).partition.labels) :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b

/-- Product of the original augmented relative families, formal degree q≥0. -/
abbrev All := ∀ q : ℕ, Family x d n hn raw q

def dHorz : Module.End ℂ (All x d n hn raw) :=
  LinearMap.pi (fun q => (delta x d n hn raw q).comp (LinearMap.proj q))

def homHorz : Module.End ℂ (All x d n hn raw) :=
  LinearMap.pi (fun q => (H x d n hn raw q).comp (LinearMap.proj q))

def dVert : Module.End ℂ (All x d n hn raw) :=
  LinearMap.pi (fun q => match q with
    | 0 => 0
    | k+1 => (V x d n hn raw k).comp (LinearMap.proj k))

theorem dHorz_apply (a : All x d n hn raw) (q : ℕ) :
    dHorz x d n hn raw a q = delta x d n hn raw q (a q) := rfl

theorem homHorz_apply (a : All x d n hn raw) (q : ℕ) :
    homHorz x d n hn raw a q = H x d n hn raw q (a q) := rfl

theorem dVert_zero (a : All x d n hn raw) :
    dVert x d n hn raw a 0 = 0 := rfl

theorem dVert_succ (a : All x d n hn raw) (q : ℕ) :
    dVert x d n hn raw a (q+1) = V x d n hn raw q (a q) := rfl

/-- Module.End multiplication is composition; this is precisely V after H. -/
def N : Module.End ℂ (All x d n hn raw) := dVert x d n hn raw * homHorz x d n hn raw

abbrev slots := Fintype.card ↥((P).partition.labels)

private theorem H_eq_zero_on_insert (q : ℕ) (a : Family x d n hn raw q) (s : Finset ↥((P).partition.labels))
    (hs : ∀ i : ↥((P).partition.labels), i ∉ s → a (insert i s) = 0) :
    H x d n hn raw q a s = 0 := by
  rw [H,LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [downward,hi]
  · simp [downward,hi,hs i hi]

theorem N_zero (a : All x d n hn raw) : N x d n hn raw a 0 = 0 :=
  dVert_zero x d n hn raw (homHorz x d n hn raw a)

theorem N_succ (a : All x d n hn raw) (q : ℕ) :
    N x d n hn raw a (q+1) = V x d n hn raw q (H x d n hn raw q (a q)) := rfl

/-- Each additional VH consumes one remaining distinct original label. -/
theorem N_pow_cell_zero (r : ℕ) (a : All x d n hn raw) (q : ℕ) (s : Finset ↥((P).partition.labels))
    (hs : slots x d n hn raw < s.card+r) :
    (((N x d n hn raw)^r) a) q s = 0 := by
  induction r generalizing a q s with
  | zero =>
    have hc : s.card ≤ slots x d n hn raw := Finset.card_le_univ s
    omega
  | succ r ih =>
    rw [pow_succ']
    change (N x d n hn raw (((N x d n hn raw)^r) a)) q s = 0
    cases q with
    | zero => exact congrFun (N_zero x d n hn raw _) s
    | succ q =>
      rw [N_succ,vertical_apply]
      rw [H_eq_zero_on_insert x d n hn raw q _ s]
      · rw [map_zero,smul_zero]
      · intro i hi
        apply ih
        rw [Finset.card_insert_of_notMem hi]
        omega

theorem N_nilpotent :
    (N x d n hn raw)^(slots x d n hn raw+1) = 0 := by
  apply LinearMap.ext
  intro a
  funext q s
  exact N_pow_cell_zero x d n hn raw (slots x d n hn raw+1) a q s (by omega)

/-- Product entries supported at shifted total degree t.
    Original Čech degree is |s|−1, so t is total degree +1. -/
def Pure (t : ℕ) (a : All x d n hn raw) : Prop :=
  ∀ (q : ℕ) (s : Finset ↥((P).partition.labels)), q+s.card ≠ t → a q s = 0

theorem N_preserves_Pure (t : ℕ) (a : All x d n hn raw) (ha : Pure x d n hn raw t a) :
    Pure x d n hn raw t (N x d n hn raw a) := by
  intro q s hq
  cases q with
  | zero => exact congrFun (N_zero x d n hn raw _) s
  | succ q =>
    rw [N_succ,vertical_apply]
    rw [H_eq_zero_on_insert x d n hn raw q _ s]
    · rw [map_zero,smul_zero]
    · intro i hi
      apply ha
      rw [Finset.card_insert_of_notMem hi]
      omega

/-- Existing degreewise horizontal contraction, lifted to the exact product. -/
theorem horizontal_product_anti :
    dHorz x d n hn raw * homHorz x d n hn raw +
      homHorz x d n hn raw * dHorz x d n hn raw = 1 := by
  apply LinearMap.ext
  intro a
  funext q
  exact LinearMap.congr_fun (actual_horizontal_anticommutator x d n hn raw q) (a q)

#print axioms horizontal_product_anti
#print axioms N_pow_cell_zero
#print axioms N_nilpotent
#print axioms N_preserves_Pure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualProductNilpotence
