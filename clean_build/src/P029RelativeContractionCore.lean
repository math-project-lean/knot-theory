import P029RelativeGraded

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeGraded
open SC01 DR01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualRelativeHorizontal DR02ActualProductNilpotence DR02ActualFiniteContraction
open DR02ActualAugmentationReceiver DR02ActualGradingAndDefect DR02ActualEmptyCellReceiver
attribute [local irreducible] rawSelected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "AllR" => All x d n hn raw
local notation "PosR" => Pos x d n hn raw
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance

@[simp] theorem r_empty (a : AllR) (q : ℕ) : (r x d n hn raw a).val q ∅ = 0 := by
  change a q ∅ - (e x d n hn raw (b x d n hn raw a)) q ∅ = 0
  simp only [e, LinearMap.pi_apply, dif_pos rfl, LinearMap.comp_apply, LinearMap.proj_apply]
  change a q ∅ - toEmpty x d n hn raw q (fromEmpty x d n hn raw q (a q ∅)) = 0
  rw [toEmpty_fromEmpty, sub_self]

theorem r_nonempty (a : AllR) (q : ℕ) (s : Finset L) (hs : s ≠ ∅) :
    (r x d n hn raw a).val q s = a q s := by
  change a q s - (e x d n hn raw (b x d n hn raw a)) q s = a q s
  simp only [e, LinearMap.pi_apply, dif_neg hs, LinearMap.zero_apply, sub_zero]

theorem pure_r (t : ℕ) (a : AllR) (ha : Pure x d n hn raw t a) :
    Pure x d n hn raw t (r x d n hn raw a).val := by
  intro q s hq
  by_cases hs : s = ∅
  · subst s; exact r_empty x d n hn raw a q
  · rw [r_nonempty x d n hn raw a q s hs]
    exact ha q s hq

theorem pos_empty (a : PosR) (q : ℕ) : a.val q ∅ = 0 := by
  have h := (actualDR02Data x d n hn raw).signedAugmentation.positive_retract a
  have he := congrArg (fun z : PosR => z.val q ∅) h
  exact he.symm.trans (r_empty x d n hn raw (j x d n hn raw a) q)

theorem pure_zero_pos (a : PosR) (ha : Pure x d n hn raw 0 a.val) : a = 0 := by
  apply Subtype.ext
  funext q s
  by_cases hs : s = ∅
  · subst s; exact pos_empty x d n hn raw a q
  · exact ha q s (by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs); omega)

theorem P_single (N : ℕ) (a : Total x d n hn raw N) :
    P x d n hn raw a.val = singleGlobal x d n hn N (retraction x d n hn raw N a) := by
  have hp : Pure x d n hn raw N (J x d n hn raw (j x d n hn raw a.val)) :=
    (actualDR02Data x d n hn raw).signedAugmentation.lowers a.property
  funext q
  by_cases hq : q = N
  · subst q; rw [singleGlobal_same]; rfl
  · rw [singleGlobal_ne x d n hn N q hq]
    change fromEmpty x d n hn raw q (J x d n hn raw (j x d n hn raw a.val) q ∅) = 0
    rw [hp q ∅ (by simpa only [Finset.card_empty,Nat.add_zero] using hq), map_zero]

/-- The actual finite DR02 perturbation homotopy in its original degree. -/
def homotopy (N : ℕ) : Total x d n hn raw (N+1) →ₗ[ℂ] Total x d n hn raw N where
  toFun a := ⟨h x d n hn raw a.val, by
    exact pure_r x d n hn raw (N+1) _
      ((actualDR02Data x d n hn raw).signedAugmentation.lowers a.property)⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' c a := Subtype.ext (map_smul _ _ _)

theorem h_zero_grade (a : Total x d n hn raw 0) : h x d n hn raw a.val = 0 := by
  apply pure_zero_pos x d n hn raw
  exact pure_r x d n hn raw 0 _
    ((actualDR02Data x d n hn raw).signedAugmentation.lowers a.property)

theorem homotopy_succ (N : ℕ) (a : Total x d n hn raw (N+1)) :
    inclusion x d n hn raw (N+1) (retraction x d n hn raw (N+1) a) +
      differential x d n hn raw N (homotopy x d n hn raw N a) +
      homotopy x d n hn raw (N+1) (differential x d n hn raw (N+1) a) = a := by
  apply Subtype.ext
  have he := (actualDR02Data x d n hn raw).signedAugmentation.positive_homotopy a.val
  rw [P_single x d n hn raw (N+1) a] at he
  exact he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeGraded
