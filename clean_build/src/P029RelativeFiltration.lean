import P029RelativeCoordinates
import P029GradedComparison
import Lean.Elab.Term

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Set Function
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeFiltration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02ActualRelativeHorizontal
open DR02ActualRelativeSignedSquares DR02ActualProductNilpotence DR02ActualFiniteContraction
open P029RelativeCoordinates

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "A" => All x d n hn raw
local instance : LinearOrder L := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq L :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b
local instance (U : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localForms x d n hn U k) := fun _ => inferInstance
local instance (U : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localForms x d n hn U k) := fun _ => inferInstance
local instance (U : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localRelative x d n hn U k) := fun _ => inferInstance
local instance (U : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localRelative x d n hn U k) := fun _ => inferInstance

elab "frozenRelativeUpYes" : term => do
  let privatePrefix := Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "_private")
    "DR02ActualRelativeSignedSquares") 0
  Lean.Meta.mkConstWithFreshMVarLevels (privatePrefix ++
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualRelativeSignedSquares.upward_yes)
elab "frozenRelativeUpNo" : term => do
  let privatePrefix := Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "_private")
    "DR02ActualRelativeSignedSquares") 0
  Lean.Meta.mkConstWithFreshMVarLevels (privatePrefix ++
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualRelativeSignedSquares.upward_no)

def signedLocalD (s : Finset L) (q : ℕ) : Cells x d n hn raw q s →ₗ[ℂ] Cells x d n hn raw (q+1) s :=
  verticalSign s.card • localRelativeD x d n hn (W x d n hn raw s) q

theorem native_delta_leading (a : A) (s : Finset L)
    (hl : ∀q t,t.card<s.card → a q t=0) (q : ℕ) : delta x d n hn raw q (a q) s=0 := by
  simp only [delta,LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈s
  · rw [frozenRelativeUpYes x d n hn raw q i s hi]
    have hc := Finset.card_erase_of_mem hi
    have hp := Finset.card_pos.mpr ⟨i,hi⟩
    rw [hl q (s.erase i) (by omega),map_zero,smul_zero]
  · exact frozenRelativeUpNo x d n hn raw q i s hi _

theorem native_D_zero (a : A) : D x d n hn raw a 0=delta x d n hn raw 0 (a 0) := by
  change delta x d n hn raw 0 (a 0)+0=_
  rw [add_zero]
theorem native_D_succ (a : A) (q : ℕ) :
    D x d n hn raw a (q+1)=delta x d n hn raw (q+1) (a (q+1))+V x d n hn raw q (a q) := rfl

theorem productD_leading : P029Homogeneous.Leading L (Cells x d n hn raw)
    (signedLocalD x d n hn raw) (productD x d n hn raw) := by
  intro a s hl
  have lower (N : ℕ) : ∀q t,t.card<s.card →
      (P029Homogeneous.homogeneousProductEquiv L (Cells x d n hn raw) a N).val.val q t=0 := by
    intro q t ht
    rw [P029Homogeneous.homogeneousProductEquiv_apply,hl q t ht]
    split <;> rfl
  constructor
  · by_cases hs : s=∅
    · subst s
      exact (productD x d n hn raw a).property 0
    · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      by_cases h1 : s.card=1
      · exact P029Homogeneous.differentialFromGraded_degree_one L (Cells x d n hn raw)
          (differential x d n hn raw) a 0 s (by omega)
      · let N := s.card-2
        rw [show (productD x d n hn raw a).val 0 s =
          (differential x d n hn raw N
            (P029Homogeneous.homogeneousProductEquiv L (Cells x d n hn raw) a N)).val.val 0 s from
          P029Homogeneous.differentialFromGraded_component L (Cells x d n hn raw)
            (differential x d n hn raw) a N 0 s (by dsimp [N]; omega)]
        rw [differential_readback,native_D_zero]
        exact native_delta_leading x d n hn raw _ s (lower N) 0
  · intro q
    by_cases hs : s=∅
    · subst s
      rw [(productD x d n hn raw a).property (q+1),a.property q,map_zero]
    · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      let N := q+s.card-1
      rw [show (productD x d n hn raw a).val (q+1) s =
        (differential x d n hn raw N
          (P029Homogeneous.homogeneousProductEquiv L (Cells x d n hn raw) a N)).val.val (q+1) s from
        P029Homogeneous.differentialFromGraded_component L (Cells x d n hn raw)
          (differential x d n hn raw) a N (q+1) s (by dsimp [N]; omega)]
      rw [differential_readback,native_D_succ]
      change delta x d n hn raw (q+1)
          ((P029Homogeneous.homogeneousProductEquiv L (Cells x d n hn raw) a N).val.val (q+1)) s +
        V x d n hn raw q
          ((P029Homogeneous.homogeneousProductEquiv L (Cells x d n hn raw) a N).val.val q) s = _
      rw [native_delta_leading x d n hn raw _ s (lower N) (q+1),zero_add,vertical_apply,
        P029Homogeneous.homogeneousProductEquiv_apply,if_pos (by dsimp [N]; omega)]
      rfl

theorem productD_cut : P029Homogeneous.CutChain L (Cells x d n hn raw) (productD x d n hn raw) :=
  P029Homogeneous.differentialFromGraded_cut L (Cells x d n hn raw) (differential x d n hn raw)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeFiltration
