import P029GlobalMaps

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
open DR02ActualAugmentationReceiver DR02ActualGradingAndDefect
attribute [local irreducible] rawSelected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "AllR" => All x d n hn raw
local notation "PosR" => Pos x d n hn raw
local notation "GR" => Global x d n hn
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localForms x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, AddCommGroup (localRelative x d n hn V k) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ k, Module ℂ (localRelative x d n hn V k) := fun _ => inferInstance

/-- Degree N of the existing DR02 positive total, without changing any
relative cell, differential, order, or augmentation. -/
def purePos (N : ℕ) : Submodule ℂ PosR where
  carrier a := Pure x d n hn raw (N+1) a.val
  zero_mem' := by intro q s h; rfl
  add_mem' := by
    intro a b ha hb q s h
    change a.val q s + b.val q s = 0
    rw [ha q s h, hb q s h, add_zero]
  smul_mem' := by
    intro c a ha q s h
    change c • a.val q s = 0
    rw [ha q s h, smul_zero]

abbrev Total (N : ℕ) := purePos x d n hn raw N

def differential (N : ℕ) : Total x d n hn raw N →ₗ[ℂ] Total x d n hn raw (N+1) where
  toFun a := ⟨DT x d n hn raw a.val, by
    change Pure x d n hn raw ((N+1)+1) (j x d n hn raw (DT x d n hn raw a.val))
    rw [← (actualDR02Data x d n hn raw).signedAugmentation.positive_chain]
    exact (actualDR02Data x d n hn raw).signedAugmentation.raises a.property⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' c a := Subtype.ext (map_smul _ _ _)

theorem differential_sq (N : ℕ) :
    (differential x d n hn raw (N+1)).comp (differential x d n hn raw N) = 0 := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact (actualDR02Data x d n hn raw).signedAugmentation.positive_square a.val

def singleGlobal (N : ℕ) : Erel x d n hn N →ₗ[ℂ] GR :=
  LinearMap.single ℂ (fun q => Erel x d n hn q) N

@[simp] theorem singleGlobal_same (N : ℕ) (a : Erel x d n hn N) :
    singleGlobal x d n hn N a N = a := by simp [singleGlobal]

theorem singleGlobal_ne (N k : ℕ) (h : k ≠ N) (a : Erel x d n hn N) :
    singleGlobal x d n hn N a k = 0 := by simp [singleGlobal, h]

def inclusion (N : ℕ) : Erel x d n hn N →ₗ[ℂ] Total x d n hn raw N :=
  ((i x d n hn raw).comp (singleGlobal x d n hn N)).codRestrict
    (purePos x d n hn raw N) (by
    intro a
    intro q s hneq
    change (i x d n hn raw (singleGlobal x d n hn N a)).val q s = 0
    by_cases hs : s.card = 1
    · obtain ⟨l,rfl⟩ := Finset.card_eq_one.mp hs
      rw [(actualDR02Data x d n hn raw).signedAugmentation.singleton]
      have hq : q ≠ N := by simp only [Finset.card_singleton] at hneq; omega
      rw [singleGlobal_ne x d n hn N q hq a, map_zero]
    · exact (actualDR02Data x d n hn raw).signedAugmentation.zero_elsewhere _ q s hs)

def retraction (N : ℕ) : Total x d n hn raw N →ₗ[ℂ] Erel x d n hn N :=
  (LinearMap.proj N).comp ((P x d n hn raw).comp (purePos x d n hn raw N).subtype)

theorem retraction_inclusion (N : ℕ) (a : Erel x d n hn N) :
    retraction x d n hn raw N (inclusion x d n hn raw N a) = a := by
  change P x d n hn raw (i x d n hn raw (singleGlobal x d n hn N a)) N = a
  rw [(actualDR02Data x d n hn raw).signedAugmentation.retraction, singleGlobal_same]

theorem gD_single (N : ℕ) (a : Erel x d n hn N) :
    gD x d n hn (singleGlobal x d n hn N a) =
      singleGlobal x d n hn (N+1) (dRel x d n hn N a) := by
  funext q
  cases q with
  | zero => simp [gD, singleGlobal, Pi.single_eq_of_ne (Nat.succ_ne_zero N).symm]
  | succ q =>
    change dRel x d n hn q (singleGlobal x d n hn N a q) =
      singleGlobal x d n hn (N+1) (dRel x d n hn N a) (q+1)
    by_cases hq : q = N
    · subst q
      rw [singleGlobal_same, singleGlobal_same]
    · rw [singleGlobal_ne x d n hn N q hq a,
        singleGlobal_ne x d n hn (N+1) (q+1) (by omega), map_zero]

theorem inclusion_chain (N : ℕ) (a : Erel x d n hn N) :
    differential x d n hn raw N (inclusion x d n hn raw N a) =
      inclusion x d n hn raw (N+1) (dRel x d n hn N a) := by
  apply Subtype.ext
  change DT x d n hn raw (i x d n hn raw (singleGlobal x d n hn N a)) = _
  rw [(actualDR02Data x d n hn raw).signedAugmentation.inclusion_chain, gD_single]
  rfl

theorem retraction_chain (N : ℕ) (a : Total x d n hn raw N) :
    dRel x d n hn N (retraction x d n hn raw N a) =
      retraction x d n hn raw (N+1) (differential x d n hn raw N a) := by
  exact congrFun ((actualDR02Data x d n hn raw).signedAugmentation.retraction_chain a.val) (N+1)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029RelativeGraded
