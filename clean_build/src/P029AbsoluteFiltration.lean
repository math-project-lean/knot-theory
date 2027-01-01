import P029AbsoluteAugmentation
import P029GradedComparison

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
local notation "A" => All x d n hn raw
local instance : LinearOrder L := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq L :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b
local instance : ∀ q, AddCommGroup (C q) := fun _ => inferInstance
local instance : ∀ q, Module ℂ (C q) := fun _ => inferInstance
local instance : ∀q s, AddCommGroup (Cells x d n hn raw q s) := fun _ _ => inferInstance
local instance : ∀q s, Module ℂ (Cells x d n hn raw q s) := fun _ _ => inferInstance

def signedLocalD (s : Finset L) (q : ℕ) : Cells x d n hn raw q s →ₗ[ℂ] Cells x d n hn raw (q+1) s :=
  verticalSign s.card • localD x d n hn (W x d n hn raw s) q

theorem Delta_leading (a : A) (s : Finset L)
    (hl : ∀q t,t.card<s.card → a q t=0) (q : ℕ) : Delta x d n hn raw a q s=0 := by
  rw [Delta_apply,absDelta_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈s
  · rw [upward_yes x d n hn raw q i s hi]
    have hcard := Finset.card_erase_of_mem hi
    have hpos := Finset.card_pos.mpr ⟨i,hi⟩
    rw [hl q (s.erase i) (by omega),map_zero,smul_zero]
  · exact upward_no x d n hn raw q i s hi _

theorem positiveD_leading : P029Homogeneous.Leading L (Cells x d n hn raw)
    (signedLocalD x d n hn raw) (positiveD x d n hn raw) := by
  intro a s hl
  constructor
  · change D x d n hn raw a.val 0 s=0
    rw [D_zero]
    exact Delta_leading x d n hn raw a.val s hl 0
  · intro q
    change D x d n hn raw a.val (q+1) s=signedLocalD x d n hn raw s q (a.val q s)
    rw [D_succ]
    change Delta x d n hn raw a.val (q+1) s+absV x d n hn raw q (a.val q) s=_
    rw [Delta_leading x d n hn raw a.val s hl (q+1),zero_add]
    rfl

theorem Delta_cut_apply (t : ℕ) (a : Pos x d n hn raw) (q : ℕ) (s : Finset L) :
    Delta x d n hn raw (P029Homogeneous.cut L (Cells x d n hn raw) t a).val q s =
      if q+s.card=t+1 then Delta x d n hn raw a.val q s else 0 := by
  by_cases hs : q+s.card=t+1
  · rw [if_pos hs,Delta_apply,Delta_apply,absDelta_apply,absDelta_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i∈s
    · rw [upward_yes x d n hn raw q i s hi,upward_yes x d n hn raw q i s hi]
      have hc := Finset.card_erase_of_mem hi
      have hp := Finset.card_pos.mpr ⟨i,hi⟩
      rw [P029Homogeneous.cut_apply,if_pos (by omega)]
    · rw [upward_no x d n hn raw q i s hi,upward_no x d n hn raw q i s hi]
  · rw [if_neg hs,Delta_apply,absDelta_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i∈s
    · rw [upward_yes x d n hn raw q i s hi]
      have hc := Finset.card_erase_of_mem hi
      have hp := Finset.card_pos.mpr ⟨i,hi⟩
      rw [P029Homogeneous.cut_apply,if_neg (by omega),map_zero,smul_zero]
    · exact upward_no x d n hn raw q i s hi _

theorem Vert_cut_apply (t : ℕ) (a : Pos x d n hn raw) (q : ℕ) (s : Finset L) :
    Vert x d n hn raw (P029Homogeneous.cut L (Cells x d n hn raw) t a).val q s =
      if q+s.card=t+1 then Vert x d n hn raw a.val q s else 0 := by
  cases q with
  | zero => simp only [Vert_zero,Pi.zero_apply,ite_self]
  | succ q =>
    rw [Vert_succ,Vert_succ,absV_apply,absV_apply,P029Homogeneous.cut_apply]
    by_cases hs : q+s.card=t
    · rw [if_pos hs,if_pos (by omega)]
    · rw [if_neg hs,if_neg (by omega),map_zero,smul_zero]

theorem positiveD_cut : P029Homogeneous.CutChain L (Cells x d n hn raw) (positiveD x d n hn raw) := by
  intro t a
  apply Subtype.ext
  funext q s
  change Delta x d n hn raw (P029Homogeneous.cut L (Cells x d n hn raw) t a).val q s+
    Vert x d n hn raw (P029Homogeneous.cut L (Cells x d n hn raw) t a).val q s =
    (P029Homogeneous.cut L (Cells x d n hn raw) (t+1) (positiveD x d n hn raw a)).val q s
  rw [Delta_cut_apply,Vert_cut_apply,P029Homogeneous.cut_apply]
  split
  · rfl
  · exact add_zero 0

theorem positiveD_square (a : Pos x d n hn raw) :
    positiveD x d n hn raw (positiveD x d n hn raw a)=0 :=
  Subtype.ext (LinearMap.congr_fun (D_sq x d n hn raw) a.val)


/-- The augmentation evaluates to the original restriction on each singleton
cell of the selected finite cover. -/
theorem inclusion_singleton (N : ℕ) (a : OmegaF x d n hn N) (l : L) :
    (inclusion x d n hn raw N a).val.val N {l} =
      restrictFilled x d n hn (W x d n hn raw {l}) N a := by
  change Delta x d n hn raw (emptyExtend x d n hn raw N a) N {l}=_
  rw [Delta_apply,absDelta_apply]
  rw [Finset.sum_eq_single l]
  · rw [upward_yes x d n hn raw N l {l} (by simp)]
    simp only [Finset.erase_singleton,slotSign,Finset.filter_empty,Finset.card_empty,pow_zero,
      Complex.ofReal_one,one_smul]
    rw [R_source_congr x d n hn raw N (emptyExtend x d n hn raw N a N)
      (Finset.erase_subset l {l}) (Finset.empty_subset {l}) (by simp),extend_same]
    exact LinearMap.congr_fun (P023Forms.restriction_global x d n hn
      (W x d n hn raw ∅) (W x d n hn raw {l})
      (actual_W_anti x d n hn raw (Finset.empty_subset {l})) N) a
  · intro i _ hil
    exact upward_no x d n hn raw N i {l} (by simpa using hil) _
  · intro h
    exact (h (Finset.mem_univ l)).elim

theorem inclusion_degree_ne (N q : ℕ) (hq : q≠N) (a : OmegaF x d n hn N) (s : Finset L) :
    (inclusion x d n hn raw N a).val.val q s=0 := by
  change absDelta x d n hn raw q (emptyExtend x d n hn raw N a q) s=0
  rw [extend_degree_ne x d n hn raw N q hq a,map_zero]
  rfl

theorem inclusion_card_ne (N : ℕ) (a : OmegaF x d n hn N) (q : ℕ) (s : Finset L)
    (hs : s.card≠1) : (inclusion x d n hn raw N a).val.val q s=0 := by
  by_cases hq : q=N
  · subst q
    change Delta x d n hn raw (emptyExtend x d n hn raw N a) N s=0
    rw [Delta_apply,absDelta_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i∈s
    · rw [upward_yes x d n hn raw N i s hi]
      have hc := Finset.card_erase_of_mem hi
      have hp := Finset.card_pos.mpr ⟨i,hi⟩
      have he : s.erase i≠∅ := by
        intro he
        have hz : (s.erase i).card=0 := by rw [he,Finset.card_empty]
        omega
      rw [extend_cell_ne x d n hn raw N (s.erase i) he a,map_zero,smul_zero]
    · exact upward_no x d n hn raw N i s hi _
  · exact inclusion_degree_ne x d n hn raw N q hq a s

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Absolute
