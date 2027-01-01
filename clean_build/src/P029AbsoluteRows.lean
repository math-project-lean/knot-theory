import P029LocalAllCells
import Lean.Elab.Term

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

/-- Resolves the already checked fixed V001 sign lemma. This elaborator only
constructs a reference to an existing constant; all generated terms are kernel checked. -/
elab "frozenErasedSigns" : term => do
  let privatePrefix :=  Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "_private")
    "DR02ActualRelativeSignedSquares") 0
  Lean.Meta.mkConstWithFreshMVarLevels (privatePrefix ++
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualRelativeSignedSquares.erased_signs)

/-- The fixed V001 finite-sum anticommutator lemma. -/
elab "frozenSquareSumSlots" : term => do
  let privatePrefix :=  Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "_private")
    "DR02ActualRelativeSignedSquares") 0
  Lean.Meta.mkConstWithFreshMVarLevels (privatePrefix ++
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualRelativeSignedSquares.square_sum_slots)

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

/-- The original ordinary restriction is the same native smooth pullback
used by the adopted DR03 local comparison. -/
theorem ordinaryPull_restriction {U V : TopologicalSpace.Opens (Filled x d n)}
    (h : U ≤ V) (q : ℕ) : ordinaryPull x d n hn h q = P023Forms.restriction x d n hn V U h q := rfl

abbrev R {s t : Finset L} (h : s ⊆ t) (q : ℕ) :=
  ordinaryPull x d n hn (actual_W_anti x d n hn raw h) q

theorem R_comp {s t u : Finset L} (hst : s ⊆ t) (htu : t ⊆ u) (q : ℕ) :
    (R x d n hn raw htu q).comp (R x d n hn raw hst q) =
      R x d n hn raw (Finset.Subset.trans hst htu) q := by
  exact P023Forms.restriction_comp x d n hn (W x d n hn raw s) (W x d n hn raw t) (W x d n hn raw u)
    (actual_W_anti x d n hn raw hst) (actual_W_anti x d n hn raw htu) q

theorem R_chain {s t : Finset L} (hst : s ⊆ t) (q : ℕ) :
    (localD x d n hn (W x d n hn raw t) q).comp (R x d n hn raw hst q) =
      (R x d n hn raw hst (q+1)).comp (localD x d n hn (W x d n hn raw s) q) :=
  P023Forms.restriction_chain x d n hn (W x d n hn raw s) (W x d n hn raw t)
    (actual_W_anti x d n hn raw hst) q

theorem R_source_congr (q : ℕ) (a : C q) {s b c : Finset L}
    (hb : b ⊆ s) (hc : c ⊆ s) (h : b = c) :
    R x d n hn raw hb q (a b) = R x d n hn raw hc q (a c) := by
  subst c
  rfl

theorem upward_yes (q : ℕ) (i : L) (s : Finset L) (hi : i ∈ s) (a : C q) :
    absUpward x d n hn raw q i a s =
      (slotSign (s.erase i) i : ℂ) •
        R x d n hn raw (Finset.erase_subset i s) q (a (s.erase i)) := by
  simp only [absUpward,LinearMap.pi_apply,if_pos hi,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]

theorem upward_no (q : ℕ) (i : L) (s : Finset L) (hi : i ∉ s) (a : C q) :
    absUpward x d n hn raw q i a s = 0 := by
  simp only [absUpward,LinearMap.pi_apply,if_neg hi,LinearMap.zero_apply]

/-- Pairwise cancellation of the fixed ordinary signed incidence operators. -/
theorem upward_anti (q : ℕ) (i j : L) (a : C q) :
    absUpward x d n hn raw q i (absUpward x d n hn raw q j a) +
      absUpward x d n hn raw q j (absUpward x d n hn raw q i a) = 0 := by
  funext s
  change absUpward x d n hn raw q i (absUpward x d n hn raw q j a) s +
    absUpward x d n hn raw q j (absUpward x d n hn raw q i a) s = 0
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · by_cases hij : i = j
      · subst j
        rw [upward_yes x d n hn raw q i s hi,upward_no x d n hn raw q i (s.erase i) (fun h => (Finset.mem_erase.mp h).1 rfl),map_zero,smul_zero,zero_add]
      · have hji : j ≠ i := Ne.symm hij
        have hje : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hji,hj⟩
        have hie : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij,hi⟩
        rw [upward_yes x d n hn raw q i s hi,upward_yes x d n hn raw q j s hj,
          upward_yes x d n hn raw q j (s.erase i) hje,
          upward_yes x d n hn raw q i (s.erase j) hie,
          map_smul,map_smul,smul_smul,smul_smul]
        rw [←LinearMap.comp_apply, R_comp, ←LinearMap.comp_apply, R_comp]
        have he := R_source_congr x d n hn raw q a
          (Finset.Subset.trans (Finset.erase_subset j (s.erase i)) (Finset.erase_subset i s))
          (Finset.Subset.trans (Finset.erase_subset i (s.erase j)) (Finset.erase_subset j s))
          (by ext k; simp only [Finset.mem_erase]; tauto)
        rw [he,←add_smul]
        have hsg : (slotSign (s.erase i) i : ℂ) * (slotSign ((s.erase i).erase j) j : ℂ) +
            (slotSign (s.erase j) j : ℂ) * (slotSign ((s.erase j).erase i) i : ℂ) = 0 := by
          exact_mod_cast
            frozenErasedSigns
              x d n hn raw s i j hi hj hij
        rw [hsg,zero_smul]
    · rw [upward_yes x d n hn raw q i s hi,
        upward_no x d n hn raw q j (s.erase i) (fun h => hj (Finset.mem_of_mem_erase h)),
        upward_no x d n hn raw q j s hj,map_zero,smul_zero,add_zero]
  · rw [upward_no x d n hn raw q i s hi,zero_add]
    by_cases hj : j ∈ s
    · rw [upward_yes x d n hn raw q j s hj,
        upward_no x d n hn raw q i (s.erase j) (fun h => hi (Finset.mem_of_mem_erase h)),
        map_zero,smul_zero]
    · exact upward_no x d n hn raw q j s hj _

theorem delta_sq (q : ℕ) :
    (absDelta x d n hn raw q).comp (absDelta x d n hn raw q) = 0 :=
  frozenSquareSumSlots
    (absUpward x d n hn raw q) (upward_anti x d n hn raw q)


/-- Original fixed finite-cover parity flip for an erased label. -/
elab "frozenEraseFlip" : term => do
  let privatePrefix := Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "_private")
    "DR02ActualRelativeSignedSquares") 0
  Lean.Meta.mkConstWithFreshMVarLevels (privatePrefix ++
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualRelativeSignedSquares.erase_flip)

/-- Ordinary vertical differential, with the original DR02 sign. -/
def absV (q : ℕ) : C q →ₗ[ℂ] C (q+1) :=
  LinearMap.pi fun s => verticalSign s.card •
    (localD x d n hn (W x d n hn raw s) q).comp (LinearMap.proj s)

theorem absV_apply (q : ℕ) (a : C q) (s : Finset L) :
    absV x d n hn raw q a s = verticalSign s.card •
      localD x d n hn (W x d n hn raw s) q (a s) := rfl

theorem absV_sq (q : ℕ) :
    (absV x d n hn raw (q+1)).comp (absV x d n hn raw q) = 0 := by
  apply LinearMap.ext
  intro a
  funext s
  change verticalSign s.card • localD x d n hn (W x d n hn raw s) (q+1)
      (verticalSign s.card • localD x d n hn (W x d n hn raw s) q (a s)) = 0
  rw [map_smul, ←LinearMap.comp_apply, localD_sq, LinearMap.zero_apply, smul_zero, smul_zero]

theorem upward_vertical_anti (q : ℕ) (i : L) (a : C q) :
    absUpward x d n hn raw (q+1) i (absV x d n hn raw q a) +
      absV x d n hn raw q (absUpward x d n hn raw q i a) = 0 := by
  funext s
  change absUpward x d n hn raw (q+1) i (absV x d n hn raw q a) s +
      absV x d n hn raw q (absUpward x d n hn raw q i a) s = 0
  by_cases hi : i ∈ s
  · rw [upward_yes x d n hn raw (q+1) i s hi, absV_apply, absV_apply,
      upward_yes x d n hn raw q i s hi, map_smul, map_smul, smul_smul, smul_smul]
    have hr := LinearMap.congr_fun (R_chain x d n hn raw (Finset.erase_subset i s) q) (a (s.erase i))
    simp only [LinearMap.comp_apply] at hr
    rw [hr, ←add_smul]
    have hsign : (slotSign (s.erase i) i : ℂ) * verticalSign (s.erase i).card +
        verticalSign s.card * (slotSign (s.erase i) i : ℂ) = 0 := by
      rw [frozenEraseFlip x d n hn raw i s hi]
      ring
    rw [hsign, zero_smul]
  · rw [upward_no x d n hn raw (q+1) i s hi, absV_apply,
      upward_no x d n hn raw q i s hi, map_zero, smul_zero, add_zero]

theorem delta_absV_anti (q : ℕ) :
    (absDelta x d n hn raw (q+1)).comp (absV x d n hn raw q) +
      (absV x d n hn raw q).comp (absDelta x d n hn raw q) = 0 := by
  apply LinearMap.ext
  intro a
  change (∑ i, absUpward x d n hn raw (q+1) i) (absV x d n hn raw q a) +
    absV x d n hn raw q ((∑ i, absUpward x d n hn raw q i) a) = 0
  simp only [LinearMap.sum_apply, map_sum, ←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => upward_vertical_anti x d n hn raw q i a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Absolute
