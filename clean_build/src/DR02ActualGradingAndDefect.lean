import DR02ActualFiniteContraction

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
open Finset
open scoped BigOperators Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualGradingAndDefect

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightDefect DR02ActualRelativeHorizontal DR02ActualRelativeSignedSquares
open DR02ActualProductNilpotence DR02ActualFiniteContraction

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "P" => (rawSelected x d n hn raw)
local notation "T" => All x d n hn raw
local notation "N₀" => (DR02ActualProductNilpotence.N x d n hn raw)
local notation "dₕ" => (dHorz x d n hn raw)
local notation "dᵥ" => (dVert x d n hn raw)
local notation "hₕ" => (homHorz x d n hn raw)
local notation "Pure₀" => (Pure x d n hn raw)

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
local instance : LinearOrder ↥((P).partition.labels) := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq ↥((P).partition.labels) :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b

@[instance_reducible] private def subAG {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U : Submodule ℂ M) : AddCommGroup U := inferInstance
@[instance_reducible] private def piAG {I : Type*} {C : I → Type*}
    [∀ i, AddCommGroup (C i)] : AddCommGroup (∀ i, C i) := inferInstance

set_option synthInstance.maxHeartbeats 120000 in
@[instance_reducible] local instance cellAG (q : ℕ) (s : Finset ↥((rawSelected x d n hn raw).partition.labels)) :
    AddCommGroup ↥(localRelative x d n hn (W x d n hn raw s) q) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let U := W x d n hn raw s
  letI : AddCommGroup ↥(localForms x d n hn U q) := subAG (NativeSmooth (M := U) (𝓡∂ 4) q)
  exact subAG (localRelative x d n hn U q)

@[instance_reducible] local instance : AddCommGroup (All x d n hn raw) :=
  @piAG ℕ _ (fun q => @piAG _ _ (fun s => cellAG x d n hn raw q s))

private theorem pure_add {t : ℕ} {a b : T} (ha : Pure₀ t a) (hb : Pure₀ t b) :
    Pure₀ t (a + b) := by
  intro q s h
  change a q s + b q s = 0
  rw [ha q s h, hb q s h, add_zero]

private theorem pure_neg {t : ℕ} {a : T} (ha : Pure₀ t a) :
    Pure₀ t (-a) := by
  intro q s h
  change -(a q s) = 0
  rw [ha q s h, neg_zero]

theorem horz_raises_Pure {t : ℕ} {a : T} (ha : Pure₀ t a) :
    Pure₀ (t+1) (dₕ a) := by
  intro q s h
  rw [dHorz_apply, delta, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · have hz : a q (s.erase i) = 0 := by
      apply ha
      have hc := Finset.card_erase_of_mem hi
      have hp := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    simp [upward, hi, hz]
  · simp [upward, hi]

theorem vert_raises_Pure {t : ℕ} {a : T} (ha : Pure₀ t a) :
    Pure₀ (t+1) (dᵥ a) := by
  intro q s h
  cases q with
  | zero => exact congrFun (dVert_zero x d n hn raw a) s
  | succ q =>
    have hz : a q s = 0 := ha q s (by omega)
    rw [dVert_succ, vertical_apply, hz, map_zero, smul_zero]

private theorem homHorz_cell_zero (a : T) (q : ℕ) (s : Finset ↥((P).partition.labels))
    (hz : ∀ i : ↥((P).partition.labels), i ∉ s → a q (insert i s) = 0) :
    hₕ a q s = 0 := by
  rw [homHorz_apply, H, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [downward, hi]
  · simp [downward, hi, hz i hi]

theorem homHorz_lowers_Pure {t : ℕ} {a : T} (ha : Pure₀ (t+1) a) :
    Pure₀ t (hₕ a) := by
  intro q s h
  apply homHorz_cell_zero
  intro i hi
  apply ha
  rw [Finset.card_insert_of_notMem hi]
  omega

theorem homHorz_annihilates_Pure_zero {a : T} (ha : Pure₀ 0 a) :
    hₕ a = 0 := by
  funext q s
  change hₕ a q s = 0
  apply homHorz_cell_zero
  intro i hi
  apply ha
  rw [Finset.card_insert_of_notMem hi]
  omega

private theorem negative_N_preserves_Pure {t : ℕ} {a : T} (ha : Pure₀ t a) :
    Pure₀ t ((-N₀) a) := by
  change Pure₀ t (-(N₀ a))
  exact pure_neg x d n hn raw (N_preserves_Pure x d n hn raw t a ha)

private theorem negative_N_pow_preserves_Pure {t : ℕ} {a : T} (ha : Pure₀ t a) (r : ℕ) :
    Pure₀ t (((-N₀)^r) a) := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact ha
  | succ r ih =>
    rw [pow_succ']
    change Pure₀ t ((-N₀) (((-N₀)^r) a))
    exact negative_N_preserves_Pure x d n hn raw ih

theorem A_preserves_Pure {t : ℕ} {a : T} (ha : Pure₀ t a) :
    Pure₀ t (A x d n hn raw a) := by
  change Pure₀ t (a + N₀ a)
  exact pure_add x d n hn raw ha (N_preserves_Pure x d n hn raw t a ha)

theorem B_preserves_Pure {t : ℕ} {a : T} (ha : Pure₀ t a) :
    Pure₀ t (B x d n hn raw a) := by
  intro q s h
  rw [B, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  exact negative_N_pow_preserves_Pure x d n hn raw ha r q s h

theorem actual_D_raises_Pure {t : ℕ} {a : T} (ha : Pure₀ t a) :
    Pure₀ (t+1) (D x d n hn raw a) := by
  change Pure₀ (t+1) (dₕ a + dᵥ a)
  exact pure_add x d n hn raw (horz_raises_Pure x d n hn raw ha)
    (vert_raises_Pure x d n hn raw ha)

theorem actual_J_lowers_Pure {t : ℕ} {a : T} (ha : Pure₀ (t+1) a) :
    Pure₀ t (J x d n hn raw a) := by
  change Pure₀ t (A x d n hn raw (hₕ (B x d n hn raw a)))
  exact A_preserves_Pure x d n hn raw
    (homHorz_lowers_Pure x d n hn raw (B_preserves_Pure x d n hn raw ha))

theorem actual_J_annihilates_Pure_zero {a : T} (ha : Pure₀ 0 a) :
    J x d n hn raw a = 0 := by
  change A x d n hn raw (hₕ (B x d n hn raw a)) = 0
  rw [homHorz_annihilates_Pure_zero x d n hn raw (B_preserves_Pure x d n hn raw ha), map_zero]

#print axioms actual_D_raises_Pure
#print axioms actual_J_lowers_Pure
#print axioms actual_J_annihilates_Pure_zero

private theorem actualDefect_apply_formula (q : ℕ) (i : ↥((P).partition.labels)) (s : Finset ↥((P).partition.labels))
    (b : localRelative x d n hn (W x d n hn raw (insert i s)) q) :
    actualDefect x d n hn raw i s q b =
      localRelativeD x d n hn (W x d n hn raw s) q
        (actualOneCell x d n hn raw i s q b) +
      (-1 : ℂ) • actualOneCell x d n hn raw i s (q+1)
        (localRelativeD x d n hn (W x d n hn raw (insert i s)) q b) := rfl

private theorem signed_defect_slot (q : ℕ) (a : Family x d n hn raw q)
    (s : Finset ↥((P).partition.labels)) (i : ↥((P).partition.labels)) :
    verticalSign s.card • localRelativeD x d n hn (W x d n hn raw s) q
      (downward x d n hn raw q i a s) +
      downward x d n hn raw (q+1) i (V x d n hn raw q a) s =
    verticalSign s.card •
      (if i ∈ s then 0 else (slotSign s i : ℂ) •
        actualDefect x d n hn raw i s q (a (insert i s))) := by
  by_cases hi : i ∈ s
  · simp [downward, hi]
  · have hc : (slotSign s i : ℂ) * verticalSign (insert i s).card =
        verticalSign s.card * ((slotSign s i : ℂ) * (-1 : ℂ)) := by
      rw [Finset.card_insert_of_notMem hi]
      simp only [verticalSign, pow_succ]
      ring
    simp only [downward, LinearMap.pi_apply, hi, ite_false, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, vertical_apply, map_smul,
      actualDefect_apply_formula, smul_add, smul_smul, hc]

/-- This is the signed mixed defect of the already verified horizontal homotopy.
The `actualDefect` summands are the same terms whose dρ chart value and
off-support zero are verified in `DR02RelativeWeightDefect`. -/
theorem actual_signed_H_defect (q : ℕ) (a : Family x d n hn raw q) (s : Finset ↥((P).partition.labels)) :
    V x d n hn raw q (H x d n hn raw q a) s +
      H x d n hn raw (q+1) (V x d n hn raw q a) s =
    verticalSign s.card • (∑ i : ↥((P).partition.labels), if i ∈ s then 0 else
      (slotSign s i : ℂ) • actualDefect x d n hn raw i s q (a (insert i s))) := by
  simp only [vertical_apply, H, LinearMap.sum_apply, Finset.sum_apply, map_sum,
    smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact signed_defect_slot x d n hn raw q a s i

#print axioms actual_signed_H_defect

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualGradingAndDefect
