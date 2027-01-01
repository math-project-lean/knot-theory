import DR02ActualRelativeHorizontal

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Finset
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualRelativeSignedSquares
open SC01 DR01 GC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier
open DR02ActualRelativeHorizontal DR02RelativeWeightedOpenExtension DR02RelativeWeightRestriction
open DR02RelativeWeightDefect DR02OriginalRelativeZeroActualConsumer

private theorem smul_cancel_eq {A : Type*} [AddCommMonoid A] [Module ℂ A]
    {r t : ℂ} {a b : A} (e : a = b) (h : r + t = 0) : r • a + t • b = 0 := by
  rw [e, ← add_smul, h, zero_smul]

private theorem square_sum_slots {K V : Type*} [Fintype K] [AddCommMonoid V] [Module ℂ V]
    (A : K → Module.End ℂ V) (h : ∀ i j v,A i (A j v) + A j (A i v) = 0) :
    (∑ i,A i).comp (∑ i,A i) = 0 := by
  classical
  apply LinearMap.ext; intro v
  simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum,LinearMap.zero_apply]
  let x := ∑ i,∑ j,A i (A j v)
  have hx : x + x = 0 := by
    calc x+x = (∑ i,∑ j,A i (A j v)) + ∑ i,∑ j,A j (A i v) := congrArg (x+·) Finset.sum_comm
         _ = 0 := by simp only [← Finset.sum_add_distrib,h,Finset.sum_const_zero]
  rw [← two_smul ℂ] at hx
  have hz := congrArg (fun z : V => (2:ℂ)⁻¹ • z) hx
  rw [Finset.sum_comm]
  simpa [smul_smul] using hz

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "P" => (rawSelected x d n hn raw)

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
local instance : LinearOrder ↥((P).partition.labels) := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq ↥((P).partition.labels) :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b

private abbrev R {s t : Finset ↥((P).partition.labels)} (h : s ⊆ t) (q : ℕ) :=
  relPull x d n hn (actual_W_anti x d n hn raw h) q

private theorem R_comp {s t u : Finset ↥((P).partition.labels)} (hst : s ⊆ t) (htu : t ⊆ u) (q : ℕ) :
    (R x d n hn raw htu q).comp (R x d n hn raw hst q) =
      R x d n hn raw (hst.trans htu) q :=
  relPull_comp x d n hn _ _ q

private theorem upward_yes (q : ℕ) (i : ↥((P).partition.labels)) (s : Finset ↥((P).partition.labels)) (hi : i ∈ s)
    (a : Family x d n hn raw q) :
    upward x d n hn raw q i a s =
      (slotSign (s.erase i) i : ℂ) • R x d n hn raw (Finset.erase_subset i s) q (a (s.erase i)) := by
  simp only [upward, LinearMap.pi_apply, hi, ite_true, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem upward_no (q : ℕ) (i : ↥((P).partition.labels)) (s : Finset ↥((P).partition.labels)) (hi : i ∉ s)
    (a : Family x d n hn raw q) :
    upward x d n hn raw q i a s = 0 := by
  simp [upward,hi]

/-- The two signed erasure paths use exactly the same cell and literal nested
pullback. No pointwise tangent reproof. -/
private theorem R_source_congr (q : ℕ) (a : Family x d n hn raw q)
    {s b c : Finset ↥((P).partition.labels)} (hb : b ⊆ s) (hc : c ⊆ s) (e : b = c) :
    R x d n hn raw hb q (a b) = R x d n hn raw hc q (a c) := by
  subst c
  rfl

private theorem erase_twice_comm {L : Type*} [DecidableEq L] (s : Finset L) (i j : L) :
    (s.erase i).erase j = (s.erase j).erase i := by
  ext a
  simp only [Finset.mem_erase]
  tauto

private theorem erased_signs (s : Finset ↥((P).partition.labels)) (i j : ↥((P).partition.labels)) (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) :
    slotSign (s.erase i) i * slotSign ((s.erase i).erase j) j +
      slotSign (s.erase j) j * slotSign ((s.erase j).erase i) i = 0 := by
  let b := (s.erase i).erase j
  have e : (s.erase j).erase i = b := by rw [erase_twice_comm]
  have inb : i ∉ b := fun h => (Finset.notMem_erase i s) (Finset.mem_of_mem_erase h)
  have jnb : j ∉ b := Finset.notMem_erase j _
  have e₁ : insert j b = s.erase i := Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm,hj⟩)
  have e₂ : insert i b = s.erase j := by
    rw [← e]
    exact Finset.insert_erase (Finset.mem_erase.mpr ⟨hij,hi⟩)
  have he := slotSign_anticomm jnb inb hij.symm
  rw [e₁,e₂] at he
  rw [e]
  linarith only [he]

private theorem upward_anti (q : ℕ) (i j : ↥((P).partition.labels)) (a : Family x d n hn raw q) :
    upward x d n hn raw q i (upward x d n hn raw q j a) +
      upward x d n hn raw q j (upward x d n hn raw q i a) = 0 := by
  funext s
  change upward x d n hn raw q i (upward x d n hn raw q j a) s +
    upward x d n hn raw q j (upward x d n hn raw q i a) s = 0
  by_cases e : i = j
  · subst j
    by_cases hi : i ∈ s
    · simp only [upward_yes x d n hn raw q i s hi,
        upward_no x d n hn raw q i (s.erase i) (Finset.notMem_erase i s),map_zero,smul_zero,add_zero]
    · simp only [upward_no x d n hn raw q i s hi,add_zero]
  · by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm e,hj⟩
        have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨e,hi⟩
        let bi := (Finset.erase_subset j (s.erase i)).trans (Finset.erase_subset i s)
        let bj := (Finset.erase_subset i (s.erase j)).trans (Finset.erase_subset j s)
        have qi :
            R x d n hn raw (Finset.erase_subset i s) q
              (R x d n hn raw (Finset.erase_subset j (s.erase i)) q (a ((s.erase i).erase j))) =
            R x d n hn raw bi q (a ((s.erase i).erase j)) :=
          LinearMap.congr_fun (R_comp x d n hn raw (Finset.erase_subset j (s.erase i)) (Finset.erase_subset i s) q) (a ((s.erase i).erase j))
        have qj :
            R x d n hn raw (Finset.erase_subset j s) q
              (R x d n hn raw (Finset.erase_subset i (s.erase j)) q (a ((s.erase j).erase i))) =
            R x d n hn raw bj q (a ((s.erase j).erase i)) :=
          LinearMap.congr_fun (R_comp x d n hn raw (Finset.erase_subset i (s.erase j)) (Finset.erase_subset j s) q) (a ((s.erase j).erase i))
        simp only [upward_yes x d n hn raw q i s hi,upward_yes x d n hn raw q j s hj,
          upward_yes x d n hn raw q j (s.erase i) hj',upward_yes x d n hn raw q i (s.erase j) hi',
          map_smul,smul_smul,qi,qj]
        have h : ((slotSign (s.erase i) i : ℂ) * slotSign ((s.erase i).erase j) j +
            (slotSign (s.erase j) j : ℂ) * slotSign ((s.erase j).erase i) i) = 0 := by
          exact_mod_cast erased_signs x d n hn raw s i j hi hj e
        exact smul_cancel_eq (R_source_congr x d n hn raw q a bi bj (erase_twice_comm s i j)) h
      · simp only [upward_yes x d n hn raw q i s hi,upward_no x d n hn raw q j s hj,
          upward_no x d n hn raw q j (s.erase i) (fun h => hj (Finset.mem_of_mem_erase h)),
          map_zero,smul_zero,add_zero]
    · by_cases hj : j ∈ s
      · simp only [upward_no x d n hn raw q i s hi,upward_yes x d n hn raw q j s hj,
          upward_no x d n hn raw q i (s.erase j) (fun h => hi (Finset.mem_of_mem_erase h)),
          map_zero,smul_zero,add_zero]
      · simp only [upward_no x d n hn raw q i s hi,upward_no x d n hn raw q j s hj,add_zero]

theorem delta_sq (q : ℕ) :
    (delta x d n hn raw q).comp (delta x d n hn raw q) = 0 :=
  square_sum_slots (upward x d n hn raw q) (upward_anti x d n hn raw q)

/-- Horizontal degree is card(s)-1, including degree -1 for the empty slot. -/
def verticalSign (r : ℕ) : ℂ := -((-1 : ℂ)^r)

theorem verticalSign_empty : verticalSign 0 = -1 := by simp [verticalSign]

private theorem erase_flip (i : ↥((P).partition.labels)) (s : Finset ↥((P).partition.labels)) (hi : i ∈ s) :
    verticalSign s.card = -verticalSign (s.erase i).card := by
  have he : s.card = (s.erase i).card + 1 := by
    have hh : (s.erase i).card = s.card - 1 := Finset.card_erase_of_mem hi
    have hp : 0 < s.card := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  rw [he]
  simp [verticalSign,pow_succ]

def V (q : ℕ) : Family x d n hn raw q →ₗ[ℂ] Family x d n hn raw (q+1) :=
  LinearMap.pi (fun s => verticalSign s.card •
    (localRelativeD x d n hn (W x d n hn raw s) q).comp (LinearMap.proj s))

theorem vertical_apply (q : ℕ) (a : Family x d n hn raw q) (s : Finset ↥((P).partition.labels)) :
    V x d n hn raw q a s =
      verticalSign s.card • localRelativeD x d n hn (W x d n hn raw s) q (a s) := rfl

theorem vertical_empty_apply (q : ℕ) (a : Family x d n hn raw q) :
    V x d n hn raw q a ∅ = (-1 : ℂ) • localRelativeD x d n hn (W x d n hn raw ∅) q (a ∅) := by
  change verticalSign 0 • localRelativeD x d n hn (W x d n hn raw ∅) q (a ∅) = _
  exact congrArg (fun t : ℂ => t • localRelativeD x d n hn (W x d n hn raw ∅) q (a ∅))
    verticalSign_empty

theorem V_sq (q : ℕ) :
    (V x d n hn raw (q+1)).comp (V x d n hn raw q) = 0 := by
  apply LinearMap.ext
  intro a
  funext s
  change V x d n hn raw (q+1) (V x d n hn raw q a) s = 0
  rw [vertical_apply,vertical_apply,map_smul,smul_smul]
  have hh := LinearMap.congr_fun (localRelativeD_sq x d n hn (W x d n hn raw s) q) (a s)
  change localRelativeD x d n hn (W x d n hn raw s) (q+1)
    (localRelativeD x d n hn (W x d n hn raw s) q (a s)) = 0 at hh
  rw [hh,smul_zero]

set_option maxHeartbeats 500000 in
private theorem up_vertical_anti (q : ℕ) (i : ↥((P).partition.labels)) (a : Family x d n hn raw q) :
    upward x d n hn raw (q+1) i (V x d n hn raw q a) +
      V x d n hn raw q (upward x d n hn raw q i a) = 0 := by
  funext s
  change upward x d n hn raw (q+1) i (V x d n hn raw q a) s +
      V x d n hn raw q (upward x d n hn raw q i a) s = 0
  by_cases hi : i ∈ s
  · let h := actual_W_anti x d n hn raw (Finset.erase_subset i s)
    have ha := upward_yes x d n hn raw (q+1) i s hi (V x d n hn raw q a)
    have hb := vertical_apply x d n hn raw q (upward x d n hn raw q i a) s
    have hc := vertical_apply x d n hn raw q a (s.erase i)
    have hd := upward_yes x d n hn raw q i s hi a
    simp only [ha, hb, hc, hd, R, map_smul, smul_smul]
    have hs : (slotSign (s.erase i) i : ℂ) * verticalSign (s.erase i).card +
        verticalSign s.card * (slotSign (s.erase i) i : ℂ) = 0 := by
      rw [erase_flip x d n hn raw i s hi]
      ring
    exact smul_cancel_eq (relPull_localRelativeD x d n hn h q (a (s.erase i))) hs
  · have ha := upward_no x d n hn raw (q+1) i s hi (V x d n hn raw q a)
    have hb := vertical_apply x d n hn raw q (upward x d n hn raw q i a) s
    have hc := upward_no x d n hn raw q i s hi a
    simp only [ha,hb,hc,map_zero,smul_zero,add_zero]

theorem delta_V_anti (q : ℕ) :
    (delta x d n hn raw (q+1)).comp (V x d n hn raw q) +
      (V x d n hn raw q).comp (delta x d n hn raw q) = 0 := by
  apply LinearMap.ext
  intro a
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.zero_apply,
    delta,LinearMap.sum_apply,map_sum,← Finset.sum_add_distrib,up_vertical_anti,Finset.sum_const_zero]

#print axioms delta_sq
#print axioms vertical_empty_apply
#print axioms V_sq
#print axioms delta_V_anti
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualRelativeSignedSquares
