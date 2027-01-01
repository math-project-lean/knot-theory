import RegularRoot036
import VortexAway036
import SingleRoot036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Real
theorem finite_vortices {U : Set Axis2} {f : Axis2 → Axis2}
    (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (Z : Finset Axis2)
    (hZ : ∀ z ∈ Z, z ∈ U ∧ f z = 0 ∧ Function.Bijective (fderiv ℝ f z))
    (b : Axis2 → ℝ) (hb : Continuous b) (hk : HasCompactSupport b)
    (hK : tsupport b ⊆ U) (hs : ∀ z ∈ tsupport b, f z = 0 → z ∈ Z) :
    Tendsto (fun t => ∫ x, vortexRow f b t x) (𝓝[>] (0:ℝ))
      (𝓝 (∑ z ∈ Z, b z * jacSign f z * (2*π))) := by
  classical
  induction Z using Finset.induction_on generalizing b with
  | empty =>
    rw [Finset.sum_empty]
    exact vortex_away hu hf hb hk hK (fun x hx hz => Finset.notMem_empty x (hs x hx hz))
  | @insert z Z hne ih =>
    have hz := hZ z (Finset.mem_insert_self z Z)
    have ht := fun x (hx : x ∈ Z) => hZ x (Finset.mem_insert_of_mem hx)
    obtain ⟨χ,hχ,hχk,ho,e,hez,heU,hχU,he,hed⟩ := localize_root hu hf hz.1 hz.2.2
    let a := b * χ
    let d := b - a
    have ha : Continuous a := hb.mul hχ
    have hd : Continuous d := hb.sub ha
    have has : tsupport a ⊆ tsupport b := tsupport_mul_subset_left
    have hak : HasCompactSupport a := hk.of_isClosed_subset isClosed_closure has
    have hae : tsupport a ⊆ e.source := Set.Subset.trans tsupport_mul_subset_right hχU
    have hds : tsupport d ⊆ tsupport b :=
      Set.Subset.trans (tsupport_sub b a) (Set.union_subset (Set.Subset.refl _) has)
    have hdk : HasCompactSupport d := hk.of_isClosed_subset isClosed_closure hds
    have hnz : z ∉ tsupport d := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [ho] with x hx
      change χ x = 1 at hx
      change b x - b x * χ x = 0
      rw [hx,mul_one,sub_self]
    have hRest (x : Axis2) (hx : x ∈ tsupport d) (hx₀ : f x = 0) : x ∈ Z := by
      rcases Finset.mem_insert.mp (hs x (hds hx) hx₀) with h | h
      · exact False.elim (hnz (h ▸ hx))
      · exact h
    have hTail := ih ht d hd hdk (hds.trans hK) hRest
    have hOthers : ∀ x ∈ Z, d x = b x := by
      intro x hx
      have ha₀ : a x = 0 := by
        by_contra h
        have hex := hae (subset_tsupport _ h)
        have hEq : e x = e z := by rw [he x hex,he z hez,(ht x hx).2.1,hz.2.1]
        exact hne (e.injOn hex hez hEq ▸ hx)
      exact (congrArg (fun r => b x - r) ha₀).trans (sub_zero _)
    have hZ' : (∑ x ∈ Z, d x * jacSign f x * (2*π)) =
        ∑ x ∈ Z, b x * jacSign f x * (2*π) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hOthers x hx]
    rw [hZ'] at hTail
    have hNear : Tendsto (fun t => ∫ x, vortexRow f a t x) (𝓝[>] (0:ℝ))
        (𝓝 (a z * jacSign f z * (2*π))) :=
      single_root (hf.mono heU) ha hak hae hez hz.2.1 he hed
    have heq : a z = b z := by
      change b z * χ z = b z
      rw [ho.eq_of_nhds,mul_one]
    rw [heq] at hNear
    rw [Finset.sum_insert hne]
    apply (hNear.add hTail).congr'
    filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
    have hi := vortex_row_integrable hu hf ha hak (has.trans hK) htp
    have hj := vortex_row_integrable hu hf hd hdk (hds.trans hK) htp
    rw [← integral_add hi hj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [vortexRow,d,Pi.sub_apply]
    ring

#print axioms finite_vortices
end Knot036.Chart
end
