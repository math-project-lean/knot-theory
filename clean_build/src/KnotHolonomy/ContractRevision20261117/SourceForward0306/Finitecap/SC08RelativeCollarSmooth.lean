import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CollarGlueSmoothV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08RelativeCollarTopology
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open GC01 SC07
variable {F : Type*} [TopologicalSpace F]
variable (B : Set F) (ε : ℝ) (γ : F × ℝ → F)

variable (H : Homeomorph (CollarDomain B ε) (↥(collarImageV2 B ε γ)))
variable (hε : 0 < ε) (hH : ∀ z : CollarDomain B ε, (H z).val = γ z.val)



include hε in
theorem collapseClosedSlab_subset : closedCollarSlabV2 B ε γ ⊆ (collarImageV2 B ε γ) := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨⟨z,hz.1,hz.2.1,hz.2.2.trans_lt (by linarith)⟩,rfl⟩

include hH in
theorem collarCollapse_fixed_off_slabV2 (s : ℝ) {p : F} (hp : p ∉ closedCollarSlabV2 B ε γ) :
    collarCollapse B ε H hε s p = p := by
  by_cases hu : p ∈ (collarImageV2 B ε γ)
  · obtain ⟨z,hz⟩ := H.surjective ⟨p,hu⟩
    have hh : (H z).val = p := congrArg Subtype.val hz
    have ht : ε / 2 ≤ z.val.2 := by
      by_contra! ht
      exact hp ⟨z.val,⟨z.property.1,z.property.2.1,ht.le⟩,(hH z).symm.trans hh⟩
    rw [←hh]
    exact collarCollapse_collar_fixed B ε H hε s z ht
  · exact collarCollapse_fixed_outside B ε H hε s hu

include hH in
theorem collarCollapse_formula_on_rangeV2 {s : ℝ} {p : F} (hp : p ∈ (collarImageV2 B ε γ)) :
    collarCollapse B ε H hε s p =
      γ ((collarInverseMap B ε γ H p).1,collapseNormal ε (s,(collarInverseMap B ε γ H p).2)) := by
  simp only [collarCollapse,collarInverseMap,dite_eq_left hp,hH]
  rfl

section Smooth
variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace S] [ChartedSpace S F]
variable (I : ModelWithCorners ℝ E S)
local notation "R" => 𝓘(ℝ,ℝ)
variable (hU : IsOpen (collarImageV2 B ε γ))
variable (hf : ContMDiffOn (I.prod R) I ∞ γ (B ×ˢ Ico 0 ε))
variable (hi : ContMDiffOn I (I.prod R) ∞ (collarInverseMap B ε γ H) (collarImageV2 B ε γ))

include hf hi hH in
theorem collarCollapse_smoothOnV2 :
    ContMDiffOn ((R).prod I) I ∞ (fun z : ℝ × F => collarCollapse B ε H hε z.1 z.2)
      (Prod.snd ⁻¹' (collarImageV2 B ε γ)) := by
  let D : Set (ℝ × F) := Prod.snd ⁻¹' (collarImageV2 B ε γ)
  let a := fun z : ℝ × F => collarInverseMap B ε γ H z.2
  have ha : ContMDiffOn ((R).prod I) (I.prod R) ∞ a D :=
    hi.comp contMDiff_snd.contMDiffOn (by intro z hz; exact hz)
  have ht : ContMDiffOn ((R).prod I) R ∞ (fun z : ℝ × F => (a z).2) D :=
    contMDiff_snd.comp_contMDiffOn ha
  have hb : ContMDiffOn ((R).prod I) I ∞ (fun z : ℝ × F => (a z).1) D :=
    contMDiff_fst.comp_contMDiffOn ha
  have hs : ContMDiffOn ((R).prod I) ((R).prod R) ∞ (fun z : ℝ × F => (z.1,(a z).2)) D :=
    contMDiff_fst.contMDiffOn.prodMk ht
  have hns : ContMDiff ((R).prod R) R ∞ (collapseNormal ε) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact (collapseNormal_smooth ε).contMDiff
  have hn : ContMDiffOn ((R).prod I) R ∞ (fun z : ℝ × F => collapseNormal ε (z.1,(a z).2)) D :=
    hns.comp_contMDiffOn hs
  have hmap : MapsTo (fun z : ℝ × F => ((a z).1,collapseNormal ε (z.1,(a z).2)))
      D (B ×ˢ Ico 0 ε) := by
    intro z hz
    have h := (collarInverseMap_mem_and_right_inverse B ε γ H hH z.2 hz).1
    exact ⟨h.1,collapseNormal_mem h.2⟩
  exact (hf.comp (hb.prodMk hn) hmap).congr
    (fun z hz => collarCollapse_formula_on_rangeV2 B ε γ H hε hH hz)

include hU hf hi hH in
theorem collarCollapse_smoothV2 [T2Space F] (hB : IsCompact B) :
    ContMDiff ((R).prod I) I ∞ (fun z : ℝ × F => collarCollapse B ε H hε z.1 z.2) := by
  have hsub : B ×ˢ Icc 0 (ε/2) ⊆ B ×ˢ Ico 0 ε :=
    fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans_lt (by linarith)⟩
  have hclosed : IsClosed (closedCollarSlabV2 B ε γ) :=
    ((hB.prod isCompact_Icc).image_of_continuousOn (hf.continuousOn.mono hsub)).isClosed
  intro z
  by_cases hz : z.2 ∈ (collarImageV2 B ε γ)
  · exact (collarCollapse_smoothOnV2 B ε γ H hε hH I hf hi).contMDiffAt
      ((hU.preimage (continuous_snd : Continuous (Prod.snd : ℝ × F → F))).mem_nhds hz)
  · have hz' : z.2 ∈ (closedCollarSlabV2 B ε γ)ᶜ :=
      fun hh => hz (collapseClosedSlab_subset B ε γ hε hh)
    apply (contMDiff_snd.contMDiffAt : ContMDiffAt ((R).prod I) I ∞ Prod.snd z).congr_of_eventuallyEq
    filter_upwards [(hclosed.isOpen_compl.preimage (continuous_snd : Continuous (Prod.snd : ℝ × F → F))).mem_nhds hz'] with w hw
    exact collarCollapse_fixed_off_slabV2 B ε γ H hε hH w.1 hw

#print axioms collarCollapse_fixed_off_slabV2
#print axioms collarCollapse_formula_on_rangeV2
#print axioms collarCollapse_smoothOnV2
#print axioms collarCollapse_smoothV2
end Smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
