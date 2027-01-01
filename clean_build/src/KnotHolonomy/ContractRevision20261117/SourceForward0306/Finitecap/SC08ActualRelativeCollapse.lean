import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08RelativeCollarSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08CompactTrackSupport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel
open GC01 SC07

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Oc" => capInteriorOpen x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IR" => 𝓘(ℝ,ℝ)

def nativeCollapseSmooth (f : Fc × ℝ → Fc) : Prop := by
  letI := capFilledChartedSpace x d n hn
  exact ContMDiff ((IF).prod IR) IF ∞ f

def nativeCollapseLaws (f : Fc × ℝ → Fc) : Prop :=
  nativeCollapseSmooth x d n hn f ∧
  (∀ p : Fc, f (p,0) = p) ∧
  (∀ (p : Fc), p ∈ Bc → ∀ s : ℝ, f (p,s) = p) ∧
  (∃ U : Set Fc, IsOpen U ∧ Bc ⊆ U ∧ MapsTo (fun p => f (p,1)) U Bc)

abbrev ActualCollapseGeometry := {f : Fc × ℝ → Fc // nativeCollapseLaws x d n hn f}

namespace ActualCollapseGeometry
variable {x d n hn}
abbrev collapse (P : ActualCollapseGeometry x d n hn) := P.val
theorem smooth (P : ActualCollapseGeometry x d n hn) :
    nativeCollapseSmooth x d n hn P.collapse := P.property.1
theorem start (P : ActualCollapseGeometry x d n hn) (p : Fc) : P.collapse (p,0) = p := P.property.2.1 p
theorem fixBoundary (P : ActualCollapseGeometry x d n hn) (p : Fc) (hp : p ∈ Bc) (s : ℝ) :
    P.collapse (p,s) = p := P.property.2.2.1 p hp s
theorem inner (P : ActualCollapseGeometry x d n hn) :
    ∃ U : Set Fc, IsOpen U ∧ Bc ⊆ U ∧ MapsTo (fun p => P.collapse (p,1)) U Bc :=
  P.property.2.2.2
end ActualCollapseGeometry

def actualCollapseGeometry : ActualCollapseGeometry x d n hn := Classical.choice (by
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  obtain ⟨ε,hε,γ,H,hH,hU,hf,hi,hz,_,_⟩ := actualBoundary_bismooth_collar x d n hn
  have hzero (b : Bc) : (H ⟨(b.val,0),b.property,le_rfl,hε⟩).val = b.val :=
    (hH _).trans (hz b.val b.property)
  let f : Fc × ℝ → Fc := fun a => collarCollapse Bc ε H hε a.2 a.1
  have hs : ContMDiff ((IR).prod IF) IF ∞ (fun a : ℝ × Fc =>
      collarCollapse Bc ε H hε a.1 a.2) :=
    collarCollapse_smoothV2 Bc ε γ H hε hH IF hU hf hi (actualBoundary_compact x d n hn)
  have hread (z : CollarDomain Bc ε) : collarInverseMap Bc ε γ H (H z).val = z.val :=
    collarInverseMap_eq_of_image Bc ε γ H hH z.val z.property _ (hH z).symm
  refine ⟨⟨f, hs.comp (contMDiff_snd.prodMk contMDiff_fst), ?_, ?_, ?_⟩⟩
  · intro p
    exact collarCollapse_start Bc ε H hε le_rfl p
  · intro p hp s
    exact collarCollapse_boundary Bc ε H hε hzero s p hp
  · let U := (collarImageV2 Bc ε γ) ∩ (fun p => (collarInverseMap Bc ε γ H p).2) ⁻¹' Iio (ε/8)
    have hcont : ContinuousOn (fun p => (collarInverseMap Bc ε γ H p).2)
        (collarImageV2 Bc ε γ) := continuous_snd.comp_continuousOn hi.continuousOn
    have hop : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro p hp
      have hnU := hU.mem_nhds hp.1
      exact Filter.inter_mem hnU
        ((hcont.continuousAt hnU).preimage_mem_nhds (isOpen_Iio.mem_nhds hp.2))
    refine ⟨U,hop,?_,?_⟩
    · intro b hb
      let z : CollarDomain Bc ε := ⟨(b,0),hb,le_rfl,hε⟩
      have he : (H z).val = b := hzero ⟨b,hb⟩
      rw [← he]
      refine ⟨(H z).property, ?_⟩
      have heq := hread z
      change (collarInverseMap Bc ε γ H (H z).val).2 < ε / 8
      rw [heq]
      change (0:ℝ) < ε / 8
      linarith
    · intro p hp
      obtain ⟨z,hz⟩ := H.surjective ⟨p,hp.1⟩
      have he : (H z).val = p := congrArg Subtype.val hz
      have ht : z.val.2 ≤ ε/8 := by
        have hh : (collarInverseMap Bc ε γ H p).2 < ε/8 := hp.2
        rw [← he, hread z] at hh
        exact hh.le
      change collarCollapse Bc ε H hε 1 p ∈ Bc
      rw [← he, collarCollapse_end_slab Bc ε H hε z ht, hzero ⟨z.val.1,z.property.1⟩]
      exact z.property.1)

theorem collapse_compact_bound {A : Set Fc} (hA : IsCompact A)
    (hInside : A ⊆ (Oc : Set Fc)) :
    IsCompact (trackSet (actualCollapseGeometry x d n hn).collapse A) ∧
      trackSet (actualCollapseGeometry x d n hn).collapse A ⊆ (Oc : Set Fc) := by
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let P := actualCollapseGeometry x d n hn
  have hs : ContMDiff ((IF).prod IR) IF ∞ P.collapse := P.smooth
  exact trackSet_inside hs.continuous hA hInside (fun p hp s _ => P.fixBoundary p hp s)

#print axioms actualCollapseGeometry
#print axioms collapse_compact_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
