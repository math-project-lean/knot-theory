import PatchTransfer036
import HalfOpenEnds036

noncomputable section

open Set
open Filter
open MeasureTheory
open scoped BigOperators

namespace Knot036.Chart

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open EndpointIndexContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P044IntegrationGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

private theorem disjoint_restricted_images {X Y : Type*} {U S T : Set X} {f : X → Y}
    (hf : Set.InjOn f U) (hS : S ⊆ U) (hT : T ⊆ U) (hd : Disjoint S T) :
    Disjoint (f '' S) (f '' T) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  have hEq : q = p := hf (hT hq) (hS hp) he
  exact Set.disjoint_left.mp hd hp (hEq ▸ hq)

theorem glue_surface {K : Representative} (d : ImmersedDisk K)
    (U : Set (Completion.Surface d)) (f : Completion.Surface d → Axis2)
    (hf : Set.InjOn f U) (g : Axis2 → ℝ) (a : ℝ) (b : Bool → ℝ)
    (hg : Integrable g volume) (hs : ∀ u, g u ≠ 0 → ∃ p ∈ U, f p = u)
    (hc : let C := f ∘ Completion.surfaceCore d
          let V := Completion.surfaceCore d ⁻¹' U
          MeasurableSet (C '' V) ∧ (∫ u in C '' V, g u) = a)
    (he : ∀ s : Bool,
      let E := f ∘ surfaceEndParam d s
      let W := endFundamentalDomain ∩ (surfaceEndParam d s ⁻¹' U)
      MeasurableSet (E '' W) ∧ (∫ u in E '' W, g u) = b s) :
    (∫ u, g u) = a + ∑ s, b s := by
  let C := f ∘ Completion.surfaceCore d
  let V := Completion.surfaceCore d ⁻¹' U
  let E (s : Bool) := f ∘ surfaceEndParam d s
  let W (s : Bool) := endFundamentalDomain ∩ (surfaceEndParam d s ⁻¹' U)
  let C₀ := Completion.surfaceCore d '' V
  let E₀ (s : Bool) := surfaceEndParam d s '' W s
  have hC : f '' C₀ = C '' V := Set.image_image _ _ _
  have hE (s : Bool) : f '' E₀ s = E s '' W s := Set.image_image _ _ _
  have hCU : C₀ ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hEU (s : Bool) : E₀ s ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hCRange : C₀ ⊆ range (Completion.surfaceCore d) := by
    rintro _ ⟨x, _, rfl⟩
    exact mem_range_self x
  have hERange (s : Bool) : E₀ s ⊆ surfaceEndParam d s '' endFundamentalDomain :=
    image_mono inter_subset_left
  have hDisjCore (s : Bool) : Disjoint (C '' V) (E s '' W s) := by
    rw [← hC, ← hE s]
    exact disjoint_restricted_images hf hCU (hEU s)
      ((half_end_disjoint_core d s).mono hCRange (hERange s))
  have hDisjEnds : Disjoint (E false '' W false) (E true '' W true) := by
    rw [← hE false, ← hE true]
    exact disjoint_restricted_images hf (hEU false) (hEU true)
      ((half_end_disjoint d).mono (hERange false) (hERange true))
  have hCovered : ∀ u, g u ≠ 0 → u ∈ C '' V ∨ ∃ s, u ∈ E s '' W s := by
    intro u hu
    obtain ⟨p, hp, hpu⟩ := hs u hu
    rcases half_end_cover d p with ⟨x, hx⟩ | ⟨s, z, hz, hzp⟩
    · refine Or.inl ⟨x, ?_, (congrArg f hx).trans hpu⟩
      change Completion.surfaceCore d x ∈ U
      rwa [hx]
    · refine Or.inr ⟨s, z, ⟨hz, ?_⟩, (congrArg f hzp).trans hpu⟩
      change surfaceEndParam d s z ∈ U
      rwa [hzp]
  have hCoreInt : (∫ u in C '' V, g u) = a := hc.2
  have hEndInt (s : Bool) : (∫ u in E s '' W s, g u) = b s := (he s).2
  have hsplit := patch_split hc.1 (fun s => (he s).1) hDisjCore hDisjEnds hg (Eventually.of_forall hCovered)
  exact hsplit.trans (congrArg₂ (fun x y : ℝ => x + y) hCoreInt
    (Finset.sum_congr rfl (fun s _ => hEndInt s)))

#print axioms Knot036.Chart.glue_surface

end Knot036.Chart
