import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Transport the density of the regular locus through the actual open
partial homeomorphism. This also applies to arbitrary smaller open
subsets, as required by uniqueness of local smooth extensions. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set
namespace P053.PartialChartDensity
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem transfer (e : OpenPartialHomeomorph X Y) (D : Set Y)
    (hdense : ∀ W : Set Y, IsOpen W → W ⊆ e.target → W ⊆ closure (W ∩ D)) :
    ∀ V : Set X, IsOpen V → V ⊆ e.source → V ⊆ closure (V ∩ e ⁻¹' D) := by
  intro V hV hVS x hx
  apply mem_closure_iff.mpr
  intro O hO hxO
  have hB : IsOpen (e '' (O ∩ V)) :=
    e.isOpen_image_of_subset_source (hO.inter hV) (fun y hy => hVS hy.2)
  have hBT : e '' (O ∩ V) ⊆ e.target := by
    rintro y ⟨z,hz,rfl⟩
    exact e.map_source (hVS hz.2)
  have hcl : e x ∈ closure ((e '' (O ∩ V)) ∩ D) :=
    hdense _ hB hBT ⟨x,⟨hxO,hx⟩,rfl⟩
  obtain ⟨y,hyB,hyD⟩ := Set.Nonempty.of_closure ⟨e x,hcl⟩
  obtain ⟨z,hz,rfl⟩ := hyB
  exact ⟨z,hz.1,hz.2,hyD⟩

#print axioms transfer
end P053.PartialChartDensity
