import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualOriginalInteriorBoxUnit
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PinnedGlobalCapSupport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalSeamShellMissesCenter
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 GC01
variable {X : Type} [TopologicalSpace X] (B : Set X) [T2Space (GC01.Double B)]
theorem chosenStarOnTrueCube (G : C(V 4,X)) (p : B) (ε : ℝ) (he : 0<ε)
    (bottom : G (normalAxis (-1)) = p.val)
    (collar : ∀ y,G y ∈ B ↔ inwardTime ε y = 0)
    (miss : inclusion B true p.val ∉ shellSet (capShellMaps B G))
    (stars : ∀ (O : Set (GC01.Double B)),inclusion B true p.val ∈ O → IsOpen O →
      ∃ T : Set (GC01.Double B),IsCompact T ∧ T ⊆ range (inclusion B true) ∧ T ⊆ O ∧
        (∃ V : Set (GC01.Double B),IsOpen V ∧ inclusion B true p.val ∈ V ∧ V ∩ range (inclusion B true) ⊆ T) ∧
        ∀ t : T, Injective (supportRestriction 4 (singleton_subset_iff.mpr t.property))) :
    ∃ T : Set (GC01.Double B),IsCompact T ∧ T ⊆ range (inclusion B true) ∧ shellSet (capShellMaps B G) ⊆ Tᶜ ∧
      p.val ∈ interior ((inclusion B true) ⁻¹' T) ∧
      ∃ s : ℝ,s ∈ Ioo (-1:ℝ) 1 ∧
        let q := inclusion B true (G (normalAxis s))
        ∃ qt : q ∈ T, q ∉ range (inclusion B false) ∧
          Injective (supportRestriction 4 (singleton_subset_iff.mpr qt)) := by
  obtain ⟨T,tc,tf,tO,⟨V,vo,vp,vf⟩,inj⟩ := stars _ miss (shellSet_compact _).isClosed.isOpen_compl
  have op := vo.preimage (inclusion_continuous B true)
  have inside : p.val ∈ interior ((inclusion B true) ⁻¹' T) :=
    interior_mono (show (inclusion B true) ⁻¹' V ⊆ (inclusion B true) ⁻¹' T from fun x hx => vf ⟨hx,⟨x,rfl⟩⟩)
      (by rw [op.interior_eq];exact vp)
  obtain ⟨s,hs,_,qt,_,qn⟩ := find_true_interior_witness B G p bottom he collar T inside
  exact ⟨T,tc,tf,fun _ h ht => tO ht h,inside,s,hs,qt,qn,inj ⟨_,qt⟩⟩
#print axioms chosenStarOnTrueCube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
