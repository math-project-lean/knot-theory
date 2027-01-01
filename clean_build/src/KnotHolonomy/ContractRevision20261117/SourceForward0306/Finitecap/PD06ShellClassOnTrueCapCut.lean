import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalSeamShellMissesCenter
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06WallCubeIsOriginalPositiveFour
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] (g : Bool → C(V 4,X))
theorem twoCopy_closed_on_cut (glue : ∀ y,y 3 = -1 → g true y = g false y) (C : Set X) (avoid : shellSet g ⊆ Cᶜ) :
    ((integralRelativeChains Cᶜ).d 4 3).hom (((integralRelativeChainSequence Cᶜ).g.f 4).hom (twoCopyCube g)) = 0 := by
  let π := (integralRelativeChainSequence Cᶜ).g
  have h := ConcreteCategory.congr_hom (π.comm 4 3) (twoCopyCube g)
  change ((integralRelativeChains Cᶜ).d 4 3).hom ((π.f 4).hom (twoCopyCube g)) =
    (π.f 3).hom (((integralSingularChains X).d 4 3).hom (twoCopyCube g)) at h
  refine h.trans ?_
  change ((integralRelativeChainSequence Cᶜ).g.f 3).hom _ = 0
  let e := integralRelativeChainMap (ContinuousMap.id X) avoid
  have natural := ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f 3) (original_integral_π_nat (ContinuousMap.id X) avoid))
    (((integralSingularChains X).d 4 3).hom (twoCopyCube g))
  rw [integralSingularChainMap_id,Category.id_comp] at natural
  change (e.f 3).hom (((integralRelativeChainSequence (shellSet g)).g.f 3).hom _) = _ at natural
  rw [twoCopy_boundary_in_shell g glue,map_zero] at natural
  exact natural.symm
def twoCopyCutClass (glue : ∀ y,y 3 = -1 → g true y = g false y) (C : Set X) (avoid : shellSet g ⊆ Cᶜ) :
    integralRelativeHomology 4 Cᶜ :=
  ((integralRelativeChains Cᶜ).homologyπ 4).hom ((intCycleMorphism _ 3 _ (twoCopy_closed_on_cut g glue C avoid)).hom 1)
theorem compact_true_copy_cut [T2Space X] [CompactSpace X] (B : Set X) (G : C(V 4,X)) (p : B)
    (miss : inclusion B true p.val ∉ shellSet (capShellMaps B G))
    [T2Space (GC01.Double B)] :
    ∃ C : Set (GC01.Double B), IsCompact C ∧ C ⊆ range (inclusion B true) ∧
      p.val ∈ interior ((inclusion B true) ⁻¹' C) ∧ shellSet (capShellMaps B G) ⊆ Cᶜ := by
  let V := (inclusion B true) ⁻¹' (shellSet (capShellMaps B G))ᶜ
  have op : IsOpen V := (shellSet_compact _).isClosed.isOpen_compl.preimage (inclusion_continuous B true)
  obtain ⟨K,hK,hcl,sub⟩ := exists_mem_nhds_isClosed_subset (op.mem_nhds (show p.val ∈ V from miss))
  refine ⟨inclusion B true '' K, hcl.isCompact.image (inclusion_continuous B true),image_subset_range ..,?_,?_⟩
  · exact interior_mono (subset_preimage_image (inclusion B true) K) (mem_interior_iff_mem_nhds.mpr hK)
  · rintro z hz ⟨a,ha,rfl⟩;exact sub ha hz
#print axioms twoCopy_closed_on_cut
#print axioms compact_true_copy_cut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
