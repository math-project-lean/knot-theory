import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductRelative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

abbrev puncture (X : TopCat.{0}) (x : X) : Set X := ({x} : Set X)ᶜ

def originalLeftToProductPuncture (X Y : TopCat.{0}) (x : X) (y : Y) :
    actualProduct (originalSubspaceTop X (puncture X x)) Y ⟶
      originalSubspaceTop (actualProduct X Y) (puncture (actualProduct X Y) (x,y)) := by
  let F : actualProduct (originalSubspaceTop X (puncture X x)) Y ⟶ actualProduct X Y :=
    actualProductMap (originalSubspaceInclusion X (puncture X x)) (𝟙 Y)
  refine TopCat.ofHom ⟨fun w => ⟨F w, ?_⟩, ?_⟩
  · intro hw
    have hh := congrArg Prod.fst (Set.mem_singleton_iff.mp hw)
    exact w.1.property (Set.mem_singleton_iff.mpr hh)
  · exact F.hom.continuous.subtype_mk _

def originalRightToProductPuncture (X Y : TopCat.{0}) (x : X) (y : Y) :
    actualProduct X (originalSubspaceTop Y (puncture Y y)) ⟶
      originalSubspaceTop (actualProduct X Y) (puncture (actualProduct X Y) (x,y)) := by
  let F : actualProduct X (originalSubspaceTop Y (puncture Y y)) ⟶ actualProduct X Y :=
    actualProductMap (𝟙 X) (originalSubspaceInclusion Y (puncture Y y))
  refine TopCat.ofHom ⟨fun w => ⟨F w, ?_⟩, ?_⟩
  · intro hw
    have hh := congrArg Prod.snd (Set.mem_singleton_iff.mp hw)
    exact w.2.property (Set.mem_singleton_iff.mpr hh)
  · exact F.hom.continuous.subtype_mk _

theorem originalLeftToProductPuncture_comp (X Y : TopCat.{0}) (x : X) (y : Y) :
    originalLeftToProductPuncture X Y x y ≫ originalSubspaceInclusion
      (actualProduct X Y) (puncture (actualProduct X Y) (x,y)) =
      actualProductMap (originalSubspaceInclusion X (puncture X x)) (𝟙 Y) := by
  apply ConcreteCategory.hom_ext
  intro w
  rfl

theorem originalRightToProductPuncture_comp (X Y : TopCat.{0}) (x : X) (y : Y) :
    originalRightToProductPuncture X Y x y ≫ originalSubspaceInclusion
      (actualProduct X Y) (puncture (actualProduct X Y) (x,y)) =
      actualProductMap (𝟙 X) (originalSubspaceInclusion Y (puncture Y y)) := by
  apply ConcreteCategory.hom_ext
  intro w
  rfl

theorem originalProductPieceSupport_le_productPuncture (X Y : TopCat.{0}) (x : X) (y : Y) (n : ℕ) :
    originalProductPieceSupport X Y (puncture X x) (puncture Y y) n ≤
      originalSubspaceChainSupport (actualProduct X Y) (puncture (actualProduct X Y) (x,y)) n := by
  let V := actualProduct X Y
  let j := originalSubspaceInclusion V (puncture V (x,y))
  change originalProductChainImage (originalSubspaceInclusion X (puncture X x)) (𝟙 Y) n ⊔
    originalProductChainImage (𝟙 X) (originalSubspaceInclusion Y (puncture Y y)) n ≤
      LinearMap.range ((originalChainPush j).f n).hom
  apply sup_le
  · intro z hz
    rcases hz with ⟨u,hu⟩
    let f := originalLeftToProductPuncture X Y x y
    refine ⟨(originalChainPush f).f n u, ?_⟩
    change (originalChainPush j).f n ((originalChainPush f).f n u) = z
    change (originalChainPush (actualProductMap (originalSubspaceInclusion X (puncture X x)) (𝟙 Y))).f n u = z at hu
    have h := congrArg (fun m => m u) (originalChainPush_comp_f f j n)
    change (originalChainPush (f ≫ j)).f n u =
      (originalChainPush j).f n ((originalChainPush f).f n u) at h
    have e : f ≫ j = actualProductMap (originalSubspaceInclusion X (puncture X x)) (𝟙 Y) :=
      originalLeftToProductPuncture_comp X Y x y
    rw [e] at h
    exact h.symm.trans hu
  · intro z hz
    rcases hz with ⟨u,hu⟩
    let f := originalRightToProductPuncture X Y x y
    refine ⟨(originalChainPush f).f n u, ?_⟩
    change (originalChainPush j).f n ((originalChainPush f).f n u) = z
    change (originalChainPush (actualProductMap (𝟙 X) (originalSubspaceInclusion Y (puncture Y y)))).f n u = z at hu
    have h := congrArg (fun m => m u) (originalChainPush_comp_f f j n)
    change (originalChainPush (f ≫ j)).f n u =
      (originalChainPush j).f n ((originalChainPush f).f n u) at h
    have e : f ≫ j = actualProductMap (𝟙 X) (originalSubspaceInclusion Y (puncture Y y)) :=
      originalRightToProductPuncture_comp X Y x y
    rw [e] at h
    exact h.symm.trans hu

#print axioms originalLeftToProductPuncture_comp
#print axioms originalRightToProductPuncture_comp
#print axioms originalProductPieceSupport_le_productPuncture

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
