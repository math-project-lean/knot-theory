import P032TE06PointNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

theorem originalProductMap_avoids {X Y U V : TopCat.{0}}
    (x : X) (y : Y) (u : U) (v : V) (f : X ⟶ U) (g : Y ⟶ V)
    (hf : Set.MapsTo f (puncture X x) (puncture U u))
    (hg : Set.MapsTo g (puncture Y y) (puncture V v)) :
    Set.MapsTo (actualProductMap f g) (puncture (actualProduct X Y) (x,y))
      (puncture (actualProduct U V) (u,v)) := by
  intro z hz he
  apply hz
  apply Prod.ext
  · by_contra h
    exact hf h (congrArg Prod.fst he)
  · by_contra h
    exact hg h (congrArg Prod.snd he)

theorem originalLocalProduct_natural {X Y U V : TopCat.{0}}
    (x : X) (y : Y) (u : U) (v : V) (f : X ⟶ U) (g : Y ⟶ V)
    (hf : Set.MapsTo f (puncture X x) (puncture U u))
    (hg : Set.MapsTo g (puncture Y y) (puncture V v))
    (a : (originalPunctureRelative X x).homology 2)
    (b : (originalPunctureRelative Y y).homology 2) :
    HomologicalComplex.homologyMap
      (originalPunctureMap (x,y) (u,v) (actualProductMap f g)
        (originalProductMap_avoids x y u v f g hf hg)) 4
      (originalLocalProduct X Y x y a b) =
    originalLocalProduct U V u v
      (HomologicalComplex.homologyMap (originalPunctureMap x u f hf) 2 a)
      (HomologicalComplex.homologyMap (originalPunctureMap y v g hg) 2 b) := by
  let A := originalRelativeRepresentative X x 1 a
  let B := originalRelativeRepresentative Y y 1 b
  rw [← A.class_eq, ← B.class_eq]
  rw [originalLocalProduct_representatives, originalPunctureClass_map,
    originalPunctureClass_map, originalPunctureClass_map,
    originalLocalProduct_representatives]
  congr 1
  exact originalShufflePure_natural f g 4 2 2 rfl A.chain B.chain

#print axioms originalLocalProduct_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
