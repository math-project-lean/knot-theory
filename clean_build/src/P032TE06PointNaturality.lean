import P032TE06LocalProduct

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open DG01.RationalCap TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

def originalPunctureMap {X Y : TopCat.{0}} (x : X) (y : Y) (f : X ⟶ Y)
    (h : Set.MapsTo f (puncture X x) (puncture Y y)) :
    originalPunctureRelative X x ⟶ originalPunctureRelative Y y :=
  (originalPuncturePairComparison X x).inv ≫ qSubsetMap f.hom h ≫
    (originalPuncturePairComparison Y y).hom

theorem originalPunctureMap_projection {X Y : TopCat.{0}} (x : X) (y : Y)
    (f : X ⟶ Y) (h : Set.MapsTo f (puncture X x) (puncture Y y)) :
    originalPunctureProjection X x ≫ originalPunctureMap x y f h =
      originalChainPush f ≫ originalPunctureProjection Y y := by
  rw [← originalPuncturePairComparison_projection X x]
  unfold originalPunctureMap
  rw [Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, original_rational_π_nat f.hom h, Category.assoc,
    originalPuncturePairComparison_projection]
  rfl

theorem originalPunctureCycle_map {X Y : TopCat.{0}} (x : X) (y : Y)
    (f : X ⟶ Y) (h : Set.MapsTo f (puncture X x) (puncture Y y))
    (r : ℕ) (a : (chainComplexQ X).X (r+1))
    (ha : originalPunctureRelativeCycle X x r a) :
    originalPunctureRelativeCycle Y y r ((originalChainPush f).f (r+1) a) := by
  let m := originalPunctureMap x y f h
  have hp (k : ℕ) (c : (chainComplexQ X).X k) :
      (originalPunctureProjection Y y).f k ((originalChainPush f).f k c) =
        m.f k ((originalPunctureProjection X x).f k c) :=
    (ConcreteCategory.congr_hom
      (congrArg (fun t => t.f k) (originalPunctureMap_projection x y f h)) c).symm
  apply (originalPunctureRelativeCycle_iff Y y r _).mpr
  rw [hp]
  have hc := ConcreteCategory.congr_hom (m.comm (r+1) r)
    ((originalPunctureProjection X x).f (r+1) a)
  change (originalPunctureRelative Y y).d (r+1) r
    (m.f (r+1) ((originalPunctureProjection X x).f (r+1) a)) =
    m.f r ((originalPunctureRelative X x).d (r+1) r
      ((originalPunctureProjection X x).f (r+1) a)) at hc
  rw [hc, (originalPunctureRelativeCycle_iff X x r a).mp ha, map_zero]

theorem originalPunctureClass_map {X Y : TopCat.{0}} (x : X) (y : Y)
    (f : X ⟶ Y) (h : Set.MapsTo f (puncture X x) (puncture Y y))
    (r : ℕ) (a : (chainComplexQ X).X (r+1))
    (ha : originalPunctureRelativeCycle X x r a) :
    HomologicalComplex.homologyMap (originalPunctureMap x y f h) (r+1)
      (originalPunctureClass X x r a ha) =
    originalPunctureClass Y y r ((originalChainPush f).f (r+1) a)
      (originalPunctureCycle_map x y f h r a ha) := by
  let m := originalPunctureMap x y f h
  apply (P032CycleAlgebra.closedClass_map _
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ)
      (ComplexShape.down ℕ) (r+1)).map m)
    (originalPunctureClosedChain X x r a ha)
    (originalPunctureClosedChain Y y r ((originalChainPush f).f (r+1) a)
      (originalPunctureCycle_map x y f h r a ha)) ?_).symm
  exact (ConcreteCategory.congr_hom
    (congrArg (fun t => t.f (r+1)) (originalPunctureMap_projection x y f h)) a).symm

#print axioms originalPunctureClass_map
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
