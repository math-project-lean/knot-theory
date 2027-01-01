import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PhysicalRationalRestrictionInjective
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PositiveHalfDoubleProjection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06MappedClassesReadFromSameChains
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05
variable {Y : Type} [TopologicalSpace Y]
theorem signedTwoCopyAtInterior (g : Bool → C(V 4,Y))
    (glue : ∀ y,y 3 = -1 → g true y = g false y) (C : Set Y) (avoid : shellSet g ⊆ Cᶜ)
    (q : C) (neg : ∀ y,g false y ≠ q.val) (pos : MapsTo (g true) wall {q.val}ᶜ) (β : ℤ) :
    integralSupportRestriction 4 (singleton_subset_iff.mpr q.property) (β • twoCopyCutClass g glue C avoid) =
      integralRelativeHomologyMap 4 (g true) pos (β • wallCubeClass) := by
  let T := ({q.val} : Set Y)ᶜ
  have sub : MapsTo (ContinuousMap.id Y) Cᶜ T := fun y h hy => h ((show y=q.val from hy) ▸ q.property)
  let f := integralRelativeChainMap (ContinuousMap.id Y) sub
  let k := integralRelativeChainMap (g true) pos
  let u := (intCycleMorphism _ 3 _ (twoCopy_closed_on_cut g glue C avoid)).hom 1
  have ru : ((integralRelativeChains Cᶜ).iCycles 4).hom u = qproj Cᶜ 4 (twoCopyCube g) := intCycleMorphism_value _ _ _ _
  have rv : ((integralRelativeChains wall).iCycles 4).hom wallCubeCycle = qproj wall 4 fourActual := intCycleMorphism_value _ _ _ _
  have die : qproj T 4 (((integralSingularChainMap (g false)).f 4).hom fourActual)=0 := qproj_inRange T (g false) neg _ _
  have eq : (f.f 4).hom (((integralRelativeChains Cᶜ).iCycles 4).hom u) =
      (k.f 4).hom (((integralRelativeChains wall).iCycles 4).hom wallCubeCycle) := by
    rw [ru,rv];unfold f k;rw [qproj_nat,qproj_nat,integralSingularChainMap_id]
    change qproj T 4 (_-_) = _
    rw [map_sub,die,sub_zero]
  have eqH := equalMappedClassesOfSameChains f k 4 u wallCubeCycle eq
  rw [map_zsmul,map_zsmul]
  exact congrArg (fun v => β • v) eqH
#print axioms signedTwoCopyAtInterior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
