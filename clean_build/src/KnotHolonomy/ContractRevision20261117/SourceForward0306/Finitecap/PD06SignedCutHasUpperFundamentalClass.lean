import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PositiveHalfDoubleProjection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06MappedClassesReadFromSameChains
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 GC01
variable {X : Type} [TopologicalSpace X] (B : Set X) (G : C(V 4,X)) (C : Set (GC01.Double B))
local notation "g" => capShellMaps B G
local notation "D" => cutDenom B ((inclusion B true) ⁻¹' C)
theorem signedShadowClass_equals_upperClass (β : ℤ) (glue : ∀ y,y 3 = -1 → (g) true y = (g) false y)
    (avoid : shellSet (g) ⊆ Cᶜ) (v : (integralRelativeChains (D)).cycles 4)
    (hv : ((integralRelativeChains (D)).iCycles 4).hom v = capProjChain B G C β) :
    (HomologicalComplex.homologyMap (cutShadowMap (range (inclusion B false)) C) 4).hom
        (β • twoCopyCutClass (g) glue C avoid) =
      (HomologicalComplex.homologyMap (cutUpperMap B C) 4).hom (((integralRelativeChains (D)).homologyπ 4).hom v) := by
  let u := (intCycleMorphism _ 3 _ (twoCopy_closed_on_cut (g) glue C avoid)).hom 1
  have hu : ((integralRelativeChains Cᶜ).iCycles 4).hom u = qproj Cᶜ 4 (twoCopyCube (g)) := intCycleMorphism_value _ _ _ _
  have signed : ((integralRelativeChains Cᶜ).iCycles 4).hom (β • u) = doubleProjChain B G C β := by
    rw [map_zsmul,hu];unfold doubleProjChain;rw [map_zsmul]
  have eq := equalMappedClassesOfSameChains (cutShadowMap (range (inclusion B false)) C) (cutUpperMap B C) 4 (β • u) v
    ((congrArg ((cutShadowMap (range (inclusion B false)) C).f 4).hom signed).trans
      ((clean_signedDoubleCut_is_upperHalf B G C β).trans (congrArg ((cutUpperMap B C).f 4).hom hv.symm)))
  simpa only [map_zsmul,twoCopyCutClass,u] using eq
#print axioms signedShadowClass_equals_upperClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
