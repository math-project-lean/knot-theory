import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05NativeSupportLES
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SupportHomologySigns
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01
variable {X : Type} [TopologicalSpace X] (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
local notation "E" => actualSmallSupportRow_shortExact K L

def actualSupportHomologyRow (n : ℕ) :=
  ShortComplex.mk (nativeHomologyT n K L) (nativeHomologyF n K L) (nativeHomologyTF_zero n K L)

include hK hL in
theorem actualSupportHomologyRow_exact (n : ℕ) : (actualSupportHomologyRow K L n).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 ((E).homology_exact₂ n)
  refine ShortComplex.isoMk (Iso.refl _) (supportMiddleHomologyEquiv K L n)
    (actualAmbientSupportHomologyIso K L hK hL n) ?_ ?_
  · exact (Category.id_comp _).trans (homologySignedT_coordinate K L n).symm
  · change (supportMiddleHomologyEquiv K L n).hom ≫ nativeHomologyF n K L =
      HomologicalComplex.homologyMap (smallSupportF K L) n ≫
        (actualAmbientSupportHomologyIso K L hK hL n).hom
    let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n
    calc
      _ = H.map (nativeChainF K L) := by
        rw [←homologySignedF_coordinate K L n,←Category.assoc,Iso.hom_inv_id,Category.id_comp]
      _ = H.map (smallSupportF K L ≫ ambientSmallToFull K L) :=
        congrArg H.map (ambientSmallSupportF_full K L).symm
      _ = H.map (smallSupportF K L) ≫ H.map (ambientSmallToFull K L) := H.map_comp _ _
      _ = _ := congrArg _ (actualAmbientSupportHomologyIso_hom K L hK hL n).symm

include hK hL in
theorem actualSupportHomologyT_mono_of_overlap_zero (n : ℕ)
    (h : Subsingleton (supportH (n+1) (K ∩ L))) : Mono (nativeHomologyT n K L) := by
  rw [←homologySignedT_coordinate K L n]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n
  letI : Mono (H.map (nativeChainT K L)) := nativeSupportRestriction_mono_of_overlap_zero K L hK hL n h
  exact mono_comp (H.map (nativeChainT K L)) (supportMiddleHomologyEquiv K L n).hom

#print axioms actualSupportHomologyRow_exact
#print axioms actualSupportHomologyT_mono_of_overlap_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
