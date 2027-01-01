import KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportCohomology074

/-!
SOURCE-FIRST / UNBUILT. Four finite SAME actual046 support/Hc heads.
X is Type0; original Runit.u=ULift.uQ, scalar Q0 and ONE T:ModuleCat.uQ
are unchanged. An endomorphism s:T->T is existing coefficient data,
not a new SOURCE hypothesis, F-module instance or replacement cochain model.

At K use the actual RELATIVE chain complex of supportPair K, not an
absolute SSet wrapper. The PUBLIC generic coefficient postmap acts on
this relative chain Hom complex, and PUBLIC actual homologyMap gives its
endomorphism of actual046 D_T(K). For K<=L the pair/chain map goes L->K,
so pullback is D_T(K)->D_T(L). The SAME target-postcompose/pullback
interchange gives D(h)>>E_L=E_K>>D(h), not its opposite.

The actual colim functor maps this natural endomorphism to an endomorphism
of literal046 Hc. Its actual kappa_K is targetSupportClassToColimit, and
the square is colimit.iota_map. The final head reads an ACTUAL supported
relative cocycle/class through that square and PUBLIC homologyPi naturality.
No fixed-support zero, compactness/excision/finality/AB5 premise or new
quotient construction is used. Empty X/compacts and every n are retained.

This is not a global F-module on Hc, relative pointwise evaluation factory,
freeQ/freeF bridge, eta/deck/AW/deRham/PD or full A8/FullContract completion.
New elaboration/instances/ALLowners/native coherence remain UNKNOWN.
Old source bytes, original SOURCE+1/SAME Raw/metric/operators/all binders
unchanged. No Lean/import/probe/guard/PC/network/download/transfer/spawn.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SmallBaseTargetSupportCoefficientPostmap074

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open KnotHolonomy.Geometry.SurfaceHomology
open CompactSupportCohomology064 SmallBaseTargetCompactSupportCohomology074

universe u
variable (X : Type) [TopologicalSpace X] (T : ModuleCat.{u} ℚ)

/-- Coefficient target postmap on EACH actual relative support cohomology
object, natural for the literal046 support arrows. No new geometry input. -/
def targetSupportCoefficientNatEnd (n : ℕ) (s : T ⟶ T) :
    targetSupportCohomologyDiagram (X := X) T n ⟶
      targetSupportCohomologyDiagram (X := X) T n where
  app K := HomologicalComplex.homologyMap
    (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ s) n
  naturality {K L} h := by
    let β := TopPair.singularChainComplexMap
      (supportPairMap (leOfHom h)) rationalCoefficient.{u}
    change HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor ℚ T).map β.op) n ≫
          HomologicalComplex.homologyMap
            (((supportPair L).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ s) n =
      HomologicalComplex.homologyMap
          (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ s) n ≫
        HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor ℚ T).map β.op) n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg
      (fun f : (supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T ⟶
          (supportPair L).singularCochainComplex rationalCoefficient.{u} ℚ T =>
        HomologicalComplex.homologyMap f n)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map
        (k := ℚ) β s).symm

/-- Actual colim.map on the SAME046 diagram, not an assumed Hc target map. -/
def targetCompactSupportCoefficientEnd (n : ℕ) (s : T ⟶ T) :
    targetCompactSupportCohomology X T n ⟶ targetCompactSupportCohomology X T n :=
  (colim (J := Compacts X) (C := ModuleCat.{u} ℚ)).map
    (targetSupportCoefficientNatEnd X T n s)

/-- The ACTUAL046 coprojection is natural for this induced endomorphism. -/
theorem targetSupportClassToColimit_coefficient_square
    (n : ℕ) (s : T ⟶ T) (K : Compacts X) :
    targetSupportClassToColimit T n K ≫ targetCompactSupportCoefficientEnd X T n s =
      (targetSupportCoefficientNatEnd X T n s).app K ≫ targetSupportClassToColimit T n K := by
  exact colimit.ι_map (targetSupportCoefficientNatEnd X T n s) K

/-- Supported actual homologyPi representative readback. Its image is the
class of actual cyclesMap(postcompose s), not a chosen or scalar-retagged
representative. This does not assume a global F-module on the colimit. -/
theorem targetCompactSupportCoefficientEnd_supportedClass_readback
    (n : ℕ) (s : T ⟶ T) (K : Compacts X)
    (a : ((supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T).cycles n) :
    (targetCompactSupportCoefficientEnd X T n s).hom
        ((targetSupportClassToColimit T n K).hom
          ((((supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T).homologyπ n).hom a)) =
      (targetSupportClassToColimit T n K).hom
        ((((supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T).homologyπ n).hom
          ((HomologicalComplex.cyclesMap
            (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ s) n).hom a)) := by
  calc
    _ = (targetSupportClassToColimit T n K).hom
        ((HomologicalComplex.homologyMap
          (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ s) n).hom
            ((((supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T).homologyπ n).hom a)) := by
      exact congrArg
        (fun f : (supportPair K).singularCohomology rationalCoefficient.{u} ℚ T n ⟶
            targetCompactSupportCohomology X T n =>
          f.hom ((((supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T).homologyπ n).hom a))
        (targetSupportClassToColimit_coefficient_square X T n s K)
    _ = _ := by
      exact congrArg (targetSupportClassToColimit T n K).hom
        (ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply
          (k := ℚ) ((supportPair K).singularChainComplex rationalCoefficient.{u}) s n a)

end KnotHolonomy.ContractRevision20261114.SmallBaseTargetSupportCoefficientPostmap074
