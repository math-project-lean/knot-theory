import KnotHolonomy.ContractRevision20261114.SmallBaseTargetSupportCoefficientPostmap074
import KnotHolonomy.ContractRevision20261114.SmallBaseTargetCochainScalarPostcompose074
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
SOURCE-FIRST / UNBUILT. Four finite heads CONSTRUCT Module F on literal046
Hc, conditionally on the SAME already specified target Module F T action
commuting with Q. No unit/add/composition/module law is a caller premise.

First construct End_Q(T)->+*End_Q(Hc) from actual support coefficient maps.
At each actual relative chain complex the existing coefficient functor
supplies id/zero/add/comp, actual homologyMap preserves them, and actual
kappa_K squares plus colimit.hom_ext prove the Hc laws. Module.End product
is linear composition f after g, hence categorical g>>f; order is retained.
Then compose with PUBLIC Module.toModuleEnd Q T and use Module.compHom
with the tautological Module.End action. The existing Hc carrier, additive
group, original Q-module and actual colimit object are NOT reconstructed.
The result is a RETURNED Module F value, never a global instance.

No finiteQrank/nonempty/Injective/new SOURCE hypotheses, QHom=wholeFHom
retag, new coefficient-chain object, relative evaluation implementation,
eta/deck/deRham/PD/nativeLS or wholeA8/FullContract completion. All X:Type0,
T.u, n and compacts including empty survive. New actual elaboration and
ALLowners/native qualification UNKNOWN. Original SOURCE+1/SAME Raw,
metric/operators/all quantifiers/old files unchanged. No Lean/import/
guard/probe/PC/network/download/transfer/spawn execution.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportFModule074

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open KnotHolonomy.Geometry.SurfaceHomology
open CompactSupportCohomology064 SmallBaseTargetCompactSupportCohomology074
open SmallBaseTargetSupportCoefficientPostmap074 SmallBaseTargetCochainScalarPostcompose074

universe u v
variable (X : Type) [TopologicalSpace X] (T : ModuleCat.{u} ℚ)

/-- Actual coefficient End-ring representation on SAME046 Hc. All laws
are proved here using existing component functors and actual kappa. -/
def targetHcEndRingHom (n : ℕ) :
    Module.End ℚ T →+* Module.End ℚ (targetCompactSupportCohomology X T n) := by
  let H := targetCompactSupportCohomology X T n
  let E (s : T ⟶ T) : H ⟶ H := targetCompactSupportCoefficientEnd X T n s
  let A (K : Compacts X) (s : T ⟶ T) := (targetSupportCoefficientNatEnd X T n s).app K
  have a_id (K : Compacts X) : A K (𝟙 T) = 𝟙 _ := by
    change HomologicalComplex.homologyMap
      (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ (𝟙 T)) n = 𝟙 _
    rw [ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id]
  have a_zero (K : Compacts X) : A K (0 : T ⟶ T) = 0 := by
    have hc : ((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ (0 : T ⟶ T) = 0 :=
      (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjFunctor ℚ).map_zero T T
    change HomologicalComplex.homologyMap
      (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ (0 : T ⟶ T)) n = 0
    rw [hc, HomologicalComplex.homologyMap_zero]
  have a_add (K : Compacts X) (s t : T ⟶ T) : A K (s + t) = A K s + A K t := by
    have hc : ((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ (s + t) =
        ((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ s +
          ((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ t :=
      (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjFunctor ℚ).map_add
    change HomologicalComplex.homologyMap
      (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ (s + t)) n = _
    rw [hc, HomologicalComplex.homologyMap_add]
    rfl
  have a_comp (K : Compacts X) (s t : T ⟶ T) : A K (s ≫ t) = A K s ≫ A K t := by
    change HomologicalComplex.homologyMap
      (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ (s ≫ t)) n = _
    rw [ChainComplex.linearYonedaObjMap_comp, HomologicalComplex.homologyMap_comp]
    rfl
  have h_id : E (𝟙 T) = 𝟙 H := by
    apply colimit.hom_ext
    intro K
    change targetSupportClassToColimit T n K ≫ E (𝟙 T) = targetSupportClassToColimit T n K ≫ 𝟙 H
    calc
      _ = A K (𝟙 T) ≫ targetSupportClassToColimit T n K :=
        targetSupportClassToColimit_coefficient_square X T n (𝟙 T) K
      _ = targetSupportClassToColimit T n K := by rw [a_id, Category.id_comp]
      _ = _ := by rw [Category.comp_id]
  have h_zero : E (0 : T ⟶ T) = 0 := by
    apply colimit.hom_ext
    intro K
    change targetSupportClassToColimit T n K ≫ E (0 : T ⟶ T) = targetSupportClassToColimit T n K ≫ 0
    calc
      _ = A K (0 : T ⟶ T) ≫ targetSupportClassToColimit T n K :=
        targetSupportClassToColimit_coefficient_square X T n 0 K
      _ = 0 := by rw [a_zero, zero_comp]
      _ = _ := by rw [comp_zero]
  have h_add (s t : T ⟶ T) : E (s + t) = E s + E t := by
    apply colimit.hom_ext
    intro K
    change targetSupportClassToColimit T n K ≫ E (s + t) = targetSupportClassToColimit T n K ≫ (E s + E t)
    calc
      _ = A K (s + t) ≫ targetSupportClassToColimit T n K :=
        targetSupportClassToColimit_coefficient_square X T n (s + t) K
      _ = (A K s + A K t) ≫ targetSupportClassToColimit T n K :=
        congrArg (fun f => f ≫ targetSupportClassToColimit T n K) (a_add K s t)
      _ = A K s ≫ targetSupportClassToColimit T n K + A K t ≫ targetSupportClassToColimit T n K := by
        rw [Preadditive.add_comp]
      _ = targetSupportClassToColimit T n K ≫ E s + targetSupportClassToColimit T n K ≫ E t :=
        congrArg₂ (fun f g => f + g)
          (targetSupportClassToColimit_coefficient_square X T n s K).symm
          (targetSupportClassToColimit_coefficient_square X T n t K).symm
      _ = _ := by rw [Preadditive.comp_add]
  have h_comp (s t : T ⟶ T) : E (s ≫ t) = E s ≫ E t := by
    apply colimit.hom_ext
    intro K
    change targetSupportClassToColimit T n K ≫ E (s ≫ t) = targetSupportClassToColimit T n K ≫ (E s ≫ E t)
    calc
      _ = A K (s ≫ t) ≫ targetSupportClassToColimit T n K :=
        targetSupportClassToColimit_coefficient_square X T n (s ≫ t) K
      _ = (A K s ≫ A K t) ≫ targetSupportClassToColimit T n K :=
        congrArg (fun f => f ≫ targetSupportClassToColimit T n K) (a_comp K s t)
      _ = A K s ≫ (A K t ≫ targetSupportClassToColimit T n K) := Category.assoc _ _ _
      _ = A K s ≫ (targetSupportClassToColimit T n K ≫ E t) :=
        congrArg (fun f => A K s ≫ f) (targetSupportClassToColimit_coefficient_square X T n t K).symm
      _ = (A K s ≫ targetSupportClassToColimit T n K) ≫ E t := (Category.assoc _ _ _).symm
      _ = (targetSupportClassToColimit T n K ≫ E s) ≫ E t :=
        congrArg (fun f => f ≫ E t) (targetSupportClassToColimit_coefficient_square X T n s K).symm
      _ = _ := Category.assoc _ _ _
  exact
    { toFun := fun f => (E (ModuleCat.ofHom f)).hom
      map_zero' := by
        change (E (0 : T ⟶ T)).hom = (0 : H ⟶ H).hom
        exact congrArg (fun f : H ⟶ H => f.hom) h_zero
      map_one' := by
        change (E (𝟙 T)).hom = ModuleCat.Hom.hom (𝟙 H : H ⟶ H)
        exact congrArg (fun f : H ⟶ H => f.hom) h_id
      map_add' := by
        intro f g
        change (E (ModuleCat.ofHom f + ModuleCat.ofHom g)).hom =
          (E (ModuleCat.ofHom f) + E (ModuleCat.ofHom g)).hom
        exact congrArg (fun f : H ⟶ H => f.hom) (h_add (ModuleCat.ofHom f) (ModuleCat.ofHom g))
      map_mul' := by
        intro f g
        change (E (ModuleCat.ofHom g ≫ ModuleCat.ofHom f)).hom =
          (E (ModuleCat.ofHom g) ≫ E (ModuleCat.ofHom f)).hom
        exact congrArg (fun f : H ⟶ H => f.hom) (h_comp (ModuleCat.ofHom g) (ModuleCat.ofHom f)) }

variable {F : Type v} [Semiring F] [Module F T] [SMulCommClass ℚ F T]

/-- A genuine returned Module F structure on the SAME literal Hc carrier.
The ONLY local instance is symmetric commutation on the existing target. -/
def targetCompactSupportFModule (n : ℕ) :
    Module F (targetCompactSupportCohomology X T n) := by
  letI : SMulCommClass F ℚ T := SMulCommClass.symm ℚ F T
  let ρ : F →+* Module.End ℚ T := Module.toModuleEnd ℚ T
  exact Module.compHom (targetCompactSupportCohomology X T n)
    ((targetHcEndRingHom X T n).comp ρ)

/-- Constructed scalar multiplication IS the actual Hc coefficient map. -/
theorem targetCompactSupportFModule_smul (n : ℕ) (c : F)
    (z : targetCompactSupportCohomology X T n) :
    letI := targetCompactSupportFModule (F := F) X T n
    c • z = (targetCompactSupportCoefficientEnd X T n (targetScalarEnd T c)).hom z := by
  rfl

/-- Actual supported cocycle/class readback for the CONSTRUCTED F action.
No Module F on the local cycles object is assumed or installed. -/
theorem targetCompactSupportFModule_supportedClass_readback
    (n : ℕ) (c : F) (K : Compacts X)
    (a : ((supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T).cycles n) :
    letI := targetCompactSupportFModule (F := F) X T n
    c • (targetSupportClassToColimit T n K).hom
        ((((supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T).homologyπ n).hom a) =
      (targetSupportClassToColimit T n K).hom
        ((((supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T).homologyπ n).hom
          ((HomologicalComplex.cyclesMap
            (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ
              (targetScalarEnd T c)) n).hom a)) := by
  change (targetCompactSupportCoefficientEnd X T n (targetScalarEnd T c)).hom
      ((targetSupportClassToColimit T n K).hom
        ((((supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T).homologyπ n).hom a)) = _
  exact targetCompactSupportCoefficientEnd_supportedClass_readback X T n (targetScalarEnd T c) K a

end KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportFModule074
