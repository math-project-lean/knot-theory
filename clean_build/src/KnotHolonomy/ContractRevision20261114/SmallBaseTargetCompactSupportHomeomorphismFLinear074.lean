import KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportFModule074
import KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportHomeomorphism074

/-!
SOURCE-FIRST / UNBUILT. Four finite heads on SAME actual046 Hc and the
actual qualified066 homeomorphism iso. Both spaces remain universe0;
Runit.u and ONE target T.u remain independent of the space universe.

The actual066 eta_K is cohomology pullback along the INVERSE actual
complement-pair homeomorphism. Target coefficient postcomposition commutes
with that genuine pair pullback by the existing PUBLIC chain square.
The original066 kappa readback then proves the Hc coefficient square.
Only afterwards are the two already-CONSTRUCTED ModuleF values locally
installed. The FLinearEquiv uses EXACTLY066 iso.hom.hom and iso.inv.hom;
its inverse laws are the original iso laws, not additional assumptions.

No desired F-linearity/cancellability/finite-rank/Final/IsIso/vanishing
input; no T2/LC/open/nonempty/orientation/isometry requirement is added.
All degrees and empty spaces/compacts remain. No carrier or Q-object is
replaced, and no global instance is registered. This constant-target
homeomorphism receiver is a prerequisite for later deck-sector action,
NOT its group laws or a full varying-local-system/PD/A8 completion.
Original SOURCE+1/full quantifiers/SAME metric/operators/Raw unchanged.
Lean/import/guard/probe/PC/network/download/transfer/spawn0.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportHomeomorphismFLinear074

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace
open KnotHolonomy.Geometry.SurfaceHomology
open CompactSupportCohomology064 SmallBaseTargetCompactSupportCohomology074
open SmallBaseTargetCompactSupportHomeomorphism074
open SmallBaseTargetSupportCoefficientPostmap074
open SmallBaseTargetCompactSupportFModule074 SmallBaseTargetCochainScalarPostcompose074

universe u v
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (e : X ≃ₜ Y) (T : ModuleCat.{u} ℚ)

/-- Actual066 eta_K intertwines coefficient maps. The recreated local p
has the SAME actual pair-homeomorphism data; its membership proof is Prop.
Its INVERSE, not its forward map, is the cohomological pullback here. -/
theorem targetSupportHomeomorphCoefficient_square (n : ℕ) (s : T ⟶ T) (K : Compacts X) :
    (targetSupportCoefficientNatEnd X T n s).app K ≫
        (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K =
      (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        (targetSupportCoefficientNatEnd Y T n s).app ((compactPushFunctor e).obj K) := by
  have himage (x : X) :
      x ∈ (K : Set X)ᶜ ↔ x ∈ e ⁻¹' (((compactPushFunctor e).obj K : Set Y)ᶜ) := by
    change x ∉ (K : Set X) ↔ e x ∉ e '' (K : Set X)
    constructor
    · intro hx ⟨x', hx', heq⟩
      exact hx ((e.injective heq) ▸ hx')
    · intro hx hxK
      exact hx ⟨x, hxK, rfl⟩
  let p : supportPair K ≅ supportPair ((compactPushFunctor e).obj K) :=
    TopPair.ofSubsetIso (X := TopCat.of X) (Y := TopCat.of Y) e himage
  let β := TopPair.singularChainComplexMap p.inv rationalCoefficient.{u}
  change HomologicalComplex.homologyMap
      (((supportPair K).singularChainComplex rationalCoefficient.{u}).linearYonedaObjMap ℚ s) n ≫
        HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor ℚ T).map β.op) n =
    HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor ℚ T).map β.op) n ≫
      HomologicalComplex.homologyMap
        (((supportPair ((compactPushFunctor e).obj K)).singularChainComplex
          rationalCoefficient.{u}).linearYonedaObjMap ℚ s) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg
    (fun f : (supportPair K).singularCochainComplex rationalCoefficient.{u} ℚ T ⟶
        (supportPair ((compactPushFunctor e).obj K)).singularCochainComplex
          rationalCoefficient.{u} ℚ T => HomologicalComplex.homologyMap f n)
    (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map (k := ℚ) β s)

/-- Coefficient naturality for the EXACT066 Hc iso hom, by its original
actual kappa readback and colimit.hom_ext, not a new naturality premise. -/
theorem targetCompactSupportHomeomorphIso_coefficient_square (n : ℕ) (s : T ⟶ T) :
    targetCompactSupportCoefficientEnd X T n s ≫ (targetCompactSupportHomeomorphIso e T n).hom =
      (targetCompactSupportHomeomorphIso e T n).hom ≫ targetCompactSupportCoefficientEnd Y T n s := by
  apply colimit.hom_ext
  intro K
  calc
    _ = (targetSupportClassToColimit T n K ≫ targetCompactSupportCoefficientEnd X T n s) ≫
        (targetCompactSupportHomeomorphIso e T n).hom := (Category.assoc _ _ _).symm
    _ = ((targetSupportCoefficientNatEnd X T n s).app K ≫ targetSupportClassToColimit T n K) ≫
        (targetCompactSupportHomeomorphIso e T n).hom := by
      rw [targetSupportClassToColimit_coefficient_square]
    _ = (targetSupportCoefficientNatEnd X T n s).app K ≫
        (targetSupportClassToColimit T n K ≫ (targetCompactSupportHomeomorphIso e T n).hom) :=
      Category.assoc _ _ _
    _ = (targetSupportCoefficientNatEnd X T n s).app K ≫
        ((targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
          targetSupportClassToColimit T n ((compactPushFunctor e).obj K)) := by
      rw [targetCompactSupportHomeomorphIso_ι_hom]
    _ = ((targetSupportCoefficientNatEnd X T n s).app K ≫
        (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K) ≫
          targetSupportClassToColimit T n ((compactPushFunctor e).obj K) :=
      (Category.assoc _ _ _).symm
    _ = ((targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        (targetSupportCoefficientNatEnd Y T n s).app ((compactPushFunctor e).obj K)) ≫
          targetSupportClassToColimit T n ((compactPushFunctor e).obj K) := by
      rw [targetSupportHomeomorphCoefficient_square]
    _ = (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        ((targetSupportCoefficientNatEnd Y T n s).app ((compactPushFunctor e).obj K) ≫
          targetSupportClassToColimit T n ((compactPushFunctor e).obj K)) := Category.assoc _ _ _
    _ = (targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        (targetSupportClassToColimit T n ((compactPushFunctor e).obj K) ≫
          targetCompactSupportCoefficientEnd Y T n s) := by
      rw [← targetSupportClassToColimit_coefficient_square]
    _ = ((targetSupportCohomologyHomeomorphNatIso e T n).hom.app K ≫
        targetSupportClassToColimit T n ((compactPushFunctor e).obj K)) ≫
          targetCompactSupportCoefficientEnd Y T n s := (Category.assoc _ _ _).symm
    _ = (targetSupportClassToColimit T n K ≫ (targetCompactSupportHomeomorphIso e T n).hom) ≫
        targetCompactSupportCoefficientEnd Y T n s := by
      rw [targetCompactSupportHomeomorphIso_ι_hom]
    _ = _ := Category.assoc _ _ _

variable {F : Type v} [Semiring F] [Module F T] [SMulCommClass ℚ F T]

/-- SAME066 hom and inv, bundled F-linearly using ONLY the already
constructed ModuleF values. No new action on a replacement Hc is used. -/
def targetCompactSupportHomeomorphFLinearEquiv (n : ℕ) :
    letI := targetCompactSupportFModule (F := F) X T n
    letI := targetCompactSupportFModule (F := F) Y T n
    targetCompactSupportCohomology X T n ≃ₗ[F] targetCompactSupportCohomology Y T n := by
  letI := targetCompactSupportFModule (F := F) X T n
  letI := targetCompactSupportFModule (F := F) Y T n
  let i := targetCompactSupportHomeomorphIso e T n
  exact
    { toFun := i.hom.hom
      invFun := i.inv.hom
      left_inv := by
        intro z
        exact congrArg
          (fun f : targetCompactSupportCohomology X T n ⟶ targetCompactSupportCohomology X T n => f.hom z)
          i.hom_inv_id
      right_inv := by
        intro z
        exact congrArg
          (fun f : targetCompactSupportCohomology Y T n ⟶ targetCompactSupportCohomology Y T n => f.hom z)
          i.inv_hom_id
      map_add' := fun a b => i.hom.hom.map_add a b
      map_smul' := by
        intro c z
        change i.hom.hom ((targetCompactSupportCoefficientEnd X T n (targetScalarEnd T c)).hom z) =
          (targetCompactSupportCoefficientEnd Y T n (targetScalarEnd T c)).hom (i.hom.hom z)
        exact congrArg
          (fun f : targetCompactSupportCohomology X T n ⟶ targetCompactSupportCohomology Y T n => f.hom z)
          (targetCompactSupportHomeomorphIso_coefficient_square e T n (targetScalarEnd T c)) }

/-- The F-linear equivalence retains066's EXACT coprojection equation.
The local stage map is eta_K, i.e. inverse-pair cohomology pullback. -/
theorem targetCompactSupportHomeomorphFLinearEquiv_supportedClass (n : ℕ) (K : Compacts X)
    (z : (targetSupportCohomologyDiagram (X := X) T n).obj K) :
    letI := targetCompactSupportFModule (F := F) X T n
    letI := targetCompactSupportFModule (F := F) Y T n
    targetCompactSupportHomeomorphFLinearEquiv (F := F) e T n
        ((targetSupportClassToColimit T n K).hom z) =
      (targetSupportClassToColimit T n ((compactPushFunctor e).obj K)).hom
        (((targetSupportCohomologyHomeomorphNatIso e T n).hom.app K).hom z) := by
  change (targetCompactSupportHomeomorphIso e T n).hom.hom
      ((targetSupportClassToColimit T n K).hom z) = _
  exact congrArg
    (fun f : (targetSupportCohomologyDiagram (X := X) T n).obj K ⟶
        targetCompactSupportCohomology Y T n => f.hom z)
    (targetCompactSupportHomeomorphIso_ι_hom e T n K)

end KnotHolonomy.ContractRevision20261114.SmallBaseTargetCompactSupportHomeomorphismFLinear074
