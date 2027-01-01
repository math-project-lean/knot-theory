import TE06OriginalExternalAWPairing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE03.OriginalSurface TE04.NormalizedProduct
open KnotHolonomy.Topology.SingularLoopClass

def OriginalRationalCocycle (X : TopCat.{0}) (p : ℕ) (a : RationalFunctional X p) : Prop :=
  ∀ u : (chainComplexQ X).X (p+1), a ((chainComplexQ X).d (p+1) p u) = 0

private theorem originalTensorPairing_left_boundary (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q)
    (ha : OriginalRationalCocycle X p a) (z : awTarget X Y (p+1) q) :
    tensorRationalFunctional X Y p q a b (leftTensorBoundary X Y p q z) = 0 := by
  have h : (tensorRationalFunctional X Y p q a b).comp (leftTensorBoundary X Y p q).hom = 0 := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, leftTensorBoundary, ModuleCat.hom_ofHom,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.zero_apply]
    change tensorRationalFunctional X Y p q a b (((chainComplexQ X).d (p+1) p u) ⊗ₜ[ℚ] v) = 0
    rw [tensorRationalFunctional_pure, ha u, zero_mul]
  exact congrArg (fun f : awTarget X Y (p+1) q →ₗ[ℚ] ℚ => f z) h

private theorem originalTensorPairing_right_boundary (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q)
    (hb : OriginalRationalCocycle Y q b) (z : awTarget X Y p (q+1)) :
    tensorRationalFunctional X Y p q a b (rightTensorBoundary X Y p q z) = 0 := by
  have h : (tensorRationalFunctional X Y p q a b).comp (rightTensorBoundary X Y p q).hom = 0 := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, rightTensorBoundary, ModuleCat.hom_ofHom,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.zero_apply]
    change tensorRationalFunctional X Y p q a b (u ⊗ₜ[ℚ] ((chainComplexQ Y).d (q+1) q v)) = 0
    rw [tensorRationalFunctional_pure, hb v, mul_zero]
  exact congrArg (fun f : awTarget X Y p (q+1) →ₗ[ℚ] ℚ => f z) h

theorem originalTensorPairing_is_cocycle (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q)
    (ha : OriginalRationalCocycle X p a) (hb : OriginalRationalCocycle Y q b)
    (z : (awTotalComplex X Y).X (p+q+1)) :
    originalTensorPairing X Y p q a b ((awTotalComplex X Y).d (p+q+1) (p+q) z) = 0 := by
  let k : Bidegree (p+q) := ⟨(p,q),rfl⟩
  let z' : awTotal X Y (p+q+1) := z
  let L : awTarget X Y (p+1) q := awTotalComponent X Y (p+q+1) (leftSourceIndex k) z'
  let R : awTarget X Y p (q+1) := awTotalComponent X Y (p+q+1) (rightSourceIndex k) z'
  have h : awTotalComponent X Y (p+q) k (awTotalBoundary X Y (p+q) z') =
      leftTensorBoundary X Y p q L + ((-1 : ℤ)^p) • rightTensorBoundary X Y p q R :=
    awTotalBoundary_component X Y (p+q) k z'
  rw [awTotalComplex_d]
  change tensorRationalFunctional X Y p q a b
    (awTotalComponent X Y (p+q) k (awTotalBoundary X Y (p+q) z')) = 0
  rw [h, map_add, map_zsmul, originalTensorPairing_left_boundary X Y p q a b ha L,
    originalTensorPairing_right_boundary X Y p q a b hb R, smul_zero, add_zero]

theorem originalCrossAWFunctional_is_cocycle (X Y : TopCat.{0}) (p q : ℕ)
    (W : chainComplexQ (actualProduct X Y) ⟶ awTotalComplex X Y)
    (a : RationalFunctional X p) (b : RationalFunctional Y q)
    (ha : OriginalRationalCocycle X p a) (hb : OriginalRationalCocycle Y q b) :
    OriginalRationalCocycle (actualProduct X Y) (p+q)
      (originalCrossAWFunctional X Y p q W a b) := by
  intro z
  let F := W ≫ originalTensorP X Y
  have h := congrArg (fun f : (chainComplexQ (actualProduct X Y)).X (p+q+1) ⟶
    (awTotalComplex X Y).X (p+q) => f z) (F.comm (p+q+1) (p+q))
  change (awTotalComplex X Y).d (p+q+1) (p+q) (F.f (p+q+1) z) =
    F.f (p+q) ((chainComplexQ (actualProduct X Y)).d (p+q+1) (p+q) z) at h
  change originalTensorPairing X Y p q a b
    (F.f (p+q) ((chainComplexQ (actualProduct X Y)).d (p+q+1) (p+q) z)) = 0
  rw [← h]
  exact originalTensorPairing_is_cocycle X Y p q a b ha hb _

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

theorem actual_original_crossAW_cocycle (T : TopologyData d.disk) (hT : T.Conditions)
    (hn : 0 < n) (D7 : GG07Data x d n S hn) (p q : ℕ)
    (a : RationalFunctional Σ₀ p) (b : RationalFunctional Σ₀ q)
    (ha : OriginalRationalCocycle Σ₀ p a) (hb : OriginalRationalCocycle Σ₀ q b) :
    let K := TE04.actualTE05_original_late_input x d n S T hT hn D7
    OriginalRationalCocycle (SurfaceProduct x d n S) (p+q)
      (originalCrossAWFunctional Σ₀ Σ₀ p q K.chainData.AW a b) :=
  originalCrossAWFunctional_is_cocycle Σ₀ Σ₀ p q (TE03.actual x d n S hn D7).AW a b ha hb

#print axioms originalTensorPairing_is_cocycle
#print axioms originalCrossAWFunctional_is_cocycle
#print axioms actual_original_crossAW_cocycle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
