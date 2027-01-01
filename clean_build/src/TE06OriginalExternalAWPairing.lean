import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalLateInput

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

abbrev RationalFunctional (X : TopCat.{0}) (p : ℕ) :=
  (chainComplexQ X).X p →ₗ[ℚ] ℚ

def tensorRationalFunctional (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) :
    awTarget X Y p q →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map a b)

@[simp] theorem tensorRationalFunctional_pure (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q)
    (u : (chainComplexQ X).X p) (v : (chainComplexQ Y).X q) :
    tensorRationalFunctional X Y p q a b (u ⊗ₜ[ℚ] v) = a u * b v := by
  simp only [tensorRationalFunctional, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul]

def originalTensorPairing (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) :
    awTotal X Y (p + q) →ₗ[ℚ] ℚ :=
  (tensorRationalFunctional X Y p q a b).comp
    (awTotalComponent X Y (p + q) (⟨(p,q),rfl⟩ : Bidegree (p + q)))

def originalCrossAWFunctional (X Y : TopCat.{0}) (p q : ℕ)
    (W : chainComplexQ (actualProduct X Y) ⟶ awTotalComplex X Y)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) :
    (chainComplexQ (actualProduct X Y)).X (p + q) →ₗ[ℚ] ℚ :=
  (originalTensorPairing X Y p q a b).comp
    (((originalTensorP X Y).f (p + q)).hom.comp (W.f (p + q)).hom)

theorem originalTensorPairing_projected_pure (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q)
    (u : (chainComplexQ X).X p) (v : (chainComplexQ Y).X q) :
    originalTensorPairing X Y p q a b
      (originalTensorPTotal X Y (p + q)
        (awTotalInclusion X Y (p + q) ⟨(p,q),rfl⟩ (u ⊗ₜ[ℚ] v))) =
      a ((originalAD07P X).f p u) * b ((originalAD07P Y).f q v) := by
  change tensorRationalFunctional X Y p q a b (awTotalComponent X Y (p + q)
    ⟨(p,q),rfl⟩ (originalTensorPTotal X Y (p + q)
      (awTotalInclusion X Y (p + q) ⟨(p,q),rfl⟩ (u ⊗ₜ[ℚ] v)))) = _
  rw [originalTensorPTotal_inclusion, awTotalComponent_inclusion_same]
  simp only [originalTensorPBlock, TensorProduct.map_tmul, tensorRationalFunctional_pure]
  rfl

theorem originalCrossAWFunctional_shuffle (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q)
    (u : (chainComplexQ X).X p) (v : (chainComplexQ Y).X q) :
    originalCrossAWFunctional X Y p q (actualAWChainMap X Y) a b
      ((actualShuffleChainMap X Y).f (p + q)
        (awTotalInclusion X Y (p + q) ⟨(p,q),rfl⟩ (u ⊗ₜ[ℚ] v))) =
      a ((originalAD07P X).f p u) * b ((originalAD07P Y).f q v) := by
  let z := awTotalInclusion X Y (p + q) ⟨(p,q),rfl⟩ (u ⊗ₜ[ℚ] v)
  have h := congrArg (fun F : awTotalComplex X Y ⟶ awTotalComplex X Y => F.f (p + q) z)
    (actual_AS_preserves_original_tensor_projection X Y)
  change originalTensorPTotal X Y (p + q)
    ((actualAWChainMap X Y).f (p + q) ((actualShuffleChainMap X Y).f (p + q) z)) =
      originalTensorPTotal X Y (p + q) z at h
  change originalTensorPairing X Y p q a b
    (originalTensorPTotal X Y (p + q)
      ((actualAWChainMap X Y).f (p + q) ((actualShuffleChainMap X Y).f (p + q) z))) = _
  rw [h]
  exact originalTensorPairing_projected_pure X Y p q a b u v

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

theorem actual_original_crossAW_shuffle_eval (T : TopologyData d.disk) (hT : T.Conditions)
    (hn : 0 < n) (D7 : GG07Data x d n S hn) (p q : ℕ)
    (a : RationalFunctional Σ₀ p) (b : RationalFunctional Σ₀ q)
    (u : (chainComplexQ Σ₀).X p) (v : (chainComplexQ Σ₀).X q) :
    let K := TE04.actualTE05_original_late_input x d n S T hT hn D7
    originalCrossAWFunctional Σ₀ Σ₀ p q K.chainData.AW a b
      ((TE03.actual x d n S hn D7).shuffle.f (p + q)
        (awTotalInclusion Σ₀ Σ₀ (p + q) ⟨(p,q),rfl⟩ (u ⊗ₜ[ℚ] v))) =
      a ((originalAD07P Σ₀).f p u) * b ((originalAD07P Σ₀).f q v) := by
  exact originalCrossAWFunctional_shuffle Σ₀ Σ₀ p q a b u v

#print axioms tensorRationalFunctional_pure
#print axioms originalTensorPairing_projected_pure
#print axioms originalCrossAWFunctional_shuffle
#print axioms actual_original_crossAW_shuffle_eval

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
