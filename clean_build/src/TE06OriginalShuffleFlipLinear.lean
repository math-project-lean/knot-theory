import TE06OriginalShuffleFlipOnUnits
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
open TE03.PureAW TE03.OriginalSurface
open KnotHolonomy.Topology.SingularLoopClass

def originalTensorFlip (X Y : TopCat.{0}) (p q : ℕ) :
    awTarget X Y p q →ₗ[ℚ] awTarget Y X q p :=
  (TensorProduct.comm ℚ ((chainComplexQ X).X p) ((chainComplexQ Y).X q)).toLinearMap

@[simp] theorem originalTensorFlip_pure (X Y : TopCat.{0}) (p q : ℕ)
    (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    originalTensorFlip X Y p q (a ⊗ₜ[ℚ] b) = b ⊗ₜ[ℚ] a := rfl

theorem actualShuffle_bidegree_flip_linear (X Y : TopCat.{0}) (p q : ℕ)
    (z : awTarget X Y p q) :
    (originalChainPush (originalFactorFlip X Y)).f (p+q)
      ((actualShuffleChainMap X Y).f (p+q)
        (awTotalInclusion X Y (p+q) ⟨(p,q),rfl⟩ z)) =
      ((-1 : ℤ)^(p*q)) • originalChainDegreeCast (actualProduct Y X) (Nat.add_comm q p)
        ((actualShuffleChainMap Y X).f (q+p)
          (awTotalInclusion Y X (q+p) ⟨(q,p),rfl⟩ (originalTensorFlip X Y p q z))) := by
  let C := (chainComplexQ (actualProduct Y X)).X (p+q)
  let L : awTarget X Y p q ⟶ C := ModuleCat.ofHom
    (((originalChainPush (originalFactorFlip X Y)).f (p+q)).hom.comp
      (((actualShuffleChainMap X Y).f (p+q)).hom.comp (awTotalInclusion X Y (p+q) ⟨(p,q),rfl⟩)))
  let R : awTarget X Y p q ⟶ C := ModuleCat.ofHom
    (((-1 : ℤ)^(p*q)) • ((originalChainDegreeCast (actualProduct Y X) (Nat.add_comm q p)).toLinearMap.comp
      (((actualShuffleChainMap Y X).f (q+p)).hom.comp
        ((awTotalInclusion Y X (q+p) ⟨(q,p),rfl⟩).comp (originalTensorFlip X Y p q)))))
  have he : L = R := by
    apply shuffleOriginalTensorHom_ext_units X Y p q
    intro a b
    exact actualShuffle_bidegree_flip_on_units X Y a b
  exact congrArg (fun f : awTarget X Y p q ⟶ C => f z) he

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

theorem actual_original_shuffle_flip (T : TopologyData d.disk) (hT : T.Conditions)
    (hn : 0 < n) (D7 : GG07Data x d n S hn) (p q : ℕ) (z : awTarget Σ₀ Σ₀ p q) :
    let K := TE04.actualTE05_original_late_input x d n S T hT hn D7
    (originalChainPush (originalFactorFlip Σ₀ Σ₀)).f (p+q)
      (K.chainData.shuffle.f (p+q) (awTotalInclusion Σ₀ Σ₀ (p+q) ⟨(p,q),rfl⟩ z)) =
      ((-1 : ℤ)^(p*q)) • originalChainDegreeCast (SurfaceProduct x d n S) (Nat.add_comm q p)
        ((TE03.actual x d n S hn D7).shuffle.f (q+p)
          (awTotalInclusion Σ₀ Σ₀ (q+p) ⟨(q,p),rfl⟩ (originalTensorFlip Σ₀ Σ₀ p q z))) :=
  actualShuffle_bidegree_flip_linear Σ₀ Σ₀ p q z

#print axioms originalTensorFlip_pure
#print axioms actualShuffle_bidegree_flip_linear
#print axioms actual_original_shuffle_flip

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
