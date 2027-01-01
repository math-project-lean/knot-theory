import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexWedgeBilinearity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030
open SC02 SC03

local notation "A" k => (E4 [⋀^Fin k]→L[ℝ] ℂ)

def pointWedgeReversed31 : (A 3) →ₗ[ℂ] ((A 1) →ₗ[ℂ] (A 4)) :=
  LinearMap.mk₂ ℂ (fun a b => -(complexOneWedgeLinear (E := E4) 3 b a))
    (by intro a b c; rw [map_add,neg_add])
    (by intro t a b; rw [map_smul,smul_neg])
    (by intro a b c; rw [map_add,LinearMap.add_apply,neg_add])
    (by intro t a b; rw [map_smul,LinearMap.smul_apply,smul_neg])

def pointWedgeLinear (p : Fin 5) : (A p.val) →ₗ[ℂ] ((A (4-p.val)) →ₗ[ℂ] (A 4)) :=
  match p with
  | ⟨0,_⟩ => complexScalarWedgeLinear 4
  | ⟨1,_⟩ => complexOneWedgeLinear 3
  | ⟨2,_⟩ => complexMiddleWedgeLinear
  | ⟨3,_⟩ => pointWedgeReversed31
  | ⟨4,_⟩ => (complexScalarWedgeLinear 4).flip
  | ⟨Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ j)))),h⟩ => False.elim (by omega)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Forms" => capComplexSmoothSubmodule x d n hn

theorem pointWedgeLinear_readback (p : Fin 5)
    (a : Forms p.val) (b : Forms (4-p.val)) (r : M) :
    (firstPairingWedge₄ x d n hn p a b).val r =
      pointWedgeLinear p (a.val r : A p.val) (b.val r : A (4-p.val)) := by
  fin_cases p <;> rfl

theorem nativeForms_eval_add (k : ℕ) (a b : Forms k) (r : M) :
    ((a+b).val r : A k) = (a.val r : A k) + (b.val r : A k) := by
  ext v
  rfl

theorem nativeForms_eval_smul (k : ℕ) (z : ℂ) (a : Forms k) (r : M) :
    ((z • a).val r : A k) = z • (a.val r : A k) := by
  ext v
  rfl

def nativeWedgeLinear (p : Fin 5) : (↥(Forms p.val)) →ₗ[ℂ] ((↥(Forms (4-p.val))) →ₗ[ℂ] (↥(Forms 4))) :=
  LinearMap.mk₂ ℂ (firstPairingWedge₄ x d n hn p)
    (by intro a b c; apply Subtype.ext; funext r
        simp only [nativeForms_eval_add,nativeForms_eval_smul,pointWedgeLinear_readback]
        change pointWedgeLinear p (a.val r + b.val r) (c.val r) =
          pointWedgeLinear p (a.val r) (c.val r) + pointWedgeLinear p (b.val r) (c.val r)
        rw [map_add,LinearMap.add_apply])
    (by intro t a b; apply Subtype.ext; funext r
        simp only [nativeForms_eval_add,nativeForms_eval_smul,pointWedgeLinear_readback]
        change pointWedgeLinear p (t • a.val r) (b.val r) = t • pointWedgeLinear p (a.val r : A p.val) (b.val r : A (4-p.val))
        rw [map_smul,LinearMap.smul_apply])
    (by intro a b c; apply Subtype.ext; funext r
        simp only [nativeForms_eval_add,nativeForms_eval_smul,pointWedgeLinear_readback]
        change pointWedgeLinear p (a.val r) (b.val r + c.val r) =
          pointWedgeLinear p (a.val r : A p.val) (b.val r : A (4-p.val)) + pointWedgeLinear p (a.val r) (c.val r)
        exact map_add _ _ _)
    (by intro t a b; apply Subtype.ext; funext r
        simp only [nativeForms_eval_add,nativeForms_eval_smul,pointWedgeLinear_readback]
        change pointWedgeLinear p (a.val r) (t • b.val r) = t • pointWedgeLinear p (a.val r : A p.val) (b.val r : A (4-p.val))
        exact map_smul _ _ _)

#print axioms pointWedgeLinear_readback
#print axioms nativeWedgeLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
