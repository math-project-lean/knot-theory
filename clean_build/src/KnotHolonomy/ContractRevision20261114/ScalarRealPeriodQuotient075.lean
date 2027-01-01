import KnotHolonomy.ContractRevision20261114.ScalarPathConcatenation075
import KnotHolonomy.ContractRevision20261114.ScalarPathHomotopy075
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
The genuinely additive REAL scalar path value descends to endpoint-relative
path classes, then to the fundamental group. No phase is exponentiated.
The stock fundamental-group convention is g*h = h.trans g; commutativity
of real addition accounts for that order explicitly. This is not a
comparison with a legacy zero-eta representation or an actual line integral.
SOURCE_ONLY/UNBUILT. Actual S supplies the generic phase compatibility later.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology unitInterval

namespace KnotHolonomy.ContractRevision20261114.ScalarRealPeriodQuotient075
open ScalarPathValue075 ScalarPathConcatenation075 ScalarPathHomotopy075

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}
variable (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j)
  (psi : J → X → ℝ)
  (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
    psi a y-psi a x = psi b y-psi b x)

noncomputable def scalarPathClassValue (x y : X) : Path.Homotopic.Quotient x y → ℝ :=
  Quotient.lift (fun p : Path x y => scalarPathValue U hU hcover psi hcompat p p.continuous)
    (fun p q h => h.elim (fun H => scalarPathValue_homotopy U hU hcover psi hcompat p q H))

@[simp] theorem scalarPathClassValue_mk {x y : X} (p : Path x y) :
    scalarPathClassValue U hU hcover psi hcompat x y (Path.Homotopic.Quotient.mk p) =
      scalarPathValue U hU hcover psi hcompat p p.continuous := rfl

theorem scalarPathClassValue_trans {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    scalarPathClassValue U hU hcover psi hcompat x z (p.trans q) =
      scalarPathClassValue U hU hcover psi hcompat x y p+
        scalarPathClassValue U hU hcover psi hcompat y z q := by
  refine Quotient.inductionOn₂ p q ?_
  intro a b
  exact scalarPathValue_trans U hU hcover psi hcompat a b

@[simp] theorem scalarPathClassValue_refl (x : X) :
    scalarPathClassValue U hU hcover psi hcompat x x (Path.Homotopic.Quotient.refl x) = 0 :=
  scalarPathValue_const U hU hcover psi hcompat x

theorem scalarPathClassValue_symm {x y : X} (p : Path.Homotopic.Quotient x y) :
    scalarPathClassValue U hU hcover psi hcompat y x p.symm =
      -scalarPathClassValue U hU hcover psi hcompat x y p := by
  have h := scalarPathClassValue_trans U hU hcover psi hcompat p p.symm
  rw [Path.Homotopic.Quotient.trans_symm,scalarPathClassValue_refl] at h
  linarith

/-- Reversing a genuine continuous path negates the real transport. -/
theorem scalarPathValue_symm {x y : X} (p : Path x y) :
    scalarPathValue U hU hcover psi hcompat p.symm p.symm.continuous =
      -scalarPathValue U hU hcover psi hcompat p p.continuous :=
  scalarPathClassValue_symm U hU hcover psi hcompat (Path.Homotopic.Quotient.mk p)

noncomputable def scalarPeriodHom (x : X) : FundamentalGroup X x →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (scalarPathClassValue U hU hcover psi hcompat x x g)
  map_one' := by
    change scalarPathClassValue U hU hcover psi hcompat x x
      (Path.Homotopic.Quotient.refl x) = 0
    exact scalarPathClassValue_refl U hU hcover psi hcompat x
  map_mul' g h := by
    change scalarPathClassValue U hU hcover psi hcompat x x (h.trans g) =
      scalarPathClassValue U hU hcover psi hcompat x x g+
        scalarPathClassValue U hU hcover psi hcompat x x h
    rw [scalarPathClassValue_trans,add_comm]

/-- A real-valued readback; there is no exponential inversion or integer
ambiguity at this stage. Integral readback remains a separate FTC theorem. -/
theorem scalarPeriodHom_path (x : X) (p : Path x x) :
    Multiplicative.toAdd (scalarPeriodHom U hU hcover psi hcompat x
      (FundamentalGroup.fromPath ⟦p⟧)) =
      scalarPathValue U hU hcover psi hcompat p p.continuous := rfl

private theorem scalar_changeBase_path_apply {Y : Type*} [TopologicalSpace Y]
    {x y : Y} (p : Path x y) (g : FundamentalGroup Y x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p g =
      ((Path.Homotopic.Quotient.mk p).symm.trans g).trans (Path.Homotopic.Quotient.mk p) := by
  refine Quotient.inductionOn g ?_
  intro gamma
  change ⟦p.symm.trans (gamma.trans p)⟧ = ⟦(p.symm.trans gamma).trans p⟧
  exact Quotient.sound (Path.Homotopic.trans_assoc p.symm gamma p).symm

/-- The real character is invariant under genuine basepoint transport;
no single preferred based-loop lift or selector is assumed. -/
theorem scalarPeriodHom_basepoint {x y : X} (p : Path x y) (g : FundamentalGroup X x) :
    scalarPeriodHom U hU hcover psi hcompat y
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) =
        scalarPeriodHom U hU hcover psi hcompat x g := by
  change Multiplicative.ofAdd (scalarPathClassValue U hU hcover psi hcompat y y
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p g)) = _
  rw [scalar_changeBase_path_apply,scalarPathClassValue_trans,
    scalarPathClassValue_trans,scalarPathClassValue_symm]
  change (-scalarPathClassValue U hU hcover psi hcompat x y
      (Path.Homotopic.Quotient.mk p)+scalarPathClassValue U hU hcover psi hcompat x x g)+
      scalarPathClassValue U hU hcover psi hcompat x y (Path.Homotopic.Quotient.mk p) =
        scalarPathClassValue U hU hcover psi hcompat x x g
  ring

end KnotHolonomy.ContractRevision20261114.ScalarRealPeriodQuotient075
end
