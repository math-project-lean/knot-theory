import PD081057ClassCapAdd
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

/-- The actual class-level cap is additive in its cohomology slot. -/
def actualClassCapAddHom (Y : TopCat.{0}) (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B)
    (p q : ℕ) : (relativeCochains Y A).homology p →+ ActualCapHom Y A B p q where
  toFun := actualClassCap Y A B hA hB p q
  map_zero' := by
    have h := actualClassCap_add Y A B hA hB p q 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  map_add' := actualClassCap_add Y A B hA hB p q

/-- A genuine rational-linear morphism in the cohomology slot, valued in the
original rational-linear homology morphisms. No finite-dimensionality is used. -/
def actualClassCapLinear (Y : TopCat.{0}) (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B)
    (p q : ℕ) : (relativeCochains Y A).homology p →ₗ[ℚ] ActualCapHom Y A B p q :=
  (actualClassCapAddHom Y A B hA hB p q).toRatLinearMap

theorem actualClassCapLinear_apply (Y : TopCat.{0}) (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B)
    (p q : ℕ) (z : (relativeCochains Y A).homology p) :
    actualClassCapLinear Y A B hA hB p q z = actualClassCap Y A B hA hB p q z := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
