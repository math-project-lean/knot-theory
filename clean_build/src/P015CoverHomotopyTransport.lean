import Mathlib.Topology.Homotopy.Lifting

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology unitInterval

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41CoverTransport

variable {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
variable (p : E → B) (cov : IsCoveringMap p)

/-- Literal pullback, retaining the point of the base and the original cover point. -/
abbrev Pullback (f : C(A, B)) := {z : A × E // p z.2 = f z.1}

variable {f g : C(A, B)} (H : f.Homotopy g)

def liftedHomotopy : C(unitInterval × Pullback p f, E) :=
  cov.liftHomotopy
    ⟨fun z => H (z.1, z.2.val.1), by fun_prop⟩
    ⟨fun z => z.val.2, by fun_prop⟩
    (fun z => (H.apply_zero z.val.1).trans z.property.symm)

theorem liftedHomotopy_projection (t : unitInterval) (z : Pullback p f) :
    p (liftedHomotopy p cov H (t, z)) = H (t, z.val.1) := by
  exact congrFun (cov.liftHomotopy_lifts _ _ _) (t, z)

@[simp] theorem liftedHomotopy_zero (z : Pullback p f) :
    liftedHomotopy p cov H (0, z) = z.val.2 :=
  cov.liftHomotopy_zero _ _ _ z

def transport : C(Pullback p f, Pullback p g) :=
  ⟨fun z => ⟨(z.val.1, liftedHomotopy p cov H (1, z)),
    (liftedHomotopy_projection p cov H 1 z).trans (H.apply_one z.val.1)⟩,
    by fun_prop⟩

@[simp] theorem transport_base (z : Pullback p f) :
    (transport p cov H z).val.1 = z.val.1 := rfl

theorem reverse_lift (z : Pullback p f) (t : unitInterval) :
    liftedHomotopy p cov H.symm (t, transport p cov H z) =
      liftedHomotopy p cov H (unitInterval.symm t, z) := by
  have h := cov.eq_of_comp_eq
    (show Continuous (fun t : unitInterval =>
      liftedHomotopy p cov H.symm (t, transport p cov H z)) by fun_prop)
    (show Continuous (fun t : unitInterval =>
      liftedHomotopy p cov H (unitInterval.symm t, z)) by fun_prop)
    (show (fun t : unitInterval => p (liftedHomotopy p cov H.symm
        (t, transport p cov H z))) =
      (fun t : unitInterval => p (liftedHomotopy p cov H (unitInterval.symm t, z))) by
      funext t
      rw [liftedHomotopy_projection p cov H.symm t (transport p cov H z),
        liftedHomotopy_projection p cov H (unitInterval.symm t) z]
      rfl)
    (0 : unitInterval)
    (by simp only [liftedHomotopy_zero, unitInterval.symm_zero]; rfl)
  exact congrFun h t

@[simp] theorem transport_left_inverse (z : Pullback p f) :
    transport p cov H.symm (transport p cov H z) = z := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  · change liftedHomotopy p cov H.symm (1, transport p cov H z) = z.val.2
    rw [reverse_lift, unitInterval.symm_one, liftedHomotopy_zero]

/-- The same covering transported along a specified homotopy, with continuous inverse. -/
def homeomorph : Pullback p f ≃ₜ Pullback p g where
  toFun := transport p cov H
  invFun := transport p cov H.symm
  left_inv := transport_left_inverse p cov H
  right_inv z := by simpa only [ContinuousMap.Homotopy.symm_symm] using
    transport_left_inverse p cov H.symm z
  continuous_toFun := (transport p cov H).continuous
  continuous_invFun := (transport p cov H.symm).continuous

@[simp] theorem homeomorph_base (z : Pullback p f) :
    (homeomorph p cov H z).val.1 = z.val.1 := rfl

@[simp] theorem homeomorph_symm_base (z : Pullback p g) :
    ((homeomorph p cov H).symm z).val.1 = z.val.1 := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41CoverTransport
