import I07NativeI06Coefficients

/-! Descent of an invariant scalar along the actual projection of one chart.
The projection and deck action are unchanged. The equalities below are proved
from the atlas's actual fibre-orbit law, not postulated as coefficient data. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07InvariantWeightDescent
universe u
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (i : A.Chart)
  (hcover : ∀ p : M, ∃ x : A.Model, x ∈ A.domain i ∧ A.projection i x = p)
  (f : A.Model → ℝ)

def descend : M → ℝ := fun p => f (Classical.choose (hcover p))

theorem descend_projection
    (hinv : ∀ a x, x ∈ A.domain i → f (A.deck i a x) = f x)
    (x : A.Model) (hx : x ∈ A.domain i) :
    descend A i hcover f (A.projection i x) = f x := by
  let y := Classical.choose (hcover (A.projection i x))
  have hy : y ∈ A.domain i ∧ A.projection i y = A.projection i x :=
    Classical.choose_spec (hcover (A.projection i x))
  obtain ⟨a, ha⟩ := (A.projection_fibres i y x hy.1 hx).mp hy.2
  change f y = f x
  rw [← ha]
  exact (hinv a y hy.1).symm

theorem descend_positive
    (hpos : ∀ x ∈ A.domain i, 0 < f x) (p : M) :
    0 < descend A i hcover f p :=
  hpos _ (Classical.choose_spec (hcover p)).1

theorem descend_pullback_eventuallyEq
    (hinv : ∀ a x, x ∈ A.domain i → f (A.deck i a x) = f x)
    (x : A.Model) (hx : x ∈ A.domain i) :
    (fun y => descend A i hcover f (A.projection i y)) =ᶠ[𝓝 x] f := by
  filter_upwards [(A.domain_open i).mem_nhds hx] with y hy
  exact descend_projection A i hcover f hinv y hy

theorem descend_pullback_differentiableAt
    (hinv : ∀ a x, x ∈ A.domain i → f (A.deck i a x) = f x)
    (x : A.Model) (hx : x ∈ A.domain i) (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => descend A i hcover f (A.projection i y)) x :=
  (descend_pullback_eventuallyEq A i hcover f hinv x hx).differentiableAt_iff.mpr hf

theorem descend_pullback_fderiv
    (hinv : ∀ a x, x ∈ A.domain i → f (A.deck i a x) = f x)
    (x : A.Model) (hx : x ∈ A.domain i) :
    fderiv ℝ (fun y => descend A i hcover f (A.projection i y)) x =
      fderiv ℝ f x :=
  (descend_pullback_eventuallyEq A i hcover f hinv x hx).fderiv_eq

theorem descend_weightOnChart_differentiableAt
    (hinv : ∀ a x, x ∈ A.domain i → f (A.deck i a x) = f x)
    (x : A.Model) (hx : x ∈ A.domain i) (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ
      (I07NativeI06Coefficients.weightOnChart (descend A i hcover f) i) x :=
  descend_pullback_differentiableAt A i hcover f hinv x hx hf

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07InvariantWeightDescent
