import P030GG42AlternatingEquiv
import P030GG42BandRegularity

/-! Algebraic transport used by the actual P037 matching channels.

This module proves the transport mechanism, not the existence of an
auxiliary cap, its metric, or a Hodge comparison.  Its final applications
must supply the actual tangent and fibre maps and the proved Hodge
intertwining for the same physical band.  It deliberately does not import
the canonical GG42 module, so that the canonical prefix can be extended
without an import cycle. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Matching

open P030GG42Retained
open Set

universe uE uV uW uF
variable {E : Type uE} {V : Type uV} {W : Type uW} {F : Type uF}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The value uses the actual fibre map once, and the source one-form
uses the actual base derivative once. -/
def oneFormTransport (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F)
    (a : V →L[ℝ] W) : E →L[ℝ] F :=
  J.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (a.comp T.toContinuousLinearMap)

theorem oneFormTransport_apply (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F)
    (a : V →L[ℝ] W) (v : E) :
    oneFormTransport T J a v = J (a (T v)) := rfl

theorem oneFormTransport_left_inv (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F)
    (a : V →L[ℝ] W) :
    oneFormTransport T.symm J.symm (oneFormTransport T J a) = a := by
  ext v
  simp only [oneFormTransport_apply, ContinuousLinearEquiv.apply_symm_apply,
    LinearIsometryEquiv.symm_apply_apply]

def oneFormTransportEquiv (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F) :
    (V →L[ℝ] W) ≃ (E →L[ℝ] F) where
  toFun := oneFormTransport T J
  invFun := oneFormTransport T.symm J.symm
  left_inv := oneFormTransport_left_inv T J
  right_inv := oneFormTransport_left_inv T.symm J.symm

/-- Restriction of the full, invertible, two-slot pullback to genuine
Hodge-fixed two-forms.  The comparison is supplied by actual metric and
orientation matching at the later geometric application. -/
def selfDualTransportEquiv (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F)
    (oldStar : (V [⋀^Fin 2]→L[ℝ] W) → (V [⋀^Fin 2]→L[ℝ] W))
    (newStar : (E [⋀^Fin 2]→L[ℝ] F) → (E [⋀^Fin 2]→L[ℝ] F))
    (hStar : ∀ A, newStar (alternatingPullbackEquiv 2 T J A) =
      alternatingPullbackEquiv 2 T J (oldStar A)) :
    {A : V [⋀^Fin 2]→L[ℝ] W // oldStar A = A} ≃
      {A : E [⋀^Fin 2]→L[ℝ] F // newStar A = A} where
  toFun := fun A => ⟨alternatingPullbackEquiv 2 T J A.val, by
    rw [hStar, A.property]⟩
  invFun := fun A => ⟨(alternatingPullbackEquiv 2 T J).symm A.val, by
    apply (alternatingPullbackEquiv 2 T J).injective
    rw [← hStar]
    simp only [ContinuousLinearEquiv.apply_symm_apply, A.property]⟩
  left_inv := fun A => by
    apply Subtype.ext
    exact (alternatingPullbackEquiv 2 T J).symm_apply_apply A.val
  right_inv := fun A => by
    apply Subtype.ext
    exact (alternatingPullbackEquiv 2 T J).apply_symm_apply A.val

theorem selfDualTransport_true_two_slots
    (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F)
    (oldStar : (V [⋀^Fin 2]→L[ℝ] W) → (V [⋀^Fin 2]→L[ℝ] W))
    (newStar : (E [⋀^Fin 2]→L[ℝ] F) → (E [⋀^Fin 2]→L[ℝ] F))
    (hStar : ∀ A, newStar (alternatingPullbackEquiv 2 T J A) =
      alternatingPullbackEquiv 2 T J (oldStar A))
    (A : {A : V [⋀^Fin 2]→L[ℝ] W // oldStar A = A})
    (v : Fin 2 → E) :
    (selfDualTransportEquiv T J oldStar newStar hStar A).val v =
      J (A.val (fun j => T (v j))) := rfl

/-- The three degrees use one common base/fibre choice.  The SD field
is a genuine fixed point of the target Hodge operator, not an unconstrained
two-form with an SD label. -/
def scalarOneSDTransportEquiv (T : E ≃L[ℝ] V) (J : W ≃ₗᵢ[ℝ] F)
    (oldStar : (V [⋀^Fin 2]→L[ℝ] W) → (V [⋀^Fin 2]→L[ℝ] W))
    (newStar : (E [⋀^Fin 2]→L[ℝ] F) → (E [⋀^Fin 2]→L[ℝ] F))
    (hStar : ∀ A, newStar (alternatingPullbackEquiv 2 T J A) =
      alternatingPullbackEquiv 2 T J (oldStar A)) :
    (W × (V →L[ℝ] W) × {A : V [⋀^Fin 2]→L[ℝ] W // oldStar A = A}) ≃
      (F × (E →L[ℝ] F) × {A : E [⋀^Fin 2]→L[ℝ] F // newStar A = A}) :=
  Equiv.prodCongr J.toEquiv
    (Equiv.prodCongr (oneFormTransportEquiv T J)
      (selfDualTransportEquiv T J oldStar newStar hStar))

theorem matching_band_raw_clock (γ u : ℝ) :
    2 + u ∈ Ioo (2 + γ / 3) (2 + 2 * γ / 3) ↔
      u ∈ Ioo (γ / 3) (2 * γ / 3) := by
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem matching_band_positive_and_inside
    (γ u : ℝ) (hγ : 0 < γ) (hu : u ∈ Ioo (γ / 3) (2 * γ / 3)) :
    0 < u ∧ u < γ := by
  constructor <;> linarith [hu.1, hu.2]

theorem matching_band_excludes_zero
    (γ u : ℝ) (hγ : 0 < γ) (hu : u ∈ Ioo (γ / 3) (2 * γ / 3)) :
    u ≠ 0 := ne_of_gt (matching_band_positive_and_inside γ u hγ hu).1

#print axioms oneFormTransportEquiv
#print axioms selfDualTransportEquiv
#print axioms selfDualTransport_true_two_slots
#print axioms scalarOneSDTransportEquiv
#print axioms matching_band_positive_and_inside

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Matching
