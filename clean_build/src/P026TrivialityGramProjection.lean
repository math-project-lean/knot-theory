import P026TrivialityCompactTransport
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach

/-! Canonical continuous projections onto the ranges of injective finite
dimensional operators. This supplies the local operator formula used for the
intrinsic finite generating-section embedding of the original bundle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false

open Set Function Topology
open scoped InnerProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

def gramOperator (J : E →L[ℝ] W) : E →L[ℝ] E := J.adjoint.comp J

def gramLeftInverse (J : E →L[ℝ] W) : W →L[ℝ] E :=
  (Ring.inverse (gramOperator J)).comp J.adjoint

def gramProjection (J : E →L[ℝ] W) : W →L[ℝ] W := J.comp (gramLeftInverse J)

theorem gramOperator_isUnit (J : E →L[ℝ] W) (hJ : Injective J) :
    IsUnit (gramOperator J) := by
  have hi : Injective (gramOperator J) := J.adjoint_comp_self_injective_iff.mpr hJ
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi, LinearMap.surjective_of_injective (f := (gramOperator J).toLinearMap) hi⟩

theorem gramLeftInverse_apply (J : E →L[ℝ] W) (hJ : Injective J) (v : E) :
    gramLeftInverse J (J v) = v := by
  have hc := congrArg (fun A : E →L[ℝ] E => A v)
    (Ring.inverse_mul_cancel (gramOperator J) (gramOperator_isUnit J hJ))
  exact hc

theorem gramOperator_gramLeftInverse (J : E →L[ℝ] W) (hJ : Injective J) (w : W) :
    gramOperator J (gramLeftInverse J w) = J.adjoint w := by
  have hc := congrArg (fun A : E →L[ℝ] E => A (J.adjoint w))
    (Ring.mul_inverse_cancel (gramOperator J) (gramOperator_isUnit J hJ))
  exact hc

theorem gramProjection_fixed (J : E →L[ℝ] W) (hJ : Injective J) (v : E) :
    gramProjection J (J v) = J v := by
  change J (gramLeftInverse J (J v)) = J v
  rw [gramLeftInverse_apply J hJ]

theorem gramProjection_idempotent (J : E →L[ℝ] W) (hJ : Injective J) (w : W) :
    gramProjection J (gramProjection J w) = gramProjection J w :=
  gramProjection_fixed J hJ (gramLeftInverse J w)

theorem gramProjection_residual_adjoint (J : E →L[ℝ] W) (hJ : Injective J) (w : W) :
    J.adjoint (w - gramProjection J w) = 0 := by
  rw [map_sub]
  change J.adjoint w - gramOperator J (gramLeftInverse J w) = 0
  rw [gramOperator_gramLeftInverse J hJ, sub_self]

/-- The formula is intrinsic to the image subspace, so it is unchanged by
any change of coordinates on the domain, including a nonunitary one. -/
theorem gramProjection_eq_starProjection (J : E →L[ℝ] W) (hJ : Injective J) :
    gramProjection J = J.range.starProjection := by
  ext w
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨gramLeftInverse J w, rfl⟩
  · rintro u ⟨v, rfl⟩
    change inner ℝ (w - gramProjection J w) (J v) = 0
    calc
      _ = inner ℝ (J.adjoint (w - gramProjection J w)) v :=
        (J.adjoint_inner_left v (w - gramProjection J w)).symm
      _ = 0 := by rw [gramProjection_residual_adjoint J hJ, inner_zero_left]

variable {X : Type*} [TopologicalSpace X]

theorem gramOperator_continuous (J : X → E →L[ℝ] W) (hJ : Continuous J) :
    Continuous (fun x => gramOperator (J x)) :=
  (ContinuousLinearMap.adjoint.continuous.comp hJ).clm_comp hJ

theorem gramLeftInverse_continuous (J : X → E →L[ℝ] W) (hJ : Continuous J)
    (hinj : ∀ x, Injective (J x)) : Continuous (fun x => gramLeftInverse (J x)) := by
  have hginv : Continuous (fun x => Ring.inverse (gramOperator (J x))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hu := gramOperator_isUnit (J x) (hinj x)
    obtain ⟨u, hu⟩ := hu
    have hi : ContinuousAt Ring.inverse (gramOperator (J x)) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact hi.comp (f := fun y : X => gramOperator (J y))
      (gramOperator_continuous J hJ).continuousAt
  exact hginv.clm_comp (ContinuousLinearMap.adjoint.continuous.comp hJ)

theorem gramProjection_continuous (J : X → E →L[ℝ] W) (hJ : Continuous J)
    (hinj : ∀ x, Injective (J x)) : Continuous (fun x => gramProjection (J x)) :=
  hJ.clm_comp (gramLeftInverse_continuous J hJ hinj)

/-- A continuous injective local matrix expression proves continuity of the
actual orthogonal range projection. -/
theorem rangeStarProjection_continuous (J : X → E →L[ℝ] W) (hJ : Continuous J)
    (hinj : ∀ x, Injective (J x)) : Continuous (fun x => (J x).range.starProjection) := by
  have he : (fun x => (J x).range.starProjection) = (fun x => gramProjection (J x)) := by
    funext x
    exact (gramProjection_eq_starProjection (J x) (hinj x)).symm
  rw [he]
  exact gramProjection_continuous J hJ hinj

#print axioms gramProjection_eq_starProjection
#print axioms rangeStarProjection_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
