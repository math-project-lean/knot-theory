import FrameCompare
import FrameMass
import WholeColumns
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap
variable {ι κ H Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {T M t : ℝ}

namespace OuterPath
variable {j : H →ₗᵢ[ℝ] Z} (P : OuterPath j)

structure Estimates (e : HilbertBasis ι ℝ H) (T M : ℝ) : Prop where
  nonneg : 0 ≤ M
  norm : ∀ s ∈ Ioc 0 T, ‖P.V s‖ ≤ M
  size : ∀ s ∈ Ioc 0 T, HSBound e (adjoint (P.V s)) (M/s)
  residual : ∀ s ∈ Ioc 0 T, HSBound e (adjoint (P.R s)) (M*s)

variable {P} {e : HilbertBasis ι ℝ H}
theorem Estimates.bounds (h : P.Estimates e T M) :
    Bounds P.innerPath e T M where
  nonneg := h.nonneg
  norm t ht := (P.inner_norm (s:=t)).trans (h.norm t ht)
  symmetric := P.inner_symmetry
  size t ht := frame_hs e j (P.V t) (h.size t ht)
  residual t ht := frame_hs e j (P.R t) (h.residual t ht)

theorem Estimates.lost_mass (h : P.Estimates e T M)
    (f : HilbertBasis κ ℝ Z) (ht : t ∈ Ioc 0 T) :
    |(∑' i, ‖adjoint (P.V t) (e i)‖ ^ 2) - mass e (P.innerPath.U t)| ≤
      (2 * (M*M*t) * t) ^ 2 :=
  frame_mass e j (P.V t) (h.size t ht)
    (P.comparison e f h.bounds h.norm h.residual ht)

theorem Estimates.mass_limit (h : P.Estimates e T M) (f : HilbertBasis κ ℝ Z)
    {I : Type*} {l : Filter I} {t : I → ℝ} (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => (∑' k, ‖adjoint (P.V (t i)) (e k)‖ ^ 2) -
      mass e (P.innerPath.U (t i))) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hup := (((hlim.const_mul (M*M)).const_mul (2:ℝ)).mul hlim).pow 2
  simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at hup
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hup
  intro i
  rw [Real.norm_eq_abs]
  exact h.lost_mass f (ht i)

#print axioms Estimates.bounds
#print axioms Estimates.lost_mass
#print axioms Estimates.mass_limit
end OuterPath
end Knot036.ShortIndex
end
