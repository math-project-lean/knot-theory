import P053PhysicalQuotientPairing

/-! The normalized physical pre-inner product is constructed by scaling
and pulling back the actual upstairs form.  The quotient integral readback
is then a theorem, rather than an additional norm existence premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

open Set Function MeasureTheory Topology
open scoped ENNReal

namespace P053.PhysicalQuotientPairing
universe u v w z
variable {V : Type u} {W : Type v}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def scalePullback (c : ℝ≥0∞) (B : PreInnerProductSpace.Core ℝ W)
    (L : V →ₗ[ℝ] W) : PreInnerProductSpace.Core ℝ V where
  inner a b := c.toReal * B.inner (L a) (L b)
  conj_inner_symm a b := by
    change c.toReal * B.inner (L b) (L a) = c.toReal * B.inner (L a) (L b)
    exact congrArg (fun t : ℝ => c.toReal * t) (B.conj_inner_symm (L a) (L b))
  re_inner_nonneg a := by
    change 0 ≤ c.toReal * B.inner (L a) (L a)
    exact mul_nonneg ENNReal.toReal_nonneg (B.re_inner_nonneg (L a))
  add_left a b d := by
    change c.toReal * B.inner (L (a+b)) (L d) =
      c.toReal * B.inner (L a) (L d) + c.toReal * B.inner (L b) (L d)
    rw [map_add, B.add_left, mul_add]
  smul_left a b t := by
    change c.toReal * B.inner (L (t • a)) (L b) =
      t * (c.toReal * B.inner (L a) (L b))
    rw [map_smul, B.smul_left]
    exact mul_left_comm _ _ _

theorem scalePullback_inner (c : ℝ≥0∞) (B : PreInnerProductSpace.Core ℝ W)
    (L : V →ₗ[ℝ] W) (a b : V) :
    (scalePullback c B L).inner a b = c.toReal * B.inner (L a) (L b) := rfl

theorem scalePullback_physical_inner {X : Type w} {Y : Type z}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (π : X → Y) (hπ : IsQuotientMap π) (μ : Measure X) (c : ℝ≥0∞)
    (B : PreInnerProductSpace.Core ℝ W) (L : V →ₗ[ℝ] W)
    (F : W → W → X → ℝ)
    (hB : ∀ a b, B.inner a b = ∫ x, F a b x ∂μ)
    (hinv : ∀ a b x y, π x = π y → F a b x = F a b y)
    (hcont : ∀ a b, Continuous (F a b)) (a b : V) :
    (scalePullback c B L).inner a b =
      ∫ y, descend π hπ.surjective (F (L a) (L b)) y ∂normalizedMeasure π μ c := by
  rw [scalePullback_inner, hB]
  exact (integral_normalized_descend π hπ μ c (F (L a) (L b))
    (hinv (L a) (L b)) (hcont (L a) (L b))).symm

end P053.PhysicalQuotientPairing

#print axioms P053.PhysicalQuotientPairing.scalePullback
#print axioms P053.PhysicalQuotientPairing.scalePullback_physical_inner
