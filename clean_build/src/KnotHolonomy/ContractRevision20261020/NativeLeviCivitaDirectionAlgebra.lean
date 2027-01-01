import KnotHolonomy.ContractRevision20261020.NativeChartCalculus

/-! The direction argument of the literal original Levi-Civita formula
is pointwise linear. These identities use its actual chart expression and
do not assert smoothness or substitute another connection. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem nativeChartVector_add (q : M) (X Y : VectorField (n := n) (M := M))
    (z : Model n) :
    chartVector q (X + Y) z = chartVector q X z + chartVector q Y z := by
  simp only [chartVector, Pi.add_apply, map_add]

theorem nativeChartVector_smul (q : M) (phi : M → ℝ)
    (X : VectorField (n := n) (M := M)) (z : Model n) :
    chartVector q (phi • X) z =
      phi ((extChartAt (𝓡 n) q).symm z) • chartVector q X z := by
  simp only [chartVector, Pi.smul_apply', map_smul]

theorem nativeLeviCivita_direction_add (g : SmoothMetric (n := n) M)
    (Y X Z : VectorField (n := n) (M := M)) (q : M) :
    leviCivitaFormula g Y (X + Z) q =
      leviCivitaFormula g Y X q + leviCivitaFormula g Y Z q := by
  simp only [leviCivitaFormula, nativeChartVector_add, map_add, PiLp.add_apply,
    mul_add, add_mul, Finset.sum_add_distrib, add_smul]
  abel

theorem nativeLeviCivita_direction_smul (g : SmoothMetric (n := n) M)
    (Y X : VectorField (n := n) (M := M)) (phi : M → ℝ) (q : M) :
    leviCivitaFormula g Y (phi • X) q = phi q • leviCivitaFormula g Y X q := by
  let z := (extChartAt (𝓡 n) q) q
  have hcoord : chartVector q (phi • X) z = phi q • chartVector q X z := by
    rw [nativeChartVector_smul]
    change phi ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q)) • _ = _
    rw [extChartAt_to_inv]
  have hcoefficient (out : Fin n) :
      (fderiv ℝ (chartVector q Y) z (chartVector q (phi • X) z)) out +
        (∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j *
          chartVector q (phi • X) z i * chartVector q Y z j) =
      phi q * ((fderiv ℝ (chartVector q Y) z (chartVector q X z)) out +
        ∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j *
          chartVector q X z i * chartVector q Y z j) := by
    rw [hcoord]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  change (∑ out : Fin n,
    ((fderiv ℝ (chartVector q Y) z (chartVector q (phi • X) z)) out +
      ∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j *
        chartVector q (phi • X) z i * chartVector q Y z j) • chartFrame q z out) = _
  simp_rw [hcoefficient]
  simp only [leviCivitaFormula, Finset.smul_sum, smul_smul, z]

/-- Equality of actual field germs pulls back to equality of their
actual chart-vector germs at the chart center. -/
theorem nativeChartVector_eventuallyEq (q : M)
    (X Y : VectorField (n := n) (M := M))
    (hXY : ∀ᶠ x in 𝓝 q, X x = Y x) :
    chartVector q X =ᶠ[𝓝 ((extChartAt (𝓡 n) q) q)] chartVector q Y := by
  have hi : Tendsto (extChartAt (𝓡 n) q).symm
      (𝓝 ((extChartAt (𝓡 n) q) q)) (𝓝 q) := by
    have h := ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞)
      q (mem_extChartAt_target q)).contMDiffAt (extChartAt_target_mem_nhds q)).continuousAt
    simpa only [extChartAt_to_inv] using h.tendsto
  filter_upwards [hi.eventually hXY] with z hz
  simp only [chartVector, hz]

/-- The literal original LC expression depends only on the actual germs
of its two vector fields. -/
theorem nativeLeviCivita_germ_congr (g : SmoothMetric (n := n) M)
    (Y Y' X X' : VectorField (n := n) (M := M)) (q : M)
    (hY : ∀ᶠ x in 𝓝 q, Y x = Y' x) (hX : ∀ᶠ x in 𝓝 q, X x = X' x) :
    leviCivitaFormula g Y X q = leviCivitaFormula g Y' X' q := by
  have hcy := nativeChartVector_eventuallyEq q Y Y' hY
  have hcx := nativeChartVector_eventuallyEq q X X' hX
  simp only [leviCivitaFormula, hcy.fderiv_eq, hcy.self_of_nhds, hcx.self_of_nhds]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
