import SC24FirstCup

/-! The already verified IF03 Stokes theorem, extended by the same
inner-simplex limit used by SC22, now exposed for arbitrary closed source
coefficients.  This permits the universal product prism to be evaluated
without assuming a desired wedge/cup identity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC22R1

theorem closed_simplex_stokes (k : ℕ)
    (alpha : IF01.Coordinates (k+1) → (IF01.Coordinates (k+1)) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ContDiffOn ℝ ∞ alpha (IF01.coordinateSimplex (k+1)))
    (hD : ∀ z ∈ interior (IF01.coordinateSimplex (k+1)),
      extDerivWithin alpha (interior (IF01.coordinateSimplex (k+1))) z = 0) :
    IF03.boundaryIntegral k alpha = 0 := by
  have hs (e : ℝ) (he : 0<e) (he1 : e≤1) :
      IF03.boundaryIntegral k (shrunkCoefficient (k+1) k alpha e) = 0 := by
    obtain ⟨hO,hK⟩ := affine_inner_shrink_open_neighborhood (k+1) he he1
    have h := original_IF03_local_stokes k (shrunkCoefficient (k+1) k alpha e)
      (fun _ => 0) _ hO hK (shrunk_coefficient_smooth (k+1) k alpha ha e) (by
        intro z hz
        have hz' := shrunk_coefficient_D (k+1) k alpha (fun _ => 0) ha hD e z (hK hz)
        exact hz'.trans (by ext v; rfl))
    simpa using h.symm
  let e : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hepos (j : ℕ) : 0<e j := by dsimp [e]; positivity
  have hele (j : ℕ) : e j ≤ 1 := by
    dsimp [e]
    apply (div_le_one (by positivity : (0:ℝ)<(j:ℝ)+1)).mpr
    have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith
  have he (j : ℕ) : e j ∈ Icc (0:ℝ) 1 := ⟨le_of_lt (hepos j),hele j⟩
  have he0 : Tendsto e atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb := actual_boundary_integral_limit k alpha ha e he he0
  have hz : (fun j => IF03.boundaryIntegral k (shrunkCoefficient (k+1) k alpha (e j))) =
      fun _ : ℕ => (0 : ℂ) := by
    funext j
    exact hs (e j) (hepos j) (hele j)
  rw [hz] at hb
  exact tendsto_nhds_unique hb tendsto_const_nhds

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
