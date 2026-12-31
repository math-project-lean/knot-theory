import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombDifferentialProducts
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakHarmonicLpUniqueness

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombUniqueness

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B376:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5bdae4e88085_B376_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B376" then
    IO.FS.withFile "B376_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev μ : Measure E4 := volume

private abbrev directional (w : E4 → ℝ) (k : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ w x (basis k)

private abbrev scalarLaplacian (w : E4 → ℝ) (x : E4) : ℝ :=
  ∑ k : Fin 4, directional (directional w k) k x

private theorem scalarLaplacian_as_sum (w : E4 → ℝ) :
    scalarLaplacian w = ∑ k : Fin 4, directional (directional w k) k := by
  funext x
  simp only [scalarLaplacian, Finset.sum_apply]

private theorem directional_smooth {w : E4 → ℝ} (h : ContDiff ℝ ∞ w) (k : Fin 4) :
    ContDiff ℝ ∞ (directional w k) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis k)).contDiff.comp (h.fderiv_right (by simp))

private theorem scalarLaplacian_smooth {w : E4 → ℝ} (h : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (scalarLaplacian w) := by
  change ContDiff ℝ ∞ (fun x => ∑ k : Fin 4, directional (directional w k) k x)
  exact ContDiff.sum (s := Finset.univ) fun k _ => directional_smooth (directional_smooth h k) k

private theorem scalarLaplacian_compact {w : E4 → ℝ} (h : HasCompactSupport w) :
    HasCompactSupport (scalarLaplacian w) := by
  rw [scalarLaplacian_as_sum]
  exact HasCompactSupport.finset_sum fun k _ =>
    HasCompactSupport.fderiv_apply ℝ (HasCompactSupport.fderiv_apply ℝ h (basis k)) (basis k)

private theorem directional_zero (k : Fin 4) : directional (0 : E4 → ℝ) k = (0 : E4 → ℝ) := by
  funext x
  change fderiv ℝ (fun _ : E4 => (0 : ℝ)) x (basis k) = 0
  simp

private theorem scalarLaplacian_zero (x : E4) : scalarLaplacian (0 : E4 → ℝ) x = 0 := by
  unfold scalarLaplacian
  apply Finset.sum_eq_zero
  intro k _
  calc
    directional (directional 0 k) k x = directional (0 : E4 → ℝ) k x :=
      congrFun (congrArg (fun z : E4 → ℝ => directional z k) (directional_zero k)) x
    _ = 0 := congrFun (directional_zero k) x

private abbrev singleTest (i : Fin 4) (φ : E4 → ℝ) (j : Fin 4) : E4 → ℝ :=
  if j = i then φ else 0

private theorem singleTest_smooth {i : Fin 4} {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (j : Fin 4) : ContDiff ℝ ∞ (singleTest i φ j) := by
  by_cases hj : j = i
  · simpa only [singleTest, ite_eq_left hj] using hφ
  · rw [singleTest, ite_eq_right hj]
    change ContDiff ℝ ∞ (fun _ : E4 => (0 : ℝ))
    exact contDiff_const

private theorem singleTest_compact {i : Fin 4} {φ : E4 → ℝ} (hφ : HasCompactSupport φ)
    (j : Fin 4) : HasCompactSupport (singleTest i φ j) := by
  by_cases hj : j = i
  · simpa only [singleTest, ite_eq_left hj] using hφ
  · simpa only [singleTest, ite_eq_right hj] using
      (HasCompactSupport.zero : HasCompactSupport (0 : E4 → ℝ))

private theorem scalarLaplacian_singleTest (i j : Fin 4) (φ : E4 → ℝ) (x : E4) :
    scalarLaplacian (singleTest i φ j) x = if j = i then scalarLaplacian φ x else 0 := by
  by_cases hj : j = i
  · simp only [singleTest, ite_eq_left hj]
  · simp only [singleTest, ite_eq_right hj, scalarLaplacian_zero]

run_cmd recordBoundary "EXACT_SINGLE_COMPONENT_TEST_AND_COMPACT_LAPLACIAN_END"

set_option linter.unusedVariables false in
theorem original_flat_coulomb_distribution_operator_injective :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      let Δ := fun (w : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
        ∑ k : Fin 4, D (D (w i) k) k x;
      let L := fun (w : Fin 4 → E4 → ℝ) (a : Fin 4) (x : E4) =>
        ∑ k : Fin 4, ∑ i : Fin 4, A k a i * D (w i) k x;
      let R := fun (w : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
        ∑ k : Fin 4, ∑ a : Fin 4, A k a i * D (w a) k x;
      ∀ (p : ℝ), 1 < p → ∀ u v : Fin 4 → E4 → ℝ,
        (∀ i : Fin 4, MemLp (u i) (ENNReal.ofReal p) μ ∧ MemLp (v i) (ENNReal.ofReal p) μ) →
        (∀ ψ : Fin 4 → E4 → ℝ,
          (∀ a : Fin 4, ContDiff ℝ ∞ (ψ a)) → (∀ a : Fin 4, HasCompactSupport (ψ a)) →
          (∫ x : E4, ∑ i : Fin 4, u i x * R ψ i x ∂μ) =
            (∫ x : E4, ∑ i : Fin 4, v i x * R ψ i x ∂μ)) →
        ∀ i : Fin 4, u i =ᵐ[μ] v i := by
  intro μ S A D Δ L R p hp u v hMem hWeak i
  have hpE : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_le_ofReal hp.le)
  have hU := (hMem i).1
  have hV := (hMem i).2
  have hULoc := hU.locallyIntegrable hpE
  have hVLoc := hV.locallyIntegrable hpE
  have hComponent (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      (∫ x : E4, u i x * scalarLaplacian φ x ∂μ) =
        ∫ x : E4, v i x * scalarLaplacian φ x ∂μ := by
    let β := singleTest i φ
    have hβs (j : Fin 4) : ContDiff ℝ ∞ (β j) := singleTest_smooth hφ j
    have hβc (j : Fin 4) : HasCompactSupport (β j) := singleTest_compact hφc j
    have hNormal :=
      KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombDifferentialProducts.original_flat_coulomb_differential_normal_products
        β hβs
    have hLs (a : Fin 4) : ContDiff ℝ ∞ (L β a) := (hNormal.1 a).1
    have hLc (a : Fin 4) : HasCompactSupport (L β a) := (hNormal.2.2 hβc a).1
    have hRL (j : Fin 4) (x : E4) :
        R (L β) j x = if j = i then scalarLaplacian φ x else 0 := by
      exact ((hNormal.2.1 j x).1).trans (scalarLaplacian_singleTest i j φ x)
    have hSum (w : Fin 4 → E4 → ℝ) (x : E4) :
        (∑ j : Fin 4, w j x * R (L β) j x) = w i x * scalarLaplacian φ x := by
      simp [hRL, mul_ite]
    simpa only [hSum u, hSum v] using hWeak (L β) hLs hLc
  let h := fun x : E4 => u i x - v i x
  have hh : MemLp h (ENNReal.ofReal p) μ := hU.sub hV
  have hHarmonic (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      Integrable (fun x : E4 => h x * scalarLaplacian φ x) μ ∧
        (∫ x : E4, h x * scalarLaplacian φ x ∂μ) = 0 := by
    have hDs := (scalarLaplacian_smooth hφ).continuous
    have hDc := scalarLaplacian_compact hφc
    have hIntU : Integrable (fun x : E4 => u i x * scalarLaplacian φ x) μ :=
      hULoc.integrable_smul_right_of_hasCompactSupport hDs hDc
    have hIntV : Integrable (fun x : E4 => v i x * scalarLaplacian φ x) μ :=
      hVLoc.integrable_smul_right_of_hasCompactSupport hDs hDc
    constructor
    · simp only [h, sub_mul]
      exact hIntU.sub hIntV
    · simp only [h, sub_mul]
      rw [integral_sub hIntU hIntV, hComponent φ hφ hφc, sub_self]
  have hZero :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateWeakHarmonicLpUniqueness.original_four_coordinate_weak_harmonic_lp_vanishes
      p hp h hh hHarmonic
  filter_upwards [hZero] with x hx
  exact sub_eq_zero.mp hx

run_cmd recordBoundary "ORIGINAL_COMPONENTWISE_WEAK_COULOMB_INJECTIVITY_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombUniqueness

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
