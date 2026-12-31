import KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffFluxAgainstAnySquareIntegrableControlVanishes
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalFluxOfTheCutoffTestHasExactlyOneMinorTerm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold
open scoped _root_.Topology ContDiff Manifold Matrix BigOperators ENNReal NNReal
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17200000
set_option synthInstance.maxHeartbeats 660000
set_option maxRecDepth 13000
open KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
set_option maxHeartbeats 22800000
open KnotHolonomy.ProofExecution20261113
open OriginalNativeCutoffFluxAgainstAnySquareIntegrableControlVanishes
open OriginalPhysicalFluxOfTheCutoffTestHasExactlyOneMinorTerm
set_option maxHeartbeats 28200000
set_option maxRecDepth 16000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryInteriorTestHasZeroBoundaryUnderLocalSquareIntegrableMinorControl

private theorem compactBound {Y : Type*} [NormedAddCommGroup Y]
    (f : R3 → Y) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖f z‖ ≤ B := by
  obtain ⟨B, hB⟩ := hc.isCompact.bddAbove_image hf.norm.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (show ‖f z‖ ≤ B from hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have he : f z = 0 := by
    by_contra hn
    exact hz (subset_closure (show z ∈ support f from hn))
  rw [he, norm_zero]
  exact le_max_right _ _

private theorem sumThreeBound (u : Fin 3 → ℝ) (B : ℝ) (hu : ∀ i, |u i| ≤ B) :
    |∑ i, u i| ≤ 3 * B := by
  refine (Finset.abs_sum_le_sum_abs u Finset.univ).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, B := Finset.sum_le_sum (fun i _ => hu i)
    _ = _ := by simp

private theorem minorFluxBound (A : Matrix (Fin 3) (Fin 3) ℝ) (v d : R3)
    (a B C q T : ℝ) (ha : |a| ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hA : ∀ i j, |A i j| ≤ C * |q|) (hd : ∀ j, |d j| ≤ T) :
    |a * ∑ j, d j * (A.mulVec v) j| ≤ 9 * B * C * ‖v‖ * T * |q| := by
  have hB := (abs_nonneg a).trans ha
  have hrow (j : Fin 3) : |(A.mulVec v) j| ≤ 3 * (C * |q| * ‖v‖) := by
    change |∑ k, A j k * v k| ≤ _
    apply sumThreeBound
    intro k
    rw [abs_mul]
    exact mul_le_mul (hA j k) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v k)
      (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))
  have hsum : |∑ j, d j * (A.mulVec v) j| ≤ 3 * (T * (3 * (C * |q| * ‖v‖))) := by
    apply sumThreeBound
    intro j
    rw [abs_mul]
    exact mul_le_mul (hd j) (hrow j) (abs_nonneg _) hT
  rw [abs_mul]
  exact (mul_le_mul ha hsum (abs_nonneg _) hB).trans (by apply le_of_eq; ring)

theorem all_true_interior_test_derivatives_have_zero_integral_when_the_physical_minors_are_square_controlled_only_on_the_support :
  ∀ (K : Representative) (ν : ℝ), 0 < ν →
    let μ := patchedConeMeasure K ν
    let X := complementCoordinates K 1
    let U : Set R3 := complementCoordinateOpen K 1
    let e := patchedConeFrame K ν 1
    let M := fun p => (nativeFrameCoordinateRows K 1 p (e p)).transpose
    ∀ (W : Set R3) (F : R3 → R3), IsOpen W → W ⊆ U → ContDiffOn ℝ ∞ F W →
      let J := fun x => (fderiv ℝ F x).det
      let A := fun p => Matrix.of fun (i j : Fin 3) =>
        fderiv ℝ F (X p) (fun k => M p k j) i
      (∀ p, (A p).det = J (X p) * (M p).det) ∧
      (IntegrableOn J W →
        ∀ (φ : R3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∀ x ∈ U, x ∉ W → ∀ᶠ y in 𝓝 x, y ∈ W → φ (F y) = 0) →
          ∀ (Q : Complement K → ℝ) (C : ℝ), MemLp Q 2 μ → 0 ≤ C →
            (∀ p, X p ∈ W → φ (F (X p)) ≠ 0 →
              ∀ i j, |(A p).adjugate i j| ≤ C * |Q p|) →
            ∀ v : R3, (∫ x in W, J x * fderiv ℝ φ (F x) v) = 0) := by
  intro K ν hν μ X U e M W F hW hWU hF J A
  obtain ⟨hdet, hpush⟩ :=
    the_physical_jacobian_and_test_integrals_are_exact_and_the_cutoff_flux_is_the_single_physical_adjugate_error
      K ν hν W F hW hWU hF
  refine ⟨hdet, ?_⟩
  intro hJ φ hφ hc hzero Q C hQ hC hminor v
  let g := fun x => J x * fderiv ℝ φ (F x) v
  let G := fun p => W.indicator g (X p) * (M p).det
  have hd := hφ.continuous_fderiv (by simp)
  obtain ⟨D, _, hD⟩ := compactBound (fderiv ℝ φ) hd (hc.fderiv ℝ)
  have hg : IntegrableOn g W := by
    have hcont : ContinuousOn (fun x => fderiv ℝ φ (F x) v) W :=
      (hd.clm_apply continuous_const).comp_continuousOn hF.continuousOn
    have hj : Integrable J (volume.restrict W) := hJ
    refine hj.mul_bdd (c := D * ‖v‖) (hcont.aestronglyMeasurable hW.measurableSet) ?_
    filter_upwards with x
    exact ((fderiv ℝ φ (F x)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hD (F x)) (norm_nonneg _))
  obtain ⟨htransfer, hflux⟩ := hpush φ hφ hzero v
  obtain ⟨hG, hread⟩ := htransfer hg
  obtain ⟨B, hB, hb⟩ := compactBound φ hφ.continuous hc
  obtain ⟨hcut, hvanish⟩ :=
    the_true_cutoff_differential_is_small_and_any_integrable_density_with_only_a_square_integrable_flux_error_has_zero_total_integral
      K ν hν
  refine hread.trans (hvanish G Q (9 * B * C * ‖v‖) hG hQ (by positivity) ?_)
  filter_upwards [hcut] with L hL
  obtain ⟨H, hH, hz, he⟩ := hflux (nativeCutoff K L) hL.1 hL.2.1
  refine ⟨H, hH, hz, ?_⟩
  intro p
  by_cases hp : X p ∈ W
  · rw [(he p).2 hp]
    by_cases hval : φ (F (X p)) = 0
    · rw [hval, zero_mul, abs_zero]
      positivity
    have hφp : |φ (F (X p))| ≤ B := by
      simpa only [Real.norm_eq_abs] using hb (F (X p))
    exact minorFluxBound (A p).adjugate v
      (fun j => mvfderiv (𝓡 3) (nativeCutoff K L) p (e p j))
      (φ (F (X p))) B C (Q p) (Real.sqrt (nativeEnergy K ν 1 L p))
      hφp hC (Real.sqrt_nonneg _) (hminor p hp hval) (hL.2.2 p)
  · rw [(he p).1 hp, abs_zero]
    positivity

end KnotHolonomy.ProofExecution20261113.OriginalEveryInteriorTestHasZeroBoundaryUnderLocalSquareIntegrableMinorControl
