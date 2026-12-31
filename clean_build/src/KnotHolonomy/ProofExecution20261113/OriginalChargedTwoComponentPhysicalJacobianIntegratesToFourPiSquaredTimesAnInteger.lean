import KnotHolonomy.ProofExecution20261113.OriginalTwoSlitTargetHasTheExactVolumeAndEveryInteriorTestVanishesAtItsCuts
import KnotHolonomy.ProofExecution20261113.OriginalTwoSlitChoiceSeesTheWholePhysicalJacobianIncludingItsZeroLocus
import KnotHolonomy.ProofExecution20261113.OriginalPatchedConeFrameTransfersTheActualSignedJacobianToEveryOpenSubchart
import KnotHolonomy.ProofExecution20261113.OriginalFrameTransferInBothDirectionsPreservesEveryConullCoordinateSet
import KnotHolonomy.ProofExecution20261113.OriginalGlobalConeCoordinatesReadAllPhysicalDerivativesAndAdjugateFluxes
import KnotHolonomy.ProofExecution20261113.OriginalEveryInteriorTestHasZeroBoundaryUnderLocalSquareIntegrableMinorControl
import KnotHolonomy.ProofExecution20261113.OriginalOpenChartWithZeroBoundaryHasAnActualIntegerDegreeIntegral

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
open KnotHolonomy.ProofExecution20261113
open OriginalTwoSlitTargetHasTheExactVolumeAndEveryInteriorTestVanishesAtItsCuts
open OriginalTwoSlitChoiceSeesTheWholePhysicalJacobianIncludingItsZeroLocus
open OriginalPatchedConeFrameTransfersTheActualSignedJacobianToEveryOpenSubchart
open OriginalFrameTransferInBothDirectionsPreservesEveryConullCoordinateSet
open OriginalGlobalConeCoordinatesReadAllPhysicalDerivativesAndAdjugateFluxes
open OriginalEveryInteriorTestHasZeroBoundaryUnderLocalSquareIntegrableMinorControl
open OriginalOpenChartWithZeroBoundaryHasAnActualIntegerDegreeIntegral
set_option maxHeartbeats 36700000
set_option maxRecDepth 25300
set_option synthInstance.maxHeartbeats 1300000

namespace KnotHolonomy.ProofExecution20261113.OriginalChargedTwoComponentPhysicalJacobianIntegratesToFourPiSquaredTimesAnInteger

theorem the_actual_integrable_charged_three_row_jacobian_with_square_integrable_minor_control_has_total_integral_four_pi_squared_times_an_integer :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let e := patchedConeFrame K (ν : ℝ) 1
    ∀ (a b h : Complement K → ℂ) (s : Complement K → Fin 3 → ℝ)
      (w r : Complement K → Fin 3 → ℂ) (Q : Complement K → ℝ),
      let P := fun p => Matrix.of fun (i j : Fin 3) =>
        ![s p j, (w p j).re, (w p j).im] i
      let E := fun p => -2 * (ν : ℝ) * (P p).det
      (ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ a ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h ∧
      (∀ p, Complex.normSq (a p) + Complex.normSq (b p) = 1 ∧ ‖h p‖ = 1) ∧
      (∀ p j, mvfderiv (𝓡 3) a p (e p j) =
        -Complex.I * (s p j : ℂ) * a p + w p j * star (b p)) ∧
      (∀ p j, mvfderiv (𝓡 3) b p (e p j) + 2 * r p j * b p =
        -Complex.I * (s p j : ℂ) * b p - w p j * star (a p)) ∧
      (∀ p j, mvfderiv (𝓡 3) h p (e p j) = 2 * (ν : ℂ) * r p j * h p) ∧
      MemLp Q 2 μ ∧ (∀ p i j, |(P p).adjugate i j| ≤ |Q p|) ∧ Integrable E μ) →
      ∃ n : ℤ, (∫ p, E p ∂μ) = (n : ℝ) * (4 * Real.pi ^ 2) := by
  intro K ν hν μ e a b h s w r Q P E hdata
  obtain ⟨ha, hb, hh, hn, da, db, dh, hQ, hP, hE⟩ := hdata
  have hν' : 0 < ν := by exact_mod_cast hν
  let X := complementCoordinates K 1
  let U : Set R3 := complementCoordinateOpen K 1
  let M := fun p => (nativeFrameCoordinateRows K 1 p (e p)).transpose
  let col : Complement K → Fin 3 → R3 := fun p j i => M p i j
  let a' := complementCoordinateExtension K 1 a
  let b' := complementCoordinateExtension K 1 b
  let h' := complementCoordinateExtension K 1 h
  have hU : IsOpen U := (complementCoordinateOpen K 1).isOpen
  have hext :=
    (the_actual_coordinate_extensions_read_the_physical_columns_and_the_entire_adjugate_flux_in_the_positive_frame
      K (ν : ℝ)).1
  obtain ⟨ca, ea⟩ := hext a ha
  obtain ⟨cb, eb⟩ := hext b hb
  obtain ⟨ch, eh⟩ := hext h hh
  have va (p : Complement K) : a' (X p) = a p := (ea p).1
  have vb (p : Complement K) : b' (X p) = b p := (eb p).1
  have vh (p : Complement K) : h' (X p) = h p := (eh p).1
  have hn' : ∀ x ∈ U, Complex.normSq (a' x) + Complex.normSq (b' x) = 1 ∧ ‖h' x‖ = 1 := by
    intro x hx
    obtain ⟨p, hp⟩ := (complementCoordinateDiffeomorph K 1).surjective ⟨x, hx⟩
    have he : X p = x := congrArg Subtype.val hp
    rw [← he, va, vb, vh]
    exact hn p
  have da' (p : Complement K) (j : Fin 3) :
      fderiv ℝ a' (X p) (col p j) =
        -Complex.I * (s p j : ℂ) * a' (X p) + w p j * star (b' (X p)) := by
    rw [va, vb]
    exact ((ea p).2 j).trans (da p j)
  have db' (p : Complement K) (j : Fin 3) :
      fderiv ℝ b' (X p) (col p j) + 2 * r p j * b' (X p) =
        -Complex.I * (s p j : ℂ) * b' (X p) - w p j * star (a' (X p)) := by
    have he : fderiv ℝ b' (X p) (col p j) = mvfderiv (𝓡 3) b p (e p j) := (eb p).2 j
    rw [he, va, vb]
    exact db p j
  have dh' (p : Complement K) (j : Fin 3) :
      fderiv ℝ h' (X p) (col p j) = 2 * (ν : ℂ) * r p j * h' (X p) := by
    rw [vh]
    exact ((eh p).2 j).trans (dh p j)
  obtain ⟨κ, η, hκ, hη, hF, hcontrol, hoff⟩ :=
    the_same_two_unit_rotations_capture_the_whole_charged_jacobian_with_uniform_minor_control_and_almost_everywhere_zero_outside
      ν U a' b' h' hν' hU ca cb ch hn'
  let F : R3 → R3 := fun y =>
    ![Complex.normSq (a' y), Complex.arg (κ * a' y), Complex.arg (η * h' y * b' y ^ ν)]
  let W : Set R3 := {x | x ∈ U ∧ κ * a' x ∈ Complex.slitPlane ∧
    η * h' x * b' x ^ ν ∈ Complex.slitPlane}
  let V : Set R3 := {y | y 0 ∈ Ioo (0 : ℝ) 1 ∧
    y 1 ∈ Ioo (-Real.pi) Real.pi ∧ y 2 ∈ Ioo (-Real.pi) Real.pi}
  obtain ⟨hV, hconv, hne, hfin, hvol, hbox⟩ :=
    the_true_open_angle_box_has_volume_four_pi_squared_and_each_compact_interior_test_vanishes_locally_across_the_actual_slits
  obtain ⟨hW, hWU, hmaps, htest⟩ :=
    hbox ν U a' b' h' κ η hν' hU ca.continuousOn cb.continuousOn ch.continuousOn hκ hη hn'
  let J := fun x => (fderiv ℝ F x).det
  let A := fun p => Matrix.of fun (i j : Fin 3) => fderiv ℝ F (X p) (col p j) i
  obtain ⟨hdet, hzero⟩ :=
    all_true_interior_test_derivatives_have_zero_integral_when_the_physical_minors_are_square_controlled_only_on_the_support
      K (ν : ℝ) hν W F hW hWU hF
  have hinside (p : Complement K) (hp : X p ∈ W) : E p = J (X p) * (M p).det := by
    obtain ⟨_, _, hrow⟩ := hcontrol 1 one_pos
    have he : (A p).det = E p :=
      (hrow (X p) hp (col p) (s p) (w p) (r p) (da' p) (db' p) (dh' p)).1
    exact he.symm.trans (hdet p)
  have htransfer :=
    the_true_open_subchart_transfer_preserves_integrability_both_ways_and_every_almost_everywhere_coordinate_identity
      K (ν : ℝ) hν
  have hoff' := htransfer.2.2.2 _ hoff
  have hae : ∀ᵐ p ∂μ, (X p ∈ W → E p = J (X p) * (M p).det) ∧
      (X p ∉ W → E p = 0) := by
    filter_upwards [hoff'] with p hp
    refine ⟨hinside p, fun hpW => ?_⟩
    have he : (P p).det = 0 :=
      hp hpW (col p) (s p) (w p) (r p) (da' p) (db' p) (dh' p)
    change -2 * (ν : ℝ) * (P p).det = 0
    rw [he, mul_zero]
  have hframe :=
    the_positive_physical_frame_transfers_every_integrable_signed_density_to_its_true_open_euclidean_subdomain_with_the_exact_jacobian
      K (ν : ℝ) hν
  obtain ⟨hJ, hint⟩ := hframe.2.2 W J E hW hWU hE hae
  have hboundary : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ v : R3, (∫ x in W, J x * fderiv ℝ φ (F x) v) = 0 := by
    intro φ hφ hc hs
    obtain ⟨hcut, δ, hδ, hstrip⟩ := htest φ hc hs
    obtain ⟨C, hC, hrow⟩ := hcontrol δ hδ
    refine hzero hJ φ hφ hc hcut Q C hQ hC ?_
    intro p hp hval
    obtain ⟨hl, hr⟩ := hstrip (X p) hp hval
    exact (hrow (X p) hp (col p) (s p) (w p) (r p) (da' p) (db' p) (dh' p)).2
      hl hr |Q p| (abs_nonneg _) (hP p)
  obtain ⟨n, hdeg⟩ :=
    the_signed_jacobian_integral_on_an_arbitrary_open_domain_is_an_integer_times_the_volume_of_the_convex_target_when_the_boundary_term_vanishes
      W F hW hF hJ V hV hmaps hconv hne hfin hboundary
  refine ⟨n, hint.symm.trans (hdeg.trans ?_)⟩
  exact congrArg (fun t : ℝ => (n : ℝ) * t) hvol

end KnotHolonomy.ProofExecution20261113.OriginalChargedTwoComponentPhysicalJacobianIntegratesToFourPiSquaredTimesAnInteger
