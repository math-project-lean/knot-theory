import KnotHolonomy.ProofExecution20261113.OriginalDiagonalFlatHolonomyGivesAGlobalUnitPhaseForTheOffDiagonalPower
import KnotHolonomy.ProofExecution20261113.OriginalGenericBoundaryReferenceExistsOnEveryKnot
import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000

open KnotHolonomy.Family.KnotComplementPathConnected
open Filter
set_option maxHeartbeats 18400000
set_option maxRecDepth 13800
set_option synthInstance.maxHeartbeats 940000
open KnotHolonomy.ProofExecution20261113
open OriginalDiagonalFlatHolonomyGivesAGlobalUnitPhaseForTheOffDiagonalPower
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization

namespace KnotHolonomy.ProofExecution20261113.OriginalAnyKnotHasADiagonalComparisonAndAUnitCorrectionAtEachIntegralCover

theorem the_actual_diagonal_anchor_and_unit_phase_exist_together_on_the_original_complement_at_every_compatible_frequency :
  ∀ (K : Representative) (ν ell : ℕ) (freq : ℝ), 0 < ν → (ν : ℝ) * freq = (ell : ℝ) →
    ∃ A : FlatConnection K, (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
        ∃ a : ℝ, A.val.val p v = a • BoundaryModel.generator) ∧
      (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧
        0 < r ∧ r ≤ innerRadius K ∧ NativeCollarNormalForm K A.val.val freq β r) ∧
      ∃ h : Complement K → ℂ,
        ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h ∧ (∀ p, ‖h p‖ = 1) ∧
        ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
          mvfderiv (𝓡 3) h p v =
            2 * (ν : ℂ) * A.val.val p v 0 0 * h p := by
  intro K ν ell freq hν hfreq
  obtain ⟨φ,_,href⟩ :=
    (every_representative_has_the_original_generic_flat_diagonal_reference_and_one_character_for_all_frequencies
      K).1
  obtain ⟨A,hhol,_,hdiag,_,hcollar⟩ := href freq
  refine ⟨A,hdiag,hcollar,?_⟩
  have hpow (θ : ℝ) (n : ℕ) :
      KnotHolonomy.Family.SU2Characters.meridian θ ^ n =
        KnotHolonomy.Family.SU2Characters.meridian ((n : ℝ) * θ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, meridian_add]
  have hperiod : KnotHolonomy.Family.SU2Characters.meridian (2 * Real.pi) = 1 := by
    have hp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    have hn : Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, hp, inv_one]
    apply Subtype.ext
    change KnotHolonomy.Family.SU2Characters.meridianMatrix (2 * Real.pi) = (1 : Matrix2)
    rw [KnotHolonomy.Family.SU2Characters.meridianMatrix_exponential, hp, hn]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have htorsion : KnotHolonomy.Family.SU2Characters.meridian (freq * (2 * Real.pi)) ^ ν = 1 := by
    rw [hpow, ← mul_assoc, hfreq, ← hpow, hperiod, one_pow]
  apply the_actual_diagonal_connection_with_finite_holonomy_has_a_global_smooth_unit_phase_with_twice_the_positive_longitudinal_derivative
    K ν A (collarComplementCover K 0) hν hdiag
  intro γ
  rw [hhol, MonoidHom.comp_apply]
  change (KnotHolonomy.Family.SU2Characters.meridian (freq * (2 * Real.pi)) ^ (φ γ).toAdd) ^ ν = 1
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, htorsion, one_zpow]

end KnotHolonomy.ProofExecution20261113.OriginalAnyKnotHasADiagonalComparisonAndAUnitCorrectionAtEachIntegralCover
