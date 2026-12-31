import KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianBoundsInsideThePuncturedOpenTube
import KnotHolonomy.ProofExecution20261113.OriginalNativeMeridianHasAnIntegralCharacterForEveryWhisker
import KnotHolonomy.ProofExecution20261113.OriginalIntegerMeridianGivesOneDiagonalReferenceForEveryCompatibleCover
import KnotHolonomy.Family.KnotComplementPathConnected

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
open KnotHolonomy.ProofExecution20261113
open OriginalPositiveMeridianBoundsInsideThePuncturedOpenTube
open OriginalNativeMeridianHasAnIntegralCharacterForEveryWhisker
open OriginalIntegerMeridianGivesOneDiagonalReferenceForEveryCompatibleCover
open KnotHolonomy.Family.KnotComplementPathConnected
set_option maxHeartbeats 19400000

namespace KnotHolonomy.ProofExecution20261113.OriginalGenericBoundaryReferenceExistsOnEveryKnot

theorem every_representative_has_the_original_generic_flat_diagonal_reference_and_one_character_for_all_frequencies :
  ∀ K : Representative,
    (let y := collarComplementCover K 0
     ∃ φ : FundamentalGroup (Complement K) y →* Multiplicative ℤ,
       (∀ p : (z : Complement K) → Path.Homotopic.Quotient y z,
        (φ (collarBasedPositiveMeridian K y p)).toAdd = 1) ∧
       ∀ freq : ℝ, ∃ A : FlatConnection K,
        holonomy A y = (integerMeridianPower (freq * (2 * Real.pi))).comp φ ∧
        IsFlat A.val ∧
      (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
        ∃ a : ℝ, A.val.val p v = a • BoundaryModel.generator) ∧
      (∀ ν ell : ℕ, (ν : ℝ) * freq = (ell : ℝ) → BoundaryModel.NormalForm K ν ell A.val) ∧
        ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius K ∧ NativeCollarNormalForm K A.val.val freq β r) ∧
    (∀ (omega : ℚ), 0 < (omega : ℝ) → (omega : ℝ) < 1/4 →
      ∀ (nu ell : ℕ), 0 < nu → (nu : ℝ) * (omega : ℝ) = (ell : ℝ) →
        ∃ A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K,
          IsFlat A ∧
          (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
            ∃ a : ℝ, A.val p v = a • BoundaryModel.generator) ∧
          BoundaryModel.NormalForm K nu ell A) := by
  intro K
  let y := collarComplementCover K 0
  let s := Circle.exp Real.pi
  have hs : s ≠ 1 := Circle.exp_pi_ne_one
  have hfill :=
    the_native_positive_meridian_lifts_to_the_actual_overlap_and_bounds_in_the_opposite_punctured_tube
      K s hs
  obtain ⟨φ,_,hφ⟩ :=
    the_actual_one_turn_filling_supplies_a_single_integer_character_normalized_for_every_meridional_whisker
      K s hfill
  let _ : PathConnectedSpace (Complement K) := complement_pathConnected K
  let p : (z : Complement K) → Path.Homotopic.Quotient y z :=
    fun z => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y z)
  have href :=
    the_original_integer_meridian_supplies_a_flat_diagonal_reference_with_all_periods_and_all_compatible_normal_forms
      K y p φ (hφ p)
  refine ⟨⟨φ,hφ,href⟩,?_⟩
  intro omega _ _ nu ell _ hcompat
  obtain ⟨A,_,hflat,hdiag,hnormal,_⟩ := href (omega : ℝ)
  exact ⟨A.val,hflat,hdiag,hnormal nu ell hcompat⟩

end KnotHolonomy.ProofExecution20261113.OriginalGenericBoundaryReferenceExistsOnEveryKnot
