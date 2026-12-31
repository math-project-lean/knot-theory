import KnotHolonomy.ProofExecution20261113.OriginalPuncturedSphereAndItsPhysicalNormalCircleProjection
import KnotHolonomy.ProofExecution20261113.OriginalIntegralMonodromyIsOneOnEachPhysicalFillingCircle
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAdditivePeriod
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarMeridianIdentification
import KnotHolonomy.Topology.CircleFundamentalGroup

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function
open scoped Topology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ProofExecution20261113
open OriginalPuncturedSphereAndItsPhysicalNormalCircleProjection
open OriginalIntegralMonodromyIsOneOnEachPhysicalFillingCircle
set_option maxHeartbeats 15800000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeMeridianHasAnIntegralCharacterForEveryWhisker

theorem the_actual_one_turn_filling_supplies_a_single_integer_character_normalized_for_every_meridional_whisker :
  ∀ (K : Representative) (s : Circle),
    let X := ↥({K s}ᶜ : Set S3)
    let U : Set X := {x | x.val ∈ (tubeImageOpen K : Set S3)}
    let A : Set X := {x | x.val ∈ (complementOpen K : Set S3)}
    (∃ (x : ↥(actualIntersectionInU X U A)) (γ : Path x x) (r : ℝ),
      0 < r ∧ r < tubeRadius K ∧
      (∀ t, (γ t).val.val.val = (collarPositiveMeridian K t).val) ∧
      (∀ t, (γ t).val.val.val = tubeMap K (1, r • circleCoordinates (positiveLoop t))) ∧
      (γ.map (continuous_subtype_val : Continuous (fun p : ↥(actualIntersectionInU X U A) => p.val))).Homotopic
        (Path.refl x.val)) →
    let y := collarComplementCover K 0
    ∃ φ : FundamentalGroup (Complement K) y →* Multiplicative ℤ,
      (φ (FundamentalGroup.fromPath ⟦collarPositiveMeridian K⟧)).toAdd = 1 ∧
      ∀ p : (z : Complement K) → Path.Homotopic.Quotient y z,
        (φ (collarBasedPositiveMeridian K y p)).toAdd = 1 := by
  intro K s X U A hfill y
  obtain ⟨x, γ, r, hr, hrK, hγ, htube, hnull⟩ := hfill
  obtain ⟨hX, hU, hA, hcover, e, F, he, hF⟩ :=
    the_sphere_punctured_on_the_knot_has_its_actual_open_cover_and_an_oriented_normal_projection_of_the_overlap
      K s
  let : ContractibleSpace X := hX
  have heq (t : unitInterval) : (γ t).val.val = (e (collarPositiveMeridian K t)).val :=
    Subtype.ext ((hγ t).trans (he (collarPositiveMeridian K t)).symm)
  have hturn (t : unitInterval) : F (γ t) = positiveLoop t :=
    hF (γ t) (positiveLoop t) r hr hrK (htube t)
  obtain ⟨φ, hφ⟩ :=
    the_actual_loop_projecting_to_one_turn_and_bounding_in_the_other_open_set_has_an_integral_character_taking_value_one
      X U A hU hA hcover (Complement K) e y (collarPositiveMeridian K) x γ F heq hturn hnull
  refine ⟨φ, hφ, ?_⟩
  intro p
  let w : FundamentalGroup (Complement K) y := FundamentalGroup.fromPath (p y)
  let m : FundamentalGroup (Complement K) y :=
    FundamentalGroup.fromPath ⟦collarPositiveMeridian K⟧
  have hconj : collarBasedPositiveMeridian K y p = w⁻¹ * (m * w) := rfl
  have hsame : φ (collarBasedPositiveMeridian K y p) = φ m := by
    rw [hconj, map_mul φ, map_inv φ, map_mul φ, mul_left_comm, inv_mul_cancel, mul_one]
  exact (congrArg Multiplicative.toAdd hsame).trans hφ

end KnotHolonomy.ProofExecution20261113.OriginalNativeMeridianHasAnIntegralCharacterForEveryWhisker
