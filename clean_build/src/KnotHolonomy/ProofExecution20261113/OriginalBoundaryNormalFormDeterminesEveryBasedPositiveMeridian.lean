import KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianHasTheSameConjugacyClassOnEveryActualSlice
import KnotHolonomy.ProofExecution20261113.OriginalFlatBoundaryModelsHaveTheActualPositiveMeridianOnTheirOwnCollar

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
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.ProofExecution20261020
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 13500000
open KnotHolonomy.ProofExecution20261113
open OriginalPositiveMeridianHasTheSameConjugacyClassOnEveryActualSlice
open OriginalFlatBoundaryModelsHaveTheActualPositiveMeridianOnTheirOwnCollar
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
set_option maxHeartbeats 16800000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNormalFormDeterminesEveryBasedPositiveMeridian

theorem the_actual_boundary_normal_form_forces_the_prescribed_deck_holonomy_up_to_conjugation_at_every_basepoint :
  ∀ (K : Representative) (ν ell : ℕ) (freq : ℝ), 0 < (ν : ℝ) → (ν : ℝ) * freq = (ell : ℝ) →
    ∀ A : FlatConnection K, BoundaryModel.NormalForm K ν ell A.val →
    ∀ (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x),
      ∃ u : SU2, holonomy A b (collarBasedPositiveMeridian K b p) =
        u * deckHolonomy freq 0 (Multiplicative.ofAdd (1, 0)) * u⁻¹ := by
  intro K ν ell freq hν hfreq A hnormal b p
  have hν' : ν ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hν
    exact lt_irrefl _ hν
  obtain ⟨radius,hpos,_,hcollar⟩ :=
    the_native_normal_form_forces_the_actual_positive_meridian_on_the_full_permitted_subcollar
      K ν ell hν' freq hfreq A.val A.property hnormal
  let r := min (radius / 2) (collarBaseRadius K)
  have hr : 0 < r := lt_min (half_pos hpos) (collarBaseRadius_pos K)
  have hle : r ≤ collarBaseRadius K := min_le_right _ _
  have hrR : r < tubeRadius K := hle.trans_lt (collarBaseRadius_lt_tube K)
  have hradius : r < radius := (min_le_left _ _).trans_lt (half_lt_self hpos)
  let Φ := radialMeridianCircleMap K r hr hrR 1
  let γ : C(ℝ, Complement K) :=
    ⟨fun t => Φ (Circle.exp (2 * Real.pi * t)),
      Φ.contMDiff.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))⟩
  have hcurve : γ = positiveMeridianRealCurve K r hr hrR 1 := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    exact (meridianCurve_actual K r hr hrR 1 t).symm
  let T := fun η : C(ℝ, Complement K) =>
    complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property
      (Path.Homotopic.Quotient.mk (frameRealCurvePath η))
  have hdeck := (hcollar r hr hrR hradius 1).2
  change parallelFrameTransport _ _ _ _ _
    (Path.Homotopic.Quotient.mk ((frameRealCurvePath
      (positiveMeridianRealCurve K r hr hrR 1)).cast rfl (meridianCurve_isLoop K r hr hrR 1).symm)) = _
    at hdeck
  rw [Path.Homotopic.Quotient.mk_cast, parallelFrameTransport_cast] at hdeck
  have hT : T γ = deckHolonomy freq 0 (Multiplicative.ofAdd (1, 0)) := by
    rw [hcurve]
    exact hdeck
  obtain ⟨u,hu⟩ :=
    each_full_positive_circle_transport_is_conjugate_to_the_original_based_meridian K A b p 1 r hr hle
  refine ⟨u, ?_⟩
  rw [← hT]
  exact hu

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNormalFormDeterminesEveryBasedPositiveMeridian
