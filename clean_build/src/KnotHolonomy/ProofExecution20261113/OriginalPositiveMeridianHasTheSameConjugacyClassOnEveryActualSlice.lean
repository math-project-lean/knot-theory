import KnotHolonomy.FullContracts20261013.FloerConstruction
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridianConvention
import KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianHasTheSameConjugacyClassOnEveryActualSlice

theorem each_full_positive_circle_transport_is_conjugate_to_the_original_based_meridian :
  ∀ (K : Representative) (A : FlatConnection K)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (s : Circle) (r : ℝ) (hr : 0 < r) (hle : r ≤ collarBaseRadius K),
      let Φ := radialMeridianCircleMap K r hr (hle.trans_lt (collarBaseRadius_lt_tube K)) s
      let γ : C(ℝ, Complement K) :=
        ⟨fun t => Φ (Circle.exp (2 * Real.pi * t)),
          Φ.contMDiff.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))⟩
      let T := fun F : FlatConnection K =>
        complementFlatTransport K F.val.val F.val.property.1 F.val.property.2 F.property
          (Path.Homotopic.Quotient.mk (frameRealCurvePath γ))
      ∃ u : SU2, holonomy A b (collarBasedPositiveMeridian K b p) =
        u * T A * u⁻¹ := by
  intro K A b p s r hr hle Φ γ T
  obtain ⟨δ, hδ⟩ :=
    Task0505MeridionalRadialLongitude.coherent_based_radial_meridian K b p r hr hle s
  let η := (collarRadialWhisker K b p).trans (Path.Homotopic.Quotient.mk δ)
  let loop := positiveLoop.map Φ.contMDiff.continuous
  have h₀ : Φ 1 = γ 0 := congrArg (fun z => Φ z) positiveLoop.source.symm
  have h₁ : Φ 1 = γ 1 := congrArg (fun z => Φ z) positiveLoop.target.symm
  have hloop : loop = (frameRealCurvePath γ).cast h₀ h₁ := by
    apply Path.ext
    rfl
  let U := complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property η
  refine ⟨U⁻¹, ?_⟩
  rw [← hδ]
  change complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property
    ((η.trans (Path.Homotopic.Quotient.mk loop)).trans η.symm) = U⁻¹ * T A * (U⁻¹)⁻¹
  unfold complementFlatTransport
  rw [parallelFrameTransport_trans, parallelFrameTransport_trans, parallelFrameTransport_symm,
    hloop, Path.Homotopic.Quotient.mk_cast, parallelFrameTransport_cast]
  change U⁻¹ * (T A * U) = U⁻¹ * T A * (U⁻¹)⁻¹
  rw [inv_inv, mul_assoc]

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianHasTheSameConjugacyClassOnEveryActualSlice
