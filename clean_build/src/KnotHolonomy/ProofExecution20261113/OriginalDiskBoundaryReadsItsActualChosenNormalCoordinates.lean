import KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriodIndependent
import KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
import KnotHolonomy.Family.KnotTubeMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
set_option maxHeartbeats 24200000

open KnotHolonomy.ProofExecution20261113
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open MeasureTheory OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261020
open scoped ENNReal NNReal InnerProductSpace
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 26700000
set_option synthInstance.maxHeartbeats 1240000
open KnotHolonomy.ProofExecution20261113
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
set_option maxHeartbeats 34700000
set_option maxRecDepth 19000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
set_option maxHeartbeats 28400000

open Bundle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalSameTwoEndBoundaryRetainsItsExactRealOutputRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass
open DoubleTwistCanonicalPeripheral DoubleTwistCutMeridians KnotFramingCorrection
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveClass)
open scoped unitInterval

open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriodIndependent
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskBoundaryReadsItsActualChosenNormalCoordinates

universe u

section ActualBoundaryCore
open Set Function Filter _root_.KnotHolonomy.Topology Manifold
open scoped ContDiff InnerProductSpace Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType (Representative)
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Manifold
open KnotHolonomy.Family.KnotNormalFrame (ambientPosition angularTangent unitNormal_contMDiff)
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM normalDirections
  normalDirections_mem normalDirections_surjective_normal normalPlane_mem_iff secondNormal_contMDiff)

private theorem cp_mem (z:Circle) : KnotHolonomy.Dots.SharedGeometry.circlePoint z∈KnotHolonomy.Dots.SharedGeometry.closedD2 := by
  simp [KnotHolonomy.Dots.SharedGeometry.closedD2,Metric.mem_closedBall,dist_zero_right]

/-- The original collared immersion's derivative sends the actual radial
source vector to the literal actual knot ambient position at its boundary.
The derivative is the true ambient derivative; the equation is obtained
from the within-Icc collar including the one-sided endpoint. -/
private theorem radial_derivative {K:KnotHolonomy.Unknotting.KnotType.Representative} (d:KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K) (z:Circle) :
    fderiv ℝ d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z) (KnotHolonomy.Dots.SharedGeometry.circlePoint z)=KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z := by
  let C : ℝ→KnotHolonomy.Dots.SharedGeometry.E2 := fun r=>r • KnotHolonomy.Dots.SharedGeometry.circlePoint z
  have hC : HasDerivAt C (KnotHolonomy.Dots.SharedGeometry.circlePoint z) 1 := by
    simpa [C] using (hasDerivAt_id (1:ℝ)).smul_const (KnotHolonomy.Dots.SharedGeometry.circlePoint z)
  have hD : HasFDerivAt d.map (fderiv ℝ d.map (C 1)) (C 1) :=
    ((d.smooth.differentiable (by simp)) _).hasFDerivAt
  have h := (hD.comp_hasDerivAt 1 hC).hasDerivWithinAt
    (s:=Icc (1-d.collarWidth) 1)
  have hK : HasDerivAt (fun r:ℝ => r • KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z) (KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z) 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const (KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z)
  have hK' : HasDerivWithinAt (d.map ∘ C) (KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z)
      (Icc (1-d.collarWidth) 1) 1 :=
    hK.hasDerivWithinAt.congr_of_mem
      (by intro r hr; exact d.collar_eq r hr z)
      ⟨by linarith [d.collarWidth_pos],le_rfl⟩
  have hU : UniqueDiffWithinAt ℝ (Icc (1-d.collarWidth) 1) 1 :=
    (uniqueDiffOn_Icc (by linarith [d.collarWidth_pos] : 1-d.collarWidth<1))
      1 ⟨by linarith [d.collarWidth_pos],le_rfl⟩
  exact (by
    simpa [C] using (h.derivWithin hU).symm.trans (hK'.derivWithin hU))

/-- On the entire actual angular boundary curve, the same original d
equals the genuine knot curve, and differentiation places its true angular
tangent in the actual source tangent image. No arbitrary longitude input. -/
private theorem angular_derivative_range {K:KnotHolonomy.Unknotting.KnotType.Representative} (d:KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K) (z:Circle) :
    KnotHolonomy.Family.KnotNormalFrame.angularTangent K z ∈ LinearMap.range (fderiv ℝ d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z)).toLinearMap := by
  let C : ℝ→KnotHolonomy.Dots.SharedGeometry.E2 := fun t => KnotHolonomy.Dots.SharedGeometry.circlePoint (z * Circle.exp t)
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E2) ∞ C :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp
      (contMDiff_const.mul contMDiff_circleExp)
  have hC : DifferentiableAt ℝ C 0 := (hs.contDiff.differentiable (by simp)) 0
  have hD : HasFDerivAt d.map (fderiv ℝ d.map (C 0)) (C 0) :=
    ((d.smooth.differentiable (by simp)) _).hasFDerivAt
  have h := hD.comp_hasDerivAt 0 hC.hasDerivAt
  have he : d.map ∘ C = (fun t:ℝ => KnotHolonomy.Family.KnotNormalFrame.ambientPosition K (z * Circle.exp t)) :=
    funext (fun t=>d.boundary_eq (z*Circle.exp t))
  have ha := h.deriv
  rw [he] at ha
  refine ⟨deriv C 0,?_⟩
  change fderiv ℝ d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z) (deriv C 0)=KnotHolonomy.Family.KnotNormalFrame.angularTangent K z
  simpa [C,KnotHolonomy.Family.KnotNormalFrame.angularTangent] using ha.symm

/-- Exact identification of the physical normal plane of the ORIGINAL
immersed disk at its real boundary with the actual native knot normal plane. -/
private theorem boundary_plane_eq {K:KnotHolonomy.Unknotting.KnotType.Representative} (d:KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K) (z:Circle) :
    (LinearMap.range (fderiv ℝ d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z)).toLinearMap)ᗮ =
      KnotHolonomy.Family.KnotNormalTwoFrame.normalPlane K z := by
  have hR : KnotHolonomy.Family.KnotNormalFrame.ambientPosition K z ∈ LinearMap.range (fderiv ℝ d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z)).toLinearMap :=
    ⟨KnotHolonomy.Dots.SharedGeometry.circlePoint z,radial_derivative d z⟩
  have hA := angular_derivative_range d z
  have hle : (LinearMap.range (fderiv ℝ d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z)).toLinearMap)ᗮ ≤
      KnotHolonomy.Family.KnotNormalTwoFrame.normalPlane K z := by
    intro v hv
    exact (KnotHolonomy.Family.KnotNormalTwoFrame.normalPlane_mem_iff K z v).mpr ⟨hv _ hR,hv _ hA⟩
  apply Submodule.eq_of_le_of_finrank_eq hle
  let T := LinearMap.range (fderiv ℝ d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z)).toLinearMap
  have ht : Module.finrank ℝ T=2 := by
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z)).toLinearMap)=2
    rw [LinearMap.finrank_range_of_inj (d.regular _ (cp_mem z))]
    simp [KnotHolonomy.Dots.SharedGeometry.E2]
  have hdim := T.finrank_add_finrank_orthogonal
  rw [ht] at hdim
  have h4 : Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4=4 := by simp [KnotHolonomy.Dots.SharedGeometry.E4]
  rw [h4] at hdim
  rw [KnotHolonomy.Family.KnotNormalTwoFrame.normalPlane_finrank]
  change Module.finrank ℝ Tᗮ=2
  omega

private theorem nativeFrame_smooth (K:KnotHolonomy.Unknotting.KnotType.Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E2→L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4) ∞ (KnotHolonomy.Family.KnotNormalTwoFrame.normalDirectionsCLM K) := by
  have h0 : ContDiff ℝ ∞ (fun v:KnotHolonomy.Dots.SharedGeometry.E4 =>
      (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _:Fin 2=>ℝ) 0).smulRight v) :=
    contDiff_const.smulRight contDiff_id
  have h1 : ContDiff ℝ ∞ (fun v:KnotHolonomy.Dots.SharedGeometry.E4 =>
      (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _:Fin 2=>ℝ) 1).smulRight v) :=
    contDiff_const.smulRight contDiff_id
  exact (h0.contMDiff.comp (KnotHolonomy.Family.KnotNormalFrame.unitNormal_contMDiff K)).add
    (h1.contMDiff.comp (KnotHolonomy.Family.KnotNormalTwoFrame.secondNormal_contMDiff K))

private def mFrame {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K) : KnotHolonomy.Dots.SharedGeometry.E2 → KnotHolonomy.Dots.SharedGeometry.E2 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 :=
  Classical.choose (KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame.original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
private def mRead {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K) : KnotHolonomy.Dots.SharedGeometry.E2 → KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E2 :=
  Classical.choose (Classical.choose_spec (KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame.original_immersed_disk_has_its_actual_positive_radial_normal_frame d))

/-- Actual chosen native coordinates in the SAME M physical frame. -/
private def chosenCoordinates {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K) (z : Circle) : KnotHolonomy.Dots.SharedGeometry.E2 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E2 :=
  (mRead d (KnotHolonomy.Dots.SharedGeometry.circlePoint z)).comp (KnotHolonomy.Family.KnotNormalTwoFrame.normalDirectionsCLM K z)

private theorem chosenCoordinates_smooth {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K) :
    ContMDiff (𝓡 1) 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E2→L[ℝ] KnotHolonomy.Dots.SharedGeometry.E2) ∞ (chosenCoordinates d) := by
  have hR : ContMDiff (𝓡 1) 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4→L[ℝ] KnotHolonomy.Dots.SharedGeometry.E2) ∞ (fun z => mRead d (KnotHolonomy.Dots.SharedGeometry.circlePoint z)) := by
    intro z
    have h := (Classical.choose_spec (Classical.choose_spec (KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame.original_immersed_disk_has_its_actual_positive_radial_normal_frame d))) (KnotHolonomy.Dots.SharedGeometry.circlePoint z) (cp_mem z)
    exact h.2.1.comp_contMDiffAt
      (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff z)
  exact hR.clm_comp (nativeFrame_smooth K)

private theorem chosenCoordinates_exact {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K) (z : Circle) (v : KnotHolonomy.Dots.SharedGeometry.E2) :
    mFrame d (KnotHolonomy.Dots.SharedGeometry.circlePoint z) (chosenCoordinates d z v)=KnotHolonomy.Family.KnotNormalTwoFrame.normalDirectionsCLM K z v := by
  have hmem := KnotHolonomy.Family.KnotNormalTwoFrame.normalDirections_mem K z v
  rw [← boundary_plane_eq d z] at hmem
  have h := (Classical.choose_spec (Classical.choose_spec (KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame.original_immersed_disk_has_its_actual_positive_radial_normal_frame d))) (KnotHolonomy.Dots.SharedGeometry.circlePoint z) (cp_mem z)
  exact h.2.2.2.2.1 (KnotHolonomy.Family.KnotNormalTwoFrame.normalDirectionsCLM K z v) hmem

private theorem chosenCoordinates_bij {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K) (z : Circle) :
    Bijective (chosenCoordinates d z) := by
  have hi : Injective (chosenCoordinates d z) := by
    intro u v h
    have hh := congrArg (mFrame d (KnotHolonomy.Dots.SharedGeometry.circlePoint z)) h
    rw [chosenCoordinates_exact,chosenCoordinates_exact] at hh
    exact (KnotHolonomy.Family.KnotNormalTwoFrame.normalDirections K z).injective hh
  exact ⟨hi,LinearMap.surjective_of_injective (f:=(chosenCoordinates d z).toLinearMap) hi⟩

private theorem actual_boundary_coordinates_core :
  ∀ {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K),
    let F := Classical.choose (KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame.original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    ∃ Q : Circle → KnotHolonomy.Dots.SharedGeometry.E2 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E2,
      ContMDiff (𝓡 1) 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E2 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E2) ∞ Q ∧
      ∀ z : Circle, Bijective (Q z) ∧
        (∀ v : KnotHolonomy.Dots.SharedGeometry.E2, F (KnotHolonomy.Dots.SharedGeometry.circlePoint z) (Q z v) = KnotHolonomy.Family.KnotNormalTwoFrame.normalDirectionsCLM K z v) ∧
        (∀ q : Circle, Q z (KnotHolonomy.Dots.SharedGeometry.circlePoint q) ≠ 0) ∧
        (∀ (r : ℝ) (q : Circle),
          (Real.sqrt (1 + ‖r • KnotHolonomy.Dots.SharedGeometry.circlePoint q‖ ^ 2))⁻¹ •
            (d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z) + F (KnotHolonomy.Dots.SharedGeometry.circlePoint z) (Q z (r • KnotHolonomy.Dots.SharedGeometry.circlePoint q))) =
              (KnotHolonomy.Family.KnotTubeMap.tubeMap K (z,r • KnotHolonomy.Dots.SharedGeometry.circlePoint q) : KnotHolonomy.Dots.SharedGeometry.E4)) := by
  intro K d
  refine ⟨chosenCoordinates d,chosenCoordinates_smooth d,?_⟩
  intro z
  refine ⟨chosenCoordinates_bij d z,chosenCoordinates_exact d z,?_,?_⟩
  · intro q h
    have hq : KnotHolonomy.Dots.SharedGeometry.circlePoint q=0 := (chosenCoordinates_bij d z).1 (by simpa using h)
    have hh := KnotHolonomy.Dots.SharedGeometry.circlePoint_norm q
    rw [hq,norm_zero] at hh
    norm_num at hh
  · intro r q
    change (Real.sqrt (1+‖r • KnotHolonomy.Dots.SharedGeometry.circlePoint q‖^2))⁻¹ •
      (d.map (KnotHolonomy.Dots.SharedGeometry.circlePoint z)+mFrame d (KnotHolonomy.Dots.SharedGeometry.circlePoint z) (chosenCoordinates d z (r • KnotHolonomy.Dots.SharedGeometry.circlePoint q)))=_
    rw [chosenCoordinates_exact,d.boundary_eq]
    rfl


end ActualBoundaryCore

section ActualSelectedBoundaryConsumer

/-- Read the ACTUAL selected B4377N paths in the SAME physically constructed original disk frame.
The algebraic zero twist is not identified with the yet-unproved geometric preferred-framing degree. -/
theorem the_same_disk_frame_reads_the_actual_selected_real_longitude_and_access_path :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let F := Classical.choose (KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame.original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    ∃ Q : Circle → E2 →L[ℝ] E2,
      let G := fun (z : Circle) (v : E2) =>
        (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • (d.map (circlePoint z) + F (circlePoint z) (Q z v))
      ContMDiff (𝓡 1) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ Q ∧
      (∀ z : Circle, Bijective (Q z) ∧
        (∀ v : E2, F (circlePoint z) (Q z v) = normalDirectionsCLM K z v) ∧
        (∀ q : Circle, Q z (circlePoint q) ≠ 0) ∧
        (∀ (r : ℝ) (q : Circle), G z (r • circlePoint q) =
          (tubeMap K (z,r • circlePoint q) : KnotHolonomy.Dots.SharedGeometry.E4))) ∧
      ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
        (B true).val.val = (referenceB m hm x.val).form ∧
        ASDReference.BoundaryNormalForm ν ell bd ∧
        (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
        (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
          incomingPreferredRealPeriod (bd false).val a = 0) ∧
        (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
          S.boundary = bd → S.BoundaryIsFlat) ∧
        ∃ (k ε : ℝ), k ≠ 0 ∧ 0 < ε ∧ ε ≤ r0 m hm ∧
          ∀ r : ℝ, 0 < r → r < ε →
            ∃ a : ℝ, outwardClockRadius K a = r ∧
              outwardRealPeriod K (-(correctionInteger m)) a (bd true).val = 0 ∧
              ∀ n : ℤ,
                ∃ (J : C(Circle, Complement K)) (w : Path b (J 1)),
                  ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (J z : S3)) ∧
                  (∀ t : ℝ, outwardClock K (-n) a t = J (sourcePeriodClock t)) ∧
                  (∀ t : unitInterval, ((w t : S3) : KnotHolonomy.Dots.SharedGeometry.E4) =
                    G 1 ((r+(1-(t : ℝ))*(tubeRadius K-r)) • circlePoint 1)) ∧
                  (∀ t : ℝ, ((J (sourcePeriodClock t) : S3) : KnotHolonomy.Dots.SharedGeometry.E4) =
                    G (sourcePeriodClock t) (r • circlePoint ((sourcePeriodClock t)^(-n)))) ∧
                  (FundamentalGroup.fundamentalGroupMulEquivOfPath w).symm
                    (FundamentalGroup.map J 1 positiveClass) = correctedComplementLongitude K n ∧
                  let gaa := orderedPoleGaussIntegral K (b : S3) (fun z => (J z : S3))
                  outwardRealPeriod K (-n) a (bd true).val =
                    (-(x.val * (2 * Real.pi)) / k) * gaa ∧
                  (outwardRealPeriod K (-n) a (bd true).val = 0 ↔ n = correctionInteger m) := by
  intro m hm x hx ν ell hν hcompat K d F b
  obtain ⟨Q,hQ,hGraph⟩ := actual_boundary_coordinates_core d
  obtain ⟨B,hB,hN,hDiag,hIn,hFlat,_hCubic,_hBeta,k,ε,hk,hε,hεr,hReads⟩ :=
    the_same_boundary_reads_gauss_ratio_and_all_signed_source_beta_periods.{u}
      m hm x hx ν ell hν hcompat
  refine ⟨Q,hQ,hGraph,B,hB,hN,hDiag,hIn,hFlat,k,ε,hk,hε,hεr,?_⟩
  intro r hr hrε
  obtain ⟨a,ha,hZero,hAll⟩ := hReads r hr hrε
  refine ⟨a,ha,hZero,?_⟩
  intro n
  obtain ⟨J,w,hSmooth,hClock,hAccess,hClass,hRatio,hUnique⟩ := hAll n
  refine ⟨J,w,hSmooth,hClock,?_,?_,hClass,hRatio,hUnique⟩
  · intro t
    rw [hAccess t]
    exact ((hGraph 1).2.2.2 (r+(1-(t : ℝ))*(tubeRadius K-r)) 1).symm
  · intro t
    rw [← hClock t,actual_source_rotation_clock_is_the_radial_tube,ha]
    exact ((hGraph (sourcePeriodClock t)).2.2.2 r ((sourcePeriodClock t)^(-n))).symm

end ActualSelectedBoundaryConsumer
end KnotHolonomy.ProofExecution20261113.OriginalDiskBoundaryReadsItsActualChosenNormalCoordinates
