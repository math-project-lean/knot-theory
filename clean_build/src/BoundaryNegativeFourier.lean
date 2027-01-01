import BoundaryStageInstances
import BoundaryReconstructionComplete
import ReconstructedNegativeUnique
import OriginalLowFrequencyProfile

/-! Literal compact packets are equivalent to the actual original boundary
compact stage. This supplies reconstruction on the same core, with its
original global support law, instead of introducing a replacement carrier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function
open scoped Topology ContDiff BigOperators
namespace P038.BoundaryReconstruction
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactTestStages P033OriginalBoundaryNegativeDual
open P038.BoundaryCompactSynthesis P038.BoundaryPhysicalFrames P038.Cutoffs
open P038BoundaryDeckFixed P038BoundaryDeckEquivariant P038.BoundaryDeckSmooth
open NativeEuclideanL2 NativeFiniteFourier
open P038.BoundaryCoordinates
open P038.BoundaryStageProjections
open NativeCompactMultipliers NativeWeakJetFaithfulness
local notation "E" => BoundaryI01Atlas.E3
local notation "F" => BoundaryActualTransport.Fiber
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side


variable {i : ((BoundaryActualAtlas.atlas S hS side)).Chart} {Q : Set E} (c : NativeCutoff (BoundaryActualAtlas.atlas S hS side) i Q)




variable (circle0 : Circle) (m : ℕ)

local instance (D r : ℕ) : InnerProductSpace ℝ (P038.FourierWeightedReal.Spectrum D r) := InnerProductSpace.complexToReal
local instance (D r : ℕ) : InnerProductSpace ℝ (realSpectrum D r) :=
  @Submodule.innerProductSpace ℝ (P038.FourierWeightedReal.Spectrum D r) _ _ _ (realSpectrum D r)

def distribution (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 m)) :
    P038.NegativeFourierDual.Negative 3 12 m :=
  P038.ReconstructedNegativeFourier.fromReconstruction (complete S hS side c circle0 m) L

def weightedRepresentative (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 m)) :=
  P038.ReconstructedNegativeFourier.weightedRepresentative (complete S hS side c circle0 m) L

/-- The real Riesz representative is paired against the original E10 Fourier
map of the same original Schwartz insertion and the actual reconstructed test. -/
theorem original_test_pairing
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 m))
    (f : SchwartzGraphCore 3 12 m) :
    L (BoundaryActualSobolev.hmInsertion S hS side circle0 m
      (core S hS side c (schwartzReadout 3 12 m f)).val) =
      inner ℝ (weightedRepresentative S hS side c circle0 m L)
        (P038.FourierWeightedReal.weightedCore 3 12 m f) := by
  rw [← complete_core S hS side c circle0 m f]
  exact P038.ReconstructedNegativeFourier.original_test_readback _ L f

/-- The original E04 real physical test readback is consumed on the actual
reconstructed core; its value is exactly the E11 Fourier pairing. -/
theorem original_E04_E11_test
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 m))
    (f : SchwartzGraphCore 3 12 m) :
    (L.toLinearMap.comp (BoundaryActualSobolev.hmInsertion S hS side circle0 m))
      (core S hS side c (schwartzReadout 3 12 m f)).val =
      inner ℝ (weightedRepresentative S hS side c circle0 m L)
        (P038.FourierWeightedReal.weightedCore 3 12 m f) :=
  ((originalBoundaryCompleted_negativeDual S hS side circle0 m).2.1 L
    (core S hS side c (schwartzReadout 3 12 m f)).val).trans
      (original_test_pairing S hS side c circle0 m L f)

/-- Every original reconstructed Schwartz test determines the representative
uniquely; no equality on the completed space is added as an assumption. -/
theorem weightedRepresentative_unique_on_original_tests
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 m))
    (z : realSpectrum 3 12)
    (hz : ∀ f : SchwartzGraphCore 3 12 m,
      L (BoundaryActualSobolev.hmInsertion S hS side circle0 m
        (core S hS side c (schwartzReadout 3 12 m f)).val) =
        inner ℝ z (P038.FourierWeightedReal.weightedCore 3 12 m f)) :
    z = weightedRepresentative S hS side c circle0 m L := by
  apply P038.ReconstructedNegativeUnique.of_tests (complete S hS side c circle0 m) L z
  intro f
  rw [complete_core S hS side c circle0 m f]
  exact hz f

theorem weightedRepresentative_bound
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 m)) :
    ‖weightedRepresentative S hS side c circle0 m L‖ ≤
      P038.FourierWeightedReal.inverseConstant m * ‖complete S hS side c circle0 m‖ * ‖L‖ :=
  P038.ReconstructedNegativeFourier.representative_bound _ L

theorem weightedRepresentative_cutoff_independent (c₂ : NativeCutoff A i Q)
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 m))
    (hL : SupportedOn S hS side (i := i) (Q := Q) circle0 m L) :
    weightedRepresentative S hS side c circle0 m L = weightedRepresentative S hS side c₂ circle0 m L := by
  apply P038.ReconstructedNegativeFourier.independence_on_tests
  intro f
  rw [complete_core S hS side c circle0 m f,complete_core S hS side c₂ circle0 m f]
  exact original_cutoff_independence S hS side c c₂ circle0 m L hL (schwartzReadout 3 12 m f)

/-- Actual E11→E25, with the original physical boundary strong dual and its
constructed bounded native reconstruction as input to the old 0→1 call. -/
theorem actual_E11_E25 (R : ℝ) (hR : 0 < R)
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 (m+1))) :
    ∃ v : P038.SignedFourier.Chart 3 12 (Int.negSucc m+1),
      ‖v‖ ≤ (P038.SignedFourier.inverseBound (Int.negSucc m+1) * Real.sqrt (1+(2*R)^2) *
        P038.SignedFourier.forwardBound (Int.negSucc m)) * ‖distribution S hS side c circle0 (m+1) L‖ ∧
      P038.SignedFourier.field 3 12 (Int.negSucc m+1) v =ᵐ[MeasureTheory.volume]
        (fun ξ => (1-KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff.originalP004HighFrequencyCutoff 3 R ξ) •
          P038.SignedFourier.field 3 12 (Int.negSucc m) (distribution S hS side c circle0 (m+1) L) ξ) :=
  P038.OriginalLowFrequencyProfile.reconstructed_negative_gain 3 12 m R hR
    (complete S hS side c circle0 (m+1)) L

/-- Literal original negative-one distribution to the unweighted E08 endpoint. -/
theorem actual_E11_E25_negativeOne_zero (R : ℝ) (hR : 0 < R)
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 1)) :
    ∃ v : SchwartzGraphCompletion 3 12 0,
      ‖v‖ ≤ (P038.SignedFourier.inverseBound 0 * Real.sqrt (1+(2*R)^2) * P038.SignedFourier.forwardBound (-1)) *
        ‖distribution S hS side c circle0 1 L‖ ∧
      (fun ξ => realCoefficientFourier 3 12 (completedWeakSlot 3 12 0 (zeroJetIndex 3 0) v) ξ) =ᵐ[MeasureTheory.volume]
        (fun ξ => (1-KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff.originalP004HighFrequencyCutoff 3 R ξ) •
          P038.SignedFourier.field 3 12 (Int.negSucc 0) (distribution S hS side c circle0 1 L) ξ) :=
  P038.OriginalLowFrequencyProfile.reconstructed_negativeOne_zero 3 12 R hR
    (complete S hS side c circle0 1) L

end P038.BoundaryReconstruction
