import ReconstructedLowFrequencyPhysical
import BoundaryNegativeFourier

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


/-- The same literal E04 functional, native reconstruction, and weighted E11
pairing are retained in the actual old E25 0→1 call at every negative order. -/
theorem actual_E04_E11_E25 (R : ℝ) (hR : 0 < R)
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 (m+1))) :
    (∀ f : SchwartzGraphCore 3 12 (m+1),
      (L.toLinearMap.comp (BoundaryActualSobolev.hmInsertion S hS side circle0 (m+1)))
        (core S hS side c (schwartzReadout 3 12 (m+1) f)).val =
        inner ℝ (weightedRepresentative S hS side c circle0 (m+1) L)
          (P038.FourierWeightedReal.weightedCore 3 12 (m+1) f)) ∧
    (∃ v : P038.SignedFourier.Chart 3 12 (Int.negSucc m+1),
      ‖v‖ ≤ (P038.SignedFourier.inverseBound (Int.negSucc m+1) * Real.sqrt (1+(2*R)^2) *
        P038.SignedFourier.forwardBound (Int.negSucc m)) * ‖distribution S hS side c circle0 (m+1) L‖ ∧
      P038.SignedFourier.field 3 12 (Int.negSucc m+1) v =ᵐ[MeasureTheory.volume]
        (fun ξ => (1-KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff.originalP004HighFrequencyCutoff 3 R ξ) •
          P038.SignedFourier.field 3 12 (Int.negSucc m) (distribution S hS side c circle0 (m+1) L) ξ)) :=
  ⟨original_E04_E11_test S hS side c circle0 (m+1) L,
    actual_E11_E25 S hS side c circle0 m R hR L⟩

/-- Exact s=-1→0, together with the original physical E04 test readback. -/
theorem actual_E04_E11_E25_negativeOne_zero (R : ℝ) (hR : 0 < R)
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 1)) :
    (∀ f : SchwartzGraphCore 3 12 1,
      (L.toLinearMap.comp (BoundaryActualSobolev.hmInsertion S hS side circle0 1))
        (core S hS side c (schwartzReadout 3 12 1 f)).val =
        inner ℝ (weightedRepresentative S hS side c circle0 1 L)
          (P038.FourierWeightedReal.weightedCore 3 12 1 f)) ∧
    (∃ v : SchwartzGraphCompletion 3 12 0,
      ‖v‖ ≤ (P038.SignedFourier.inverseBound 0 * Real.sqrt (1+(2*R)^2) * P038.SignedFourier.forwardBound (-1)) *
        ‖distribution S hS side c circle0 1 L‖ ∧
      (fun ξ => realCoefficientFourier 3 12 (completedWeakSlot 3 12 0 (zeroJetIndex 3 0) v) ξ) =ᵐ[MeasureTheory.volume]
        (fun ξ => (1-KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff.originalP004HighFrequencyCutoff 3 R ξ) •
          P038.SignedFourier.field 3 12 (Int.negSucc 0) (distribution S hS side c circle0 1 L) ξ)) :=
  ⟨original_E04_E11_test S hS side c circle0 1 L,
    actual_E11_E25_negativeOne_zero S hS side c circle0 R hR L⟩


/-- The actual s=-1→0 physical output uses the bounded original reconstruction
at order zero; the nonlocal Fourier multiplier is not assumed to preserve a
localized chart image. -/
theorem actual_E11_E25_physical_zero (R : ℝ) (hR : 0 < R)
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 1)) :
    ∃ v : SchwartzGraphCompletion 3 12 0,
      ‖complete S hS side c circle0 0 v‖ ≤
        (‖complete S hS side c circle0 0‖ *
          (P038.SignedFourier.inverseBound 0 * Real.sqrt (1+(2*R)^2) * P038.SignedFourier.forwardBound (-1)) *
          ‖complete S hS side c circle0 1‖) * ‖L‖ ∧
      (fun ξ => realCoefficientFourier 3 12 (completedWeakSlot 3 12 0 (zeroJetIndex 3 0) v) ξ) =ᵐ[MeasureTheory.volume]
        (fun ξ => (1-KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff.originalP004HighFrequencyCutoff 3 R ξ) •
          P038.SignedFourier.field 3 12 (Int.negSucc 0) (distribution S hS side c circle0 1 L) ξ) :=
  P038.OriginalLowFrequencyPhysical.negativeOne_output 3 12 R hR
    (complete S hS side c circle0 1) (complete S hS side c circle0 0) L

end P038.BoundaryReconstruction
