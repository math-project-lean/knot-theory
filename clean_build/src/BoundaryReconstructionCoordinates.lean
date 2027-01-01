import BoundaryReconstructionPacket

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
open NativeEuclideanL2
open P038.BoundaryCoordinates
local notation "E" => BoundaryI01Atlas.E3
local notation "F" => BoundaryActualTransport.Fiber
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side





def summandCoefficient {i : (A).Chart} (k : ZMod ((A).order i)) (x : E) : NativeE 12 →L[ℝ] NativeE 12 :=
  readout.toContinuousLinearMap.comp ((deckFiber S hS side i (-k)).comp
    (physicalInverse S hS side i ((A).deck i k x)))

theorem summandCoefficient_smooth {i : (A).Chart} (k : ZMod ((A).order i)) :
    ContDiffOn ℝ ∞ (summandCoefficient S hS side k) ((A).domain i) := by
  have hg := (physicalInverse_smooth S hS side i).comp ((A).deck_smooth i k) ((A).deck_mem i k)
  exact contDiffOn_const.clm_comp (contDiffOn_const.clm_comp hg)

def matrix {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (k : ZMod ((A).order i)) : E → NativeE 12 →L[ℝ] NativeE 12 :=
  coefficientExtension ((A).domain i) c.value (summandCoefficient S hS side k)

theorem matrix_smooth {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (k : ZMod ((A).order i)) : ContDiff ℝ ∞ (matrix S hS side c k) :=
  (c.coefficientExtension (summandCoefficient S hS side k) (summandCoefficient_smooth S hS side k)).1

theorem matrix_zero_outside {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (k : ZMod ((A).order i)) (x : E) (hx : x ∉ c.carrier) :
    matrix S hS side c k x = 0 :=
  cutoff_zero_of_out
    (coefficientExtension_support (U := (A).domain i) c.compact_carrier c.value c.support_subset _) hx

/-- Literal four-probe readout of the original finite deck reconstruction. -/
theorem field_coordinates {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (f : SchwartzMap E (NativeE 12)) (x : E) :
    letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
    readout (field S hS side c f x) = (((A).order i : ℝ)⁻¹) •
      ∑ k : ZMod ((A).order i), matrix S hS side c k x (f ((A).deck i k x)) := by
  letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
  by_cases hx : x ∈ (A).domain i
  · rw [field_on S hS side c f x hx]
    unfold pairAverage
    rw [map_smul,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    change readout ((T).deck i (-k) ((A).deck i k x)
      (coefficientExtension ((A).domain i) c.value
        (fun y => physicalInverse S hS side i y (f y)) ((A).deck i k x))) = _
    rw [coefficientExtension_on c.value _ _ ((A).deck_mem i k x hx),c.invariant k x hx,map_smul,map_smul]
    change _ = coefficientExtension ((A).domain i) c.value (summandCoefficient S hS side k) x _
    rw [coefficientExtension_on c.value _ x hx]
    change _ = c.value x • readout (deckFiber S hS side i (-k)
      (physicalInverse S hS side i ((A).deck i k x) (f ((A).deck i k x))))
    rw [deckFiber_apply S hS side i (-k) ((A).deck i k x)]
  · have hxK : x ∉ c.carrier := fun h => hx (c.carrier_subset h)
    rw [field_zero_outside S hS side c f x hxK,map_zero]
    symm
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro k hk
    rw [matrix_zero_outside S hS side c k x hxK]
    rfl

end P038.BoundaryReconstruction
