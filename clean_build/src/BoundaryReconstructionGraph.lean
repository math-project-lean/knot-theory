import BoundaryReconstructionCoordinates
import FourierNativeDeckPullback
import BoundaryStageProjections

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
open P038.BoundaryCoordinates P038.BoundaryStageProjections
open NativeCompactMultipliers
local notation "E" => BoundaryI01Atlas.E3
local notation "F" => BoundaryActualTransport.Fiber
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side


variable {i : ((BoundaryActualAtlas.atlas S hS side)).Chart} {Q : Set E} (c : NativeCutoff (BoundaryActualAtlas.atlas S hS side) i Q)



def coordinateOperator (m : ℕ) : SchwartzGraphCompletion 3 12 m →L[ℝ] SchwartzGraphCompletion 3 12 m := by
  letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
  exact (((A).order i : ℝ)⁻¹) • ∑ k : ZMod ((A).order i),
    P038.NativeDeckPullback.complete A i k c.carrier c.compact_carrier c.carrier_subset
      (matrix S hS side c k) (matrix_smooth S hS side c k).contDiffOn (matrix_zero_outside S hS side c k) m

/-- Exact original graph insertion of the same reconstructed native core.
The finite deck pullbacks here are bounded on the whole original graph space. -/
theorem coordinateOperator_core (m : ℕ) (f : SchwartzGraphCore 3 12 m) :
    coordinateOperator S hS side c m (f : SchwartzGraphCompletion 3 12 m) =
      rawGraph S hS side i c.carrier c.compact_carrier c.carrier_subset m
        (core S hS side c (schwartzReadout 3 12 m f)) := by
  letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
  let ψ : ZMod ((A).order i) → SchwartzMap E (NativeE 12) := fun k =>
    P038.DiffeoPullback.schwartz ((A).domain_open i) c.compact_carrier c.carrier_subset
      (matrix S hS side c k) ((A).deck i k) (matrix_smooth S hS side c k).contDiffOn
      ((A).deck_smooth i k) (matrix_zero_outside S hS side c k) (schwartzReadout 3 12 m f)
  have hs : rawSchwartz S hS side i c.carrier c.compact_carrier c.carrier_subset
      (core S hS side c (schwartzReadout 3 12 m f)) =
        (((A).order i : ℝ)⁻¹) • ∑ k : ZMod ((A).order i), ψ k := by
    apply SchwartzMap.ext
    intro x
    change P038.BoundaryCoordinates.readout
      ((core S hS side c (schwartzReadout 3 12 m f)).val.val i x) = _
    rw [core_readback S hS side c,field_coordinates S hS side c]
    simp only [SchwartzMap.smul_apply,SchwartzMap.sum_apply]
    rfl
  let J : SchwartzGraphCore 3 12 m →ₗ[ℝ] SchwartzGraphCompletion 3 12 m :=
    P038.OriginalReconstructionExtension.insert (d := 3) (r := 12) (m := m)
  have hg : J (show SchwartzGraphCore 3 12 m from rawSchwartz S hS side i c.carrier
      c.compact_carrier c.carrier_subset (core S hS side c (schwartzReadout 3 12 m f))) =
      (((A).order i : ℝ)⁻¹) • ∑ k : ZMod ((A).order i), J (ψ k) := by
    calc
      _ = J ((((A).order i : ℝ)⁻¹) • ∑ k : ZMod ((A).order i), ψ k) := congrArg J hs
      _ = _ := by simp only [map_smul,map_sum]
  let D : ZMod ((A).order i) → (SchwartzGraphCompletion 3 12 m →L[ℝ] SchwartzGraphCompletion 3 12 m) :=
    fun k => P038.NativeDeckPullback.complete A i k c.carrier c.compact_carrier c.carrier_subset
      (matrix S hS side c k) (matrix_smooth S hS side c k).contDiffOn
      (matrix_zero_outside S hS side c k) m
  have hD (k : ZMod ((A).order i)) : D k (f : SchwartzGraphCompletion 3 12 m) = J (ψ k) :=
    P038.NativeDeckPullback.complete_core A i k c.carrier c.compact_carrier c.carrier_subset
      (matrix S hS side c k) (matrix_smooth S hS side c k).contDiffOn
      (matrix_zero_outside S hS side c k) m f
  change (((A).order i : ℝ)⁻¹) • (∑ k : ZMod ((A).order i), D k)
    (f : SchwartzGraphCompletion 3 12 m) = _
  calc
    _ = (((A).order i : ℝ)⁻¹) • ∑ k : ZMod ((A).order i), D k (f : SchwartzGraphCompletion 3 12 m) := by
      simp only [ContinuousLinearMap.sum_apply]
    _ = (((A).order i : ℝ)⁻¹) • ∑ k : ZMod ((A).order i), J (ψ k) :=
      congrArg (fun v : SchwartzGraphCompletion 3 12 m => (((A).order i : ℝ)⁻¹) • v)
        (Finset.sum_congr rfl (fun k _ => hD k))
    _ = _ := hg.symm

end P038.BoundaryReconstruction
