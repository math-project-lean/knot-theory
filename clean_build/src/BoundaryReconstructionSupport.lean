import BoundaryReconstructionPacket
import BoundaryStageInstances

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
open Set Function Filter
open scoped Topology ContDiff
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
local notation "E" => BoundaryI01Atlas.E3
local notation "F" => BoundaryActualTransport.Fiber
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local instance : AddCommGroup (BoundaryActualCore.Core S hS side) :=
  P038.BoundaryStageInstances.coreAddGroup S hS side
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side





/-- Cutoff dependence is literal scalar multiplication of the same native reconstruction. -/
theorem field_factor {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (f : SchwartzMap E (NativeE 12)) (x : E) (hx : x ∈ (A).domain i) :
    field S hS side c f x = c.value x • pairAverage S hS side i
      (fun y => physicalInverse S hS side i y (f y)) x := by
  letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
  rw [field_on S hS side c f x hx]
  unfold pairAverage
  have he (k : ZMod ((A).order i)) : candidate S hS side c f ((A).deck i k x) =
      c.value x • physicalInverse S hS side i ((A).deck i k x) (f ((A).deck i k x)) := by
    change coefficientExtension ((A).domain i) c.value
      (fun y => physicalInverse S hS side i y (f y)) ((A).deck i k x) =
      c.value x • physicalInverse S hS side i ((A).deck i k x) (f ((A).deck i k x))
    rw [coefficientExtension_on c.value _ _ ((A).deck_mem i k x hx),c.invariant k x hx]
  simp only [he,map_smul,← Finset.smul_sum]
  exact smul_comm _ _ _

/-- Tests are retained at every native point, including the axis. Vanishing
means a vanishing germ, so this condition does not erase derivatives of
axis-supported distributions. -/
def SupportedOn {i : (A).Chart} {Q : Set E} (circle0 : Circle) (m : ℕ)
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 m)) : Prop :=
  ∀ s : BoundaryActualCore.Core S hS side,
    (∀ x ∈ Q, (s.val i) =ᶠ[𝓝 x] (fun _ => 0)) →
      L (BoundaryActualSobolev.hmInsertion S hS side circle0 m s) = 0

/-- Different valid produced outer cutoffs give exactly the same ORIGINAL
physical test functional, before any Fourier representative is selected. -/
theorem original_cutoff_independence {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (c₂ : NativeCutoff A i Q)
    (circle0 : Circle) (m : ℕ)
    (L : StrongDual ℝ (BoundaryActualSobolev.Hm S hS side circle0 m))
    (hL : SupportedOn S hS side (i := i) (Q := Q) circle0 m L)
    (f : SchwartzMap E (NativeE 12)) :
    L (BoundaryActualSobolev.hmInsertion S hS side circle0 m (core S hS side c f).val) =
      L (BoundaryActualSobolev.hmInsertion S hS side circle0 m (core S hS side c₂ f).val) := by
  have hg : ∀ x ∈ Q,
      (((core S hS side c f).val - (core S hS side c₂ f).val).val i) =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx
    filter_upwards [c.open_plateau.mem_nhds (c.contains hx),c₂.open_plateau.mem_nhds (c₂.contains hx)] with y hy hy₂
    change (core S hS side c f).val.val i y - (core S hS side c₂ f).val.val i y = 0
    rw [core_readback S hS side c f,core_readback S hS side c₂ f,
      field_factor S hS side c f y (c.carrier_subset (c.plateau_subset hy)),
      field_factor S hS side c₂ f y (c₂.carrier_subset (c₂.plateau_subset hy₂)),
      c.one y hy,c₂.one y hy₂,one_smul]
    exact sub_self _
  have h := hL ((core S hS side c f).val - (core S hS side c₂ f).val) hg
  let J := L.toLinearMap.comp (BoundaryActualSobolev.hmInsertion S hS side circle0 m)
  exact sub_eq_zero.mp ((map_sub J (core S hS side c f).val
    (core S hS side c₂ f).val).symm.trans h)

end P038.BoundaryReconstruction
