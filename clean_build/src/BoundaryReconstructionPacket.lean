import BoundaryLinearAdapters
import BoundaryCompactSynthesis
import BoundaryDeckSmooth
import BoundaryPhysicalFrames

/-! Literal compact packets are equivalent to the actual original boundary
compact stage. This supplies reconstruction on the same core, with its
original global support law, instead of introducing a replacement carrier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open Set Function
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
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side




/-- Arbitrary Euclidean test, transported through the actual inverse physical frame. -/
def candidate {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) : SchwartzMap E (NativeE 12) →ₗ[ℝ] (E → F) :=
  P038.BoundaryLinearAdapters.candidate ((A).domain i) c.value
    (P038.BoundaryPhysicalFrames.physicalInverse S hS side i)

theorem candidate_smooth {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (f : SchwartzMap E (NativeE 12)) :
    ContDiff ℝ ∞ (candidate S hS side c f) :=
  P038.BoundaryLinearAdapters.candidate_smooth ((A).domain i) c.carrier
    ((A).domain_open i) c.compact_carrier c.carrier_subset c.value c.smooth c.support_subset
    (P038.BoundaryPhysicalFrames.physicalInverse S hS side i)
    (P038.BoundaryPhysicalFrames.physicalInverse_smooth S hS side i) f

def field {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) : SchwartzMap E (NativeE 12) →ₗ[ℝ] (E → F) where
  toFun f := ((A).domain i).indicator (pairAverage S hS side i (candidate S hS side c f))
  map_add' f g := by
    funext x
    by_cases hx : x ∈ (A).domain i
    · simp only [Set.indicator_of_mem hx]
      change pairAverageLinear S hS side i (candidate S hS side c (f+g)) x = _
      rw [map_add,map_add]
      simp only [Pi.add_apply,Set.indicator_of_mem hx]
      rfl
    · simp only [Set.indicator_of_notMem hx,Pi.add_apply,zero_add]
  map_smul' a f := by
    funext x
    by_cases hx : x ∈ (A).domain i
    · simp only [Set.indicator_of_mem hx]
      change pairAverageLinear S hS side i (candidate S hS side c (a • f)) x = _
      rw [map_smul,map_smul]
      simp only [Pi.smul_apply,Set.indicator_of_mem hx]
      rfl
    · simp only [Set.indicator_of_notMem hx,Pi.smul_apply]
      change (0 : F) = a • (0 : F)
      exact (@_root_.smul_zero ℝ F _ _ a).symm

theorem field_on {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (f : SchwartzMap E (NativeE 12)) (x : E) (hx : x ∈ (A).domain i) :
    field S hS side c f x = pairAverage S hS side i (candidate S hS side c f) x :=
  Set.indicator_of_mem hx _

theorem field_zero_outside {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (f : SchwartzMap E (NativeE 12)) (x : E) (hx : x ∉ c.carrier) :
    field S hS side c f x = 0 := by
  letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
  by_cases hxU : x ∈ (A).domain i
  · rw [field_on S hS side c f x hxU]
    unfold pairAverage
    have hc := cutoff_zero_of_out c.support_subset hx
    have hf (g : ZMod ((A).order i)) : candidate S hS side c f ((A).deck i g x) = 0 := by
      change coefficientExtension ((A).domain i) c.value
        (fun y => P038.BoundaryPhysicalFrames.physicalInverse S hS side i y (f y))
        ((A).deck i g x) = (0 : F)
      rw [coefficientExtension_on c.value _ _ ((A).deck_mem i g x hxU),c.invariant g x hxU,hc]
      exact _root_.zero_smul ℝ (physicalInverse S hS side i ((A).deck i g x) (f ((A).deck i g x)))
    simp only [hf,map_zero,Finset.sum_const_zero]
    exact @_root_.smul_zero ℝ F _ _ (((A).order i : ℝ)⁻¹)
  · exact Set.indicator_of_notMem hxU _

theorem field_smooth {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (f : SchwartzMap E (NativeE 12)) : ContDiff ℝ ∞ (field S hS side c f) := by
  apply contDiff_of_compact_inside ((A).domain_open i) c.compact_carrier c.carrier_subset _ _
    (field_zero_outside S hS side c f)
  apply (pairAverage_contDiff S hS side i _ (candidate_smooth S hS side c f)).contDiffOn.congr
  intro x hx
  exact field_on S hS side c f x hx

theorem field_deck {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (f : SchwartzMap E (NativeE 12)) (g : ZMod ((A).order i))
    (x : E) (hx : x ∈ (A).domain i) :
    field S hS side c f ((A).deck i g x) = (T).deck i g x (field S hS side c f x) := by
  rw [field_on S hS side c f _ ((A).deck_mem i g x hx),field_on S hS side c f x hx]
  exact pairAverage_deck S hS side i _ g x hx

/-- Actual compact deck packet; its carrier and support are produced by E16. -/
def packet {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) : SchwartzMap E (NativeE 12) →ₗ[ℝ] compactPackets S hS side i c.carrier :=
  (field S hS side c).codRestrict _ (fun f =>
    ⟨field_smooth S hS side c f,field_zero_outside S hS side c f,field_deck S hS side c f⟩)

/-- Synthesis into the unchanged original physical scalar/covector core. -/
def core {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) : SchwartzMap E (NativeE 12) →ₗ[ℝ] boundaryCompactStage S hS side i c.carrier :=
  (packetSynthesis S hS side i c.carrier c.compact_carrier c.carrier_subset).comp (packet S hS side c)

theorem core_readback {i : (A).Chart} {Q : Set E} (c : NativeCutoff A i Q) (f : SchwartzMap E (NativeE 12)) :
    (core S hS side c f).val.val i = field S hS side c f :=
  packetSynthesis_readback S hS side i c.carrier c.compact_carrier c.carrier_subset _

end P038.BoundaryReconstruction
