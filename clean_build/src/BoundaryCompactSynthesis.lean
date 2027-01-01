import BoundaryCompactPacket
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalBoundaryNegativeDual

/-! Literal compact packets are equivalent to the actual original boundary
compact stage. This supplies reconstruction on the same core, with its
original global support law, instead of introducing a replacement carrier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function
open scoped Topology ContDiff
namespace P038.BoundaryCompactSynthesis
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactTestStages P033OriginalBoundaryNegativeDual
local notation "E" => BoundaryI01Atlas.E3
local notation "F" => BoundaryActualTransport.Fiber
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side

def compactPackets (i : (A).Chart) (Q : Set E) : Submodule ℝ (E → F) where
  carrier := {v | ContDiff ℝ ∞ v ∧ (∀ x ∉ Q, v x = 0) ∧
    ∀ (g : ZMod ((A).order i)) x, x ∈ (A).domain i →
      v ((A).deck i g x) = (T).deck i g x (v x)}
  zero_mem' := by
    refine ⟨contDiff_const,?_,?_⟩
    · intros; rfl
    · intro g x hx
      exact (map_zero _).symm
  add_mem' := by
    intro v w hv hw
    refine ⟨hv.1.add hw.1,?_,?_⟩
    · intro x hx
      change v x + w x = 0
      rw [hv.2.1 x hx,hw.2.1 x hx,add_zero]
    · intro g x hx
      change v ((A).deck i g x) + w ((A).deck i g x) = (T).deck i g x (v x + w x)
      rw [map_add,hv.2.2 g x hx,hw.2.2 g x hx]
  smul_mem' := by
    intro c v hv
    refine ⟨contDiff_const.smul hv.1,?_,?_⟩
    · intro x hx
      change c • v x = 0
      rw [hv.2.1 x hx]
      exact @_root_.smul_zero ℝ F _ _ c
    · intro g x hx
      change c • v ((A).deck i g x) = (T).deck i g x (c • v x)
      rw [map_smul,hv.2.2 g x hx]

def packetRestriction (i : (A).Chart) (Q : Set E) (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) :
    boundaryCompactStage S hS side i Q →ₗ[ℝ] compactPackets S hS side i Q where
  toFun u := ⟨u.val.val i,
    contDiff_of_compact_inside ((A).domain_open i) hQ hQU _ (u.val.property.1 i) u.property.1,
    u.property.1,fun g x hx => BoundaryActualCore.deck u.val i g x hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem packetRestriction_injective (i : (A).Chart) (Q : Set E) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) : Injective (packetRestriction S hS side i Q hQ hQU) := by
  intro u v huv
  have own : u.val.val i = v.val.val i := congrArg Subtype.val huv
  apply Subtype.ext
  apply Subtype.ext
  funext j x
  by_cases hx : x ∈ (A).domain j
  · by_cases hp : (A).projection j x ∈ (A).projection i '' Q
    · obtain ⟨y,hy,hp⟩ := hp
      obtain ⟨a,haI,haJ,haY,haX⟩ := BoundaryActualAtlas.lift_complete S hS side i j y x
        (hQU hy) hx hp
      have hu := BoundaryActualCore.overlap u.val a y haY
      have hv := BoundaryActualCore.overlap v.val a y haY
      rw [haI,haJ,haX] at hu hv
      rw [hu,hv,own]
    · rw [u.property.2 j x hx hp,v.property.2 j x hx hp]
  · rw [BoundaryActualCore.zeroOutside u.val j x hx,BoundaryActualCore.zeroOutside v.val j x hx]

theorem packetRestriction_surjective (i : (A).Chart) (Q : Set E) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) : Surjective (packetRestriction S hS side i Q hQ hQU) := by
  intro v
  have hs : tsupport v.val ⊆ Q := by
    apply closure_minimal _ hQ.isClosed
    intro x hx
    by_contra hn
    exact hx (v.property.2.1 x hn)
  obtain ⟨u,hu,hsupp⟩ := P038BoundaryCompactPacket.exists_originalBoundaryCore_ofCompactDeckPacket
    S hS side i Q hQ hQU v.val v.property.1 hs v.property.2.2
  have hown : ∀ x ∉ Q, u.val i x = 0 := by
    intro x hx
    rw [hu]
    exact v.property.2.1 x hx
  refine ⟨⟨u,hown,hsupp⟩,?_⟩
  apply Subtype.ext
  exact hu

def packetEquiv (i : (A).Chart) (Q : Set E) (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) :
    boundaryCompactStage S hS side i Q ≃ₗ[ℝ] compactPackets S hS side i Q :=
  LinearEquiv.ofBijective (packetRestriction S hS side i Q hQ hQU)
    ⟨packetRestriction_injective S hS side i Q hQ hQU,
      packetRestriction_surjective S hS side i Q hQ hQU⟩

def packetSynthesis (i : (A).Chart) (Q : Set E) (hQ : IsCompact Q) (hQU : Q ⊆ (A).domain i) :
    compactPackets S hS side i Q →ₗ[ℝ] boundaryCompactStage S hS side i Q :=
  (packetEquiv S hS side i Q hQ hQU).symm.toLinearMap

theorem packetSynthesis_readback (i : (A).Chart) (Q : Set E) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (v : compactPackets S hS side i Q) :
    (packetSynthesis S hS side i Q hQ hQU v).val.val i = v.val := by
  exact congrArg Subtype.val ((packetEquiv S hS side i Q hQ hQU).apply_symm_apply v)

theorem packetSynthesis_original (i : (A).Chart) (Q : Set E) (hQ : IsCompact Q)
    (hQU : Q ⊆ (A).domain i) (u : boundaryCompactStage S hS side i Q) :
    packetSynthesis S hS side i Q hQ hQU (packetRestriction S hS side i Q hQ hQU u) = u :=
  (packetEquiv S hS side i Q hQ hQU).symm_apply_apply u

#print axioms packetEquiv
#print axioms packetSynthesis_readback
#print axioms packetSynthesis_original
end P038.BoundaryCompactSynthesis
