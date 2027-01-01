import P043GlobalCoreEnergySupport
import P043OriginalEnergyReadback

/-! Finite original physical energies have the same actual common compact
support as the original core, including normal-axis charts. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalEnergySupport
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open NativeFiniteJets
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R) (K : Set (Completion.Ambient d)) (hK : IsCompact K)
  (hs : ∀i z,z∈(originalNativeAtlas S).domain i→ originalNativeProjection S i z∉K→s.val i z=0)

include hK hs in
theorem energy_zero (m : ℕ) (p : Completion.Ambient d) (hp : p∉K) :
    P043OriginalEnergyReadback.energy S hS R m s p=0 := by
  letI := S.completion.ambientT2
  obtain ⟨i,z,hz,rfl⟩ := (originalNativeAtlas S).covers p
  rw [(P043OriginalEnergyReadback.energy_spec S hS R m s).2.2.2 i z hz]
  exact P043GlobalCoreEnergySupport.energy_zero (originalNativeConnection S hS)
    (originalNativeMetric S hS) (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS) s K hK hs m i z hz hp

#print axioms energy_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOriginalEnergySupport
