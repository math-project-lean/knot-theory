import BoundaryCompactPacket

/-! Literal aliases of the original fixed boundary packet geometry.
The helper uses the same original Name.num pattern already present in
BoundaryEnergyIdentity; kernel terms reference the original declarations. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.BoundaryPacketOriginal
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryActualAtlas BoundaryActualMixedColour
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Family.KnotTubeMap
local notation "E" => BoundaryI01Atlas.E3
local notation "E2" => EuclideanSpace ℝ (Fin 2)
universe u v
elab "originalBoundaryPacket% " n:ident : term => do
  let original := `KnotHolonomy.ContractRevision20261125.P003.P038BoundaryCompactPacket
  let target := ((Lean.Name.num (`_private ++ `BoundaryCompactPacket) 0) ++ original) ++ n.getId
  Lean.Meta.mkConstWithFreshMVarLevels target

abbrev bodyPoint := originalBoundaryPacket% bodyPoint
abbrev bodyColor := originalBoundaryPacket% bodyColor
abbrev punctured := originalBoundaryPacket% punctured
abbrev punctured_full := originalBoundaryPacket% punctured_full
abbrev punctured_reg := originalBoundaryPacket% punctured_reg
abbrev punctured_open := originalBoundaryPacket% punctured_open
abbrev bodyPoint_proj := originalBoundaryPacket% bodyPoint_proj
abbrev bodyPoint_smooth := originalBoundaryPacket% bodyPoint_smooth
abbrev vel := originalBoundaryPacket% vel
abbrev invVel := originalBoundaryPacket% invVel
abbrev vel_inv := originalBoundaryPacket% vel_inv
abbrev inv_vel := originalBoundaryPacket% inv_vel
abbrev vel_comp := originalBoundaryPacket% vel_comp
abbrev bodyColor_arrow := originalBoundaryPacket% bodyColor_arrow
abbrev fullColour_deck := originalBoundaryPacket% fullColour_deck
abbrev overlap_inverse_smooth := originalBoundaryPacket% overlap_inverse_smooth
abbrev arrowD_smooth := originalBoundaryPacket% arrowD_smooth

theorem continuous_eq_of_offAxis {U : Set E} (hU : IsOpen U)
    {W : Type v} [TopologicalSpace W] [T2Space W] {f g : E → W} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ x ∈ U, (splitModel x).2 ≠ 0 → f x = g x) {x : E} (hx : x ∈ U) : f x = g x := by
  by_cases hz : (splitModel x).2 = 0
  · let ξ : E2 → E := fun z => splitModel.symm ((splitModel x).1,z)
    have hξ : Continuous ξ := splitModel.symm.continuous.comp
      (continuous_const.prodMk continuous_id)
    have hξ0 : ξ 0 = x := by
      apply splitModel.injective
      change splitModel (splitModel.symm ((splitModel x).1,0)) = splitModel x
      rw [splitModel.apply_symm_apply]
      exact Prod.ext rfl hz.symm
    have hf' : ContinuousAt (f ∘ ξ) 0 := by
      have hc : ContinuousAt f (ξ 0) := by rw [hξ0]; exact hf.continuousAt (hU.mem_nhds hx)
      exact hc.comp hξ.continuousAt
    have hg' : ContinuousAt (g ∘ ξ) 0 := by
      have hc : ContinuousAt g (ξ 0) := by rw [hξ0]; exact hg.continuousAt (hU.mem_nhds hx)
      exact hc.comp hξ.continuousAt
    have hlim : f (ξ 0) = g (ξ 0) := by
      apply tendsto_nhds_unique_of_eventuallyEq
        (hf'.mono_left (show 𝓝[≠] (0 : E2) ≤ 𝓝 (0 : E2) from nhdsWithin_le_nhds))
        (hg'.mono_left (show 𝓝[≠] (0 : E2) ≤ 𝓝 (0 : E2) from nhdsWithin_le_nhds))
      have hD : ∀ᶠ z : E2 in 𝓝[≠] (0 : E2), ξ z ∈ U := by
        apply nhdsWithin_le_nhds
        apply hξ.continuousAt
        rw [hξ0]
        exact hU.mem_nhds hx
      have hn : ∀ᶠ z : E2 in 𝓝[≠] (0 : E2), z ≠ 0 := self_mem_nhdsWithin
      filter_upwards [hD,hn] with z hzD hzne
      apply he (ξ z) hzD
      change (splitModel (ξ z)).2 ≠ 0
      simpa only [ξ,splitModel.apply_symm_apply] using hzne
    simpa only [hξ0] using hlim
  · exact he x hx hz

#print axioms bodyColor_arrow
#print axioms fullColour_deck
#print axioms vel_comp
#print axioms overlap_inverse_smooth
#print axioms arrowD_smooth
#print axioms continuous_eq_of_offAxis
end P053.BoundaryPacketOriginal
end
