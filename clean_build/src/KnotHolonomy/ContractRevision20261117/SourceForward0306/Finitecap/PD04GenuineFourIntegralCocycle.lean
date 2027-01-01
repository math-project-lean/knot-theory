import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ConnectedComplexCochainLift
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalFourCubePrimitive
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
abbrev fourPointChains := integralRelativeChains ({(0:V 4)}ᶜ)
abbrev fourPointProj := ((integralRelativeChainSequence ({(0:V 4)}ᶜ)).g.f 4).hom
theorem four_below_top (j : ℕ) (lo : j ≤ 3) : Subsingleton (integralLocalHomology j (0:V 4)) := by
  have dim : Module.finrank ℝ (V 4) = 4 := by simp [V]
  have hd : 1 < Module.rank ℝ (V 4) := by rw [←Module.finrank_eq_rank,dim];norm_num
  letI : PathConnectedSpace ({(0:V 4)}ᶜ : Set (V 4)) := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_singleton_of_one_lt_rank hd 0)
  rcases j with _|j
  · exact integralRelativeZero_subsingleton _
  rcases j with _|j
  · exact connected_relative_one_vanishes _
  let e := (integralRelativeConnectingEquivOfContractible (j+1) (by omega) ({(0:V 4)}ᶜ)).trans (integralPuncturedSpaceSphereHomologyEquiv (V 4) (j+1))
  letI := integralSphereHomology_subsingleton 3 (j+1) (V 4) dim (by omega) (by omega)
  exact e.injective.subsingleton
theorem genuine_four_integral_cocycle :
    ∃ L : fourPointChains.X 4 →ₗ[ℤ] ℤ, (∀ w,L ((fourPointChains.d 5 4).hom w) = 0) ∧
      L (fourPointProj (cubeChain 4 fourOriginal)) = 1 := by
  obtain ⟨e,he,_⟩ := four_true_local_calibration
  obtain ⟨L,cl,h⟩ := original_integral_dual_lift fourPointChains 3 (original_relative_chains_projective _) four_below_top e.toLinearMap
  exact ⟨L,cl,by rw [←literalFourCycle_chain];exact (h literalFourCycle).trans he⟩
#print axioms genuine_four_integral_cocycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
