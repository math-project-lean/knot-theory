import P036OriginalTargetDensityCutoffBudget
import P036OriginalTargetDensityDominated

/-! Actual compact-tail approximation in every prescribed original jet
slot. The unchanged old H^m jetMap converges for the constructed native
compact candidates; this does not use A09 or a density hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalComplementMeasurableSpace originalComplementBorelSpace

def originalCutoffSequence (hS : S.GeometryConditions) (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (a : originalFiniteCore S p m) (n : ℕ) : originalFiniteCore S p m :=
  originalCutoffOldCore S hS p m R (2+(n:ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n)) a

theorem originalCutoffSequence_slot_tendsto (hS : S.GeometryConditions) (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (a : originalFiniteCore S p m) (j : Fin (m+1)) :
    Tendsto (fun n => MemLp.toLp
      (originalTensorJet S (originalCutoffSequence S hS p m R a n).val.val j.val)
      ((originalCutoffSequence S hS p m R a n).val.property.2 j)) atTop
      (𝓝 (MemLp.toLp (originalTensorJet S a.val.val j.val) (a.val.property.2 j))) := by
  obtain ⟨D,hD,hbound⟩ := originalCutoffOldCore_jet_uniform_bound S hS p m R a j
  let B : ASDGeometry.Complement S.completion → ℝ :=
    fun q => ‖(D+1) * originalJetNormSum S p m a q‖ ^ 2
  have hB : Integrable B S.measure :=
    ((originalJetNormSum_memLp S p m a).const_mul (D+1)).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  apply toLp_tendsto_of_dominated_sq _ _
    (fun n => (originalCutoffSequence S hS p m R a n).val.property.2 j)
    (a.val.property.2 j) B hB
  · intro n
    apply Eventually.of_forall
    intro q
    have hb := hbound (2+(n:ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n)) q
    have ha := originalJet_norm_le_sum S p m a j.val (Nat.le_of_lt_succ j.isLt) q
    have hnn := originalJetNormSum_nonneg S p m a q
    have hpos : 0 ≤ (D+1) * originalJetNormSum S p m a q := mul_nonneg (by linarith) hnn
    have hn : ‖originalTensorJet S (originalCutoffSequence S hS p m R a n).val.val j.val q -
        originalTensorJet S a.val.val j.val q‖ ≤ (D+1) * originalJetNormSum S p m a q := by
      calc
        _ ≤ ‖originalTensorJet S (originalCutoffSequence S hS p m R a n).val.val j.val q‖ +
            ‖originalTensorJet S a.val.val j.val q‖ := norm_sub_le _ _
        _ ≤ D * originalJetNormSum S p m a q + originalJetNormSum S p m a q := add_le_add hb ha
        _ = _ := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg
      (originalTensorJet S (originalCutoffSequence S hS p m R a n).val.val j.val q -
        originalTensorJet S a.val.val j.val q)) hn 2
    simpa only [B, Real.norm_eq_abs, abs_of_nonneg hpos] using hsq
  · apply Eventually.of_forall
    intro q
    have heq := originalCutoffOldCore_jet_eventually_eq S hS p m R a j.val q
    exact tendsto_const_nhds.congr' (heq.mono (fun n hn => hn.symm))

/-- The entire original finite-jet vector converges, simultaneously in
all slots through m, to the same original generator. -/
theorem originalCutoffSequence_jetMap_tendsto (hS : S.GeometryConditions) (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (a : originalFiniteCore S p m) :
    Tendsto (fun n => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p m
      (originalCutoffSequence S hS p m R a n)) atTop
      (𝓝 (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p m a)) := by
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp
    (tendsto_pi_nhds.mpr (fun j => originalCutoffSequence_slot_tendsto S hS p m R a j))

#print axioms originalCutoffSequence_slot_tendsto
#print axioms originalCutoffSequence_jetMap_tendsto
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
