import P036OriginalTargetDensityCutoffOldCore
import P053N12RawDensityUniformCutoff
import KnotHolonomy.ContractRevision20261021.ScalarAdjointScalarAction

/-! Uniform finite-jet budget for the actual compact cutoff candidates.
The constants come from the proved original time-translation theorem;
the products are the original scalar action with the original connection. -/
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
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ScalarNativeJets
open KnotHolonomy.ContractRevision20261021.ScalarAdjointScalarAction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalComplementMeasurableSpace originalComplementBorelSpace

def originalJetNormSum (p m : ℕ) (a : originalFiniteCore S p m)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ∑ j : Fin (m+1), ‖originalTensorJet S a.val.val j.val q‖

theorem originalJetNormSum_nonneg (p m : ℕ) (a : originalFiniteCore S p m)
    (q : ASDGeometry.Complement S.completion) : 0 ≤ originalJetNormSum S p m a q :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem originalJet_norm_le_sum (p m : ℕ) (a : originalFiniteCore S p m)
    (j : ℕ) (hj : j ≤ m) (q : ASDGeometry.Complement S.completion) :
    ‖originalTensorJet S a.val.val j q‖ ≤ originalJetNormSum S p m a q :=
  Finset.single_le_sum (fun i _ => norm_nonneg (originalTensorJet S a.val.val i.val q))
    (Finset.mem_univ (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (m+1)))

theorem originalJetNormSum_memLp (p m : ℕ) (a : originalFiniteCore S p m) :
    MemLp (originalJetNormSum S p m a) 2 S.measure := by
  exact memLp_finset_sum Finset.univ (fun j _ => (a.val.property.2 j).norm)

/-- One finite constant bounds the chosen original jet slot uniformly in
the tail radius. The full original finite jet norm of a is the budget. -/
theorem originalCutoffOldCore_jet_uniform_bound (hS : S.GeometryConditions) (p m : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) p) (a : originalFiniteCore S p m) (j : Fin (m+1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (radius : ℝ) (hR : 2 ≤ radius)
      (q : ASDGeometry.Complement S.completion),
      ‖originalTensorJet S (originalCutoffOldCore S hS p m R radius hR a).val.val j.val q‖ ≤
        D * originalJetNormSum S p m a q := by
  classical
  choose B hB hbound using (fun i => originalTimeCutoffScalar_uniform_allJets S hS i)
  let C : ℝ := ∑ i : Fin (m+1), B i.val
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hB i.val)
  have hBi (i : ℕ) (hi : i ≤ m) : B i ≤ C :=
    Finset.single_le_sum (fun k _ => hB k.val)
      (Finset.mem_univ (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (m+1)))
  refine ⟨2 ^ j.val * C, mul_nonneg (pow_nonneg (by norm_num) _) hC, ?_⟩
  intro radius hR q
  have hb := nativeScalarAction_allJet_norm_bound S.bundle S.adjoint
    S.metricData.metric S.reference S.nativeAdjoint p j.val
    (originalTimeCutoffScalar S radius) a.val.val
    (originalTimeCutoffScalar_smooth S radius) a.val.property.1 (fun _ => 1) q
  have hconv := nativeLeibnizConvolution_bound j.val
    (fun i => scalarJetNorm S.metricData.metric (originalTimeCutoffScalar S radius)
      (originalTimeCutoffScalar_smooth S radius) i q)
    (fun k => ‖originalTensorJet S a.val.val k q‖)
    (C * originalJetNormSum S p m a q) (by
      intro i k hik
      have hi : i ≤ m := by omega
      have hk : k ≤ m := by omega
      apply mul_le_mul ((hbound i radius hR q).trans (hBi i hi))
        (originalJet_norm_le_sum S p m a k hk q) (norm_nonneg _) hC)
  rw [originalCutoffOldCore_value]
  exact (hb.trans hconv).trans_eq (by ring)

#print axioms originalJetNormSum_memLp
#print axioms originalCutoffOldCore_jet_uniform_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
