import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverCalculus
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder

/-- The actual covariant direction respects finite scalar combinations by its
ordinary product rule. The differentiability assumptions are internal leaves. -/
theorem actualCoverDirection_sum_smul {ι : Type} [Fintype ι]
    (B : ActualCoverCoefficients) (a : ι → Model 4 → ℝ) (g : ι → Model 4 → AdjointModel)
    (x v : Model 4) (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    actualCoverDirection B (fun y => ∑ i, a i y • g i y) v x =
      ∑ i, ((fderiv ℝ (a i) x v) • g i x + a i x • actualCoverDirection B (g i) v x) := by
  have hd (i : ι) := (ha i).hasFDerivAt.smul (hg i).hasFDerivAt
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hd i)
  have he : (∑ i, a i • g i) = (fun y => ∑ i, a i y • g i y) := by
    funext y
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [he] at hs
  change fderiv ℝ (fun y => ∑ i, a i y • g i y) x v + B x v (∑ i, a i x • g i x) = _
  rw [hs.fderiv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,map_sum,map_smul,
    actualCoverDirection,smul_add,Finset.sum_add_distrib]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.actualCoverDirection_sum_smul
