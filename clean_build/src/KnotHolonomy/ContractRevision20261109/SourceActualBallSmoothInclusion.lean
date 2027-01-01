import KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas

/-!
The literal inclusion of the original ClosedBall4 into E4 is a smooth
immersion for the actual atlas just constructed. Smoothness into that same
ball is therefore equivalent to ambient smoothness; continuity is supplied
by the original subtype topology, not as a new input.
The local immersion argument specializes the original HalfspaceInclusion
proof to this actual ball and does not import that unqualified owner.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothInclusion
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open SourceActualBallSmoothAtlas

theorem actualBallSubtype_isImmersionOfComplement :
    IsImmersionOfComplement Unit (𝓡∂ 4) 𝓘(ℝ,E4) ∞ (Subtype.val : ClosedBall4 → E4) := by
  intro p
  let c := actualBallAmbientChart p
  have hdom : c.chart p∈IsManifold.maximalAtlas (𝓡∂ 4) ∞ ClosedBall4 :=
    IsManifold.subset_maximalAtlas ⟨p,rfl⟩
  have hcod : c.ambient∈IsManifold.maximalAtlas 𝓘(ℝ,E4) ∞ E4 :=
    c.ambient.mem_maximalAtlas_of_contMDiffOn c.smooth.contMDiffOn c.smooth_symm.contMDiffOn
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.prodUnique ℝ E4 Unit) (c.chart p) c.ambient
    (actualBallAmbientChart_source p) (actualBallAmbientChart_source p) hdom hcod
  intro u hu
  have hu' : (𝓡∂ 4).symm u∈(c.chart p).target ∧ u∈range (𝓡∂ 4) := by
    rwa [OpenPartialHomeomorph.extend_target] at hu
  have hcoord : ((𝓡∂ 4).symm u).val=u := (𝓡∂ 4).right_inv hu'.2
  have ht : ((𝓡∂ 4).symm u).val∈c.ambient.target := hu'.1
  rw [hcoord] at ht
  have hval : ((c.chart p).symm ((𝓡∂ 4).symm u)).val=c.ambient.symm ((𝓡∂ 4).symm u).val :=
    halfspaceChart_symm_val p c.ambient c.cut hu'.1
  change c.ambient (((c.chart p).symm ((𝓡∂ 4).symm u)).val)=u
  rw [hval,hcoord,c.ambient.right_inv ht]

theorem actualBallSubtype_contMDiff :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,E4) ∞ (Subtype.val : ClosedBall4 → E4) :=
  actualBallSubtype_isImmersionOfComplement.contMDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

theorem actualBall_contMDiff_iff_ambient (f : M → ClosedBall4) :
    ContMDiff I (𝓡∂ 4) ∞ f ↔ ContMDiff I 𝓘(ℝ,E4) ∞ (fun q => (f q).val) := by
  constructor
  · intro h
    exact actualBallSubtype_contMDiff.comp h
  · intro h
    apply (ContMDiff.iff_comp_isImmersionOfComplement actualBallSubtype_isImmersionOfComplement).mpr
    refine ⟨?_,h⟩
    exact h.continuous.subtype_mk (fun q => (f q).property)

theorem actualBall_contMDiffAt_iff_ambient (f : M → ClosedBall4) (q : M) :
    ContMDiffAt I (𝓡∂ 4) ∞ f q ↔ ContMDiffAt I 𝓘(ℝ,E4) ∞ (fun y => (f y).val) q := by
  constructor
  · intro h
    exact actualBallSubtype_contMDiff.contMDiffAt.comp q h
  · intro h
    apply (ContMDiffAt.iff_comp_isImmersionAtOfComplement
      (actualBallSubtype_isImmersionOfComplement (f q))).mpr
    have hc : ContinuousAt f q := tendsto_subtype_rng.mpr h.continuousAt
    exact ⟨hc,h⟩

#print axioms actualBallSubtype_isImmersionOfComplement
#print axioms actualBall_contMDiff_iff_ambient
#print axioms actualBall_contMDiffAt_iff_ambient
end KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothInclusion
