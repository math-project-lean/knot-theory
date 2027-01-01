import OriginalJoinedTransformed
import GloballyRegularOriginalLegs
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
open SourceActualIncomingMetricRestriction001 SourceActualTwoCapComplement
theorem actualIncomingSubtypeSpeed (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n:ℕ} {omega:ℝ}
    (S : ASDSetup.Raw.{u} d.disk n omega) (hn:0<n) (c:ℝ→incomingComplementOpen) (t:ℝ)
    (sm:ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) 1 c t) :
    ambientSpeed 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (Subtype.val ∘ c) t =
    ambientSpeed 𝓘(ℝ,E4) (incomingUpstairsTensor x d S hn) c t := by
  have sv : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (Subtype.val : incomingComplementOpen→incomingCapBall) := contMDiff_subtype_val
  have D:=mfderiv_comp t (sv.mdifferentiable (by simp) (c t)) (sm.mdifferentiableAt (by simp))
  have D1:=congrArg (fun L => L (1:ℝ)) D
  unfold ambientSpeed ambientVelocity
  dsimp only
  rw [D1]
  rfl
theorem actualIncomingSubtype_projectJoined (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n:ℕ} {omega:ℝ}
    (S : ASDSetup.Raw.{u} d.disk n omega) (hn:0<n) (U:Set incomingComplementOpen)
    {a b:incomingComplementOpen} {l:ℝ} (h:ambientPathLength 𝓘(ℝ,E4) (incomingUpstairsTensor x d S hn) U a b l) :
    ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (Subtype.val '' U) a.val b.val l := by
  induction h with
  | leg c sm ins =>
    have reg (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) 1 (Subtype.val ∘ c) t :=
      contMDiff_subtype_val.contMDiffAt.comp t (sm t ht)
    have inside : MapsTo (Subtype.val ∘ c) (Icc (0:ℝ) 1) (Subtype.val '' U) := fun t ht=>⟨c t,ins ht,rfl⟩
    have eq: (∫ t in (0:ℝ)..1,ambientSpeed 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (Subtype.val ∘ c) t)=
      ∫ t in (0:ℝ)..1,ambientSpeed 𝓘(ℝ,E4) (incomingUpstairsTensor x d S hn) c t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [uIcc_of_le zero_le_one] at ht
      exact actualIncomingSubtypeSpeed x d S hn c t (sm t ht)
    rw [←eq]
    exact .leg (Subtype.val ∘ c) reg inside
  | join _ _ ih jh => exact ih.join jh
#print axioms actualIncomingSubtype_projectJoined
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
