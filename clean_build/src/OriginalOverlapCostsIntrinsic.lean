import IsolatedHistoricalOverlapReceiver
import OriginalIncomingTrueOrbitEquality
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
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
variable {N M : Type*} [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Model 4) M]
theorem originalOverlap_pushCosts (i:N→M) (G:N→ Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (W:Set M)
    {a b:N} {l:ℝ} (h:ambientPathLength (𝓡 4) G (i ⁻¹' W) a b l) :
    l∈overlapPieceCosts i G W (i a) (i b) := by
  induction h with
  | leg c sm ins => exact overlapChain.leg ⟨c,sm,(fun _ ht=>ins ht),rfl,rfl,rfl⟩
  | join _ _ ih jh => exact overlapChain.join ih jh
theorem originalOverlap_extractCosts (i:N→M) (inj:Injective i) (G:N→ Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (W:Set M)
    {a b:M} {l:ℝ} (h:l∈overlapPieceCosts i G W a b) :
    ∃ p q:N,i p=a ∧ i q=b ∧ ambientPathLength (𝓡 4) G (i ⁻¹' W) p q l := by
  change overlapChain (overlapOneLeg i G W) a b l at h
  induction h with
  | leg hl =>
    obtain ⟨c,sm,ins,a,b,cost⟩:=hl
    refine ⟨c 0,c 1,a,b,?_⟩
    rw [←cost]
    exact .leg c sm (fun _ ht=>ins ht)
  | join _ _ ih jh =>
    obtain ⟨p,q,pa,qe,left⟩:=ih
    obtain ⟨s,r,se,rb,right⟩:=jh
    have same : q=s := inj (qe.trans se.symm)
    subst s
    exact ⟨p,r,pa,rb,left.join right⟩
theorem originalOverlap_intrinsic (i:N→M) (inj:Injective i) (G:N→ Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (W:Set M) (a b:N) : overlapLengthInf (overlapPieceCosts i G W (i a) (i b))=
      ambientIntrinsic (𝓡 4) G (i ⁻¹' W) a b := by
  have eq:overlapPieceCosts i G W (i a) (i b)={l|ambientPathLength (𝓡 4) G (i ⁻¹' W) a b l} := by
    ext l; constructor
    · intro h
      obtain ⟨p,q,pa,qb,j⟩:=originalOverlap_extractCosts i inj G W h
      rw [inj pa,inj qb] at j
      exact j
    · exact originalOverlap_pushCosts i G W
  rw [eq];rfl
#print axioms originalOverlap_intrinsic
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
