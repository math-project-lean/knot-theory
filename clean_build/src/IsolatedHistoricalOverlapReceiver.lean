import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricAssembly001
import IsolatedHistoricalCompetitorTransport

set_option maxHeartbeats 8000000

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open SourceActualTwoCapPieceDiffeomorph001 SourceActualTwoCapMetricPieces001 SourceActualTwoCapMetricAssembly001
open KnotHolonomy.FullContracts20261013.ASDGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))

def overlapPieceCosts {N M : Type*} [TopologicalSpace N] [ChartedSpace (Model 4) N] [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (i : N → M) (G : N → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (W : Set M) (a b : M) : Set ℝ :=
  {l | overlapChain (overlapOneLeg i G W) a b l}
def overlapLengthInf (C : Set ℝ) : ENNReal := ⨅ l : C,ENNReal.ofReal l.val

theorem outgoingSameWitnessOverlapCompetitors
    (gamma : ℝ) (cA : (outgoingComplementOpen x d)) (rA : retainedOriginalComplementOpen x d S.completion gamma) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let iC := outgoingComplementInclusion x d S.completion
    let iR := retainedOriginalComplementInclusion x d S.completion gamma
    let O := actualRetainedOriginalPoint x d n S gamma
    ∀ (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (capTensor : (outgoingComplementOpen x d) → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ),
      (∀ q u v,gX.tensor (iC q) (mfderiv (𝓡 4) (𝓡 4) iC q u) (mfderiv (𝓡 4) (𝓡 4) iC q v)=capTensor q u v) →
      (∀ q u v,gX.tensor (iR q) (mfderiv (𝓡 4) (𝓡 4) iR q u) (mfderiv (𝓡 4) (𝓡 4) iR q v)=
        S.metricData.metric.tensor (O q) (mfderiv (𝓡 4) (𝓡 4) O q u) (mfderiv (𝓡 4) (𝓡 4) O q v)) →
      ∀ W : Set (ActualTwoCapComplement x d S.completion), W ⊆ range iC ∩ range iR →
        let C := overlapPieceCosts iC capTensor W
        let R := overlapPieceCosts iR (actualRetainedMetricTensor x d n S gamma) W
        let X := overlapPieceCosts id gX.tensor W
        C = X ∧ R = X ∧ ∀ a b,overlapLengthInf (C a b)=overlapLengthInf (R a b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro iC iR O gX capTensor cap ret W sub C R X
  let eC := outgoingPieceDiffeomorph x d S.completion cA
  let eR := retainedPieceDiffeomorph x d S.completion gamma rA
  have fc : (eC : (outgoingComplementOpen x d) → _) = iC := funext (outgoingPieceDiffeomorph_apply x d S.completion cA)
  have fr : (eR : _ → _) = iR := funext (retainedPieceDiffeomorph_apply x d S.completion gamma rA)
  have sc : W ⊆ eC.target := by
    rw [show eC.target=range iC from outgoingPieceDiffeomorph_target x d S.completion cA]
    exact fun _ h=>(sub h).1
  have sr : W ⊆ eR.target := by
    rw [show eR.target=range iR from retainedPieceDiffeomorph_target x d S.completion gamma rA]
    exact fun _ h=>(sub h).2
  have cc := overlapOneLeg_transport eC (outgoingPieceDiffeomorph_mem_source x d S.completion cA) capTensor
    (fun q=>gX.tensor q) (by rw [fc]; exact cap) sc
  have rr := overlapOneLeg_transport eR (retainedPieceDiffeomorph_mem_source x d S.completion gamma rA)
    (actualRetainedMetricTensor x d n S gamma) (fun q=>gX.tensor q) (by rw [fr]; exact ret) sr
  rw [fc] at cc; rw [fr] at rr
  have HC : C = X := by unfold C X overlapPieceCosts; rw [cc]
  have HR : R = X := by unfold R X overlapPieceCosts; rw [rr]
  exact ⟨HC,HR,fun a b=>by rw [HC,HR]⟩
#print axioms outgoingSameWitnessOverlapCompetitors

theorem incomingSameWitnessOverlapCompetitors
    (gamma : ℝ) (cA : incomingComplementOpen) (rA : retainedOriginalComplementOpen x d S.completion gamma) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let iC := incomingComplementInclusion x d S.completion
    let iR := retainedOriginalComplementInclusion x d S.completion gamma
    let O := actualRetainedOriginalPoint x d n S gamma
    ∀ (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (capTensor : incomingComplementOpen → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ),
      (∀ q u v,gX.tensor (iC q) (mfderiv (𝓡 4) (𝓡 4) iC q u) (mfderiv (𝓡 4) (𝓡 4) iC q v)=capTensor q u v) →
      (∀ q u v,gX.tensor (iR q) (mfderiv (𝓡 4) (𝓡 4) iR q u) (mfderiv (𝓡 4) (𝓡 4) iR q v)=
        S.metricData.metric.tensor (O q) (mfderiv (𝓡 4) (𝓡 4) O q u) (mfderiv (𝓡 4) (𝓡 4) O q v)) →
      ∀ W : Set (ActualTwoCapComplement x d S.completion), W ⊆ range iC ∩ range iR →
        let C := overlapPieceCosts iC capTensor W
        let R := overlapPieceCosts iR (actualRetainedMetricTensor x d n S gamma) W
        let X := overlapPieceCosts id gX.tensor W
        C = X ∧ R = X ∧ ∀ a b,overlapLengthInf (C a b)=overlapLengthInf (R a b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro iC iR O gX capTensor cap ret W sub C R X
  let eC := incomingPieceDiffeomorph x d S.completion cA
  let eR := retainedPieceDiffeomorph x d S.completion gamma rA
  have fc : (eC : incomingComplementOpen → _) = iC := funext (incomingPieceDiffeomorph_apply x d S.completion cA)
  have fr : (eR : _ → _) = iR := funext (retainedPieceDiffeomorph_apply x d S.completion gamma rA)
  have sc : W ⊆ eC.target := by
    rw [show eC.target=range iC from incomingPieceDiffeomorph_target x d S.completion cA]
    exact fun _ h=>(sub h).1
  have sr : W ⊆ eR.target := by
    rw [show eR.target=range iR from retainedPieceDiffeomorph_target x d S.completion gamma rA]
    exact fun _ h=>(sub h).2
  have cc := overlapOneLeg_transport eC (incomingPieceDiffeomorph_mem_source x d S.completion cA) capTensor
    (fun q=>gX.tensor q) (by rw [fc]; exact cap) sc
  have rr := overlapOneLeg_transport eR (retainedPieceDiffeomorph_mem_source x d S.completion gamma rA)
    (actualRetainedMetricTensor x d n S gamma) (fun q=>gX.tensor q) (by rw [fr]; exact ret) sr
  rw [fc] at cc; rw [fr] at rr
  have HC : C = X := by unfold C X overlapPieceCosts; rw [cc]
  have HR : R = X := by unfold R X overlapPieceCosts; rw [rr]
  exact ⟨HC,HR,fun a b=>by rw [HC,HR]⟩
#print axioms incomingSameWitnessOverlapCompetitors

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
