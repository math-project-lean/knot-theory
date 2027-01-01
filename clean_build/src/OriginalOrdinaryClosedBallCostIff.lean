import OriginalOrdinaryClosedBallReturn
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualSeifertCap
open SourceActualBallSmoothInclusion SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110
open SourceActualCapProjectionMetric001 SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement SourceActualCapAttachment
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem originalOrdinaryBall_exactCostIff (n : ℕ) (hn:0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (T : Set (outgoingComplementOpen x d)) (a b:outgoingComplementOpen x d) (l:ℝ) :
    ambientPathLength (𝓡 4) (actualOutgoingMetricTensor x d n hn g) T a b l ↔
    ambientPathLength (𝓡∂ 4) (capDownstairsMetric x d n hn g) (actualOutgoingClosedBallPoint x d '' T)
      (actualOutgoingClosedBallPoint x d a) (actualOutgoingClosedBallPoint x d b) l := by
  refine ⟨originalOutgoingOrdinary_joinedLength x d n hn g T a b l,?_⟩
  let i := actualOutgoingClosedBallPoint x d
  let F := originalOrdinaryBallReturn x d a
  let G := capDownstairsMetric x d n hn g
  let H := actualOutgoingMetricTensor x d n hn g
  have go {p q:ClosedBall4} {s:ℝ} (h:ambientPathLength (𝓡∂ 4) G (i '' T) p q s) :
      ambientPathLength (𝓡 4) H T (F p) (F q) s := by
    induction h with
    | leg c sm ins =>
      let η:= F ∘ c
      have rc (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : c t∈originalOrdinaryBallRegion x d := by
        obtain ⟨z,_,hz⟩:=ins ht
        rw [←hz]
        exact ⟨z.val.property,z.property⟩
      have reg (t:ℝ) (ht:t∈Icc (0:ℝ) 1): ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 η t :=
        ((originalOrdinaryBallReturn_smoothAt x d a (rc t ht)).of_le (by simp)).comp t (sm t ht)
      have maps:MapsTo η (Icc (0:ℝ) 1) T := by
        intro t ht
        obtain ⟨z,hz,eq⟩:=ins ht
        change originalOrdinaryBallReturn x d a (c t)∈T
        rw [←eq,originalOrdinaryBallReturn_left]
        exact hz
      have post (t:ℝ) (ht:t∈Icc (0:ℝ) 1): (i ∘ η) =ᶠ[𝓝 t] c := by
        filter_upwards [(sm t ht).continuousAt.preimage_mem_nhds ((originalOrdinaryBallRegion_open x d).mem_nhds (rc t ht))] with s hs
        exact originalOrdinaryBallReturn_right x d a hs
      have cost : (∫ t in (0:ℝ)..1, ambientSpeed (𝓡 4) H η t) = ∫ t in (0:ℝ)..1, ambientSpeed (𝓡∂ 4) G c t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        rw [←originalOutgoingOrdinary_speed x d n hn g η t (reg t ht)]
        have hd := (post t ht).mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=𝓡∂ 4)
        let J := fun (q:ClosedBall4) (L:ℝ →L[ℝ] E4) => G q (L 1) (L 1)
        exact congrArg Real.sqrt (congrArg₂ J (post t ht).self_of_nhds hd)
      rw [←cost]
      exact .leg η reg maps
    | join _ _ ih jh => exact ih.join jh
  intro path
  simpa only [F,originalOrdinaryBallReturn_left] using go path

theorem originalOrdinaryBall_intrinsic (n : ℕ) (hn:0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (T : Set (outgoingComplementOpen x d)) (a b:outgoingComplementOpen x d) :
    ambientIntrinsic (𝓡 4) (actualOutgoingMetricTensor x d n hn g) T a b =
    ambientIntrinsic (𝓡∂ 4) (capDownstairsMetric x d n hn g) (actualOutgoingClosedBallPoint x d '' T)
      (actualOutgoingClosedBallPoint x d a) (actualOutgoingClosedBallPoint x d b) := by
  unfold ambientIntrinsic
  have rel := fun l=>propext (originalOrdinaryBall_exactCostIff x d n hn g T a b l)
  rw [show (fun l=>ambientPathLength (𝓡 4) (actualOutgoingMetricTensor x d n hn g) T a b l)=_ from funext rel]
#print axioms originalOrdinaryBall_exactCostIff
#print axioms originalOrdinaryBall_intrinsic
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
