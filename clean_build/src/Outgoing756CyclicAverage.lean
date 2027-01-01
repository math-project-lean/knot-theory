import Outgoing756LocalizedCutoff
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod

def outgoing756Average (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (F : CapFilledCarrier x d n → ℝ) (q : CapFilledCarrier x d n) : ℝ :=
  (∑ j ∈ Finset.range n, F ((capFilledPositiveDeck x d n)^[j] q)) / n

theorem outgoing756Average_smooth (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (F : CapFilledCarrier x d n → ℝ) :
    letI := capFilledChartedSpace x d n hn
    ∀ (_sf : ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ F),
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ (outgoing756Average x d n F) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sf
  apply ContMDiff.div_const
  exact ContMDiff.sum (fun j _ => sf.comp ((capFilledPositiveDeck_smooth x d n hn).of_le (by simp) |>.iterate j))

theorem outgoing756Average_zero (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (F : CapFilledCarrier x d n → ℝ) (a : CapFilledCarrier x d n)
    (zero : ∀ j<n,F ((capFilledPositiveDeck x d n)^[j] a)=0) : outgoing756Average x d n F a=0 := by
  simp only [outgoing756Average]
  rw [Finset.sum_eq_zero (fun j hj => zero j (Finset.mem_range.mp hj)),zero_div]

theorem outgoing756Average_one (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (F : CapFilledCarrier x d n → ℝ) (a : CapFilledCarrier x d n)
    (one : ∀ j<n,F ((capFilledPositiveDeck x d n)^[j] a)=1) : outgoing756Average x d n F a=1 := by
  unfold outgoing756Average
  have he : (∑ j ∈ Finset.range n,F ((capFilledPositiveDeck x d n)^[j] a))=(n:ℝ) := by
    simp only [Finset.sum_congr rfl (fun j hj => one j (Finset.mem_range.mp hj)),Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_one]
  rw [he,div_self (Nat.cast_ne_zero.mpr hn.ne')]

theorem outgoing756Average_invariant (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (_hn : 0<n) (F : CapFilledCarrier x d n → ℝ) (q : CapFilledCarrier x d n) :
    outgoing756Average x d n F (capFilledPositiveDeck x d n q)=outgoing756Average x d n F q := by
  let D := capFilledPositiveDeck x d n
  have per : D^[n] q=q := by
    exact capFilledPositiveDeck_iterate_period x d n q
  have h1 := Finset.sum_range_succ (fun j=>F (D^[j] q)) n
  have h2 := Finset.sum_range_succ' (fun j=>F (D^[j] q)) n
  have sums : (∑ j ∈ Finset.range n,F (D^[j+1] q))=(∑ j ∈ Finset.range n,F (D^[j] q)) := by
    simp only [per,Function.iterate_zero,id_eq] at h1 h2
    linarith
  unfold outgoing756Average
  simpa only [D,Function.iterate_succ_apply] using congrArg (fun t : ℝ => t/(n:ℝ)) sums
#print axioms outgoing756Average_smooth
#print axioms outgoing756Average_invariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
