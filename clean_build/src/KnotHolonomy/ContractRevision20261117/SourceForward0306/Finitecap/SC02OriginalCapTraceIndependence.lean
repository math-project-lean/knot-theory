import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02NativeWeightedTopTrace
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02TrueFiniteSupportCover

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology MeasureTheory
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Form" => ActualNativeTopForm x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "C" => sc02Chart x d n hn
local notation "coeff" => signedTopCoefficient x d n hn
local notation "supportOf" => actualTopFormSupport x d n hn

def actualPartitionTrace {ι : Type*} [Fintype ι] {K : Set M}
    (P : NativeTracePartition x d n hn K ι) (a : Top) : ℂ :=
  ∑ i, chartTrace (C (P.center i)) (P.weights i) (coeff a.val (P.center i))

theorem traceWeight_mul_support_left (f g : M → ℝ) :
    tsupport (f*g) ⊆ tsupport f := by
  apply closure_mono
  intro p hp h0
  change f p = 0 at h0
  apply hp
  change f p * g p = 0
  rw [h0,zero_mul]

/-- Independence on the exact original cap for any two supported finite
partitions, on arbitrary chart centers of its actual native atlas. -/
theorem actualPartitionTrace_independent {ι κ : Type*} [Fintype ι] [Fintype κ]
    {K L : Set M} (P : NativeTracePartition x d n hn K ι)
    (Q : NativeTracePartition x d n hn L κ) (a : Top)
    (hK : supportOf a.val ⊆ K) (hL : supportOf a.val ⊆ L) :
    actualPartitionTrace x d n hn P a = actualPartitionTrace x d n hn Q a := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  unfold actualPartitionTrace
  apply finiteChartTrace_two_partitions
  · intro i z hz hz'
    have hm : (C (P.center i)).symm z ∈ supportOf a.val :=
      not_not.mp (fun h => hz' (signedTopCoefficient_zero x d n hn a.val (P.center i) z h))
    simpa only [finsum_eq_sum_of_fintype] using Q.sumsToOne _ (hL hm)
  · intro i z hz hz'
    have hm : (C (Q.center i)).symm z ∈ supportOf a.val :=
      not_not.mp (fun h => hz' (signedTopCoefficient_zero x d n hn a.val (Q.center i) z h))
    simpa only [finsum_eq_sum_of_fintype] using P.sumsToOne _ (hK hm)
  · intro i j
    apply weightedSignedTop_integrable x d n hn a (P.center i)
    · exact (P.continuous i).mul (Q.continuous j)
    · exact (traceWeight_mul_support_left x d n hn _ _).trans (P.subordinate i)
  · intro j i
    apply weightedSignedTop_integrable x d n hn a (Q.center j)
    · exact (Q.continuous j).mul (P.continuous i)
    · exact (traceWeight_mul_support_left x d n hn _ _).trans (Q.subordinate j)
  · intro i j
    exact weightedSignedTop_pair_trace x d n hn a _ _ _ _ (P.subordinate i) (Q.subordinate j)

theorem actualPartitionTrace_add {ι : Type*} [Fintype ι] {K : Set M}
    (P : NativeTracePartition x d n hn K ι) (a b : Top) :
    actualPartitionTrace x d n hn P (a+b) =
      actualPartitionTrace x d n hn P a + actualPartitionTrace x d n hn P b := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  unfold actualPartitionTrace
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change chartTrace (C (P.center i)) (P.weights i) (coeff (a.val+b.val) (P.center i)) = _
  rw [signedTopCoefficient_add]
  apply chartTrace_add
  · exact weightedSignedTop_integrable x d n hn a _ _ (P.continuous i) (P.subordinate i)
  · exact weightedSignedTop_integrable x d n hn b _ _ (P.continuous i) (P.subordinate i)

theorem actualPartitionTrace_smul {ι : Type*} [Fintype ι] {K : Set M}
    (P : NativeTracePartition x d n hn K ι) (c : ℂ) (a : Top) :
    actualPartitionTrace x d n hn P (c • a) = c • actualPartitionTrace x d n hn P a := by
  unfold actualPartitionTrace
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change chartTrace (C (P.center i)) (P.weights i) (coeff (c • a.val) (P.center i)) = _
  rw [signedTopCoefficient_complex_smul,chartTrace_complex_smul]

#print axioms actualPartitionTrace_independent
#print axioms actualPartitionTrace_add
#print axioms actualPartitionTrace_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
