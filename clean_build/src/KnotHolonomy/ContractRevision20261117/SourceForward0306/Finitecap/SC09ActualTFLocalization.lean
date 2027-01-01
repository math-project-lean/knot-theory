import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualFiniteTraces
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualFilledOverlapTrace
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ChartFormSupportIntegral
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09FiniteIntegralRecombine
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local notation "AF" => OmegaF x d n hn 4

theorem actualTF_supported_chart (p : Fc) (a : AF)
    (K : Set Fc) (hK : IsCompact K) (hSource : letI := capFilledChartedSpace x d n hn
      K ⊆ (extChartAt IF p).source) (hzero : ∀ y ∉ K, a.val y = 0) :
    letI := capFilledChartedSpace x d n hn
    actualTF x d n hn a = ∫ z in (extChartAt IF p).target, filledSignedCoefficient x d n hn p a z := by
  letI := capFilledChartedSpace x d n hn
  let e := extChartAt IF p
  let data := selectedCommonCut x d n hn
  let f := filledSignedCoefficient x d n hn p a
  have hsign : ContinuousOn (filledSign x d n p) e.target := by
    intro z hz
    exact tendsto_const_nhds.congr' (filledSign_germ x d n hn p z hz).symm
  have hcont : ContinuousOn f e.target :=
    hsign.smul (nativeChartCoefficient_continuousOn IF 4 p filledFrame a)
  have hZ (z : E4) (_ : z ∈ e.target) (hn : e.symm z ∉ K) : f z = 0 := by
    change filledSign x d n p z • nativeCoordinate IF 4 a.val p z filledFrame = 0
    unfold nativeCoordinate
    change filledSign x d n p z • (a.val (e.symm z)).compContinuousLinearMap _ filledFrame = 0
    rw [hzero (e.symm z) hn]
    simp
  have hMeas := filled_extendedTarget_measurable x d n hn p
  have hI (i : data.1) : IntegrableOn (fun z => data.2.weight i (e.symm z) • f z) e.target volume :=
    chartForm_weightIntegrable volume e hMeas (continuousOn_extChartAt p)
      (continuousOn_extChartAt_symm p) _ (data.2.smooth i).continuous K hK hSource f hcont hZ
  have hw (z : E4) (_ : z ∈ e.target) (_ : f z ≠ 0) :
      ∑ i : data.1, data.2.weight i (e.symm z) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using data.2.sumsToOne (e.symm z) (mem_univ _)
  unfold actualTF
  rw [LinearMap.sum_apply]
  change (∑ i : data.1, ∫ z in (extChartAt IF (termCenter x d n hn (data.2.label i))).target,
    filledWeightedCoefficient x d n hn (termCenter x d n hn (data.2.label i)) (data.2.weight i) a z) = _
  calc
    _ = ∑ i : data.1, ∫ z in e.target, data.2.weight i (e.symm z) • f z := by
      apply Finset.sum_congr rfl
      intro i hi
      exact filledWeightedOverlap_trace x d n hn (termCenter x d n hn (data.2.label i)) p
        (data.2.weight i) a (fun y hY => by
          by_contra hy
          exact hY ((termCenter_source x d n hn (data.2.label i))
            (data.2.subordinate i (subset_closure hy))))
        (fun y hy => hzero y (fun hyK => hy (hSource hyK)))
    _ = _ := finiteIntegral_recombine volume e.target hMeas
      (fun i z => data.2.weight i (e.symm z)) f hI hw

#print axioms actualTF_supported_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
