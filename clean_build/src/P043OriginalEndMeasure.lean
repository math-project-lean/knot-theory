import P037SameOriginalWitness

/-! The actual original S.measure on the whole positive end, obtained by
specializing the preserved original product-end measure theorem. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEndMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
attribute [local instance]
  KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure.instMeasurableSpaceComplement
  KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure.instBorelSpaceComplement
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
include hS

theorem original_measure_preserving (anchor : Circle) (side : Bool) :
    MeasurePreserving (nativeProductEndPoint S.completion side)
      (nativeProductEndTailMeasure K (n:ℝ) side)
      (S.measure.restrict (nativeProductEndPoint S.completion side ''
        nativeProductEndTail K side)) :=
  nativeProductEndPoint_tail_measurePreserving S.completion n S.metricData
    hS.metric S.measure hS.volume anchor side

theorem original_pushforward (anchor : Circle) (side : Bool) :
    Measure.map (nativeProductEndPoint S.completion side)
      (nativeProductEndTailMeasure K (n:ℝ) side)=
      S.measure.restrict (nativeProductEndPoint S.completion side ''
        nativeProductEndTail K side) :=
  (original_measure_preserving S hS anchor side).map_eq

theorem original_domination (anchor : Circle) (side : Bool) :
    Measure.map (nativeProductEndPoint S.completion side)
      (nativeProductEndTailMeasure K (n:ℝ) side)≤S.measure := by
  rw [original_pushforward S hS anchor side]
  exact Measure.restrict_le_self

#print axioms original_measure_preserving
#print axioms original_pushforward
#print axioms original_domination
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEndMeasure
