import P013SmoothPrism
import GC12ActualSelectedSameHConjugation
import P023HistoricalDR03

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open P013SmoothPrism GC01 GC12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
  SourceActualCapInteriorModel SourceCapFilledChartedSpace

namespace P013SmoothPrism

/-- Coordinate extensions are unchanged by a literal change of subtype
presentation. The source map and homotopy readbacks are kept explicit. -/
theorem ChartPrismExtension.transport
    {X Z Y : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [ChartedSpace M Y]
    (ι : C(X,Y)) (h : C(unitInterval × X,X))
    (ι' : C(Z,Y)) (h' : C(unitInterval × Z,Z)) (r : Z → X)
    (hs : ∀ z, ι' z = ι (r z))
    (hh : ∀ q : unitInterval × Z, ι' (h' q) = ι (h (q.1,r q.2)))
    (he : ChartPrismExtension I ι h) : ChartPrismExtension I ι' h' := by
  intro y t p hp
  rw [hs] at hp
  obtain ⟨p',U,F,hU,hc,hF,hr⟩ := he (r y) t p hp
  refine ⟨p',U,F,hU,?_,hF,?_⟩
  · simpa only [hs] using hc
  · intro q hq hqU
    rw [hs] at hq hqU
    have a := hr (q.1,r q.2) hq hqU
    simpa only [hh,hs] using a
end P013SmoothPrism

namespace P013Actual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "Mcap" => ActualAuxiliaryDouble x d n hn
local notation "Fcap" => range (inclusion B true)

/-- The literal projection from the original clipped intersection. -/
def clippedIntoCap (S : Fcap → Set Mcap) (J : Set Fcap) :
    C(↥((⋂ p ∈ J,S p) ∩ Fcap),CapFilledCarrier x d n) :=
  ⟨fun y => projection B y.val,(projection_continuous B).comp continuous_subtype_val⟩

/-- Original selected-index transport preserves the actual smooth prism
extension, with the same `b`, `H`, and filled point at every time. -/
theorem selectedChartExtension
    (S : Fcap → Set Mcap) (a : Finset Fcap) (J : Set Fcap) (hJa : J ⊆ ↑a)
    (b : ↥((⋂ p ∈ J,S p) ∩ Fcap))
    (H : (ContinuousMap.id ↥((⋂ p ∈ J,S p) ∩ Fcap)).Homotopy
      (ContinuousMap.const _ b)) :
    letI := capFilledChartedSpace x d n hn
    ChartPrismExtension (𝓡∂ 4) (clippedIntoCap x d n hn S J) H.toContinuousMap →
      ChartPrismExtension (𝓡∂ 4) (DR03.localIntoCap x d n hn S a J).hom
        (actualSelectedIntersectionConjugateH x d n hn S a J hJa b H).toContinuousMap := by
  letI := capFilledChartedSpace x d n hn
  intro he
  let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
  apply ChartPrismExtension.transport (𝓡∂ 4) (clippedIntoCap x d n hn S J)
    H.toContinuousMap (DR03.localIntoCap x d n hn S a J).hom
    (actualSelectedIntersectionConjugateH x d n hn S a J hJa b H).toContinuousMap
    e.symm
  · intro z
    rfl
  · intro q
    rfl
  · exact he

#print axioms selectedChartExtension
end P013Actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306
