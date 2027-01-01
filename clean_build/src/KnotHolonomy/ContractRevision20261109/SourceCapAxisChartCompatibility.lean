import KnotHolonomy.ContractRevision20261109.SourceCapNativeChartSmoothTransition

/-!
Actual H4 axis-chart compatibility, including all branch points and the
original boundary. The same coordinate changes are the proved native
deck rotation between actual charts, conjugated by the genuine model maps.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAxisChartCompatibility
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback SourceCapNativeChartSmoothTransition

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAxisCoordinatePartialDiffeomorph (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (EuclideanHalfSpace 4) (EuclideanHalfSpace 4) ∞ :=
  (((capFullModelPartialDiffeomorph x d p).symm.trans
    (capNativeChartPartialDiffeomorph x d n hn p q)).trans
      (capFullModelPartialDiffeomorph x d q))

theorem capAxisChartTransition_smoothOn (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞
      ((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q))
      ((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q)).source := by
  have hs : ((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q)).source ⊆
      (capAxisCoordinatePartialDiffeomorph x d n hn p q).source := by
    intro a h
    exact ⟨⟨h.1.1,⟨h.1.2,h.2.1⟩⟩,h.2.2⟩
  exact (capAxisCoordinatePartialDiffeomorph x d n hn p q).contMDiffOn_toFun.mono hs

theorem capAxisChartTransition_contDiffOn (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    ContDiffOn ℝ ∞
      ((𝓡∂ 4) ∘ ((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q)) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹'
        ((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q)).source ∩ range (𝓡∂ 4)) :=
  model_extended_contDiffOn_of_smoothOn (𝓡∂ 4) (capAxisChartTransition_smoothOn x d n hn p q)

#print axioms capAxisChartTransition_smoothOn
#print axioms capAxisChartTransition_contDiffOn
end KnotHolonomy.ContractRevision20261109.SourceCapAxisChartCompatibility
