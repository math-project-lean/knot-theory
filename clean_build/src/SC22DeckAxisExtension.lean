import SC22DeckGeometry

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SurfaceLocalGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceFiniteFourier
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFullDiskTransition
open SourceActualCapNativeCoverTransition
open SourceCapFullDiskSmoothTransition SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph
open SourceCapFullModelDiffeomorph SourceCapSmoothChartReadback SourceCapCoverChartReadback

private def positiveAxisProductLinear (n : ℕ) : (E2 × E2) →L[ℝ] (E2 × E2) :=
  LinearMap.toContinuousLinearMap {
    toFun a := (a.1, nativeNormalRotation (deckRoot n) a.2)
    map_add' a b := Prod.ext rfl ((nativeNormalRotation (deckRoot n)).map_add a.2 b.2)
    map_smul' r a := Prod.ext rfl ((nativeNormalRotation (deckRoot n)).map_smul r a.2) }

/-- The literal ambient real-linear positive deck rotation on the original
four-dimensional axis chart. -/
def positiveAxisLinear (n : ℕ) : E4 →L[ℝ] E4 :=
  nativeCapModelCoordinates.toContinuousLinearMap.comp
    ((positiveAxisProductLinear n).comp nativeCapModelCoordinates.symm.toContinuousLinearMap)

theorem positiveAxisLinear_coordinates (n : ℕ) (a : E2 × E2) :
    positiveAxisLinear n (nativeCapModelCoordinates a) =
      nativeCapModelCoordinates (a.1, nativeNormalRotation (deckRoot n) a.2) := by
  change nativeCapModelCoordinates
    (positiveAxisProductLinear n (nativeCapModelCoordinates.symm (nativeCapModelCoordinates a))) = _
  rw [nativeCapModelCoordinates.symm_apply_apply]
  rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

private def positiveAxisChartRotation (n : ℕ) (p : CapSurface x)
    (a : CapFullChartDomain x d p) : CapFullChartDomain x d p :=
  (a.1, nativeFullDiskPositiveDeck n (capLocalNativeRadius x d) a.2)

private theorem positiveAxisChartRotation_map (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (a : CapFullChartDomain x d p) :
    capFilledPositiveDeck x d n (capFullChartMap x d n p a) =
      capFullChartMap x d n p (positiveAxisChartRotation x d n p a) := by
  rcases a with ⟨u,v⟩
  exact capFilledPositiveDeck_chart x d n hn p u v

theorem positiveAxis_source (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (y : CapFilledCarrier x d n)
    (hy : y ∈ (capFilledAxisChart x d n hn p).source) :
    capFilledPositiveDeck x d n y ∈ (capFilledAxisChart x d n hn p).source := by
  rw [capFilledAxisChart_source] at hy ⊢
  obtain ⟨a,rfl⟩ := hy
  rw [positiveAxisChartRotation_map x d n hn p a]
  exact mem_range_self (positiveAxisChartRotation x d n p a)

private theorem positiveAxis_fullModelCoordinates (n : ℕ) (p : CapSurface x)
    (a : CapFullChartDomain x d p) :
    (𝓡∂4) (capFullModelEmbedding x d p (positiveAxisChartRotation x d n p a)) =
      positiveAxisLinear n ((𝓡∂4) (capFullModelEmbedding x d p a)) := by
  change nativeCapModelCoordinates
      ((capContractibleModelMap x d p a.1).val, nativeNormalRotation (deckRoot n) a.2.val) =
    positiveAxisLinear n
      (nativeCapModelCoordinates ((capContractibleModelMap x d p a.1).val,a.2.val))
  exact (positiveAxisLinear_coordinates n
    ((capContractibleModelMap x d p a.1).val,a.2.val)).symm

theorem positiveAxis_coordinates (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (y : CapFilledCarrier x d n)
    (hy : y ∈ (capFilledAxisChart x d n hn p).source) :
    (𝓡∂4) ((capFilledAxisChart x d n hn p) (capFilledPositiveDeck x d n y)) =
      positiveAxisLinear n ((𝓡∂4) ((capFilledAxisChart x d n hn p) y)) := by
  rw [capFilledAxisChart_source] at hy
  obtain ⟨a,rfl⟩ := hy
  rw [positiveAxisChartRotation_map x d n hn p a,
    capFilledAxisChart_actual, capFilledAxisChart_actual]
  exact positiveAxis_fullModelCoordinates x d n p a

#print axioms positiveAxisLinear
#print axioms positiveAxis_source
#print axioms positiveAxis_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
