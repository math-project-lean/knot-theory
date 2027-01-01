import P026GG28DeckLinear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)



namespace P026GG28OutgoingDeck
open SourceCapHalfspaceModel SourceActualCapNormalCharts SourceActualCapContractibleCharts
open SourceActualCapLocalNativeTube SourceCapFilledChartEmbedding
open Geometry.GG02.Outgoing809 Geometry.GG02.OutgoingFields809 Geometry.GG02.Repair809
open P026GG28DeckLinear

/-- Iteration of the actual positive filled-cap deck on the original full chart. -/
theorem cap_full_chart_deck_iterate (hn : 0 < n) (p : CapSurface x)
    (a : CapFullChartDomain x d p) (k : ℕ) :
    (capFilledPositiveDeck x d n)^[k] (capFullChartMap x d n p a) =
      capFullChartMap x d n p
        (a.1, (nativeFullDiskPositiveDeck n (capLocalNativeRadius x d))^[k] a.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, capFilledPositiveDeck_chart x d n hn,
        Function.iterate_succ_apply']

private theorem phase_power (n k : ℕ) :
    (deckCircle n (k : ℤ) : ℂ) = deckRoot n ^ k := by
  rw [← retained1103_cp1196_current_positive_phase n]
  unfold deckCircle
  change Complex.exp _ = Complex.exp _ ^ k
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem full_disk_positive_iterate_value (n : ℕ) (r : ℝ)
    (v : Metric.ball (0 : E2) r) (k : ℕ) :
    ((nativeFullDiskPositiveDeck n r)^[k] v).val =
      normalRotation (deckCircle n (k : ℤ)) v.val := by
  have value : ∀ j : ℕ,
      Complex.orthonormalBasisOneI.repr.symm
        ((nativeFullDiskPositiveDeck n r)^[j] v).val =
      deckRoot n ^ j * Complex.orthonormalBasisOneI.repr.symm v.val := by
    intro j
    induction j with
    | zero => simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    | succ j ih =>
        rw [Function.iterate_succ_apply']
        change Complex.orthonormalBasisOneI.repr.symm
          (Complex.orthonormalBasisOneI.repr
            (deckRoot n * Complex.orthonormalBasisOneI.repr.symm
              ((nativeFullDiskPositiveDeck n r)^[j] v).val)) = _
        rw [LinearIsometryEquiv.symm_apply_apply, ih, pow_succ]
        ring
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [value]
  change _ = Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr
      ((deckCircle n (k : ℤ) : ℂ) * Complex.orthonormalBasisOneI.repr.symm v.val))
  rw [LinearIsometryEquiv.symm_apply_apply, phase_power]

theorem retained_deck_cap_coordinates (n : ℕ) (k : ZMod n) (t v : E2) :
    retained949Deck n k (nativeCapModelCoordinates (t, v)) =
      nativeCapModelCoordinates (t, normalRotation (deckCircle n (k.val : ℤ)) v) := by
  have hnrm : normalProjection (nativeCapModelCoordinates (t, v)) = v := by
    ext i
    fin_cases i
    · simpa [normalProjection_coordinates] using (actual966_normal_slots t v).1
    · simpa [normalProjection_coordinates] using (actual966_normal_slots t v).2
  change deckCoordinates n (k.val : ℤ) (nativeCapModelCoordinates (t, v)) = _
  rw [retained1103_cp1196_current_deck_coordinates, hnrm]
  ext i
  fin_cases i <;> rfl

/-- The actual outgoing filled-cap chart deck is the literal original normal
rotation on its whole chart source; this also identifies its axis derivative. -/
theorem outgoing_axis_deck_readback (hn : 0 < n) (p : CapSurface x)
    (hm : (Sum.inr p : CapFilledCarrier x d n) ∈ actual962FullPiece x d n)
    (k : ZMod n) (v : E4)
    (hv : v ∈ (actual962ChartAtAxis x d n S hn p hm).domain) :
    (actual962ChartAtAxis x d n S hn p hm).deck k v = retained949Deck n k v := by
  let q : actual962FullPiece x d n := ⟨Sum.inr p, hm⟩
  let j := actual962Chart x d n hn q
  let w := actual962Deck x d n hn q k v
  have read := actual962_deck_readback x d n hn q rfl k v hv
  have hw : w ∈ (actual962ChartAtAxis x d n S hn p hm).domain := read.2
  obtain ⟨a, ha, ca⟩ := actual966_axis_chart_coordinates x d n hn p hm v hv.1
  obtain ⟨b, hb, cb⟩ := actual966_axis_chart_coordinates x d n hn p hm w hw.1
  have maps : capFullChartMap x d n p b = capFullChartMap x d n p
      (a.1, (nativeFullDiskPositiveDeck n (capLocalNativeRadius x d))^[k.val] a.2) := by
    rw [hb, read.1, ← ha, cap_full_chart_deck_iterate x d n hn]
  have eq := capFullChartMap_injective x d n hn p maps
  rw [eq] at cb
  change w = retained949Deck n k v
  rw [← cb, ← ca, retained_deck_cap_coordinates, full_disk_positive_iterate_value]

#print axioms outgoing_axis_deck_readback
end P026GG28OutgoingDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306
