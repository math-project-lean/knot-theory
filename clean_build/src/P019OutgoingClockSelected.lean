import P019OutgoingClockD7
import P019ClockOutgoingPhysicalCircle
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClockSelected
open GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer

open SourceCapNativeTubeDiffeomorph SourceActualCapLocalNativeTube
open P019Clock
open KnotHolonomy.Dots.Development.ReferenceConnection

open Geometry.GG02.OutgoingFields809
open P019OutgoingClock P019OutgoingClockQuotient


open SourceActualCapContractibleCharts SourceCapFilledChartedSpace SourceCapHalfspaceModel
open P019OutgoingClockD7 P019NormalOutgoingCalibration
variable (P : GP03Data x d n S hn D7)

/-- The original outgoing full-family axis endpoint at the given physical base. -/
theorem outgoing_axis_mem_fullPiece (z : outgoingParameterOpen x d) :
    Sum.inr z.val ∈ actual962FullPiece x d n := by
  change (capBranchedProjection x d n (capBranchInclusion x d n z.val)).val ∈ capAttachmentBall x d
  rw [capBranchedProjection_axis]
  exact z.property

def outgoingSourceIndex (z : outgoingParameterOpen x d) : Normalized809Index x d n S :=
  Sum.inl ⟨Sum.inr z.val, outgoing_axis_mem_fullPiece x d n z⟩

def outgoingSourceBase (z : outgoingParameterOpen x d) : capContractibleChart x d z.val :=
  ⟨z.val, capContractibleChart_self x d z.val⟩

/-- A continuous full-plane native source coordinate, at one fixed original
surface base and using the same measured positive normal correction. -/
def outgoingSourceCurve (z : outgoingParameterOpen x d) : C(ℂ, V4) where
  toFun w := (normalized809Coordinate x d n S hn (outgoingSourceIndex x d n S z)).symm
    (nativeCapModelCoordinates
      ((capContractibleModelMap x d z.val (outgoingSourceBase x d z)).val,
        Complex.orthonormalBasisOneI.repr
          (nativeCorrection (outgoingConjugate x d n S hn D7 P z) w)))
  continuous_toFun := (normalized809Coordinate x d n S hn (outgoingSourceIndex x d n S z)).symm.continuous.comp
    (nativeCapModelCoordinates.continuous.comp
      (continuous_const.prodMk
        (Complex.orthonormalBasisOneI.repr.continuous.comp
          (nativeCorrection (outgoingConjugate x d n S hn D7 P z)).continuous)))

theorem outgoingSourceCurve_eq_registered (z : outgoingParameterOpen x d)
    (w : ℂ) (hw : ‖w‖ < capLocalNativeRadius x d) :
    outgoingSourceCurve x d n S hn D7 P z w =
      registeredCoordinate x d n S hn z.val (outgoing_axis_mem_fullPiece x d n z)
        (outgoingPositiveNormalParameter x d n S hn D7 P z.val z
          (capContractibleChart_self x d z.val) w hw) := rfl

/-- The axis coordinate belongs to the genuine original outgoing native
window, before its positive gauge normalization. -/
theorem outgoingSourceCurve_zero_original (z : outgoingParameterOpen x d) :
    normalized809Coordinate x d n S hn (outgoingSourceIndex x d n S z)
        (outgoingSourceCurve x d n S hn D7 P z 0) ∈
      actual962NativeDomain x d n hn ⟨Sum.inr z.val, outgoing_axis_mem_fullPiece x d n z⟩ ∧
    actual962SameX x d n S hn ⟨Sum.inr z.val, outgoing_axis_mem_fullPiece x d n z⟩
      (normalized809Coordinate x d n S hn (outgoingSourceIndex x d n S z)
        (outgoingSourceCurve x d n S hn D7 P z 0)) =
      outgoingInclusion x d S.completion ⟨(sourceCap x d).map z.val, z.property⟩ := by
  let q : actual962FullPiece x d n := ⟨Sum.inr z.val, outgoing_axis_mem_fullPiece x d n z⟩
  let j := actual962Chart x d n hn q
  have ht : q.val ∈ j.target := actual962_center_target x d n hn q
  have hv : j.symm q.val ∈ actual962NativeDomain x d n hn q := by
    refine ⟨j.map_target ht, ?_⟩
    change j (j.symm q.val) ∈ actual962AxisWindow x d n hn q
    rw [j.right_inv ht]
    exact actual962_genuine_axis_window x d n hn z.val (outgoing_axis_mem_fullPiece x d n z)
  let a0 : CapFullChartDomain x d z.val :=
    (outgoingSourceBase x d z, ⟨0, by simpa using capLocalNativeRadius_pos x d⟩)
  have ha0 : capFullChartMap x d n z.val a0 = q.val :=
    capFullChartMap_axis x d n z.val (outgoingSourceBase x d z)
  have hparam : nativeFullParameter x d n hn z.val
      (outgoing_axis_mem_fullPiece x d n z) (j.symm q.val) hv = a0 := by
    apply capFullChartMap_injective x d n hn z.val
    rw [nativeFullParameter_map]
    exact (j.right_inv ht).trans ha0.symm
  have hcoord := nativeFullParameter_coordinates x d n hn z.val
    (outgoing_axis_mem_fullPiece x d n z) (j.symm q.val) hv
  rw [hparam] at hcoord
  have hz : normalized809Coordinate x d n S hn (outgoingSourceIndex x d n S z)
      (outgoingSourceCurve x d n S hn D7 P z 0) = j.symm q.val := by
    change (normalized809Coordinate x d n S hn (outgoingSourceIndex x d n S z))
      ((normalized809Coordinate x d n S hn (outgoingSourceIndex x d n S z)).symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simpa only [map_zero] using hcoord
  rw [hz]
  refine ⟨hv, ?_⟩
  change outgoingInclusion x d S.completion
      (actual962PiecePoint x d n q (j (j.symm q.val))) = _
  rw [j.right_inv ht]
  apply congrArg (outgoingInclusion x d S.completion)
  apply Subtype.ext
  rw [actual962_piece_point_val x d n q q.property]
  exact capBranchedProjection_axis x d n z.val

/-- The same axis coordinate lies in the normalized full-family source; the
base-open restriction is discharged using its original sign-data witness. -/
theorem outgoingSourceCurve_zero_mem (z : outgoingParameterOpen x d) :
    outgoingSourceCurve x d n S hn D7 P z 0 ∈
      (normalized809Family x d n S hn D7.charts.beta (outgoingSourceIndex x d n S z)).domain := by
  let q : actual962FullPiece x d n := ⟨Sum.inr z.val, outgoing_axis_mem_fullPiece x d n z⟩
  let sign := OriginalWeight809.outgoing809SignData x d n S hn q
  have h := outgoingSourceCurve_zero_original x d n S hn D7 P z
  change (normalized809Coordinate x d n S hn (outgoingSourceIndex x d n S z)
      (outgoingSourceCurve x d n S hn D7 P z 0)) ∈ actual962NativeDomain x d n hn q ∧
    actual962SameX x d n S hn q
      (normalized809Coordinate x d n S hn (outgoingSourceIndex x d n S z)
        (outgoingSourceCurve x d n S hn D7 P z 0)) ∈ sign.base
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hb := sign.center_base
  rw [sign.hit] at hb
  convert hb using 1
  congr 1

/-- Literal original full-family projection of a concrete cap source
coordinate. No finite selected endpoint or assumed compatibility equation is
used in this readback. -/
theorem full_family_projection_of_coordinate (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (a : CapFullChartDomain x d p)
    (ha : registeredCoordinate x d n S hn p hm a ∈
      (normalized809Family x d n S hn D7.charts.beta (Sum.inl ⟨Sum.inr p, hm⟩)).domain)
    (hphysical : (projectionInTube x d n p a).val.val ∈ capAttachmentBall x d) :
    (normalized809Family x d n S hn D7.charts.beta (Sum.inl ⟨Sum.inr p, hm⟩)).projection
      (registeredCoordinate x d n S hn p hm a) =
      outgoingPhysicalProjection x d n S p a hphysical := by
  let κ : Normalized809Index x d n S := Sum.inl ⟨Sum.inr p, hm⟩
  let v := normalized809Coordinate x d n S hn κ
    (registeredCoordinate x d n S hn p hm a)
  have h := normalized809_coordinate_readback x d n S hn D7.charts.beta κ
    (registeredCoordinate x d n S hn p hm a) ha
  have hd : v ∈ actual962NativeDomain x d n hn ⟨Sum.inr p, hm⟩ := h.1
  have hcoord := nativeFullParameter_coordinates x d n hn p hm v hd
  have hv : v = nativeCapModelCoordinates
      ((capContractibleModelMap x d p a.1).val, a.2.val) := by
    exact (normalized809Coordinate x d n S hn κ).apply_symm_apply _
  have hparam : nativeFullParameter x d n hn p hm v hd = a := by
    have hp := nativeCapModelCoordinates.injective (hcoord.trans hv)
    apply Prod.ext
    · apply (capContractibleModelMap_isOpenEmbedding x d p).injective
      exact Subtype.ext (congrArg Prod.fst hp)
    · exact Subtype.ext (congrArg Prod.snd hp)
  have hmap := nativeFullParameter_map x d n hn p hm v hd
  rw [hparam] at hmap
  rw [h.2]
  change outgoingInclusion x d S.completion
    (actual962PiecePoint x d n ⟨Sum.inr p, hm⟩
      (actual962Chart x d n hn ⟨Sum.inr p, hm⟩ v)) = _
  rw [← hmap]
  apply congrArg (outgoingInclusion x d S.completion)
  apply Subtype.ext
  exact actual962_piece_point_val x d n ⟨Sum.inr p, hm⟩ hphysical

open P019NormalOutgoingWindow

/-- The continuous curve is the exact original physical cap projection
wherever it belongs to the original full-family native source domain. -/
theorem outgoingSourceCurve_physical_projection (z : outgoingParameterOpen x d)
    (w : ℂ) (hw : ‖w‖ < outgoingPhysicalRadius x d z)
    (ha : outgoingSourceCurve x d n S hn D7 P z w ∈
      (normalized809Family x d n S hn D7.charts.beta (outgoingSourceIndex x d n S z)).domain) :
    (normalized809Family x d n S hn D7.charts.beta (outgoingSourceIndex x d n S z)).projection
      (outgoingSourceCurve x d n S hn D7 P z w) =
      outgoingPhysicalProjection x d n S z.val
        (outgoingPositiveNormalParameter x d n S hn D7 P z.val z
          (capContractibleChart_self x d z.val) w
          (hw.trans (outgoingPhysicalRadius_lt_native x d z)))
        (outgoing_positive_projection_in_physical_cap x d n S hn D7 P z.val z
          (capContractibleChart_self x d z.val) w hw) := by
  rw [outgoingSourceCurve_eq_registered x d n S hn D7 P z w
    (hw.trans (outgoingPhysicalRadius_lt_native x d z))] at ha ⊢
  exact full_family_projection_of_coordinate x d n S hn D7 z.val
    (outgoing_axis_mem_fullPiece x d n z)
    (outgoingPositiveNormalParameter x d n S hn D7 P z.val z
      (capContractibleChart_self x d z.val) w
      (hw.trans (outgoingPhysicalRadius_lt_native x d z))) ha
    (outgoing_positive_projection_in_physical_cap x d n S hn D7 P z.val z
      (capContractibleChart_self x d z.val) w hw)

/-- The same original full-family source curve projects to the already
verified whole positive physical cap circle, with one fixed base. -/
theorem outgoingSourceCurve_circle_projection (z : outgoingParameterOpen x d)
    (r : ℝ) (hr : 0 < r) (hR : r < outgoingPhysicalRadius x d z) (c : Circle)
    (ha : outgoingSourceCurve x d n S hn D7 P z (r • (c : ℂ)) ∈
      (normalized809Family x d n S hn D7.charts.beta (outgoingSourceIndex x d n S z)).domain) :
    (normalized809Family x d n S hn D7.charts.beta (outgoingSourceIndex x d n S z)).projection
      (outgoingSourceCurve x d n S hn D7 P z (r • (c : ℂ))) =
      outgoingPhysicalCirclePoint x d n S hn D7 P z.val z
        (capContractibleChart_self x d z.val) r hr hR c := by
  have hw : ‖r • (c : ℂ)‖ < outgoingPhysicalRadius x d z := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
    exact hR
  exact outgoingSourceCurve_physical_projection x d n S hn D7 P z _ hw ha

/-- A whole disk of the original positive native source lies in its actual
normalized family domain and in the original physical cap radius. -/
theorem exists_outgoing_full_source_radius (z : outgoingParameterOpen x d) :
    ∃ ε : ℝ, 0 < ε ∧ ε < outgoingPhysicalRadius x d z ∧
      ∀ w : ℂ, ‖w‖ < ε →
        outgoingSourceCurve x d n S hn D7 P z w ∈
          (normalized809Family x d n S hn D7.charts.beta (outgoingSourceIndex x d n S z)).domain := by
  have hopen := (normalized809Family x d n S hn D7.charts.beta
    (outgoingSourceIndex x d n S z)).domain_open
  have hnhds := (outgoingSourceCurve x d n S hn D7 P z).continuous.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds (outgoingSourceCurve_zero_mem x d n S hn D7 P z))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨ε, hε, hεbound⟩ := exists_between (lt_min hδ (outgoingPhysicalRadius_pos x d z))
  refine ⟨ε, hε, hεbound.trans_le (min_le_right _ _), ?_⟩
  intro w hw
  apply hsub
  rw [Metric.mem_ball, dist_zero_right]
  exact hw.trans (hεbound.trans_le (min_le_left _ _))

#print axioms outgoingSourceCurve_zero_original
#print axioms outgoingSourceCurve_zero_mem
#print axioms full_family_projection_of_coordinate
#print axioms outgoingSourceCurve_circle_projection
#print axioms exists_outgoing_full_source_radius
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClockSelected
