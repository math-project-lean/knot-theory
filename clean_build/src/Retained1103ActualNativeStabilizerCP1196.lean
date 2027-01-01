import Selected1029RetainedTensor
import Selected1061QuotientNullV2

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

/-- Direct coordinate readback of the current original registered deck map. -/
theorem retained1103_cp1196_current_deck_coordinates (n : ℕ) (k : ℤ) (z : Model 4) :
    deckCoordinates n k z = WithLp.toLp 2 ![z 0, z 1,
      (normalRotation (deckCircle n k) (normalProjection z)) 0,
      (normalRotation (deckCircle n k) (normalProjection z)) 1] := by
  ext i
  fin_cases i <;> simp [deckCoordinates, tangentialProjection, normalInclusion,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

/-- Both original rotation spellings are the same literal map. -/
theorem retained1103_cp1196_current_normal_rotation (c : Circle) (v : E2) :
    nativeNormalRotation (c : ℂ) v = normalRotation c v := by
  rfl

/-- The original positive generator has the literal primitive-root phase. -/
theorem retained1103_cp1196_current_positive_phase (n : ℕ) :
    (deckCircle n 1 : ℂ) = deckRoot n := by
  unfold deckCircle deckRoot
  simp only [Int.cast_one, mul_one]
  change Complex.exp (((2 * Real.pi / (n : ℝ)) : ℝ) * Complex.I) = _
  congr 1
  push_cast
  ring

/-- The literal normalized retained chart has trivial stabilizer at a
point whose original projection is off the divisor. -/
theorem retained1103_cp1196_regular_deck_freeness (hn : 0 < n) (β : ℝ)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (v : E4) (hv : v ∈ (retained809NormalizedChart x d n S hn β p bp).domain)
    (off : (retained809NormalizedChart x d n S hn β p bp).projection v ∉
      actualTwoCapDivisor x d S.completion)
    (k : ZMod n)
    (fix : (retained809NormalizedChart x d n S hn β p bp).deck k v = v) : k = 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  let r := (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm
  let z : E4 := r v
  have hz : normalProjection z ≠ 0 := by
    intro h
    exact off ((retained996_axis x d n S hn β p bp v hv).mpr
      ((GG13.normalProjection_eq_zero_iff z).mp h))
  have rot : deckCoordinates n (k.val : ℤ) z = z := by
    have he := congrArg (fun w : E4 => r w) fix
    change r (r.symm (retained949Deck n k z)) = z at he
    rw [r.apply_symm_apply] at he
    exact he
  have normalFix : normalRotation (deckCircle n (k.val : ℤ)) (normalProjection z) =
      normalProjection z := by
    rw [retained1103_cp1196_current_deck_coordinates] at rot
    ext j
    fin_cases j
    · simpa [normalProjection_coordinates] using congrArg (fun w : E4 => w 2) rot
    · simpa [normalProjection_coordinates] using congrArg (fun w : E4 => w 3) rot
  let w := normalProjection z
  have complex_ne : normalComplexCLM w ≠ 0 := by
    intro h
    apply hz
    have repr (u : E2) : Complex.orthonormalBasisOneI.repr (normalComplexCLM u) = u := by
      change Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm u) = u
      exact Complex.orthonormalBasisOneI.repr.apply_symm_apply u
    exact (repr w).symm.trans (by rw [h, map_zero])
  have linear : (deckCircle n (k.val : ℤ) : ℂ) * normalComplexCLM w = normalComplexCLM w := by
    rw [← retained1103_cp1196_current_normal_rotation] at normalFix
    simpa [nativeNormalRotation, normalComplexCLM, w] using congrArg normalComplexCLM normalFix
  have phaseOne : (deckCircle n (k.val : ℤ) : ℂ) = 1 :=
    mul_right_cancel₀ complex_ne (linear.trans (one_mul _).symm)
  have phase (j : ℕ) : (deckCircle n (j : ℤ) : ℂ) = deckRoot n ^ j := by
    rw [← retained1103_cp1196_current_positive_phase n]
    unfold deckCircle
    change Complex.exp _ = Complex.exp _ ^ j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow : deckRoot n ^ k.val = 1 := (phase k.val).symm.trans phaseOne
  have hdvd : n ∣ k.val := ((deckRoot_isPrimitiveRoot hn).pow_eq_one_iff_dvd k.val).mp hpow
  have hval : k.val = 0 := by
    by_contra h
    exact (Nat.not_le_of_gt k.val_lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdvd)
  rw [← ZMod.natCast_zmod_val k, hval, Nat.cast_zero]

#print axioms retained1103_cp1196_regular_deck_freeness

/-- On the literal chart in the original GG07 selection, each off-divisor
point has trivial stabilizer for that chart's own native order. -/
theorem selected1103_retained_cp1196_off_divisor_stabilizer
    (hn : 0 < n) (hS : S.GeometryConditions)
    (D : GG07Data x d n S hn)
    (i : Fin D.charts.finite.size) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D.charts.finite.index i = Sum.inr (Sum.inr (Sum.inl ⟨p, bp⟩))) :
    let C := D.charts.chart i
    ∀ v ∈ C.domain, C.projection v ∉ actualTwoCapDivisor x d S.completion →
      ∀ k : ZMod C.order, C.deck k v = v → k = 0 := by
  let C := D.charts.chart i
  let P : Registry809.Native949ChartData (ActualTwoCapAttachment x d S.completion) → Prop :=
    fun K => ∀ v ∈ K.domain, K.projection v ∉ actualTwoCapDivisor x d S.completion →
      ∀ k : ZMod K.order, K.deck k v = v → k = 0
  have ci : C = retained809NormalizedChart x d n S hn D.charts.beta p bp :=
    (selected1029_retained_full_tensor x d n S hn hS D i p bp hi).1
  have canonical : P (retained809NormalizedChart x d n S hn D.charts.beta p bp) := by
    intro v hv off k fix
    exact retained1103_cp1196_regular_deck_freeness x d n S hn D.charts.beta p bp v hv off k fix
  exact Eq.mpr (congrArg P ci) canonical

#print axioms selected1103_retained_cp1196_off_divisor_stabilizer
end KnotHolonomy.ContractRevision20261117.SourceForward0306
