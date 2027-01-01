import ReferenceFields
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH05
import P044NativeKadMeasure
import P044NativeKadD8

/-! C0306-369, original PH02 terminal. The fixed global scalar is the
actual native quarter-adjoint invariant, including its axis values.
PH01 supplies the actual polynomial/trace/frame laws. PH05 supplies the
same paired core and both finite bands and the per-a omitted ambient
zero. The integral uses the literal original embeddings and SAME (Q).mu.
No late solution or topological datum enters the global scalar definition. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020 NativeOriginalSolutionCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMeasureTransport001
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open P026OriginalContext P026Ordinary GG28Construction P030Original
open P037SameWitness P044AmbientTransport P044GlobalKad P044NativeKadMeasure
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (Complement S.completion) := borel _
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (paired : Paired x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "Q" => paired.Q
local notation "D38" => GG38Data.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "Kad" => P044NativeKad.k_ad x d n S hS hAb pos anchor hn Q hReduction
local notation "Fref" => Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference S.nativeAdjoint S.order
local notation "Kref" => fun a => ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric (Fref a)

/-- The terminal package includes the actual global pointwise invariant,
its entire atlas, both integrabilities and the same original integral. -/
structure PH02Data : Prop where
  quarterTrace : PH01Field_traceFactor x d n S hS hAb pos anchor hn Q hReduction D38
  quarterFrameArrow : PH01Field_frameArrow x d n S hS hAb pos anchor hn Q hReduction D38
  quarterFrameDeck : PH01Field_frameDeck x d n S hS hAb pos anchor hn Q hReduction D38
  quarterFourTangent : PH01Field_fourTangentArrow x d n S hS hAb pos anchor hn Q hReduction D38
  allNativeChartValues : ∀ (a : (Knot036.ReferenceFields.Solution S)) (i : (Q).D7.native.Chart) (z : E4),
    z ∈ (Q).D7.native.domain i →
    Kad ((Q).D7.native.projection i z) =
      P044NativeKad.chartDensity x d n S hS hAb pos anchor hn Q hReduction i z
  allNativeChartInvariance : ∀ (a : (Knot036.ReferenceFields.Solution S)) (i j : (Q).D7.native.Chart) (z y : E4),
    z ∈ (Q).D7.native.domain i → y ∈ (Q).D7.native.domain j →
    (Q).D7.native.projection i z = (Q).D7.native.projection j y →
    P044NativeKad.chartDensity x d n S hS hAb pos anchor hn Q hReduction i z =
      P044NativeKad.chartDensity x d n S hS hAb pos anchor hn Q hReduction j y
  allChartContinuity : ∀ (a : (Knot036.ReferenceFields.Solution S)) (i : (Q).D7.native.Chart),
    ContinuousOn (P044NativeKad.chartDensity x d n S hS hAb pos anchor hn Q hReduction i)
      ((Q).D7.native.domain i)
  normalPolynomialIncludingAxis : ∀ (a : (Knot036.ReferenceFields.Solution S)) (i : (Q).D7.native.Chart)
    (p : Completion.Surface d.disk) (v : retained949Domain x d n S p),
    (Q).D7.charts.finite.index i = .inr (.inr (.inl ⟨p,v⟩)) →
    ∀ z : E4, z ∈ (Q).D7.native.domain i →
      Kad ((Q).D7.native.projection i z) =
        P044NativeKad.normalDensity x d n S hS hAb pos anchor hn Q hReduction i p v z
  normalVolumeSameD8 : ∀ (i : (Q).D7.native.Chart) (p : Completion.Surface d.disk)
    (v : retained949Domain x d n S p),
    (Q).D7.charts.finite.index i = .inr (.inr (.inl ⟨p,v⟩)) → ∀ z : E4,
      P044NativeKadD8.normalD8SignedVolume x d n S anchor hn Q i p v z =
        KnotHolonomy.ContractRevision20261020.NativeNormalCoverSignedDensity.actualNormalCoverSignedDensity
          S p ((retained950NativeGauge (retained984Weight x d n S p v.val)).symm z)
  retainedReferenceDensity : ∀ (a : (Knot036.ReferenceFields.Solution S)) (i : (Q).D7.native.Chart)
    (p : Completion.Surface d.disk) (v : retained949Domain x d n S p),
    (Q).D7.charts.finite.index i = .inr (.inr (.inl ⟨p,v⟩)) →
    ∀ z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart,
      retained950NativeGauge (retained984Weight x d n S p v.val) z.val ∈ (Q).D7.native.domain i →
      retainedPH01SignedDensity x d n S hS hAb pos anchor hn Q hReduction i p v z =
        Kref a (coverPoint n (S.atlas.charts p).chart z)
  normalPhysicalReference : ∀ (a : (Knot036.ReferenceFields.Solution S)) (i : (Q).D7.native.Chart)
    (p : Completion.Surface d.disk) (v : retained949Domain x d n S p),
    (Q).D7.charts.finite.index i = .inr (.inr (.inl ⟨p,v⟩)) →
    ∀ z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart,
      retained950NativeGauge (retained984Weight x d n S p v.val) z.val ∈ (Q).D7.native.domain i →
      Kad ((Q).D7.native.projection i
        (retained950NativeGauge (retained984Weight x d n S p v.val) z.val)) =
        Kref a (coverPoint n (S.atlas.charts p).chart z)
  ordinaryPhysicalReference : ∀ (a : (Knot036.ReferenceFields.Solution S)) (i : (Q).D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain),
    (Q).D7.charts.finite.index i = .inr (.inr (.inr ⟨q,v⟩)) →
    ∀ z : E4, z ∈ (Q).D7.native.domain i →
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      Kad ((Q).D7.native.projection i z) = Kref a (ordinaryPoint x d S q v z)
  flatCapValues : ∀ (a : (Knot036.ReferenceFields.Solution S)) (i : (Q).D7.native.Chart),
    P026Curvature.isCapIndex x d S ((Q).D7.charts.finite.index i) →
    ∀ z : E4, z ∈ (Q).D7.native.domain i → Kad ((Q).D7.native.projection i z) = 0
  samePhysicalMeasure :
    (Q).mu.restrict (range (retainedOriginalInclusion x d S.completion (Q).beta)) =
      actualRetainedOriginalMeasureOnX x d S (Q).beta
  physicalAxisNull : (Q).mu (actualTwoCapDivisor x d S.completion) = 0
  bothRetainedBandsAndTails : PH05Data x d n hn S hS anchor paired
  nativeRepresentative : ∀ a : (Knot036.ReferenceFields.Solution S),
    Kad =ᵐ[(Q).mu] transportRepresentative x d n hn S anchor paired
  bothIntegrabilities : ∀ a : (Knot036.ReferenceFields.Solution S), Integrable Kad (Q).mu ∧ Integrable (Kref a) S.measure
  integralEachOriginal : ∀ a : (Knot036.ReferenceFields.Solution S),
    (∫ y, Kad y ∂(Q).mu) = ∫ q, Kref a q ∂S.measure

/-- Exact PH05 omitted curvature is used to discharge the ambient support
condition in the literal retained pushforward integral. -/
theorem ph02_integral_from_PH05 (D5 : PH05Data x d n hn S hS anchor paired) (a : (Knot036.ReferenceFields.Solution S)) :
    (∫ y, Kad y ∂(Q).mu) = ∫ q, Kref a q ∂S.measure := by
  have hsupp : ∀ q : Completion.Ambient d.disk,
      q ∉ P044Retained.retainedAmbient x d n hn S anchor paired →
      originalScalarExtension x d n S (canonicalKappa S) q = 0 := by
    classical
    intro q hq
    by_cases hr : q ∈ range (Subtype.val : Complement S.completion → Completion.Ambient d.disk)
    · obtain ⟨r,rfl⟩ := hr
      rw [originalScalarExtension_on,canonicalKappa_eq_each_original_solution S a]
      have hz := D5.originalAmbientOmitted a r hq
      unfold ASDClosedGraph.curvatureKappaDensity
      simp [ASDClosedGraph.traceWedgeCoefficient,ASDAdjoint.AdjointFiber.toEnd,hz]
    · exact Function.extend_apply' _ _ q hr
  calc
    _ = ∫ y, transportRepresentative x d n hn S anchor paired y ∂(Q).mu :=
      integral_congr_ae (k_ad_ae_representative x d n hn S hS hAb pos anchor paired Q hReduction a)
    _ = ∫ q, Kref a q ∂S.measure := by
      change (∫ y, retainedScalarExtension x d n hn S anchor paired
        (originalScalarExtension x d n S (canonicalKappa S)) y ∂(Q).mu) = _
      rw [retainedScalarExtension_integral x d n hn S anchor paired _ hsupp,
        originalScalarExtension_integral,canonicalKappa_eq_each_original_solution S a]

/-- This is the actual PH01/PH05 receiver on the unchanged original Q/B. -/
def PH02Data.ofPH01PH05
    (D1 : PH01Data x d n S hS hAb pos anchor hn Q hReduction D38)
    (D5 : PH05Data x d n hn S hS anchor paired) :
    PH02Data x d n hn S hS hAb pos anchor paired hReduction where
  quarterTrace := D1.traceFactor
  quarterFrameArrow := D1.frameArrow
  quarterFrameDeck := D1.frameDeck
  quarterFourTangent := D1.fourTangentArrow
  allNativeChartValues := P044NativeKad.k_ad_each_original_chart x d n S hS hAb pos anchor hn Q hReduction
  allNativeChartInvariance := fun a => P044NativeKad.chartDensity_same_projection x d n S hS hAb pos anchor hn Q hReduction
    (Fref a) (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order a)
  allChartContinuity := fun a => P044NativeKad.chartDensity_continuousOn x d n S hS hAb pos anchor hn Q hReduction
    (Fref a) (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order a)
  normalPolynomialIncludingAxis := by
    intro a i p v hi z hz
    exact (P044NativeKad.k_ad_each_original_chart x d n S hS hAb pos anchor hn Q hReduction a i z hz).trans
      (P044NativeKad.chartDensity_normal x d n S hS hAb pos anchor hn Q hReduction i p v hi z)
  normalVolumeSameD8 := P044NativeKadD8.normalD8SignedVolume_eq x d n S hS anchor hn Q
  retainedReferenceDensity := fun a => D1.retainedReference (Fref a)
    (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order a)
  normalPhysicalReference := by
    intro a i p v hi z hz
    exact (P044NativeKad.k_ad_each_original_chart x d n S hS hAb pos anchor hn Q hReduction a i _ hz).trans
      ((P044NativeKad.chartDensity_normal x d n S hS hAb pos anchor hn Q hReduction i p v hi _).trans
        ((P044NativeKad.normalDensity_eq_original x d n S hS hAb pos anchor hn Q hReduction
          (Fref a) (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference S.nativeAdjoint S.order a) i p v hi z hz).trans
          (congrFun (canonicalKappa_eq_each_original_solution S a) _)))
  ordinaryPhysicalReference := by
    intro a i q v hi z hz
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    exact (P044NativeKad.k_ad_each_original_chart x d n S hS hAb pos anchor hn Q hReduction a i z hz).trans
      ((P044NativeKad.chartDensity_ordinary x d n S hS hAb pos anchor hn Q hReduction i q v hi z hz).trans
        ((canonicalKappa_ordinary_quarter_readback x d n S hS hAb pos anchor hn Q hReduction
          (Fref a) (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference S.nativeAdjoint S.order a) i q v hi z _).symm.trans
          (congrFun (canonicalKappa_eq_each_original_solution S a) _)))
  flatCapValues := by
    intro a i hi z hz
    exact (P044NativeKad.k_ad_each_original_chart x d n S hS hAb pos anchor hn Q hReduction a i z hz).trans
      (P044NativeKad.chartDensity_eq_zero_of_quarter_zero x d n S hS hAb pos anchor hn Q hReduction i z
        (D1.flatCaps i hi z))
  samePhysicalMeasure := same_retained_measure x d n hn S anchor paired
  physicalAxisNull := (Q).D11.native.physicalAxisNull
  bothRetainedBandsAndTails := D5
  nativeRepresentative := k_ad_ae_representative x d n hn S hS hAb pos anchor paired Q hReduction
  bothIntegrabilities := fun a =>
    ⟨actual_k_ad_integrable x d n hn S hS hAb pos anchor paired Q hReduction a,
      P044ReferenceKappa.eachOriginalSolution_referenceKappa_integrable_of_abelian S hS hAb a⟩
  integralEachOriginal := ph02_integral_from_PH05 x d n hn S hS hAb pos anchor paired hReduction D5

def PH02Data.ofOriginal : PH02Data x d n hn S hS hAb pos anchor paired hReduction :=
  PH02Data.ofPH01PH05 x d n hn S hS hAb pos anchor paired hReduction
    (PH01Data.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)
    (PH05Data.ofOriginal x d n hn S hS anchor paired hAb)

/-- Literal original PH02 final export for each late actual solution. -/
theorem reference_ambient_integral (a : (Knot036.ReferenceFields.Solution S)) :
    Integrable Kad (Q).mu ∧ Integrable (Kref a) S.measure ∧
      (∫ y, Kad y ∂(Q).mu) = ∫ q, Kref a q ∂S.measure :=
  let D := PH02Data.ofOriginal x d n hn S hS hAb pos anchor paired hReduction
  ⟨(D.bothIntegrabilities a).1,(D.bothIntegrabilities a).2,D.integralEachOriginal a⟩

#print axioms PH02Data.ofPH01PH05
#print axioms PH02Data.ofOriginal
#print axioms reference_ambient_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306
