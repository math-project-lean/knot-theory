import ReferenceFields
import P044GlobalKadOrdinary

/-! The ordinary PH01 density uses the SAME D8 metric on the true
ordinaryPoint differential, with its original signed physical volume. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeKad
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG08Reentry1032 GG08Reentry1034 GG08Reentry1040
open NativeNormalCoverSignedDensity NativeNormalCoverTangentBasis
open NativeCurvatureTraceBounds NativeAdjointModelIdentification
open Geometry.GG02.Reentry996
open P044GlobalKad P044ReferenceKappa
open P026OriginalContext GG28Construction P026Ordinary P026OrdinaryCurvature P030Original

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction

/-- Same native PH01 quarter trace in the original real metric. -/
theorem quarterPair_eq_inner (i : Q.D7.native.Chart)
    (a b : selectedFibre x d n S hS hAb anchor hn Q.D7 i) :
    quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction i a b =
      -2 * inner ℝ a b := by
  rw [quarterAdjointPair_eq_native_matrix,modelMatrix_traceProduct,
    realTraceProduct_eq,LinearIsometryEquiv.inner_map_map]

theorem quarterSix_continuousOn (i : Q.D7.native.Chart) (w : Fin 4 → E4) :
    ContinuousOn (fun z => quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z w)
      (Q.D7.native.domain i) := by
  have hc := ((P).D32.smooth i).continuousOn
  have he (v : Fin 2 → E4) : ContinuousOn (fun z => (P).D32.curvature i z v)
      (Q.D7.native.domain i) := by
    exact (ContinuousAlternatingMap.apply ℝ E4 _ v).continuous.comp_continuousOn hc
  simp only [quarterCurvatureSix,quarterPair_eq_inner]
  exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul ((he _).inner (he _)))

/-- The normal polynomial uses the actual transported original basis and
full signed normal-cover volume. Its definition includes the axis. -/
def normalDensity (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : E4) : ℝ :=
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  ((1 / (8 * Real.pi^2) : ℝ) *
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z
      (fun j => L (EuclideanSpace.basisFun (Fin 4) ℝ j))) /
    actualNormalCoverSignedDensity S p (L.symm z)

theorem normalDensity_eq_original
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i) :
    normalDensity x d n S hS hAb pos anchor hn Q hReduction i p a
        (retained950NativeGauge (retained984Weight x d n S p a.val) z.val) =
      canonicalKappa S (coverPoint n (S.atlas.charts p).chart z) := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  let b := actualAtlasCoverTangentBasis S hS p z
  have hb : (b : Fin 4 → _) = fun j => coverTangent n (S.atlas.charts p).chart z
      (EuclideanSpace.basisFun (Fin 4) ℝ j) :=
    funext (actualAtlasCoverTangentBasis_apply S hS p z)
  have hq := quarterCurvatureSix_retained_physical x d n S hS hAb pos anchor hn Q hReduction
    Fref hFref i p a hi z hz (fun j => L (EuclideanSpace.basisFun (Fin 4) ℝ j))
  dsimp only at hq
  simp only [L,ContinuousLinearEquiv.symm_apply_apply] at hq
  rw [← hb] at hq
  rw [canonicalKappa_eq S Fref hFref,
    curvatureKappaDensity_any_basis S.bundle S.metricData.metric Fref _ b,
    ← nativeHodgeBasisVolume_eq_signedDensity,
    actualNormalCoverSignedDensity_eq_original S hS p z]
  unfold normalDensity physicalCurvatureC2FourForm
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,ContinuousLinearEquiv.symm_apply_apply,hq]

theorem normalDomain_maps_source
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩))) :
    MapsTo (retained950NativeGauge (retained984Weight x d n S p a.val)).symm
      (Q.D7.native.domain i) (uniformizingSource S.completion n (S.atlas.charts p).chart) := by
  intro z hz
  rw [Q.D7.literal_domain] at hz
  change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).domain at hz
  rw [hi] at hz
  obtain ⟨h,_,_,_⟩ := retained996_readback x d n S hn Q.D7.charts.beta p a z hz
  exact h.1

theorem normalDensity_continuousOn
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩))) :
    ContinuousOn (normalDensity x d n S hS hAb pos anchor hn Q hReduction i p a)
      (Q.D7.native.domain i) := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  exact (continuousOn_const.mul (quarterSix_continuousOn x d n S hS hAb pos anchor hn Q hReduction
      i (fun j => L (EuclideanSpace.basisFun (Fin 4) ℝ j)))).div
    ((actualNormalCoverSignedDensity_contDiffOn S hS p).continuousOn.comp L.symm.continuous.continuousOn
      (normalDomain_maps_source x d n S anchor hn Q i p a hi))
    (fun z _ => actualNormalCoverSignedDensity_ne_zero S p (L.symm z))

theorem nativeDomain_eq_original (i : Q.D7.native.Chart) :
    Q.D7.native.domain i =
      (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).domain :=
  Q.D7.literal_domain i

theorem nativeProjection_eq_original (i : Q.D7.native.Chart) :
    Q.D7.native.projection i =
      (normalized809Family x d n S hn Q.D7.charts.beta (Q.D7.charts.finite.index i)).projection :=
  Q.D7.literal_projection i

/-- The literal quarter polynomial scalar in each of the four unchanged
native chart kinds. Only values outside an ordinary chart's domain use 0. -/
def chartDensity (i : Q.D7.native.Chart) (z : E4) : ℝ := by
  classical
  exact match Q.D7.charts.finite.index i with
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl ⟨p,a⟩)) => normalDensity x d n S hS hAb pos anchor hn Q hReduction i p a z
  | .inr (.inr (.inr ⟨q,v⟩)) =>
      if hz : z ∈ ordinarySource x d S Q.D7.charts.beta q v then
        ordinaryPH01SignedDensity x d n S hS hAb pos anchor hn Q hReduction i q v z hz
      else 0

theorem chartDensity_cap
    (i : Q.D7.native.Chart)
    (hi : P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i)) (z : E4) :
    chartDensity x d n S hS hAb pos anchor hn Q hReduction i z = 0 := by
  unfold chartDensity
  rcases hidx : Q.D7.charts.finite.index i with q | q | ⟨p,a⟩ | ⟨q,v⟩
  · rfl
  · rfl
  · simp [P026Curvature.isCapIndex,hidx] at hi
  · simp [P026Curvature.isCapIndex,hidx] at hi

theorem chartDensity_normal (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩))) (z : E4) :
    chartDensity x d n S hS hAb pos anchor hn Q hReduction i z =
      normalDensity x d n S hS hAb pos anchor hn Q hReduction i p a z := by
  simp only [chartDensity,hi]

theorem nativeOrdinaryDomain (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,v⟩))) :
    Q.D7.native.domain i = (ordinarySource x d S Q.D7.charts.beta q v : Set E4) := by
  rw [nativeDomain_eq_original,hi]
  rfl

theorem nativeOrdinaryDomain_mem (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,v⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    z ∈ ordinarySource x d S Q.D7.charts.beta q v := by
  change z ∈ (ordinarySource x d S Q.D7.charts.beta q v : Set E4)
  rw [← nativeOrdinaryDomain x d n S anchor hn Q i q v hi]
  exact hz

theorem chartDensity_ordinary (i : Q.D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,v⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    chartDensity x d n S hS hAb pos anchor hn Q hReduction i z =
      ordinaryPH01SignedDensity x d n S hS hAb pos anchor hn Q hReduction i q v z
        (nativeOrdinaryDomain_mem x d n S anchor hn Q i q v hi z hz) := by
  classical
  have hzo := nativeOrdinaryDomain_mem x d n S anchor hn Q i q v hi z hz
  simp only [chartDensity,hi,dite_eq_left hzo]

theorem chartDensity_continuousOn
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart) :
    ContinuousOn (chartDensity x d n S hS hAb pos anchor hn Q hReduction i)
      (Q.D7.native.domain i) := by
  classical
  change ContinuousOn (fun z => chartDensity x d n S hS hAb pos anchor hn Q hReduction i z) _
  rcases hidx : Q.D7.charts.finite.index i with q | q | ⟨p,a⟩ | ⟨q,v⟩
  · simpa only [chartDensity,hidx] using (continuousOn_const : ContinuousOn (fun _ : E4 => (0:ℝ)) (Q.D7.native.domain i))
  · simpa only [chartDensity,hidx] using (continuousOn_const : ContinuousOn (fun _ : E4 => (0:ℝ)) (Q.D7.native.domain i))
  · simpa only [chartDensity,hidx] using normalDensity_continuousOn x d n S hS hAb pos anchor hn Q hReduction i p a hidx
  · letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    have hc : ContinuousOn (fun z => canonicalKappa S (ordinaryPoint x d S q v z))
        (Q.D7.native.domain i) := by
      rw [canonicalKappa_eq S Fref hFref]
      intro z hz
      exact (originalReferenceKappa_continuous S Fref hFref).continuousAt.comp_continuousWithinAt
        (ordinaryPoint_contMDiffAt x d S Q.D7.charts.beta q v z
          (nativeOrdinaryDomain_mem x d n S anchor hn Q i q v hidx z hz)).continuousAt.continuousWithinAt
    apply hc.congr
    intro z hz
    change chartDensity x d n S hS hAb pos anchor hn Q hReduction i z =
      canonicalKappa S (ordinaryPoint x d S q v z)
    rw [chartDensity_ordinary x d n S hS hAb pos anchor hn Q hReduction i q v hidx z hz]
    exact (canonicalKappa_ordinary_quarter_readback x d n S hS hAb pos anchor hn Q hReduction
      Fref hFref i q v hidx z _).symm

/-- Vanishing is a statement about the whole invariant polynomial, before
a metric-volume scalar is chosen. -/
theorem chartDensity_eq_zero_of_quarter_zero
    (i : Q.D7.native.Chart) (z : E4)
    (hzero : ∀ w : Fin 4 → E4,
      quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z w = 0) :
    chartDensity x d n S hS hAb pos anchor hn Q hReduction i z = 0 := by
  classical
  unfold chartDensity
  rcases hidx : Q.D7.charts.finite.index i with q | q | ⟨p,a⟩ | ⟨q,v⟩
  · rfl
  · rfl
  · simp only [normalDensity,hzero,mul_zero,zero_div]
  · dsimp only
    split_ifs with hz
    · simp only [ordinaryPH01SignedDensity,hzero,mul_zero,zero_div]
    · rfl

theorem quarter_zero_same_projection
    (i j : Q.D7.native.Chart) (z y : E4)
    (hz : z ∈ Q.D7.native.domain i) (hy : y ∈ Q.D7.native.domain j)
    (hp : Q.D7.native.projection i z = Q.D7.native.projection j y)
    (hzero : ∀ w : Fin 4 → E4,
      quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z w = 0) :
    ∀ w : Fin 4 → E4,
      quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction j y w = 0 := by
  obtain ⟨a,ha,hb,hza,hay⟩ := Q.D7.laws.lift_complete i j z y hz hy hp
  change Q.D7.native.sourceChart a = i at ha
  change Q.D7.native.targetChart a = j at hb
  change Q.D7.native.arrow a z = y at hay
  intro w
  have he := P030PH01.quarterCurvatureSix_arrow x d n S hS hAb pos anchor hn Q hReduction
    a z hza (fun k => (Q.D7.native.derivative a z).symm (w k))
  rw [ha,hb,hay] at he
  have hv (k : Fin 4) : fderiv ℝ (Q.D7.native.arrow a) z
      ((Q.D7.native.derivative a z).symm (w k)) = w k := by
    rw [← GG29Construction.arrowDerivative_eq_fderiv Q.D7.native a z hza]
    exact (Q.D7.native.derivative a z).apply_symm_apply (w k)
  simpa only [hv,hzero] using he

theorem chartDensity_regular_original
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart)
    (hnc : ¬ P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉
      SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion) :
    chartDensity x d n S hS hAb pos anchor hn Q hReduction i z =
      canonicalKappa S
        (P026FullOriginalRead.originalPoint x d n S hS hAb anchor (Q.D7.native.projection i z)) := by
  classical
  rcases hidx : Q.D7.charts.finite.index i with q | q | ⟨p,a⟩ | ⟨q,v⟩
  · simp [P026Curvature.isCapIndex,hidx] at hnc
  · simp [P026Curvature.isCapIndex,hidx] at hnc
  · have hd := hz
    rw [nativeDomain_eq_original,hidx] at hd
    have hp := nativeProjection_eq_original x d n S anchor hn Q i
    rw [hidx] at hp
    change Q.D7.native.projection i = (retained809NormalizedChart x d n S hn Q.D7.charts.beta p a).projection at hp
    have hr' : P026FullRegularity.Regular x d n S hn Q.D7.charts.beta
        (.inr (.inr (.inl ⟨p,a⟩))) z := by
      change (retained809NormalizedChart x d n S hn Q.D7.charts.beta p a).projection z ∉ _
      rw [← hp]
      exact hr
    have hreg := P026FullRegularity.noncap_regular x d n S hn Q.D7.charts.beta
      (.inl ⟨p,a⟩) z hd hr'
    obtain ⟨h,_,_,_⟩ := retained996_readback x d n S hn Q.D7.charts.beta p a z hd
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    let z₀ : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart :=
      ⟨L.symm z,by rw [Geometry.GG13.actualOffAxisSource_eq]; exact ⟨h.1,hreg⟩⟩
    have hz₀ : L z₀.val ∈ Q.D7.native.domain i := by
      simpa only [z₀,ContinuousLinearEquiv.apply_symm_apply] using hz
    have hnormal := normalDensity_eq_original x d n S hS hAb pos anchor hn Q hReduction
      Fref hFref i p a hidx z₀ hz₀
    change normalDensity x d n S hS hAb pos anchor hn Q hReduction i p a (L (L.symm z)) = _ at hnormal
    rw [L.apply_symm_apply] at hnormal
    have hlift : P026FullOriginalRead.OriginalLift x d n S
        (Q.D7.native.projection i z) (coverPoint n (S.atlas.charts p).chart z₀) := by
      rw [hp]
      exact P026FullOriginalRead.retained_lift x d n S hn Q.D7.charts.beta p a z hd z₀ rfl
    rw [chartDensity_normal x d n S hS hAb pos anchor hn Q hReduction i p a hidx,
      hnormal,P026FullOriginalRead.originalPoint_eq x d n S hS hAb anchor hlift]
  · letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    have hd := hz
    rw [nativeDomain_eq_original,hidx] at hd
    have hp := nativeProjection_eq_original x d n S anchor hn Q i
    rw [hidx] at hp
    have hlift : P026FullOriginalRead.OriginalLift x d n S
        (Q.D7.native.projection i z) (ordinaryPoint x d S q v z) := by
      rw [hp]
      exact P026FullOriginalRead.ordinary_lift x d n S Q.D7.charts.beta q v z hd
    rw [chartDensity_ordinary x d n S hS hAb pos anchor hn Q hReduction i q v hidx z hz,
      ← canonicalKappa_ordinary_quarter_readback x d n S hS hAb pos anchor hn Q hReduction
        Fref hFref i q v hidx z _,
      P026FullOriginalRead.originalPoint_eq x d n S hS hAb anchor hlift]

/-- Continuity propagates equality from the actual regular locus to the
axis; no point of the divisor is replaced by an arbitrary scalar. -/
theorem chartDensity_arrow_noncap
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (a : Q.D7.native.Arrow)
    (hs : ¬ P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index (Q.D7.native.sourceChart a)))
    (ht : ¬ P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index (Q.D7.native.targetChart a)))
    (z : E4) (hz : z ∈ Q.D7.native.arrowDomain a) :
    chartDensity x d n S hS hAb pos anchor hn Q hReduction
        (Q.D7.native.targetChart a) (Q.D7.native.arrow a z) =
      chartDensity x d n S hS hAb pos anchor hn Q hReduction (Q.D7.native.sourceChart a) z := by
  let U : Set E4 := Q.D7.native.arrowDomain a
  let f := chartDensity x d n S hS hAb pos anchor hn Q hReduction
  have hl : ContinuousOn (fun y : E4 => f (Q.D7.native.targetChart a) (Q.D7.native.arrow a y)) U :=
    (chartDensity_continuousOn x d n S hS hAb pos anchor hn Q hReduction Fref hFref _).comp
      (Q.D7.native.arrow_smooth a).continuousOn (Q.D7.native.arrow_mem a)
  have hr : ContinuousOn (fun y : E4 => f (Q.D7.native.sourceChart a) y) U :=
    (chartDensity_continuousOn x d n S hS hAb pos anchor hn Q hReduction Fref hFref _).mono
      (Q.D7.native.arrowDomain_subset a)
  have he : EqOn (fun y : E4 => f (Q.D7.native.targetChart a) (Q.D7.native.arrow a y))
      (fun y : E4 => f (Q.D7.native.sourceChart a) y)
      (U ∩ {y : E4 | Q.D7.native.projection (Q.D7.native.sourceChart a) y ∉
        SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion}) := by
    intro y hy
    have htreg : Q.D7.native.projection (Q.D7.native.targetChart a) (Q.D7.native.arrow a y) ∉
        SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion := by
      rw [Q.D7.native.arrow_projection a y hy.1]
      exact hy.2
    change chartDensity x d n S hS hAb pos anchor hn Q hReduction _ _ =
      chartDensity x d n S hS hAb pos anchor hn Q hReduction _ _
    rw [chartDensity_regular_original x d n S hS hAb pos anchor hn Q hReduction Fref hFref
      _ ht _ (Q.D7.native.arrow_mem a y hy.1) htreg,
      chartDensity_regular_original x d n S hS hAb pos anchor hn Q hReduction Fref hFref
      _ hs y (Q.D7.native.arrowDomain_subset a hy.1) hy.2,
      Q.D7.native.arrow_projection a y hy.1]
  apply he.of_subset_closure hl hr inter_subset_left ?_ hz
  have hd := P026FullRegularity.closure_regular x d n S hn Q.D7.charts.beta
    (Q.D7.charts.finite.index (Q.D7.native.sourceChart a)) U (Q.D7.native.arrowDomain_open a)
    (by rw [← nativeDomain_eq_original]; exact Q.D7.native.arrowDomain_subset a)
  simpa only [P026FullRegularity.Regular,← nativeProjection_eq_original x d n S anchor hn Q] using hd

/-- Every chosen lift reads the same actual invariant, including the axis
and both cap seams. -/
theorem chartDensity_same_projection
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i j : Q.D7.native.Chart) (z y : E4)
    (hz : z ∈ Q.D7.native.domain i) (hy : y ∈ Q.D7.native.domain j)
    (hp : Q.D7.native.projection i z = Q.D7.native.projection j y) :
    chartDensity x d n S hS hAb pos anchor hn Q hReduction i z =
      chartDensity x d n S hS hAb pos anchor hn Q hReduction j y := by
  classical
  by_cases hi : P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i)
  · rw [chartDensity_cap x d n S hS hAb pos anchor hn Q hReduction i hi z]
    symm
    apply chartDensity_eq_zero_of_quarter_zero
    exact quarter_zero_same_projection x d n S hS hAb pos anchor hn Q hReduction
      i j z y hz hy hp
      (flat_cap_quarter_polynomial_zero x d n S hS hAb pos anchor hn Q hReduction i hi z)
  · by_cases hj : P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index j)
    · rw [chartDensity_cap x d n S hS hAb pos anchor hn Q hReduction j hj y]
      apply chartDensity_eq_zero_of_quarter_zero
      exact quarter_zero_same_projection x d n S hS hAb pos anchor hn Q hReduction
        j i y z hy hz hp.symm
        (flat_cap_quarter_polynomial_zero x d n S hS hAb pos anchor hn Q hReduction j hj y)
    · obtain ⟨a,ha,hb,hza,hay⟩ := Q.D7.laws.lift_complete i j z y hz hy hp
      change Q.D7.native.sourceChart a = i at ha
      change Q.D7.native.targetChart a = j at hb
      change Q.D7.native.arrow a z = y at hay
      have h := chartDensity_arrow_noncap x d n S hS hAb pos anchor hn Q hReduction Fref hFref a
        (by rwa [ha]) (by rwa [hb]) z hza
      rw [ha,hb,hay] at h
      exact h.symm

/-- The atlas choice uses only the fixed original GG07 cover, before any
late solution or topological parameter is supplied. -/
def pointChart (y : ActualTwoCapAttachment x d S.completion) : Q.D7.native.Chart :=
  Classical.choose (Q.D7.native.covers y)
def pointLift (y : ActualTwoCapAttachment x d S.completion) : E4 :=
  Classical.choose (Classical.choose_spec (Q.D7.native.covers y))
theorem pointLift_mem (y : ActualTwoCapAttachment x d S.completion) :
    pointLift x d n S anchor hn Q y ∈ Q.D7.native.domain (pointChart x d n S anchor hn Q y) :=
  (Classical.choose_spec (Classical.choose_spec (Q.D7.native.covers y))).1
theorem pointLift_projection (y : ActualTwoCapAttachment x d S.completion) :
    Q.D7.native.projection (pointChart x d n S anchor hn Q y) (pointLift x d n S anchor hn Q y) = y :=
  (Classical.choose_spec (Classical.choose_spec (Q.D7.native.covers y))).2

/-- The global scalar is the actual native PH01 quarter-adjoint polynomial
in the same original signed metric volume, including points on the axis. -/
def k_ad (y : ActualTwoCapAttachment x d S.completion) : ℝ :=
  chartDensity x d n S hS hAb pos anchor hn Q hReduction
    (pointChart x d n S anchor hn Q y) (pointLift x d n S anchor hn Q y)

theorem k_ad_chart
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart) (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    k_ad x d n S hS hAb pos anchor hn Q hReduction (Q.D7.native.projection i z) =
      chartDensity x d n S hS hAb pos anchor hn Q hReduction i z := by
  unfold k_ad
  exact chartDensity_same_projection x d n S hS hAb pos anchor hn Q hReduction
    Fref hFref _ i _ z (pointLift_mem x d n S anchor hn Q _) hz
    (pointLift_projection x d n S anchor hn Q _)

theorem k_ad_each_original_chart (a : (Knot036.ReferenceFields.Solution S))
    (i : Q.D7.native.Chart) (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    k_ad x d n S hS hAb pos anchor hn Q hReduction (Q.D7.native.projection i z) =
      chartDensity x d n S hS hAb pos anchor hn Q hReduction i z :=
  k_ad_chart x d n S hS hAb pos anchor hn Q hReduction _
    (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order a) i z hz

#print axioms chartDensity_same_projection
#print axioms k_ad
#print axioms k_ad_each_original_chart

#print axioms quarterSix_continuousOn
#print axioms normalDensity_eq_original
#print axioms normalDensity_continuousOn
#print axioms chartDensity_continuousOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeKad
