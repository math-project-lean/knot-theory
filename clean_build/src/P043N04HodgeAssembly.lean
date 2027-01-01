import P043RetainedCovariantMetric
import P053N12RawTargetOriginalNativeHodgeData
import P043OrdinaryMetricReadback
import P043RotationCanonicalTargetGlue
import P037OriginalCanonicalPointSD
import P037TwoNativeSourceMetric
import P037TwoNativeTargetMetric
import P037SourceHodgeZero

set_option linter.unusedSectionVars false

/-! N04 Hodge helper assembly. The preserved original helper bodies below
keep their original namespaces, physical data, and local scopes. -/

/-! Original helper module: P043OriginalNormalHodge. -/
section P043N04HodgeAssemblyPart1


/-! Full-axis original retained Hodge transport.  The source metric and
orientation are the preserved original full-cover ones; the normalized
950 gauge supplies its actual signed Jacobian. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalNormalHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983
open Geometry.GG02.Reentry984 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverHodge NativeNormalFullCoverOrientation
open NativeNormalCoverMetricGram NativeNormalCoverSignedDensity NativeNormalCoverMetricRegularity
open NativeEuclideanMetricTensor NativeSmoothNormalCoverMetric NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open P026Hodge P037Hodge P037BandFields P030ExactHodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The literal P036 original normal star is the calibrated native star
with the original signed full-cover orientation. -/
theorem original_star (p : Completion.Surface d.disk) (z : E4)
    (T : E4 [⋀^Fin 2]→L[ℝ]AdjointModel) :
    KnotHolonomy.P036OriginalNativeHodgeOperator.star S (.inl p) z T=
      calibratedHodge nativeBasis ((originalNativeMetric S hS).tensor (.inl p) z)
        (actualNormalFullCoverOrientationSign S.completion n (S.atlas.charts p).chart z) T := by
  apply actualTwoFormFrameCoefficient_injective nativeBasis
  rw [calibratedHodge_coefficients]
  have hG : P026Hodge.metricGram nativeBasis ((originalNativeMetric S hS).tensor (.inl p) z)=
      actualCoverMetricGram n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) z := by
    ext i j
    simp only [P026Hodge.metricGram,LinearMap.BilinForm.toMatrix_apply]
    change (originalNativeMetric S hS).tensor (.inl p) z (nativeBasis i) (nativeBasis j)=_
    rw [←P043RetainedCovariantMetric.original_metric_model x d n S hS p z]
    change (actualAtlasCoverSmoothMetric S hS p).tensor z
      ((NormedSpace.fromTangentSpace z).symm (nativeBasis i))
      ((NormedSpace.fromTangentSpace z).symm (nativeBasis j))=_
    rw [actualAtlasCoverSmoothMetric,actualSmoothNormalCoverMetric_tensor]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [hG]
  have hc := retainedOriginalFullCoefficients_inverseGram x d n S p z
    (actualTwoFormFrameCoefficient T nativeBasis)
  funext k
  have hr := KnotHolonomy.P036OriginalNativeHodgeOperator.star_readback S (.inl p) z T k
  change actualTwoFormFrameCoefficient
    (KnotHolonomy.P036OriginalNativeHodgeOperator.star S (.inl p) z T) nativeBasis k=
      ∑l,actualNormalCoverHodgeCoefficient S p z k l • actualTwoFormFrameCoefficient T nativeBasis l at hr
  calc
    _ = ∑l,actualNormalCoverHodgeCoefficient S p z k l • actualTwoFormFrameCoefficient T nativeBasis l := hr
    _ = _ := ?_
  rw [congrFun hc k]
  unfold P037Hodge.calibratedCoefficients P026Hodge.inverseGramHodge
  simp only [Pi.smul_apply,smul_smul]

variable (hn : 0<n)
  (gcap : ∀ _z : CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)
  (i : D7.native.Chart) (p : Completion.Surface d.disk)
  (a : retained949Domain x d n S p)
  (hi : D7.charts.finite.index i=.inr (.inr (.inl ⟨p,a⟩)))
local notation "L" => (retained950NativeGauge (retained984Weight x d n S p a.val)).symm

include hi in
theorem original_sign (z : E4) (hz : z∈D7.native.domain i) :
    actualNormalFullCoverOrientationSign S.completion n (S.atlas.charts p).chart (L z)=
      axis953Sign (retained984Weight x d n S p a.val) := by
  have hz' := hz
  rw [GG07Data.literal_domain] at hz'
  change z∈(normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain at hz'
  rw [hi] at hz'
  have hp := retained809_normalized_positive x d n S hn D7.charts.beta p a z hz'
  let c := retained984Weight x d n S p a.val
  change nativeScalarOrientationSign (retained984Weight x d n S p (L z))=axis953Sign c
  have hs := axis953_sign_sq c
  rcases mul_pos_iff.mp hp with hp | hp
  · have he : axis953Sign c=1 := by nlinarith [hp.1]
    rw [he]
    exact if_pos hp.2
  · have he : axis953Sign c= -1 := by nlinarith [hp.1]
    rw [he]
    exact if_neg (not_lt_of_ge hp.2.le)

include hS hi in
/-- Full Hodge commutation in both actual tangent slots, including the axis. -/
theorem hodge_pullback (z : E4) (hz : z∈D7.native.domain i)
    (T : E4 [⋀^Fin 2]→L[ℝ]AdjointModel) :
    calibratedHodge nativeBasis (D8.metric.tensor i z) 1
      (T.compContinuousLinearMap (L).toContinuousLinearMap)=
      (KnotHolonomy.P036OriginalNativeHodgeOperator.star S (.inl p) (L z) T).compContinuousLinearMap
        (L).toContinuousLinearMap := by
  let sg := actualNormalFullCoverOrientationSign S.completion n (S.atlas.charts p).chart (L z)
  have hsg : sg=axis953Sign (retained984Weight x d n S p a.val) :=
    original_sign x d n S hn D7 i p a hi z hz
  have hsq : sg^2=1 := by rw [hsg,pow_two];exact axis953_sign_sq _
  have hcal : 0<sg*(L).toLinearMap.det*1 := by
    rw [hsg,gauge1097_symm_det]
    have hs := axis953_sign_sq (retained984Weight x d n S p a.val)
    nlinarith
  have hm (v w : E4) :
      (originalNativeMetric S hS).tensor (.inl p) (L z) (L v) (L w)=D8.metric.tensor i z v w :=
    (P043RetainedCovariantMetric.metric_read x d n S hS hn gcap D7 D8 i p a hi z v w).symm
  have h := calibratedHodge_covariant nativeBasis (D8.metric.tensor i z)
    ((originalNativeMetric S hS).tensor (.inl p) (L z)) L (ContinuousLinearMap.id ℝ AdjointModel)
    1 sg (by norm_num) hsq hcal hm
    (T.compContinuousLinearMap (L).toContinuousLinearMap) T (by
      intro v w
      change T ![L v,L w]=T (fun j=>L (![v,w] j))
      congr 1
      funext j
      fin_cases j <;> rfl)
  rw [←original_star x d n S hS p (L z) T] at h
  exact h.symm

include hS hi in
theorem selfDual (z : E4) (hz : z∈D7.native.domain i)
    (T : E4 [⋀^Fin 2]→L[ℝ]AdjointModel)
    (hT : KnotHolonomy.P036OriginalNativeHodgeOperator.star S (.inl p) (L z) T=T) :
    calibratedHodge nativeBasis (D8.metric.tensor i z) 1
      (T.compContinuousLinearMap (L).toContinuousLinearMap)=T.compContinuousLinearMap (L).toContinuousLinearMap := by
  rw [hodge_pullback x d n S hS hn gcap D7 D8 i p a hi z hz T,hT]

include hS hi in
theorem selfDual_iff (z : E4) (hz : z∈D7.native.domain i)
    (T : E4 [⋀^Fin 2]→L[ℝ]AdjointModel) :
    calibratedHodge nativeBasis (D8.metric.tensor i z) 1
      (T.compContinuousLinearMap (L).toContinuousLinearMap)=T.compContinuousLinearMap (L).toContinuousLinearMap ↔
      KnotHolonomy.P036OriginalNativeHodgeOperator.star S (.inl p) (L z) T=T := by
  constructor
  · intro h
    rw [hodge_pullback x d n S hS hn gcap D7 D8 i p a hi z hz T] at h
    apply ContinuousAlternatingMap.ext
    intro v
    have hh := congrArg (fun A : E4 [⋀^Fin 2]→L[ℝ]AdjointModel=>A (fun j=>(L).symm (v j))) h
    change KnotHolonomy.P036OriginalNativeHodgeOperator.star S (.inl p) (L z) T
      (fun j=>L ((L).symm (v j)))=T (fun j=>L ((L).symm (v j))) at hh
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh
  · exact selfDual x d n S hS hn gcap D7 D8 i p a hi z hz T

#print axioms original_star
#print axioms hodge_pullback
#print axioms selfDual_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalNormalHodge

end -- close original noncomputable section
end P043N04HodgeAssemblyPart1

/-! Original helper module: P043OriginalOrdinaryHodge. -/
section P043N04HodgeAssemblyPart2


/-! The ordinary original SOURCE uses the original physical Hodge,
original orientation and original global colour frame, in both true
ordinary tangent slots. The actual prescribed metric fills every input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOrdinaryHodge
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 GG08Reentry1032
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open P026Hodge P037Hodge P037BandFields P030ExactHodge P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain) (z : E4)
  (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z∈
    (retained949RegularChart x d n S q).domain)
local notation "P" => ordinaryPoint x d S q a z
local notation "T" => ordinaryOriginalTangent x d n S q a z hz

/-- The two spellings of the preserved genuine ordinary tangent agree. -/
theorem tangent_read (v : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    T v=mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let L := (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm
  let F := ordinary1032Parameter x d n S q a
  have hs := ordinary1032_source x d n S q a (L z) hz
  have hd := mfderiv_comp z (F.mdifferentiableAt (by simp) hs)
    (L.toDiffeomorph.contMDiff.mdifferentiable (by simp) z)
  rw [mfderiv_eq_fderiv,ContinuousLinearEquiv.fderiv] at hd
  change mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z=
    (mfderiv (𝓡 4) (𝓡 4) F (L z)).comp L.toContinuousLinearMap at hd
  rw [hd,ordinaryOriginalTangent_apply]
  rfl

def pull (A : TangentSpace (𝓡 4) P [⋀^Fin 2]→L[ℝ]Fiber S.bundle P) :
    E4 [⋀^Fin 2]→L[ℝ]AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact (actualOriginalFrame S.bundle P).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    (A.compContinuousLinearMap (T).toContinuousLinearMap)

theorem pull_coefficients
    (A : TangentSpace (𝓡 4) P [⋀^Fin 2]→L[ℝ]Fiber S.bundle P) :
    actualTwoFormFrameCoefficient (pull x d n S q a z hz A) nativeBasis=
      fun k=>(actualOriginalFrame S.bundle P).symm
        (actualTwoFormFrameCoefficient A (ordinaryOriginalBasis x d n S q a z hz) k) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  funext k
  unfold actualTwoFormFrameCoefficient
  change (actualOriginalFrame S.bundle P).symm
      (A (fun j=>T (![nativeBasis (pairFirst k),nativeBasis (pairSecond k)] j)))=
    (actualOriginalFrame S.bundle P).symm
      (A ![ordinaryOriginalBasis x d n S q a z hz (pairFirst k),
        ordinaryOriginalBasis x d n S q a z hz (pairSecond k)])
  apply congrArg (actualOriginalFrame S.bundle P).symm
  apply congrArg (fun v=>A v)
  funext j
  fin_cases j <;> rfl


theorem pull_injective : Function.Injective (pull x d n S q a z hz) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro A B h
  apply ContinuousAlternatingMap.ext
  intro v
  have hh := congrArg (fun C : E4 [⋀^Fin 2]→L[ℝ]AdjointModel=>C (fun j=>(T).symm (v j))) h
  change (actualOriginalFrame S.bundle P).symm (A (fun j=>T ((T).symm (v j))))=
    (actualOriginalFrame S.bundle P).symm (B (fun j=>T ((T).symm (v j)))) at hh
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hh
  exact (actualOriginalFrame S.bundle P).symm.injective hh

variable (hn : 0<n) (D7 : GG07Data x d n S hn)
  (gcap : ∀ _z : CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
  (D8 : GG08Data x d n S hn gcap D7) (i : D7.native.Chart)
  (hi : D7.charts.finite.index i=.inr (.inr (.inr ⟨q,a⟩)))

include hi in
theorem hodge_pullback (hzi : z∈D7.native.domain i)
    (A : TangentSpace (𝓡 4) P [⋀^Fin 2]→L[ℝ]Fiber S.bundle P) :
    calibratedHodge nativeBasis (D8.metric.tensor i z) 1 (pull x d n S q a z hz A)=
      pull x d n S q a z hz (hodgeAt S.completion S.metricData.metric P A) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let B := ordinaryOriginalBasis x d n S q a z hz
  let G := P026Hodge.metricGram nativeBasis (D8.metric.tensor i z)
  have hG : (actualMetricBilinear S.metricData.metric P).toMatrix B=G := by
    ext j k
    simp only [G,P026Hodge.metricGram,LinearMap.BilinForm.toMatrix_apply]
    change S.metricData.metric.tensor P (T (nativeBasis j)) (T (nativeBasis k))=_
    rw [ordinaryOriginalTangent_apply,ordinaryOriginalTangent_apply,D8.actualTensor]
    simp only [GG08Reentry1034.selected1034Tensor,hi]
    rfl
  have hpos : nativeScalarOrientationSign (orientationForm S.completion P B)=1 := by
    rw [ordinaryOriginalOrientationCoefficient]
    have hz' := hzi
    rw [GG07Data.literal_domain] at hz'
    change z∈(normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain at hz'
    rw [hi] at hz'
    exact if_pos (retained809_ordinary_normalized_positive x d n S D7.charts.beta q a z hz')
  have hOld : actualTwoFormFrameCoefficient (hodgeAt S.completion S.metricData.metric P A) B=
      inverseGramHodge G (actualTwoFormFrameCoefficient A B) := by
    rw [nativeHodgeAt_basisCoefficients,nativeHodgeBasisVolume_eq_signedDensity,hG,hpos]
    simp only [one_mul]
    rfl
  apply actualTwoFormFrameCoefficient_injective nativeBasis
  rw [calibratedHodge_coefficients,pull_coefficients,pull_coefficients,hOld]
  change calibratedCoefficients G 1
    (fun k=>(actualOriginalFrame S.bundle P).symm (actualTwoFormFrameCoefficient A B k))=
      fun k=>(actualOriginalFrame S.bundle P).symm (inverseGramHodge G (actualTwoFormFrameCoefficient A B) k)
  unfold P037Hodge.calibratedCoefficients
  simp only [one_mul]
  exact P026Hodge.inverseGramHodge_map
    (actualOriginalFrame S.bundle P).symm.toContinuousLinearEquiv.toContinuousLinearMap
    G (actualTwoFormFrameCoefficient A B)

include hi in
theorem selfDual (hzi : z∈D7.native.domain i)
    (A : TangentSpace (𝓡 4) P [⋀^Fin 2]→L[ℝ]Fiber S.bundle P)
    (hA : hodgeAt S.completion S.metricData.metric P A=A) :
    calibratedHodge nativeBasis (D8.metric.tensor i z) 1 (pull x d n S q a z hz A)=
      pull x d n S q a z hz A := by
  rw [hodge_pullback x d n S q a z hz hn D7 gcap D8 i hi hzi A,hA]


include hi in
theorem selfDual_iff (hzi : z∈D7.native.domain i)
    (A : TangentSpace (𝓡 4) P [⋀^Fin 2]→L[ℝ]Fiber S.bundle P) :
    calibratedHodge nativeBasis (D8.metric.tensor i z) 1 (pull x d n S q a z hz A)=
      pull x d n S q a z hz A ↔ hodgeAt S.completion S.metricData.metric P A=A := by
  rw [hodge_pullback x d n S q a z hz hn D7 gcap D8 i hi hzi A]
  exact (pull_injective x d n S q a z hz).eq_iff

#print axioms tangent_read
#print axioms hodge_pullback
#print axioms selfDual_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOrdinaryHodge

end -- close original noncomputable section
end P043N04HodgeAssemblyPart2

/-! Original helper module: P043RotationCanonicalSelfDual. -/
section P043N04HodgeAssemblyPart3


/-! Actual same-Q Hodge propagation for an arbitrary genuine normalized
SOURCE subfamily. The full derivative and orientation law are provided by
the existing original two-chart native selection. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSelfDual
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections P037PairedSourceMetric P037BandFields P037Hodge
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {D : Family x d n S hn w.Q.D7.charts.beta} {I : Type v}
  {index : I→Normalized809Index x d n S}
  (s : SourceSection x d n S hn w.Q.D7.charts.beta D I index)

theorem point (j : I) (i : Normalized809Index x d n S) (z y : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (hy : y∈(normalized809Family x d n S hn w.Q.D7.charts.beta (index j)).domain)
    (hp : (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z=
      (normalized809Family x d n S hn w.Q.D7.charts.beta (index j)).projection y)
    (hs : calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS (index j) y) 1
      (s.two j y)=s.two j y) :
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1
      (canonicalTwo s i z)=canonicalTwo s i z := by
  let J := LinearIsometryEquiv.refl ℝ AdjointModel
  have h := P037OriginalCanonicalSD.canonical_point_selfDual
    (P037PairedTwoNative.atlas x d n S hn anchor w (index j) i)
    (P037PairedTwoNative.nativeMetricView x d n S hn anchor w hS (index j) i)
    D s i j (0 : Fin (w.Q.D7.charts.finite.size+1+1))
    (1 : Fin (w.Q.D7.charts.finite.size+1+1)) rfl rfl
    (sourceTensor x d n S hn anchor w hS (index j))
    (sourceTensor x d n S hn anchor w hS i)
    (two_source_tensor x d n S hn anchor w hS (index j) i)
    (two_target_tensor x d n S hn anchor w hS (index j) i)
    J z y hz hy hp hs
  have he : J.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
      (canonicalTwo s i z)=canonicalTwo s i z := by
    ext v
    rfl
  rwa [he] at h

theorem canonical
    (hs : ∀j y,y∈(normalized809Family x d n S hn w.Q.D7.charts.beta (index j)).domain→
      calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS (index j) y) 1
        (s.two j y)=s.two j y)
    (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain) :
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1
      (canonicalTwo s i z)=canonicalTwo s i z := by
  by_cases hc : z∈sourceDomain (hn:=hn) (β:=w.Q.D7.charts.beta) index i
  · obtain ⟨j,A,hA⟩ := hc
    exact point x d n S hn anchor w hS s j i z (A.base z) hz
      (A.target (A.base.map_source hA)) (A.projection z hA).symm
      (hs j _ (A.target (A.base.map_source hA)))
  · rw [P043RotationCanonicalSection.two_zero s i z hc]
    exact P037SourceHodge.calibratedHodge_zero _ _ _

theorem multiplied
    (hs : ∀j y,y∈(normalized809Family x d n S hn w.Q.D7.charts.beta (index j)).domain→
      calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS (index j) y) 1
        (s.two j y)=s.two j y)
    (f : ActualTwoCapAttachment x d S.completion→ℝ)
    (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain) :
    calibratedHodge nativeBasis (sourceTensor x d n S hn anchor w hS i z) 1
      (P043RotationCanonicalSection.multipliedTwo w.Q.D7.charts f s i z)=
      P043RotationCanonicalSection.multipliedTwo w.Q.D7.charts f s i z := by
  unfold P043RotationCanonicalSection.multipliedTwo
  exact (P037MatchingWeight.calibratedHodge_smul nativeBasis
    (sourceTensor x d n S hn anchor w hS i z) 1
    (f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z))
    (canonicalTwo s i z)).trans
      (congrArg (fun T : E4 [⋀^Fin 2]→L[ℝ]AdjointModel =>
        f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z) • T)
        (canonical x d n S hn anchor w hS s hs i z hz))

#print axioms canonical
#print axioms multiplied
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSelfDual

end -- close original noncomputable section
end P043N04HodgeAssemblyPart3

