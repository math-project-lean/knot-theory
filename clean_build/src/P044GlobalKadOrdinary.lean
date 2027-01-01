import P044GlobalKad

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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044GlobalKad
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
open P026OriginalContext GG28Construction P026Ordinary P026OrdinaryCurvature P030Original

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def ordinaryOriginalTangentEquiv (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (ordinaryPoint x d S q v z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let P := ordinary1032Parameter x d n S q v
  let L := retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)
  have hs : L.symm z ∈ P.source := ordinary1032_source x d n S q v _ hz.1
  exact L.symm.trans
    ((PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ P hs).mfderivToContinuousLinearEquiv
      (by simp))

theorem ordinaryOriginalTangentEquiv_apply (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (w : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ordinaryOriginalTangentEquiv x d n S β q v z hz w =
      mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let P := ordinary1032Parameter x d n S q v
  let L := retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)
  have hs : L.symm z ∈ P.source := ordinary1032_source x d n S q v _ hz.1
  have hp := P.mdifferentiableAt (by simp) hs
  have hls : ContMDiffAt (𝓡 4) (𝓡 4) ∞ L.symm z :=
    L.symm.contDiff.contMDiff.contMDiffAt
  have hl := hls.mdifferentiableAt (by simp)
  change mfderiv (𝓡 4) (𝓡 4) P (L.symm z) (L.symm w) =
    mfderiv (𝓡 4) (𝓡 4) (P ∘ L.symm) z w
  rw [mfderiv_comp z hp hl, mfderiv_eq_fderiv, L.symm.fderiv]
  rfl

def ordinaryOriginalPhysicalBasis (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (ordinaryPoint x d S q v z)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (ordinaryOriginalTangentEquiv x d n S β q v z hz).toLinearEquiv

theorem ordinaryOriginalPhysicalBasis_apply (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (j : Fin 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ordinaryOriginalPhysicalBasis x d n S β q v z hz j =
      mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z
        (EuclideanSpace.basisFun (Fin 4) ℝ j) :=
  ordinaryOriginalTangentEquiv_apply x d n S β q v z hz _

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

theorem ordinaryD8_metric_on_true_tangents
    (i : Q.D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,v⟩)))
    (z : Model 4) (hz : z ∈ ordinarySource x d S Q.D7.charts.beta q v) (a b : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Q.D8.metric.tensor i z a b =
      S.metricData.metric.tensor (ordinaryPoint x d S q v z)
        (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z a)
        (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  calc
    Q.D8.metric.tensor i z a b = ordinary1032NormalizedTensor x d n S q v z a b := by
      rw [Q.D8.actualTensor]
      simp only [selected1034Tensor,hi]
      rfl
    _ = _ := by
      rw [ordinary1040_tensor_apply x d n S q v z a b]
      rw [← ordinaryOriginalTangentEquiv_apply x d n S Q.D7.charts.beta q v z hz a,
        ← ordinaryOriginalTangentEquiv_apply x d n S Q.D7.charts.beta q v z hz b]
      rfl

def ordinaryD8SignedVolume
    (i : Q.D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (z : Model 4) (hz : z ∈ ordinarySource x d S Q.D7.charts.beta q v) : ℝ :=
  nativeScalarOrientationSign
    (orientationForm S.completion (ordinaryPoint x d S q v z)
      (ordinaryOriginalPhysicalBasis x d n S Q.D7.charts.beta q v z hz)) *
    Real.sqrt (Matrix.of (fun j k : Fin 4 => Q.D8.metric.tensor i z
      (EuclideanSpace.basisFun (Fin 4) ℝ j) (EuclideanSpace.basisFun (Fin 4) ℝ k))).det

theorem ordinaryD8SignedVolume_eq_original
    (i : Q.D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,v⟩)))
    (z : Model 4) (hz : z ∈ ordinarySource x d S Q.D7.charts.beta q v) :
    ordinaryD8SignedVolume x d n S anchor hn Q i q v z hz =
      nativeHodgeBasisVolume S.completion S.metricData.metric (ordinaryPoint x d S q v z)
        (ordinaryOriginalPhysicalBasis x d n S Q.D7.charts.beta q v z hz) := by
  rw [nativeHodgeBasisVolume_eq_signedDensity]
  unfold ordinaryD8SignedVolume
  congr 3
  ext j k
  simp only [LinearMap.BilinForm.toMatrix_apply, ordinaryOriginalPhysicalBasis_apply]
  exact ordinaryD8_metric_on_true_tangents x d n S anchor hn Q i q v hi z hz _ _

def ordinaryPH01SignedDensity
    (i : Q.D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (z : Model 4) (hz : z ∈ ordinarySource x d S Q.D7.charts.beta q v) : ℝ :=
  ((1 / (8 * Real.pi^2) : ℝ) *
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z
      (EuclideanSpace.basisFun (Fin 4) ℝ)) /
    ordinaryD8SignedVolume x d n S anchor hn Q i q v z hz

theorem canonicalKappa_ordinary_quarter_readback
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,v⟩)))
    (z : Model 4) (hz : z ∈ ordinarySource x d S Q.D7.charts.beta q v) :
    canonicalKappa S (ordinaryPoint x d S q v z) =
      ordinaryPH01SignedDensity x d n S hS hAb pos anchor hn Q hReduction i q v z hz := by
  rw [canonicalKappa_eq S Fref hFref]
  let b := ordinaryOriginalPhysicalBasis x d n S Q.D7.charts.beta q v z hz
  rw [curvatureKappaDensity_any_basis S.bundle S.metricData.metric Fref _ b,
    ← nativeHodgeBasisVolume_eq_signedDensity,
    ← ordinaryD8SignedVolume_eq_original x d n S anchor hn Q i q v hi z hz]
  unfold ordinaryPH01SignedDensity physicalCurvatureC2FourForm
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  congr 2
  have hb : (b : Fin 4 → _) = fun j => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z
      (EuclideanSpace.basisFun (Fin 4) ℝ j) :=
    funext (ordinaryOriginalPhysicalBasis_apply x d n S Q.D7.charts.beta q v z hz)
  rw [hb]
  exact (quarterCurvatureSix_ordinary_physical x d n S hS hAb pos anchor hn Q hReduction
    Fref hFref i q v hi z hz (EuclideanSpace.basisFun (Fin 4) ℝ)).symm

#print axioms ordinaryOriginalPhysicalBasis
#print axioms ordinaryD8_metric_on_true_tangents
#print axioms ordinaryD8SignedVolume_eq_original
#print axioms canonicalKappa_ordinary_quarter_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044GlobalKad
