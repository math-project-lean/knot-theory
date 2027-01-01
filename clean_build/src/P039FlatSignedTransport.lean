import P039SignedCompletion

import P053E29OriginalFlatSignedFoundation

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option quotPrecheck false
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039FlatSignedSource
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativePositiveWeights NativeSobolevInclusions
open I13OriginalGlobalPairing I13OriginalGlobalTransport P039SignedCompletion
open P037OriginalFlat P037NativeAtlas
open Geometry Geometry.GG26CanonicalFibre Geometry.GG17
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
/-- The literal original I13 isometry, with every data parameter explicit. -/
abbrev ambientTransport
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) {n0 : ℕ}
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    {M0 : Type v} [TopologicalSpace M0] [T2Space M0]
    {E0 : Type w} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {H0 : Type r} [TopologicalSpace H0] [ChartedSpace H0 M0]
    (I0 : ModelWithCorners ℝ E0 H0) {dimension0 : ℕ} {index0 : Type v}
    (charts0 : index0 → PartialDiffeomorph I0 𝓘(ℝ,NativeE dimension0) M0 (NativeE dimension0) ∞)
    (covers0 : ∀ p : M0, ∃ i, p ∈ (charts0 i).source)
    [MeasurableSpace M0] [BorelSpace M0]
    (laws0 : NativeAtlasLaws (ofDiffeomorphicCover I0 charts0 covers0))
    (metric0 : NativeMetricData (ofDiffeomorphicCover I0 charts0 covers0))
    (measure0 : Measure M0) [IsFiniteMeasureOnCompacts measure0]
    (weight0 : BaseWeight (ofDiffeomorphicCover I0 charts0 covers0)) (k0 : ℕ) :
    completedCore (ambientForm x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 k0) ≃ₗᵢ[ℝ]
      AmbientSource x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 weight0 k0 :=
  I13OriginalGlobalTransport.sourceTransport
    (A := ofDiffeomorphicCover I0 charts0 covers0)
    (V := nativeFibres x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0))
    (B := nativeCoefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0))
    laws0
    (coefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0)
    metric0
    (coefficients_smooth x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0)
    (christoffel_smooth x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0)
    (first_arrow x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0)
    measure0
    (nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1)
    weight0 k0

#print axioms ambientTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039FlatSignedSource
