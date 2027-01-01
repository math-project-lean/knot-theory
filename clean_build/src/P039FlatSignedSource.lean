import P039SignedCompletion

import P039FlatSignedClosure

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false
open Lean Elab Command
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

def sourceInsertion
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) {n0 : ℕ}
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    {M0 : Type v} [TopologicalSpace M0] [T2Space M0]
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0)
    {E0 : Type w} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {H0 : Type r} [TopologicalSpace H0] [ChartedSpace H0 M0]
    (I0 : ModelWithCorners ℝ E0 H0) {dimension0 : ℕ} {index0 : Type v}
    (charts0 : index0 → PartialDiffeomorph I0 𝓘(ℝ,NativeE dimension0) M0 (NativeE dimension0) ∞)
    (covers0 : ∀ p : M0, ∃ i, p ∈ (charts0 i).source)
    (action0 : ZMod n0 → Diffeomorph I0 I0 M0 M0 ∞)
    [MeasurableSpace M0] [BorelSpace M0]
    (laws0 : NativeAtlasLaws (ofDiffeomorphicCover I0 charts0 covers0))
    (metric0 : NativeMetricData (ofDiffeomorphicCover I0 charts0 covers0))
    (measure0 : Measure M0) [IsFiniteMeasureOnCompacts measure0]
    (weight0 : BaseWeight (ofDiffeomorphicCover I0 charts0 covers0)) (k0 : ℕ) :
    SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 →ₗ[ℝ] SignedSource x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0 :=
  (exactPhysicalIsometry x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0).toLinearMap.comp (coreInsertion (signedForm x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 k0))


theorem sourceInsertion_physical_readback
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) {n0 : ℕ}
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    {M0 : Type v} [TopologicalSpace M0] [T2Space M0]
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0)
    {E0 : Type w} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {H0 : Type r} [TopologicalSpace H0] [ChartedSpace H0 M0]
    (I0 : ModelWithCorners ℝ E0 H0) {dimension0 : ℕ} {index0 : Type v}
    (charts0 : index0 → PartialDiffeomorph I0 𝓘(ℝ,NativeE dimension0) M0 (NativeE dimension0) ∞)
    (covers0 : ∀ p : M0, ∃ i, p ∈ (charts0 i).source)
    (action0 : ZMod n0 → Diffeomorph I0 I0 M0 M0 ∞)
    [MeasurableSpace M0] [BorelSpace M0]
    (laws0 : NativeAtlasLaws (ofDiffeomorphicCover I0 charts0 covers0))
    (metric0 : NativeMetricData (ofDiffeomorphicCover I0 charts0 covers0))
    (measure0 : Measure M0) [IsFiniteMeasureOnCompacts measure0]
    (weight0 : BaseWeight (ofDiffeomorphicCover I0 charts0 covers0)) (k0 : ℕ)
    (s0 : SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) :
    (sourceInsertion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0 s0).val = (ambientTransport x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 weight0 k0) (coreInsertion (ambientForm x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 k0) ((signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) s0)) := by
  have hcore := completedInclusion_core (E := (SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0)) (F := (ActualNativeCores.Source (ofDiffeomorphicCover I0 charts0 covers0) (nativeFibres x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeCoefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1))) (ambientForm x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 k0) (signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) s0
  exact congrArg (ambientTransport x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 weight0 k0) hcore


theorem sourceInsertion_norm_sq
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) {n0 : ℕ}
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    {M0 : Type v} [TopologicalSpace M0] [T2Space M0]
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0)
    {E0 : Type w} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {H0 : Type r} [TopologicalSpace H0] [ChartedSpace H0 M0]
    (I0 : ModelWithCorners ℝ E0 H0) {dimension0 : ℕ} {index0 : Type v}
    (charts0 : index0 → PartialDiffeomorph I0 𝓘(ℝ,NativeE dimension0) M0 (NativeE dimension0) ∞)
    (covers0 : ∀ p : M0, ∃ i, p ∈ (charts0 i).source)
    (action0 : ZMod n0 → Diffeomorph I0 I0 M0 M0 ∞)
    [MeasurableSpace M0] [BorelSpace M0]
    (laws0 : NativeAtlasLaws (ofDiffeomorphicCover I0 charts0 covers0))
    (metric0 : NativeMetricData (ofDiffeomorphicCover I0 charts0 covers0))
    (measure0 : Measure M0) [IsFiniteMeasureOnCompacts measure0]
    (weight0 : BaseWeight (ofDiffeomorphicCover I0 charts0 covers0)) (k0 : ℕ)
    (s0 : SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) :
    ‖sourceInsertion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0 s0‖^2 = (ambientForm x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 k0).inner ((signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) s0) ((signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) s0) := by
  rw [show ‖sourceInsertion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0 s0‖ = ‖coreInsertion (signedForm x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 k0) s0‖ from (exactPhysicalIsometry x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0).norm_map _]
  exact coreInsertion_norm_sq (signedForm x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 k0) s0


/-- Literal integral of every original finite covariant jet at the same measure. -/
theorem sourceInsertion_physical_integral
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) {n0 : ℕ}
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    {M0 : Type v} [TopologicalSpace M0] [T2Space M0]
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0)
    {E0 : Type w} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {H0 : Type r} [TopologicalSpace H0] [ChartedSpace H0 M0]
    (I0 : ModelWithCorners ℝ E0 H0) {dimension0 : ℕ} {index0 : Type v}
    (charts0 : index0 → PartialDiffeomorph I0 𝓘(ℝ,NativeE dimension0) M0 (NativeE dimension0) ∞)
    (covers0 : ∀ p : M0, ∃ i, p ∈ (charts0 i).source)
    (action0 : ZMod n0 → Diffeomorph I0 I0 M0 M0 ∞)
    [MeasurableSpace M0] [BorelSpace M0]
    (laws0 : NativeAtlasLaws (ofDiffeomorphicCover I0 charts0 covers0))
    (metric0 : NativeMetricData (ofDiffeomorphicCover I0 charts0 covers0))
    (measure0 : Measure M0) [IsFiniteMeasureOnCompacts measure0]
    (weight0 : BaseWeight (ofDiffeomorphicCover I0 charts0 covers0)) (k0 : ℕ)
    (s0 : SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) :
    ‖sourceInsertion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0 s0‖^2 =
      ∫ p, globalJetPairingField (R := (nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1)) laws0 (coefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) metric0
        (coefficients_smooth x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) (christoffel_smooth x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) (first_arrow x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) k0 measure0 ((signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) s0) ((signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) s0) p ∂measure0 :=
  sourceInsertion_norm_sq x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0 s0


theorem sourceInsertion_denseRange
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) {n0 : ℕ}
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    {M0 : Type v} [TopologicalSpace M0] [T2Space M0]
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0)
    {E0 : Type w} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {H0 : Type r} [TopologicalSpace H0] [ChartedSpace H0 M0]
    (I0 : ModelWithCorners ℝ E0 H0) {dimension0 : ℕ} {index0 : Type v}
    (charts0 : index0 → PartialDiffeomorph I0 𝓘(ℝ,NativeE dimension0) M0 (NativeE dimension0) ∞)
    (covers0 : ∀ p : M0, ∃ i, p ∈ (charts0 i).source)
    (action0 : ZMod n0 → Diffeomorph I0 I0 M0 M0 ∞)
    [MeasurableSpace M0] [BorelSpace M0]
    (laws0 : NativeAtlasLaws (ofDiffeomorphicCover I0 charts0 covers0))
    (metric0 : NativeMetricData (ofDiffeomorphicCover I0 charts0 covers0))
    (measure0 : Measure M0) [IsFiniteMeasureOnCompacts measure0]
    (weight0 : BaseWeight (ofDiffeomorphicCover I0 charts0 covers0)) (k0 : ℕ) : DenseRange (sourceInsertion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0) :=
  (exactPhysicalIsometry x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0).surjective.denseRange.comp
    (coreInsertion_denseRange (signedForm x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 k0)) (exactPhysicalIsometry x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0).continuous


#print axioms SignedSource
#print axioms physicalClosureTransport
#print axioms exactPhysicalIsometry
#print axioms sourceInsertion_physical_readback
#print axioms sourceInsertion_norm_sq
#print axioms sourceInsertion_physical_integral
#print axioms sourceInsertion_denseRange
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039FlatSignedSource
