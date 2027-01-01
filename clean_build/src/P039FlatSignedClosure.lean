import P039SignedCompletion

import P039FlatSignedTransport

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


/-- Restrict a genuine ambient isometry to the inverse-image submodule. -/
private def submoduleTransport {E0 : Type u} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    {F0 : Type v} [NormedAddCommGroup F0] [NormedSpace ℝ F0]
    (transport0 : E0 ≃ₗᵢ[ℝ] F0) (closure0 : Submodule ℝ E0) :
    closure0 ≃ₗᵢ[ℝ] closure0.comap transport0.symm.toLinearMap where
  toFun a := ⟨transport0 a.val, by
    change transport0.symm (transport0 a.val) ∈ closure0
    simpa only [LinearIsometryEquiv.symm_apply_apply] using a.property⟩
  invFun a := ⟨transport0.symm a.val,a.property⟩
  left_inv a := Subtype.ext (transport0.symm_apply_apply a.val)
  right_inv a := Subtype.ext (transport0.apply_symm_apply a.val)
  map_add' a b := Subtype.ext (transport0.map_add a.val b.val)
  map_smul' c a := Subtype.ext (transport0.map_smul c a.val)
  norm_map' a := transport0.norm_map a.val


/-- The original signed core closure inside the unchanged physical I13 H^k.
All data have an explicit telescope, including the original finite action. -/
def SignedSource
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
    Submodule ℝ (AmbientSource x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 weight0 k0) :=
  (originalCoreClosure (E := (SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0)) (F := (ActualNativeCores.Source (ofDiffeomorphicCover I0 charts0 covers0) (nativeFibres x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeCoefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1))) (ambientForm x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 k0) (signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0)).comap (ambientTransport x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 weight0 k0).symm.toLinearMap


/-- The restriction of the literal original I13 physical isometry. -/
def physicalClosureTransport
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
    originalCoreClosure (E := (SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0)) (F := (ActualNativeCores.Source (ofDiffeomorphicCover I0 charts0 covers0) (nativeFibres x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeCoefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1))) (ambientForm x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 k0) (signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) ≃ₗᵢ[ℝ] SignedSource x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0 :=
  submoduleTransport (ambientTransport x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 weight0 k0) (originalCoreClosure (E := (SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0)) (F := (ActualNativeCores.Source (ofDiffeomorphicCover I0 charts0 covers0) (nativeFibres x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeCoefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1))) (ambientForm x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 k0) (signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0))


/-- Exact isometry onto the original signed-core closure, with unchanged norm. -/
def exactPhysicalIsometry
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
    completedCore (signedForm x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 k0) ≃ₗᵢ[ℝ] SignedSource x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0 := by
  let signedIso := (exactClosureIsometry (E := (SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0)) (F := (ActualNativeCores.Source (ofDiffeomorphicCover I0 charts0 covers0) (nativeFibres x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeCoefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0)) (nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1))) (ambientForm x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 k0) (signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0))
  let physicalIso := (physicalClosureTransport x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0 laws0 metric0 measure0 weight0 k0)
  exact signedIso.trans physicalIso

#print axioms SignedSource
#print axioms physicalClosureTransport
#print axioms exactPhysicalIsometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039FlatSignedSource
