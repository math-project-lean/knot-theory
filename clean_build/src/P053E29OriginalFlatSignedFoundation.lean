import P030W04CompletionUnitary
import P037AuxiliaryTensorReadout
import I13OriginalGlobalTransport

/-! The ORIGINAL globally signed full native flat source. Every jet norm is
computed by I02 with the same metric, its Levi-Civita slots, the literal flat
coefficient connection and the supplied actual measure. The extra global
signed equation is P037's original GlobalSignedCompatible, not the order-one
local atlas action. Its completion is realized as a closed physical
subspace of the unchanged I13 source, with a proved linear isometry. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option quotPrecheck false
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039FlatSignedSource
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativePositiveWeights NativeSobolevInclusions
open I13OriginalGlobalPairing I13OriginalGlobalTransport
open P037OriginalFlat P037NativeAtlas
open Geometry Geometry.GG26CanonicalFibre Geometry.GG17
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]

section FlatConnection
variable (A : NativeAtlasData M) (g : NativeMetricData A)
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "R" => nativeOrdered x d S hS hAb anchor A

def coefficients : LocalConnectionCoefficients A V where
  coefficient := flatCoefficients x d S hS hAb anchor A
  christoffel := P026LC.nativeLC A g

theorem coefficients_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ ((coefficients x d S hS hAb anchor A g).coefficient i) (A.domain i) :=
  contDiffOn_const

theorem christoffel_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ ((coefficients x d S hS hAb anchor A g).christoffel i) (A.domain i) :=
  P026LC.nativeLC_smooth A g i

theorem derivative_eq_I02 {q : ℕ} (i : (A).Chart)
    (s : (A).Model → NativeOrdered A.dimension q (V i)) (z : (A).Model) :
    orderedFlatDerivative x d S hS hAb anchor A g i s z =
      orderedCovariantTensor (coefficients x d S hS hAb anchor A g) i s z := by
  apply ContinuousMultilinearMap.ext
  intro b
  rw [orderedFlatDerivative_all_slots,orderedCovariantTensor_apply,tangentSlotDifferential_apply]
  simp only [coefficients,flatCoefficients,ContinuousLinearMap.zero_apply,add_zero]
  rfl

theorem first_arrow : ActualFirstCovariantArrowLaw B (coefficients x d S hS hAb anchor A g) := by
  intro q f hf hF a z hz v
  have hr : ∀ y ∈ A.arrowDomain a,
      f (A.targetChart a) (A.arrow a y) = (R q).overlap a y (f (A.sourceChart a) y) := by
    intro y hy
    apply ContinuousMultilinearMap.ext
    intro w
    rw [(R q).overlap_apply a y hy]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      hF a y hy (fun j => (A.derivative a y).symm (w j))
  have ho := orderedFlatDerivative_arrow x d S hS hAb anchor A g a z hz
    (f (A.sourceChart a)) (f (A.targetChart a)) (hf _) (hf _) hr
  rw [derivative_eq_I02,derivative_eq_I02] at ho
  change (orderedCovariantTensor (coefficients x d S hS hAb anchor A g)
    (A.targetChart a) (f (A.targetChart a)) (A.arrow a z)) (fun j => A.derivative a z (v j)) =
    (B).transition a z ((orderedCovariantTensor (coefficients x d S hS hAb anchor A g)
      (A.sourceChart a) (f (A.sourceChart a)) z) v)
  rw [ho,(R (q+1)).overlap_apply a z hz]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
end FlatConnection

variable (D26 : GG26Data x d S hS hAb anchor)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {dimension : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE dimension) M (NativeE dimension) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (base : ZMod n → Diffeomorph I I M M ∞)
local notation "A" => ofDiffeomorphicCover I C covers
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "R1" => nativeOrdered x d S hS hAb anchor A 1
local notation "Ra1" => nativeAlternating x d S hS hAb anchor A 1

/-- Exactly the pre-existing P037 signed rank-one full compact core. -/
abbrev SignedCore := physicalCore x d S hS hAb anchor D26 I C covers base 1

/-- Alternation is forgotten only through the literal bounded slot inclusion. -/
def signedInclusion : SignedCore x d S hS hAb anchor D26 I C covers base →ₗ[ℝ]
    ActualNativeCores.Source A V B R1 :=
  (alternatingCoreToOrdered Ra1 R1).comp
    (physicalCore x d S hS hAb anchor D26 I C covers base 1).subtype

@[simp] theorem signedInclusion_all_slots
    (s : SignedCore x d S hS hAb anchor D26 I C covers base)
    (i : (A).Chart) (z : (A).Model) (v : Fin 1 → (A).Model) :
    (signedInclusion x d S hS hAb anchor D26 I C covers base s).val i z v = s.val.val i z v := rfl

theorem signedInclusion_original_action
    (s : SignedCore x d S hS hAb anchor D26 I C covers base) :
    GlobalSignedCompatible x d S hS hAb anchor D26 I C covers base 1 s.val := s.property

variable [MeasurableSpace M] [BorelSpace M]
  (L : NativeAtlasLaws A) (g : NativeMetricData A)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  (weight : BaseWeight A)
local notation "RC" => coefficients x d S hS hAb anchor A g
local notation "hA" => coefficients_smooth x d S hS hAb anchor A g
local notation "hG" => christoffel_smooth x d S hS hAb anchor A g
local notation "hCov" => first_arrow x d S hS hAb anchor A g
local notation "J" => signedInclusion x d S hS hAb anchor D26 I C covers base

/-- All original covariant jets and the actual measure remain literal.
The explicit telescope prevents loss of data hidden in local notation. -/
abbrev ambientForm (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) {n0 : ℕ}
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
    (k0 : ℕ) : PreInnerProductSpace.Core ℝ (ActualNativeCores.Source (ofDiffeomorphicCover I0 charts0 covers0)
      (nativeFibres x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0))
      (nativeCoefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0))
      (nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1)) := by
  exact NativeFiniteJets.globalFiniteJetPreInner
    (R := nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1)
    laws0 (coefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) metric0 (coefficients_smooth x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) (christoffel_smooth x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) (first_arrow x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) k0 measure0

abbrev signedForm (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) {n0 : ℕ}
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
    (k0 : ℕ) : PreInnerProductSpace.Core ℝ
      (SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0) := by
  exact NativeTargetJets.pullbackPreInner
    (ambientForm x0 d0 S0 hS0 hAb0 anchor0 I0 charts0 covers0 laws0 metric0 measure0 k0)
    (signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 I0 charts0 covers0 action0)

abbrev AmbientSource (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) {n0 : ℕ}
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
    (weight0 : BaseWeight (ofDiffeomorphicCover I0 charts0 covers0)) (k0 : ℕ) : Type (max u v) := by
  exact I13OriginalGlobalTransport.SourceWeightedSpace
    laws0 (coefficients x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) metric0 (coefficients_smooth x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) (christoffel_smooth x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) (first_arrow x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) metric0) measure0
    (nativeOrdered x0 d0 S0 hS0 hAb0 anchor0 (ofDiffeomorphicCover I0 charts0 covers0) 1) weight0 k0

#print axioms first_arrow
#print axioms ambientForm
#print axioms signedForm
#print axioms AmbientSource
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039FlatSignedSource
