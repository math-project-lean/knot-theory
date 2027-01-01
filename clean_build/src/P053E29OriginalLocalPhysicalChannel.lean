import P053E29OriginalLocalQuotientCoefficients
import P053E29OriginalSignedHodgeLaws
import P053N12OriginalNativeChannel
/-! Actual-channel assembly on preserved local finite quotient geometry.
The geometric, measure and scalar fields are supplied by their original
constructors. The signed coefficient, actual I02 arrow law and genuine
Hodge target are derived here, not supplied as analytic conclusions. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalPhysicalChannel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG26CanonicalFibre
open P037OriginalFlat P043LocalQuotientAtlas
open P036OriginalTargetDensity NativePositiveWeights
universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)
  {X : Type v} [TopologicalSpace X] [T2Space X]
  (D : CoverData I C base X)
  (g : NativeMetricData (atlas I C base D))
  [MeasurableSpace X] [BorelSpace X]
  (mu : Measure X) [IsFiniteMeasureOnCompacts mu]
  (weight : BaseWeight (atlas I C base D))
local notation "A" => atlas I C base D
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "Bc" => P043LocalQuotientCoefficients.adjoint x d S hS hAb anchor D26 I C base D
local notation "R" => P043LocalQuotientCoefficients.ordered x d S hS hAb anchor D26 I C base D
local notation "Ra" => P043LocalQuotientCoefficients.alternating x d S hS hAb anchor D26 I C base D
local notation "b" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

def channel : OriginalNativeAnalyticChannel where
  Base := X
  atlas := A
  dimension_four := rfl
  atlasLaws := laws I C base D
  colour := V
  colourNormed := fun _ => inferInstance
  colourInner := fun _ => inferInstance
  adjoint := Bc
  connection := P043LocalQuotientCoefficients.connection x d S hS hAb anchor I C base D g
  metric := g
  reference_smooth := P039FlatSignedSource.coefficients_smooth x d S hS hAb anchor A g
  lc_smooth := P039FlatSignedSource.christoffel_smooth x d S hS hAb anchor A g
  actual_first_covariant := P043LocalQuotientCoefficients.first_arrow x d S hS hAb anchor D26 I C base D g
  measure := mu
  ordered := R
  alternating2 := Ra 2
  hodge := P039ActualCapHodge.nativeData x d S hS hAb anchor A g b
  hodgeLaws := P043SignedHodgeLaws.laws x d S hS hAb anchor A (laws I C base D) g b Bc (Ra 2)
  weight := weight

def coefficientLaws : NativeAdjointLaws
    (channel x d S hS hAb anchor D26 I C base D g mu weight).atlas
    (channel x d S hS hAb anchor D26 I C base D g mu weight).atlasLaws
    (channel x d S hS hAb anchor D26 I C base D g mu weight).colour
    (channel x d S hS hAb anchor D26 I C base D g mu weight).adjoint :=
  P043LocalQuotientCoefficients.adjointLaws x d S hS hAb anchor D26 I C base D

#print axioms channel
#print axioms coefficientLaws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalPhysicalChannel
