import ReferenceFields
import P044ReferenceKappaIntegrability
import P044OriginalReferenceTails
import P044AmbientMeasureTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH01

/-! An early, fixed scalar representative, with no late solution in its
definition. Any represented original reference curvature identifies this
same representative by the native pointwise uniqueness theorem. The
actual PH01 quarter-adjoint polynomial is compared in the genuine normal
and ordinary physical tangent slots below. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044GlobalKad
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020
open NativeOriginalSolutionCurvature NativeCurvatureUniqueness NativeCovariantCalculus
open NativeCurvatureTraceBounds NativeAdjointModelIdentification NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open P026OriginalContext GG28Construction P026Ordinary P026OrdinaryCurvature
open P030Original P030PH01 P044ReferenceKappa P044Reference
open P037SameWitness P044AmbientTransport

universe u
section FixedReference
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (Complement S.completion) := borel _
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩

/-- This choice depends only on the early original reference connection.
Every actual original solution proves that the represented branch exists. -/
def canonicalReferenceCurvature : ASDClosedGraph.TwoForm S.bundle := by
  classical
  exact if h : ∃ F : ASDClosedGraph.TwoForm S.bundle,
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F
  then Classical.choose h else 0

theorem canonicalReferenceCurvature_eq
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F) :
    canonicalReferenceCurvature S = F := by
  classical
  have h : ∃ F : ASDClosedGraph.TwoForm S.bundle,
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F := ⟨F,hF⟩
  rw [canonicalReferenceCurvature,dite_eq_left h]
  exact curvatureRepresents_unique S.bundle S.reference.val.val _ F (Classical.choose_spec h) hF

def canonicalKappa : Complement S.completion → ℝ :=
  ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
    (canonicalReferenceCurvature S)

theorem canonicalKappa_eq
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F) :
    canonicalKappa S = ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F := by
  unfold canonicalKappa
  rw [canonicalReferenceCurvature_eq S F hF]

theorem canonicalKappa_eq_each_original_solution (a : (Knot036.ReferenceFields.Solution S)) :
    canonicalKappa S = ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
      (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order a) :=
  canonicalKappa_eq S _ (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order a)

theorem each_original_solution_reference_eq (a b : (Knot036.ReferenceFields.Solution S)) :
    Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order a =
      Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order b :=
  (canonicalReferenceCurvature_eq S _ (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order a)).symm.trans
  (canonicalReferenceCurvature_eq S _ (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order b))

theorem canonicalKappa_integrable (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (a : (Knot036.ReferenceFields.Solution S)) :
    Integrable (canonicalKappa S) S.measure := by
  rw [canonicalKappa_eq_each_original_solution S a]
  exact eachOriginalSolution_referenceKappa_integrable_of_abelian S hS hAb a
end FixedReference

section ActualCharts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction

theorem canonicalKappa_normal_quarter_readback
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i) :
    canonicalKappa S (coverPoint n (S.atlas.charts p).chart z) =
      retainedPH01SignedDensity x d n S hS hAb pos anchor hn Q hReduction i p a z := by
  rw [canonicalKappa_eq S Fref hFref]
  exact (retainedPH01SignedDensity_eq_reference x d n S hS hAb pos anchor hn Q hReduction
    Fref hFref i p a hi z hz).symm

/-- All ordinary-chart slots use the original ordinaryPoint derivative;
the actual selected fibre coordinates cancel by their real isometry. -/
theorem quarterCurvatureSix_ordinary_physical
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inr ⟨q,v⟩)))
    (z : Model 4) (hz : z ∈ ordinarySource x d S Q.D7.charts.beta q v)
    (w : Fin 4 → Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z w =
      physicalCurvatureTraceFourForm S.bundle Fref (ordinaryPoint x d S q v z)
        (fun j => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z (w j)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have htwo (a b : Model 4) :
      (fun j : Fin 2 => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z (![a,b] j)) =
        ![mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z a,
          mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z b] := by
    funext j
    fin_cases j <;> rfl
  unfold quarterCurvatureSix physicalCurvatureTraceFourForm
  rw [traceTwoTwoFourForm_eq_original_six]
  apply Finset.sum_congr rfl
  intro j _
  rw [quarterAdjointPair_eq_native_matrix]
  rw [(P).D32.ordinary i q v hi z _, (P).D32.ordinary i q v hi z _]
  rw [actualCurvature_physical x d S Q.D7.charts.beta q v Fref hFref z hz _,
    actualCurvature_physical x d S Q.D7.charts.beta q v Fref hFref z hz _]
  simp only [htwo]
  rw [modelMatrix_traceProduct, realTraceProduct_eq, realTraceProduct_eq,
    LinearIsometryEquiv.inner_map_map]

/-- The original PH01 flat-cap polynomial is literally zero before any
late solution or represented curvature is introduced. -/
theorem flat_cap_quarter_polynomial_zero
    (i : Q.D7.native.Chart)
    (hi : P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i))
    (z : E4) (w : Fin 4 → E4) :
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z w = 0 :=
  (PH01Data.ofOriginal x d n S hS hAb pos anchor hn Q hReduction).flatCaps i hi z w

end ActualCharts

section GlobalScalar
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (w : Paired x d n S hn anchor)

/-- One early global scalar on the original X, using exactly the paired
witness's retained map and measure. No late solution is a parameter. -/
def k_ad : ActualTwoCapAttachment x d S.completion → ℝ :=
  retainedScalarExtension x d n hn S anchor w
    (originalScalarExtension x d n S (canonicalKappa S))

theorem k_ad_eq_each_original_solution (a : (Knot036.ReferenceFields.Solution S)) :
    k_ad x d n hn S anchor w =
      retainedScalarExtension x d n hn S anchor w
        (originalScalarExtension x d n S
          (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
            (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference S.nativeAdjoint S.order a))) := by
  unfold k_ad
  rw [canonicalKappa_eq_each_original_solution S a]

theorem k_ad_integrable (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (a : (Knot036.ReferenceFields.Solution S)) :
    Integrable (k_ad x d n hn S anchor w) w.Q.mu :=
  retainedScalarExtension_integrable x d n hn S anchor w _
    (originalScalarExtension_integrable x d n S _
      (canonicalKappa_integrable S hS hAb a))
end GlobalScalar

#print axioms canonicalReferenceCurvature_eq
#print axioms canonicalKappa_eq_each_original_solution
#print axioms canonicalKappa_integrable
#print axioms canonicalKappa_normal_quarter_readback
#print axioms flat_cap_quarter_polynomial_zero
#print axioms quarterCurvatureSix_ordinary_physical
#print axioms k_ad_eq_each_original_solution
#print axioms k_ad_integrable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044GlobalKad
