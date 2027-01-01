import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG38
import P030PH01Invariant

/-! Actual PH01 consumer of the completed original GG38 output. The
polynomial is quarter adjoint trace on the original metric-Lie fibre;
the represented density uses the original signed D8 physical volume. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceNativeAdjointTrace
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection
open P030Original P030PH01

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance ph01SchemaTopologicalSpace : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance ph01SchemaMeasurableSpace : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance ph01SchemaBorelSpace : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance ph01SchemaFiberBundle : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance ph01SchemaVectorBundle : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "ad" => selectedAdjoint x d n S hS hAb pos anchor hn Q hReduction
variable (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)

set_option backward.isDefEq.respectTransparency false

include D38 in
/-- This proof consumes this GG38 output at the two actual colour values. -/
theorem GG38Data.quarter_pair (i : Q.D7.native.Chart) (a b : F i) :
    quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction i a b =
      (Matrix.trace (toMatrixLower ((GG38Data.colour x d n S hS hAb pos anchor hn Q hReduction D38) i a) * toMatrixLower ((GG38Data.colour x d n S hS hAb pos anchor hn Q hReduction D38) i b))).re := by
  unfold GG38Data.colour
  rw [D38.sameMatrix i a, D38.sameMatrix i b]
  exact quarterAdjointPair_eq_native_matrix x d n S hS hAb pos anchor hn Q hReduction i a b

include D38 in
/-- The completed GG38 is applied twice to the same actual D32 two-slot
values, and its prescribed signed-curvature law supplies the 056 readback. -/
theorem GG38Data.curvature_pair (i : Q.D7.native.Chart) (z v w s t : E4) :
    quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction i
      ((P).D32.curvature i z ![v,w]) ((P).D32.curvature i z ![s,t]) =
    (Matrix.trace (toMatrixLower (GG32Data.signed056 (P).D32 i z v w) *
      toMatrixLower (GG32Data.signed056 (P).D32 i z s t))).re := by
  have h := GG38Data.quarter_pair x d n S hS hAb pos anchor hn Q hReduction D38 i ((P).D32.curvature i z ![v,w]) ((P).D32.curvature i z ![s,t])
  unfold GG38Data.colour at h
  rw [D38.signedCurvature i z v w, D38.signedCurvature i z s t] at h
  exact h

/- The native invariant polynomial, actual represented density and skew
recovery are one PH01 output depending on this same GG38 producer. -/

set_option backward.isDefEq.respectTransparency false

def PH01Field_matrixPair
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ i a b, (quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction) i a b =
    (Matrix.trace (toMatrixLower ((GG38Data.colour x d n S hS hAb pos anchor hn Q hReduction D38) i a) * toMatrixLower ((GG38Data.colour x d n S hS hAb pos anchor hn Q hReduction D38) i b))).re

def PH01Field_traceFactor
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ i a b, LinearMap.trace ℝ ((selectedFibre x d n S hS hAb anchor hn Q.D7) i) (((selectedAdjoint x d n S hS hAb pos anchor hn Q hReduction) i a).comp ((selectedAdjoint x d n S hS hAb pos anchor hn Q hReduction) i b)) =
    4 * (Matrix.trace (toMatrixLower ((GG38Data.colour x d n S hS hAb pos anchor hn Q hReduction D38) i a) * toMatrixLower ((GG38Data.colour x d n S hS hAb pos anchor hn Q hReduction D38) i b))).re

def PH01Field_curvaturePair
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ i z v w s t,
    (quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction) i (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32.curvature i z ![v,w]) (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32.curvature i z ![s,t]) =
      (Matrix.trace (toMatrixLower (GG32Data.signed056 ((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32 i z v w) *
        toMatrixLower (GG32Data.signed056 ((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32 i z s t))).re

def PH01Field_frameArrow
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ (a : Q.D7.native.Arrow) z, z ∈ Q.D7.native.arrowDomain a →
    ∀ (b c : (selectedFibre x d n S hS hAb anchor hn Q.D7) (Q.D7.native.sourceChart a)),
      (quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction) (Q.D7.native.targetChart a) ((((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).transition a z b)
        ((((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).transition a z c) = (quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction) (Q.D7.native.sourceChart a) b c

def PH01Field_frameDeck
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ i (g : ZMod (Q.D7.native.order i)) a b,
    (quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction) i ((((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).deck i g a)
      ((((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).deck i g b) = (quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction) i a b

def PH01Field_fourTangentArrow
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ (a : Q.D7.native.Arrow) z, z ∈ Q.D7.native.arrowDomain a →
    ∀ w : Fin 4 → E4,
      quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction
        (Q.D7.native.targetChart a) (Q.D7.native.arrow a z)
        (fun j => fderiv ℝ (Q.D7.native.arrow a) z (w j)) =
      quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction
        (Q.D7.native.sourceChart a) z w

def PH01Field_retainedReference
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ (Fref : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref →
    ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk) (a : retained949Domain x d n S p),
      Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)) →
      ∀ z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart,
        retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i →
        retainedPH01SignedDensity x d n S hS hAb pos anchor hn Q hReduction i p a z =
          ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fref
            (coverPoint n (S.atlas.charts p).chart z)

def PH01Field_flatCaps
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ i, P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i) → ∀ z w,
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z w = 0

def PH01Field_recoveryEighth
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ i R, (actualRecovery x d n S hS hAb anchor hn Q) i R =
    (1 / 8 : ℝ) • ∑ j : Fin 3, (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).bracket i
      (actualGenerator x d n S hS hAb anchor hn Q i j)
      (R (actualGenerator x d n S hS hAb anchor hn Q i j))

def PH01Field_recoveryLeft
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ i a, (actualRecovery x d n S hS hAb anchor hn Q) i ((((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).bracket i a) = a

def PH01Field_recoveryRightSkew
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) : Prop :=
  ∀ i R, (∀ a b, inner ℝ (R a) b + inner ℝ a (R b) = 0) →
    (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).bracket i ((actualRecovery x d n S hS hAb anchor hn Q) i R) = R

set_option backward.isDefEq.respectTransparency true

structure PH01Data where
  matrixPair : PH01Field_matrixPair x d n S hS hAb pos anchor hn Q hReduction D38
  traceFactor : PH01Field_traceFactor x d n S hS hAb pos anchor hn Q hReduction D38
  curvaturePair : PH01Field_curvaturePair x d n S hS hAb pos anchor hn Q hReduction D38
  frameArrow : PH01Field_frameArrow x d n S hS hAb pos anchor hn Q hReduction D38
  frameDeck : PH01Field_frameDeck x d n S hS hAb pos anchor hn Q hReduction D38
  fourTangentArrow : PH01Field_fourTangentArrow x d n S hS hAb pos anchor hn Q hReduction D38
  retainedReference : PH01Field_retainedReference x d n S hS hAb pos anchor hn Q hReduction D38
  flatCaps : PH01Field_flatCaps x d n S hS hAb pos anchor hn Q hReduction D38
  recoveryEighth : PH01Field_recoveryEighth x d n S hS hAb pos anchor hn Q hReduction D38
  recoveryLeft : PH01Field_recoveryLeft x d n S hS hAb pos anchor hn Q hReduction D38
  recoveryRightSkew : PH01Field_recoveryRightSkew x d n S hS hAb pos anchor hn Q hReduction D38

namespace PH01Data
/-- The polynomial is fixed as quarter adjoint trace on the original fibre. -/
def k_ad (_D : PH01Data x d n S hS hAb pos anchor hn Q hReduction D38) :=
  quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction
/-- The recovery map is fixed on that same original metric-Lie fibre. -/
def recovery (_D : PH01Data x d n S hS hAb pos anchor hn Q hReduction D38) := actualRecovery x d n S hS hAb anchor hn Q

theorem polynomial_prescribed (D : PH01Data x d n S hS hAb pos anchor hn Q hReduction D38) :
    D.k_ad = quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction := rfl
end PH01Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
