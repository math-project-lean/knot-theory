import P030GG38Covariance
import P030GG38RootSigns

/-! Canonical implementation of the originally planned GG38 output.
The concrete colour, connection and all laws below use one unchanged P026
output and the original GG17 physical meridian. -/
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
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG17 Geometry.GG13CoverLift
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection
open P030GG38 P030GG38RetainedReturn

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance gg38SchemaTopologicalSpace : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance gg38SchemaMeasurableSpace : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance gg38SchemaBorelSpace : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance gg38SchemaFiberBundle : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance gg38SchemaVectorBundle : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance gg38SchemaContMDiffVectorBundle : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn Q.D7

/-- The original GG38 contract, now materialized on the literal original
C1 inputs. There is no compatibility or desired-conclusion input. -/

/- Transparent aliases preserve every literal field while keeping projection elaboration small. -/

def GG38Field_coordinate_formula
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i a, (actualLowerCoordinates x d n S hS hAb anchor hn Q) i a = colourFlip (nativeHilbertEquiv ((selectedCoordinates x d n S hS hAb anchor hn Q.D7) i a))

def GG38Field_sameMatrix
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i a, toMatrixLower ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i a) = modelMatrix ((selectedCoordinates x d n S hS hAb anchor hn Q.D7) i a)

def GG38Field_pairing
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i a b, inner ℝ ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i a) ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i b) = inner ℝ a b

def GG38Field_sameBracket
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i a b,
    toMatrixLower ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i ((((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).bracket i a b)) =
      toMatrixLower ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i a) * toMatrixLower ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i b) -
      toMatrixLower ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i b) * toMatrixLower ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i a)

def GG38Field_sameConnection
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i z v a, (actualLowerCoefficients x d n S hS hAb anchor hn Q) i z v ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i a) = (actualLowerCoordinates x d n S hS hAb anchor hn Q) i ((selectedCoefficients x d S hS hAb anchor hn Q.D7) i z v a)

def GG38Field_connection_smooth
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ ((actualLowerCoefficients x d n S hS hAb anchor hn Q) i) (Q.D7.native.domain i)

def GG38Field_connectionArrow
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (a : Q.D7.native.Arrow) z, z ∈ Q.D7.native.arrowDomain a →
    ∀ v (b : (selectedFibre x d n S hS hAb anchor hn Q.D7) (Q.D7.native.sourceChart a)),
    (actualLowerCoefficients x d n S hS hAb anchor hn Q) (Q.D7.native.targetChart a) (Q.D7.native.arrow a z) (Q.D7.native.derivative a z v)
      (actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a z
        ((actualLowerCoordinates x d n S hS hAb anchor hn Q) (Q.D7.native.sourceChart a) b)) =
    actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a z
      ((actualLowerCoefficients x d n S hS hAb anchor hn Q) (Q.D7.native.sourceChart a) z v ((actualLowerCoordinates x d n S hS hAb anchor hn Q) (Q.D7.native.sourceChart a) b)) -
    fderiv ℝ (actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a) z v
      ((actualLowerCoordinates x d n S hS hAb anchor hn Q) (Q.D7.native.sourceChart a) b)

def GG38Field_connectionDeck
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i (g : ZMod (Q.D7.native.order i)) z, z ∈ Q.D7.native.domain i → ∀ v a,
    (actualLowerCoefficients x d n S hS hAb anchor hn Q) i (Q.D7.native.deck i g z) (Q.D7.native.deckDerivative i g z v)
      (actualLowerDeck x d n S hS hAb pos anchor hn Q hReduction i g ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i a)) =
    actualLowerDeck x d n S hS hAb pos anchor hn Q hReduction i g
      ((actualLowerCoefficients x d n S hS hAb anchor hn Q) i z v ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i a))

def GG38Field_sameDerivative
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i (s : E4 → (selectedFibre x d n S hS hAb anchor hn Q.D7) i) z v, DifferentiableAt ℝ s z →
    localDerivative ((actualLowerCoefficients x d n S hS hAb anchor hn Q) i) ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i ∘ s) z v =
      (actualLowerCoordinates x d n S hS hAb anchor hn Q) i (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D31.ordered i (P026SelectedDerivative.rankZero x d S hS hAb anchor hn Q.D7 i s) z ![v])

def GG38Field_sameCurvature
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i z, z ∈ Q.D7.native.domain i → ∀ v w a,
    P026ArrowCurvature.operatorCurvature ((actualLowerCoefficients x d n S hS hAb anchor hn Q) i) z v w ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i a) =
      (actualLowerCoordinates x d n S hS hAb anchor hn Q) i ((((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).bracket i (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32.curvature i z ![v,w]) a)

def GG38Field_signedCurvature
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i z v w,
    (actualLowerCoordinates x d n S hS hAb anchor hn Q) i (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32.curvature i z ![v,w]) = GG32Data.signed056 ((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32 i z v w

def GG38Field_curvatureArrow
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (a : Q.D7.native.Arrow) z, z ∈ Q.D7.native.arrowDomain a → ∀ v w,
    (actualLowerCoordinates x d n S hS hAb anchor hn Q) (Q.D7.native.targetChart a)
      (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32.curvature (Q.D7.native.targetChart a) (Q.D7.native.arrow a z)
        ![fderiv ℝ (Q.D7.native.arrow a) z v, fderiv ℝ (Q.D7.native.arrow a) z w]) =
    actualLowerArrow x d n S hS hAb pos anchor hn Q hReduction a z
      ((actualLowerCoordinates x d n S hS hAb anchor hn Q) (Q.D7.native.sourceChart a) (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32.curvature (Q.D7.native.sourceChart a) z ![v,w]))

def GG38Field_curvatureDeck
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i (g : ZMod (Q.D7.native.order i)) z, z ∈ Q.D7.native.domain i →
    ∀ v : Fin 2 → E4,
    (actualLowerCoordinates x d n S hS hAb anchor hn Q) i (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32.curvature i (Q.D7.native.deck i g z)
      (fun j => Q.D7.native.deckDerivative i g z (v j))) =
    actualLowerDeck x d n S hS hAb pos anchor hn Q hReduction i g ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32.curvature i z v))

def GG38Field_originalCurvature
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i z v w,
    ((actualLowerCoordinates x d n S hS hAb anchor hn Q) i).symm (GG32Data.signed056 ((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32 i z v w) = ((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D32.curvature i z ![v,w]

def GG38Field_originalNormalReference
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ASDReference.NormalReferenceEquation S.bundle S.normalReduction x.omega
    S.angularForm S.ambientReference S.reference

def GG38Field_minusResidue
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ i (Abar : (selectedFibre x d n S hS hAb anchor hn Q.D7) i) (etaForm : ℝ),
    (actualLowerCoordinates x d n S hS hAb anchor hn Q) i (Abar - (x.omega.val * etaForm) • ((selectedCoordinates x d n S hS hAb anchor hn Q.D7) i).symm originalNativeH) =
      (actualLowerCoordinates x d n S hS hAb anchor hn Q) i Abar - (x.omega.val * etaForm) • SU2HilbertTrace.diagonal 1

def GG38Field_realRootChange
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ q c : ℂ, rootFlip (q*c) = star q * rootFlip c

def GG38Field_realRootPairing
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ c c' : ℂ, inner ℝ c c' = (star c*c').re

def GG38Field_transportedRootPairing
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (z : E4) (hz : z ∈ actualStrictTail S p) (haxis : normalProjection z = 0)
    (D : GG17Data S hS hAb p z hz haxis) (c c' : ℂ),
    inner ℝ (actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z hz haxis D c)
      (actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z hz haxis D c') = (star c*c').re

def GG38Field_transportedRootPlane
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (z : E4) (hz : z ∈ actualStrictTail S p) (haxis : normalProjection z = 0)
    (D : GG17Data S hS hAb p z hz haxis) (w : (selectedFibre x d n S hS hAb anchor hn Q.D7) i),
    inner ℝ (actualSelectedCartan x d S hS hAb anchor hn Q.D7 i p z hz haxis D) w = 0 ↔
      ∃ c : ℂ, w = actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z hz haxis D c

def GG38Field_transportedRootJ
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (z : E4) (hz : z ∈ actualStrictTail S p) (haxis : normalProjection z = 0)
    (D : GG17Data S hS hAb p z hz haxis) (c : ℂ),
    (-1 / 2 : ℝ) • (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).bracket i
      (actualSelectedCartan x d S hS hAb anchor hn Q.D7 i p z hz haxis D)
      (actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z hz haxis D c) =
    actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z hz haxis D (Complex.I*c)

def GG38Field_finiteGenerator
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p),
    Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)) →
    ∀ (z : E4) (hz : z ∈ actualStrictTail S p) (haxis : normalProjection z = 0)
      (D : GG17Data S hS hAb p z hz haxis) (c : ℂ),
      (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).deck i 1 (((selectedCoordinates x d n S hS hAb anchor hn Q.D7) i).symm (originalNativeLowerRoot c)) =
        ((selectedCoordinates x d n S hS hAb anchor hn Q.D7) i).symm (originalNativeLowerRoot (lowerGeneratorCharacter x.omega*c))

def GG38Field_finiteDeckOriginal
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p),
    Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)) → ∀ (k : ℤ) a,
      (selectedCoordinates x d n S hS hAb anchor hn Q.D7) i ((((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D28.model.native hS hAb).deck i (k : ZMod (Q.D7.native.order i)) a) =
        (S.atlas.charts p).isotropy k ((selectedCoordinates x d n S hS hAb anchor hn Q.D7) i a)

def GG38Field_physicalReturn
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (z : E4) (hz : z ∈ actualStrictTail S p) (haxis : normalProjection z = 0)
    (D : GG17Data S hS hAb p z hz haxis) (c : ℂ),
    (actualLowerCoordinates x d n S hS hAb anchor hn Q) i (selectedPhysicalReturn x d S hS hAb anchor hn Q.D7 i p z hz haxis D
      (actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z hz haxis D c)) =
      (actualLowerCoordinates x d n S hS hAb anchor hn Q) i (actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z hz haxis D
        ((lowerGeneratorCharacter x.omega)⁻¹*c))

def GG38Field_physicalCartanReturn
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (z : E4) (hz : z ∈ actualStrictTail S p) (haxis : normalProjection z = 0)
    (D : GG17Data S hS hAb p z hz haxis),
    selectedPhysicalReturn x d S hS hAb anchor hn Q.D7 i p z hz haxis D
      (actualSelectedCartan x d S hS hAb anchor hn Q.D7 i p z hz haxis D) =
      actualSelectedCartan x d S hS hAb anchor hn Q.D7 i p z hz haxis D

def GG38Field_sameMeridianConnection
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction) : Prop :=
  ∀ (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p),
    Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)) →
    ∀ (z : E4) (hz : z ∈ actualStrictTail S p) (haxis : normalProjection z = 0)
      (D : GG17Data S hS hAb p z hz haxis) (t : ℝ) (T : Section S.bundle),
      SmoothSection S.bundle S.adjoint T →
      let L := retained950NativeGauge (retained984Weight x d n S p bp.val)
      (selectedCoordinates x d n S hS hAb anchor hn Q.D7) i (((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)).D31.ordered i
        (P026SelectedDerivative.rankZero x d S hS hAb anchor hn Q.D7 i
          (retainedSectionRead x d n S hS hAb anchor hn Q i p bp
            (localLift S.bundle (S.atlas.charts p) T)))
        (L (D.lift t)) ![L (deriv D.lift t)]) =
        (S.atlas.charts p).fiberIsometry ⟨D.lift t,D.lift_offAxis t⟩
          (S.nativeAdjoint.val T (D.physicalPath t)
            (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) D.physicalPath t
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)))

set_option backward.isDefEq.respectTransparency true

structure GG38Data where
  coordinate_formula : GG38Field_coordinate_formula x d n S hS hAb pos anchor hn Q hReduction
  sameMatrix : GG38Field_sameMatrix x d n S hS hAb pos anchor hn Q hReduction
  pairing : GG38Field_pairing x d n S hS hAb pos anchor hn Q hReduction
  sameBracket : GG38Field_sameBracket x d n S hS hAb pos anchor hn Q hReduction
  sameConnection : GG38Field_sameConnection x d n S hS hAb pos anchor hn Q hReduction
  connection_smooth : GG38Field_connection_smooth x d n S hS hAb pos anchor hn Q hReduction
  connectionArrow : GG38Field_connectionArrow x d n S hS hAb pos anchor hn Q hReduction
  connectionDeck : GG38Field_connectionDeck x d n S hS hAb pos anchor hn Q hReduction
  sameDerivative : GG38Field_sameDerivative x d n S hS hAb pos anchor hn Q hReduction
  sameCurvature : GG38Field_sameCurvature x d n S hS hAb pos anchor hn Q hReduction
  signedCurvature : GG38Field_signedCurvature x d n S hS hAb pos anchor hn Q hReduction
  curvatureArrow : GG38Field_curvatureArrow x d n S hS hAb pos anchor hn Q hReduction
  curvatureDeck : GG38Field_curvatureDeck x d n S hS hAb pos anchor hn Q hReduction
  originalCurvature : GG38Field_originalCurvature x d n S hS hAb pos anchor hn Q hReduction
  originalNormalReference : GG38Field_originalNormalReference x d n S hS hAb pos anchor hn Q hReduction
  minusResidue : GG38Field_minusResidue x d n S hS hAb pos anchor hn Q hReduction
  realRootChange : GG38Field_realRootChange x d n S hS hAb pos anchor hn Q hReduction
  realRootPairing : GG38Field_realRootPairing x d n S hS hAb pos anchor hn Q hReduction
  transportedRootPairing : GG38Field_transportedRootPairing x d n S hS hAb pos anchor hn Q hReduction
  transportedRootPlane : GG38Field_transportedRootPlane x d n S hS hAb pos anchor hn Q hReduction
  transportedRootJ : GG38Field_transportedRootJ x d n S hS hAb pos anchor hn Q hReduction
  finiteGenerator : GG38Field_finiteGenerator x d n S hS hAb pos anchor hn Q hReduction
  finiteDeckOriginal : GG38Field_finiteDeckOriginal x d n S hS hAb pos anchor hn Q hReduction
  physicalReturn : GG38Field_physicalReturn x d n S hS hAb pos anchor hn Q hReduction
  physicalCartanReturn : GG38Field_physicalCartanReturn x d n S hS hAb pos anchor hn Q hReduction
  sameMeridianConnection : GG38Field_sameMeridianConnection x d n S hS hAb pos anchor hn Q hReduction

namespace GG38Data
/-- The produced real colour is definitionally fixed by the original data. -/
def colour (_D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) :=
  actualLowerCoordinates x d n S hS hAb anchor hn Q
/-- The produced connection is definitionally the same original connection. -/
def connection (_D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) :=
  actualLowerCoefficients x d n S hS hAb anchor hn Q

theorem colour_prescribed (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) :
    D38.colour = actualLowerCoordinates x d n S hS hAb anchor hn Q := rfl

theorem connection_prescribed (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction) :
    D38.connection = actualLowerCoefficients x d n S hS hAb anchor hn Q := rfl
end GG38Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
