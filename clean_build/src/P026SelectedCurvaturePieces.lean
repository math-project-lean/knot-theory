import P026SelectedCoefficients
import P026CoordinateCurvature
import P026OrdinaryCurvaturePhysical

/-! One actual curvature family on the unchanged GG07 chart selection,
using precisely GG30's chosen original coefficient family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection P026ArrowCurvature

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- Literal recovery of dA+[A,A] in each original selected fibre. -/
def selectedCurvature (i : D7.native.Chart) (z : Model 4) :
    NativeAlternating 4 2 (selectedFibre x d n S hS hAb anchor hn D7 i) :=
  coordinateCurvature (selectedCoordinates x d n S hS hAb anchor hn D7 i)
    (selectedModelCoefficients x d S hS hn D7 i) z

theorem selectedCurvature_smooth (i : D7.native.Chart) :
    ContDiffOn ℝ ∞ (selectedCurvature x d S hS hAb anchor hn D7 i) (D7.native.domain i) :=
  coordinateCurvature_smooth _ _ _ (D7.native.domain_open i)
    (selectedModelCoefficients_smooth x d S hS hn D7 i)

theorem selectedCurvature_read (i : D7.native.Chart) (z : Model 4) (v : Fin 2 → Model 4) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedCurvature x d S hS hAb anchor hn D7 i z v) =
    curvatureFromCoefficients (selectedModelCoefficients x d S hS hn D7 i) z v :=
  (selectedCoordinates x d n S hS hAb anchor hn D7 i).apply_symm_apply _

theorem selectedCurvature_operator_adjoint (i : D7.native.Chart)
    (z : Model 4) (hz : z ∈ D7.native.domain i) (v w : Model 4)
    (a : selectedFibre x d n S hS hAb anchor hn D7 i) :
    operatorCurvature (selectedCoefficients x d S hS hAb anchor hn D7 i) z v w a =
      selectedBracket x d n S hS hAb anchor hn D7 i
        (selectedCurvature x d S hS hAb anchor hn D7 i z ![v, w]) a :=
  coordinateCurvature_operator_adjoint _ _ _ (D7.native.domain_open i)
    (selectedModelCoefficients_smooth x d S hS hn D7 i)
    (modelCoefficients_skew x d S hS hn D7.charts.beta (D7.charts.finite.index i)) z hz v w a

theorem selectedCurvature_commutator (i : D7.native.Chart)
    (s : Model 4 → selectedFibre x d n S hS hAb anchor hn D7 i)
    (hs : ContDiffOn ℝ ∞ s (D7.native.domain i))
    (z : Model 4) (hz : z ∈ D7.native.domain i) (v w : Model 4) :
    localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i)
        (fun y => localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i) s y w) z v -
      localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i)
        (fun y => localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i) s y v) z w =
      selectedBracket x d n S hS hAb anchor hn D7 i
        (selectedCurvature x d S hS hAb anchor hn D7 i z ![v, w]) (s z) :=
  coordinateCurvature_commutator _ _ _ (D7.native.domain_open i)
    (selectedModelCoefficients_smooth x d S hS hn D7 i)
    (modelCoefficients_skew x d S hS hn D7.charts.beta (D7.charts.finite.index i)) s hs z hz v w

def isCapIndex : Normalized809Index x d n S → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False

theorem selectedCurvature_cap_zero (i : D7.native.Chart)
    (hi : isCapIndex x d S (D7.charts.finite.index i)) (z : Model 4) :
    selectedCurvature x d S hS hAb anchor hn D7 i z = 0 := by
  have hzero : selectedModelCoefficients x d S hS hn D7 i = 0 := by
    unfold selectedModelCoefficients
    rcases h : D7.charts.finite.index i with q | q | q | q
    · rfl
    · rfl
    · simp only [h, isCapIndex] at hi
    · simp only [h, isCapIndex] at hi
  unfold selectedCurvature
  rw [hzero]
  exact coordinateCurvature_zero _ z

theorem selectedCurvature_retained_read (i : D7.native.Chart)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p, a⟩)))
    (z : Model 4) (v : Fin 2 → Model 4) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedCurvature x d S hS hAb anchor hn D7 i z v) =
      retained809Curvature x d S hS p a z v := by
  rw [selectedCurvature_read]
  simp only [selectedModelCoefficients, hi, modelCoefficients, retained809Curvature]

theorem selectedCurvature_ordinary_read (i : D7.native.Chart)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (hi : D7.charts.finite.index i = .inr (.inr (.inr ⟨q, a⟩)))
    (z : Model 4) (v : Fin 2 → Model 4) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedCurvature x d S hS hAb anchor hn D7 i z v) =
      P026OrdinaryCurvature.actualCurvature x d S D7.charts.beta q a z v := by
  rw [selectedCurvature_read]
  simp only [selectedModelCoefficients, hi, modelCoefficients,
    P026OrdinaryCurvature.actualCurvature]

/-- Native six-slot order (01,02,03,23,31,12), obtained by evaluating the
actual alternating tensor; no coefficient array is supplied independently. -/
def selectedSix (i : D7.native.Chart) (z : Model 4) :
    Fin 6 → selectedFibre x d n S hS hAb anchor hn D7 i :=
  actualTwoFormFrameCoefficient (selectedCurvature x d S hS hAb anchor hn D7 i z)
    (EuclideanSpace.basisFun (Fin 4) ℝ)

theorem selectedSix_actual (i : D7.native.Chart) (z : Model 4) (j : Fin 6) :
    selectedSix x d S hS hAb anchor hn D7 i z j =
      selectedCurvature x d S hS hAb anchor hn D7 i z
        ![EuclideanSpace.basisFun (Fin 4) ℝ (pairFirst j),
          EuclideanSpace.basisFun (Fin 4) ℝ (pairSecond j)] := rfl

#print axioms selectedCurvature_smooth
#print axioms selectedCurvature_commutator
#print axioms selectedCurvature_cap_zero
#print axioms selectedCurvature_retained_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
