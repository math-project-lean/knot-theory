import P026OrdinaryActualFrame
import P026FoundationGG32

/-! Actual ordinary curvature from the same globally constructed original
frame and the literal original native-adjoint coefficient. All derivatives
are taken on the full unchanged ordinary chart source. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OrdinaryCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus NativeWeakCurvatureConstruction
open P026Ordinary P026Curvature P026Connection P026ArrowCurvature
open Geometry.GG32Metric Geometry.GG32Recovery
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809

local instance endGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance endSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace
local instance coeffGroup : NormedAddCommGroup (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedAddCommGroup
local instance coeffSpace : NormedSpace ℝ (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedSpace

universe u v

section Extension
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

def zeroExtension (U : TopologicalSpace.Opens (Model 4)) (f : U → V) (z : Model 4) : V := by
  classical
  exact if hz : z ∈ U then f ⟨z, hz⟩ else 0

omit [NormedSpace ℝ V] in
theorem zeroExtension_on (U : TopologicalSpace.Opens (Model 4)) (f : U → V) (z : U) :
    zeroExtension U f z.val = f z := by
  simp only [zeroExtension, dite_eq_left z.property]

theorem zeroExtension_smoothOn (U : TopologicalSpace.Opens (Model 4)) (f : U → V)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ f) :
    ContDiffOn ℝ ∞ (zeroExtension U f) U := by
  intro z hz
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ (zeroExtension U f) z := by
    apply (contMDiffAt_subtype_iff (U := U) (x := (⟨z, hz⟩ : U))).mp
    have he : (fun p : U => zeroExtension U f p.val) = f := funext (zeroExtension_on U f)
    rw [he]
    exact hf.contMDiffAt
  exact h.contDiffAt.contDiffWithinAt
end Extension

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- Full-model representative of precisely the actual ordinary coefficient.
The zero value outside its chart is used only to take local derivatives. -/
def actualCoefficients (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) : CoverCoefficients :=
  zeroExtension (ordinarySource x d S β q v) (actualOrdinaryCoefficients x d S β q v)

theorem actualCoefficients_on (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : ordinarySource x d S β q v) :
    actualCoefficients x d S β q v z.val = actualOrdinaryCoefficients x d S β q v z :=
  zeroExtension_on _ _ z

theorem actualCoefficients_smooth (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) :
    ContDiffOn ℝ ∞ (actualCoefficients x d S β q v) (ordinarySource x d S β q v) :=
  zeroExtension_smoothOn _ _ (actualOrdinaryCoefficients_smooth x d S β q v)

theorem actualCoefficients_derivation (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : Model 4)
    (hz : z ∈ ordinarySource x d S β q v) (w : Model 4) (T R : AdjointModel) :
    actualCoefficients x d S β q v z w (actualCommutator SU2Model T R) =
      actualCommutator SU2Model (actualCoefficients x d S β q v z w T) R +
        actualCommutator SU2Model T (actualCoefficients x d S β q v z w R) := by
  rw [actualCoefficients_on x d S β q v ⟨z, hz⟩]
  exact ordinaryCoefficients_derivation x d S β q v (actualOrdinaryWitness x d S β q v)
    ⟨z, hz⟩ w T R

theorem actualCoefficients_skew (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : Model 4)
    (hz : z ∈ ordinarySource x d S β q v) (w : Model 4) (T R : AdjointModel) :
    inner ℝ (actualCoefficients x d S β q v z w T) R +
      inner ℝ T (actualCoefficients x d S β q v z w R) = 0 := by
  rw [actualCoefficients_on x d S β q v ⟨z, hz⟩]
  exact ordinaryCoefficients_skew x d S β q v (actualOrdinaryWitness x d S β q v)
    ⟨z, hz⟩ w T R

theorem actualCoefficients_original_read (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : ordinarySource x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ∀ (w : Model 4) (T : AdjointModel),
      actualCoefficients x d S β q v z.val w T =
        (actualOrdinaryAdjointFrame x d S β q v z.val z.property).symm
          (S.nativeAdjoint.val
            (originalFrameSection S.bundle (actualAmbientSection S.bundle)
              (actualAmbientSection_smooth S.bundle) T)
            (ordinaryPoint x d S q v z.val)
            (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z.val w)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro w T
  rw [actualCoefficients_on]
  exact actualOrdinaryCoefficients_original_read x d S β q v z w T

/-- Actual recovered alternating curvature of the same original ordinary
connection, with no solution or independently supplied curvature as input. -/
def actualCurvature (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) :=
  curvatureFromCoefficients (actualCoefficients x d S β q v)

theorem actualCurvature_smooth (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) :
    ContDiffOn ℝ ∞ (actualCurvature x d S β q v) (ordinarySource x d S β q v) :=
  curvatureFromCoefficients_smooth _ _ (ordinarySource x d S β q v).isOpen
    (actualCoefficients_smooth x d S β q v)

theorem actualCurvature_operator_adjoint (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : Model 4)
    (hz : z ∈ ordinarySource x d S β q v) (a b : Model 4) (T : AdjointModel) :
    operatorCurvature (actualCoefficients x d S β q v) z a b T =
      actualCommutator SU2Model (actualCurvature x d S β q v z ![a, b]) T := by
  have hskew := operator_curvature_skew (actualCoefficients x d S β q v)
    (ordinarySource x d S β q v) (ordinarySource x d S β q v).isOpen
    (actualCoefficients_smooth x d S β q v) (actualCoefficients_skew x d S β q v) z hz a b
  exact (congrArg (fun R : AdjointModel →L[ℝ] AdjointModel => R T)
    (adjoint_curvatureRecovery_of_skew _ hskew)).symm

/-- Literal d+A commutator of the actual original ordinary coefficients is
the adjoint action of the SAME new actual curvature. -/
theorem actualCurvature_commutator (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (f : Model 4 → AdjointModel)
    (hf : ContDiffOn ℝ ∞ f (ordinarySource x d S β q v))
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (a b : Model 4) :
    localDerivative (actualCoefficients x d S β q v)
        (fun y => localDerivative (actualCoefficients x d S β q v) f y b) z a -
      localDerivative (actualCoefficients x d S β q v)
        (fun y => localDerivative (actualCoefficients x d S β q v) f y a) z b =
      actualCommutator SU2Model (actualCurvature x d S β q v z ![a, b]) (f z) := by
  have hB := ((actualCoefficients_smooth x d S β q v).contDiffAt
    ((ordinarySource x d S β q v).isOpen.mem_nhds hz)).differentiableAt (by simp)
  have h := direction_Cartan (actualCoefficients x d S β q v) f z a b
    (hf.contDiffAt ((ordinarySource x d S β q v).isOpen.mem_nhds hz)) hB
  exact h.trans (actualCurvature_operator_adjoint x d S β q v z hz a b (f z))

#print axioms actualCoefficients_smooth
#print axioms actualCurvature_smooth
#print axioms actualCurvature_operator_adjoint
#print axioms actualCurvature_commutator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OrdinaryCurvature
