import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A01
import P036OriginalSourceEquivalence

/-! C0306-058: exact finite physical source-jet norms, descent through
the constructed zero-seminorm quotient, and the same original C_E isometry. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.A02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.P036OriginalTargetSpace
open NativeFiniteJets NativeSobolevCompletion

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
local notation "G" => orderedForm S hS S.order 1 R1

/-- Equality at every finite order for the literal original degree-one
physical jet tuple, with no rescaling or substitute seminorm. -/
theorem finite_source_jet_norm_sq (m : ℕ) (s : A01.Ecore S R1) :
    ‖physicalJetMapLinear S hS R1 m s‖ ^ 2 =
      (orderedForm S hS m 1 R1).inner s s :=
  physicalJetMapLinear_norm_sq S hS R1 m s

/-- Equality of the norm itself at every finite Sobolev order. -/
theorem finite_source_jet_norm (m : ℕ) (s : A01.Ecore S R1) :
    ‖physicalJetMapLinear S hS R1 m s‖ =
      constructedSeminorm (orderedForm S hS m 1 R1) s := by
  have hn : 0 ≤ constructedSeminorm (orderedForm S hS m 1 R1) s := by
    rw [← constructedQuotientMap_norm]
    exact norm_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  exact (finite_source_jet_norm_sq S hS R1 m s).trans
    (constructedSeminorm_sq (orderedForm S hS m 1 R1) s).symm

theorem sourceCoreMap_norm_sq (s : A01.Ecore S R1) :
    ‖A01.sourceCoreMap S hS R1 s‖ ^ 2 = (G).inner s s :=
  finite_source_jet_norm_sq S hS R1 S.order s

theorem sourceCoreMap_norm (s : A01.Ecore S R1) :
    ‖A01.sourceCoreMap S hS R1 s‖ = constructedSeminorm G s := by
  apply (sq_eq_sq₀ (norm_nonneg _) ?_).mp
  · exact (sourceCoreMap_norm_sq S hS R1 s).trans (constructedSeminorm_sq G s).symm
  · rw [← constructedQuotientMap_norm]
    exact norm_nonneg _

abbrev sourceNullQuotient := constructedNullQuotient G

def sourceQuotientIsometry : sourceNullQuotient S hS R1 →ₗᵢ[ℝ] A01.E_orig S :=
  KnotHolonomy.P036CompletionExtension.quotientIsometry G
    (A01.sourceCoreMap S hS R1) (sourceCoreMap_norm_sq S hS R1)

@[simp] theorem sourceQuotientIsometry_core (s : A01.Ecore S R1) :
    sourceQuotientIsometry S hS R1 (constructedQuotientLinearMap G s) =
      A01.sourceCoreMap S hS R1 s := rfl

theorem sourceCoreMap_eq_iff_null (s t : A01.Ecore S R1) :
    A01.sourceCoreMap S hS R1 s = A01.sourceCoreMap S hS R1 t ↔
      constructedSeminorm G (s-t) = 0 := by
  rw [← sourceQuotientIsometry_core S hS R1 s,
    ← sourceQuotientIsometry_core S hS R1 t,
    (sourceQuotientIsometry S hS R1).injective.eq_iff]
  exact constructedQuotientMap_eq_iff G s t

abbrev E_an := completedCore G

/-- The same P036 C_E, with exactly the same completion and actual source. -/
def C_E : E_an S hS R1 →ₗᵢ[ℝ] A01.E_orig S :=
  KnotHolonomy.P036OriginalSourceEquivalence.C_E S hS R1

@[simp] theorem C_E_core (s : A01.Ecore S R1) :
    C_E S hS R1 (coreInsertion G s) = A01.sourceCoreMap S hS R1 s :=
  KnotHolonomy.P036OriginalSourceEquivalence.C_E_core S hS R1 s

/-- C_E is literally the extension of the descended quotient map on the
same dense quotient insertion, so these are one source construction. -/
@[simp] theorem C_E_quotient (q : sourceNullQuotient S hS R1) :
    C_E S hS R1 (q : UniformSpace.Completion (sourceNullQuotient S hS R1)) =
      sourceQuotientIsometry S hS R1 q := by
  obtain ⟨s,rfl⟩ := constructedQuotientLinearMap_surjective G q
  exact C_E_core S hS R1 s

theorem C_E_norm (x : E_an S hS R1) : ‖C_E S hS R1 x‖ = ‖x‖ :=
  (C_E S hS R1).norm_map x

theorem C_E_isometry : Isometry (C_E S hS R1) := (C_E S hS R1).isometry

theorem C_E_same_original : C_E S hS R1 =
    KnotHolonomy.P036OriginalSourceEquivalence.C_E S hS R1 := rfl

#print axioms finite_source_jet_norm_sq
#print axioms finite_source_jet_norm
#print axioms sourceCoreMap_norm
#print axioms sourceQuotientIsometry
#print axioms sourceCoreMap_eq_iff_null
#print axioms C_E
#print axioms C_E_core
#print axioms C_E_quotient
#print axioms C_E_isometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.A02
