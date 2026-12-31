import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
import KnotHolonomy.ProofExecution20261113.LiteralJetReadout
import KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
import KnotHolonomy.ProofExecution20261113.TensorHSBasisChange

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open Function
open Bundle
open Manifold
open MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration
open GaugeGeometry
open ManifoldConnections
open SingularAnalysis
open SingularAnalysis.FixedCone
open SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
open SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
run_cmd Lean.logInfo "SOURCE_FIRST_JET:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.SourceFirstJetReadout

def scalarFirstTensor (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (u : SmoothExtended K) (q : Complement K) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace (𝓡 3) q) HilbertSU2 :=
  firstTensor HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.scalarTensor K u) (scalarTensor_smooth K u) q

def oneFirstTensor (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (u : SmoothExtended K) (q : Complement K) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 3) q) HilbertSU2 :=
  firstTensor HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.oneTensor K u.2) (oneTensor_smooth K u) q

private def oldFrame (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (q : Complement K)
    (i : Fin 3) : PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q :=
  ⟨patchedConeFrame K nu 1 q i⟩
private theorem oldFrame_orthonormal (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) : Orthonormal ℝ (oldFrame K nu hnu q) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simpa only [oldFrame, PhysicalTangent.inner_eq_g, BoundaryConeMetric.metric_tensor_apply] using
    patchedConeFrame_inner K hnu 1 q i j
private theorem oldFrame_basis_exists (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q),
      ∀ i, b i = oldFrame K nu hnu q i := by
  have h := (oldFrame_orthonormal K nu hnu q).comp
    (fun i : (Set.univ : Set (Fin 3)) => i.val) Subtype.val_injective
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout.physical_finrank (BoundaryConeMetric.metric K nu hnu) q)
  exact ⟨b, fun i => hb i (Set.mem_univ i)⟩
private def oldONB (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (q : Complement K) :
    OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q) :=
  Classical.choose (oldFrame_basis_exists K nu hnu q)
private theorem oldONB_value (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) (i : Fin 3) : oldONB K nu hnu q i = oldFrame K nu hnu q i :=
  Classical.choose_spec (oldFrame_basis_exists K nu hnu q) i
run_cmd Lean.logInfo "SOURCE_FIRST_JET:FRAME_NOT_PASS"

theorem scalar_binding :
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (u : SmoothExtended K), scalarFirstTensor K n hn A hA u = (fun q => firstTensor HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.scalarTensor K u) (scalarTensor_smooth K u) q) := by
  intro K n hn A hA u
  rfl

theorem scalar_jetAt_one :
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (u : SmoothExtended K) (q : Complement K), jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.scalarTensor K u) 1 q = ⇑(scalarFirstTensor K n hn A hA u q) := by
  intro K n hn A hA u q
  exact (firstTensor_full_value HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.scalarTensor K u) (scalarTensor_smooth K u) q).symm

theorem scalar_norm_sq :
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (u : SmoothExtended K) (q : Complement K), ‖BoundaryOrbifoldSobolev.scalarJet K n hn A hA u 1 q‖ ^ 2 = ∑ alpha : Fin 1 → Fin 3, ‖scalarFirstTensor K n hn A hA u q (fun j => patchedConeFrame K (n : ℝ) 1 q (alpha j))‖ ^ 2 := by
  intro K n hn A hA u q
  have h := weightedJet_norm_sq_of_jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA)
    BoundaryOrbifoldSobolev.coefficientBasis (fun _ => 1) (BoundaryOrbifoldSobolev.scalarTensor K u) 1 q
    (scalarFirstTensor K n hn A hA u q) (scalar_jetAt_one K n hn A hA u q) (oldONB K (n : ℝ) hn q)
  simpa only [BoundaryOrbifoldSobolev.scalarJet, one_pow, one_mul,
    physicalTensor_apply, oldONB_value, oldFrame, tensorRank] using h

theorem one_binding :
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (u : SmoothExtended K), oneFirstTensor K n hn A hA u = (fun q => firstTensor HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.oneTensor K u.2) (oneTensor_smooth K u) q) := by
  intro K n hn A hA u
  rfl

theorem one_jetAt_one :
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (u : SmoothExtended K) (q : Complement K), jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.oneTensor K u.2) 1 q = ⇑(oneFirstTensor K n hn A hA u q) := by
  intro K n hn A hA u q
  exact (firstTensor_full_value HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA) (BoundaryOrbifoldSobolev.oneTensor K u.2) (oneTensor_smooth K u) q).symm

theorem one_norm_sq :
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2) (u : SmoothExtended K) (q : Complement K), ‖BoundaryOrbifoldSobolev.oneJet K n hn A hA u.2 1 q‖ ^ 2 = ∑ alpha : Fin 2 → Fin 3, ‖oneFirstTensor K n hn A hA u q (fun j => patchedConeFrame K (n : ℝ) 1 q (alpha j))‖ ^ 2 := by
  intro K n hn A hA u q
  have h := weightedJet_norm_sq_of_jetAt HilbertSU2 (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A hA)
    BoundaryOrbifoldSobolev.coefficientBasis (fun _ => 1) (BoundaryOrbifoldSobolev.oneTensor K u.2) 1 q
    (oneFirstTensor K n hn A hA u q) (one_jetAt_one K n hn A hA u q) (oldONB K (n : ℝ) hn q)
  simpa only [BoundaryOrbifoldSobolev.oneJet, one_pow, one_mul,
    physicalTensor_apply, oldONB_value, oldFrame, tensorRank] using h

run_cmd Lean.logInfo "SOURCE_FIRST_JET:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SourceFirstJetReadout

