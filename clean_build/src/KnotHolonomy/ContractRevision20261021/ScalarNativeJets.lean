import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConnection
import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity
import KnotHolonomy.ContractRevision20261020.PositiveWeightSmoothTensor
import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev

/-!
UNVERIFIED DRAFT. Genuine scalar covariant jets on the original manifold and
metric. The scalar connection is literal manifold differentiation on the
ordinary trivial real line bundle. It is constructed and proved smooth; no
connection regularity or derivative family is supplied as a new hypothesis.

These definitions isolate the actual scalar derivatives needed in regular
weight multiplier estimates. This module does not yet claim a global bound.
Such a bound must use the original positive full-cover lift, compact ambient
middle, and exact product-end formulas, not smoothness alone.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.ScalarNativeJets
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The original scalar differential, as a genuine native connection. -/
def scalarConnection : CovariantDerivative (𝓡 n) ℝ (Bundle.Trivial M ℝ) :=
  trivialNativeCovariantDerivative (𝓡 n) ℝ

theorem scalarConnection_contMDiff :
    CovariantDerivative.ContMDiffCovariantDerivative
      (scalarConnection (n := n) (M := M)) ∞ := by
  refine ⟨⟨?_⟩⟩
  intro σ hσ
  have ht : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,ℝ)) ∞
      (fun q => (⟨q,σ q⟩ : TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    contMDiffOn_univ.mp (by simpa using hσ)
  have hf := (contMDiff_trivial_section_iff (𝓡 n) ℝ σ).mp ht
  exact (tangentForm_section_contMDiff_of_evaluation (𝓡 n) _
    (mvfderiv_evaluation_contMDiff (𝓡 n) σ hf)).contMDiffOn

/-- The real number one, as its literal scalar zero-tensor. -/
def unitScalarTensor : Tensor (n := n) (V := Bundle.Trivial M ℝ) 0 :=
  fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => TangentSpace (𝓡 n) q) 1

theorem unitScalarTensor_smooth : SmoothTensor ℝ
    (unitScalarTensor (n := n) (M := M)) := by
  intro q index
  change ContDiffOn ℝ ∞ (fun _ : Model n => (1 : ℝ)) _
  exact contDiffOn_const

/-- The SAME scalar function, evaluated without any change of base or fiber. -/
def scalarTensor (f : M → ℝ) : Tensor (n := n) (V := Bundle.Trivial M ℝ) 0 :=
  fun q => f q • unitScalarTensor q

theorem scalarTensor_apply (f : M → ℝ) (q : M)
    (v : Fin 0 → TangentSpace (𝓡 n) q) : scalarTensor f q v = f q := by
  simp [scalarTensor,unitScalarTensor]

theorem scalarTensor_smooth (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) : SmoothTensor ℝ (scalarTensor (n := n) f) :=
  smoothTensor_smul (n := n) ℝ
    (unitScalarTensor (n := n) (M := M))
    (unitScalarTensor_smooth (n := n) (M := M)) f hf

def scalarBasis : Module.Basis (Fin (Module.finrank ℝ ℝ)) ℝ ℝ :=
  (stdOrthonormalBasis ℝ ℝ).toBasis

variable [T2Space M] (g : SmoothMetric (n := n) M)

/-- Every rank is the actual iterated scalar native covariant derivative
with the original Levi-Civita corrections, not a separately chosen witness. -/
def scalarJet (f : M → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (j : ℕ) :
    { T : Tensor (n := n) (V := Bundle.Trivial M ℝ) (tensorRank 0 j) //
        SmoothTensor ℝ T } :=
  nativeSmoothTensorJet ℝ scalarBasis g scalarConnection scalarConnection_contMDiff
    (scalarTensor f) (scalarTensor_smooth f hf) j

theorem scalarJet_zero (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) :
    (scalarJet g f hf 0).val = scalarTensor f := rfl

theorem scalarJet_smooth (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (j : ℕ) :
    SmoothTensor ℝ (scalarJet g f hf j).val :=
  (scalarJet g f hf j).property

variable [SecondCountableTopology M]

/-- Norm of the actual scalar jet in the revised metric coordinates. The
same scalar jet is constructed before the Borel coordinate representation. -/
def scalarJetNorm (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (j : ℕ) (q : M) : ℝ :=
  ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    ℝ g scalarBasis (fun _ => 1) (scalarJet g f hf j).val q‖

theorem scalarJetNorm_nonneg (f : M → ℝ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f) (j : ℕ) (q : M) :
    0 ≤ scalarJetNorm g f hf j q := norm_nonneg _

#print axioms scalarConnection_contMDiff
#print axioms unitScalarTensor_smooth
#print axioms scalarTensor_apply
#print axioms scalarTensor_smooth
#print axioms scalarJet_zero
#print axioms scalarJet_smooth
#print axioms scalarJetNorm_nonneg

end KnotHolonomy.ContractRevision20261021.ScalarNativeJets
