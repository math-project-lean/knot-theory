import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection
import KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev

noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "LOCAL_NATIVE:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.LocalNativeConnectionRegularity
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
open KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Local evaluation of the actual full connection on a locally smooth section. -/
theorem hilbertNativeAdjointConnection_evaluation_contMDiffOn
    (A : TangentMatrixForm (𝓡 n) (M := M)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 n).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 n) M => A z.proj z.2))
    (U : Set M) (hU : IsOpen U) (σ : M → HilbertSU2)
    (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, HilbertSU2) ∞ σ U) :
    ContMDiffOn ((𝓡 n).tangent) 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 n) M =>
        hilbertNativeAdjointConnection (𝓡 n) A hA σ z.proj z.2)
      ((fun z : TangentBundle (𝓡 n) M => z.proj) ⁻¹' U) := by
  have hbase : ContMDiff ((𝓡 n).tangent) (𝓡 n) ∞
      (fun z : TangentBundle (𝓡 n) M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 n))
  have hs := hσ.comp hbase.contMDiffOn (Set.Subset.refl _)
  have hs' := toActual.contDiff.contMDiff.comp_contMDiffOn hs
  have hc := (tangentFormToSU2_evaluation_contMDiff (𝓡 n) A hA hreg).contMDiffOn
    (s := ((fun z : TangentBundle (𝓡 n) M => z.proj) ⁻¹' U))
  have hb := (su2BracketCLM.contDiff.contMDiff.comp_contMDiffOn hc).clm_apply hs'
  have hb' := toActual.symm.contDiff.contMDiff.comp_contMDiffOn hb
  have hd := local_mvfderiv_evaluation_contMDiffOn U hU σ hσ
  convert hd.add hb' using 1
  funext z
  rw [hilbertNativeAdjointConnection_apply, adjoint_apply]
  rfl

run_cmd Lean.logInfo "LOCAL_NATIVE:EVALUATION_NOT_PASS"

/-- Mathlib's actual local native connection predicate for the same form. -/
theorem hilbertNativeAdjointConnection_contMDiffOn
    (A : TangentMatrixForm (𝓡 n) (M := M)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 n).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 n) M => A z.proj z.2))
    (U : Set M) (hU : IsOpen U) :
    ContMDiffCovariantDerivativeOn (F := HilbertSU2) ∞
      (hilbertNativeAdjointConnection (𝓡 n) A hA).toFun U := by
  refine ⟨?_⟩
  intro σ hσ
  have hσ' : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, HilbertSU2)) ∞
      (fun q => (⟨q, σ q⟩ : Bundle.TotalSpace HilbertSU2 (Bundle.Trivial M HilbertSU2))) U := by
    simpa using hσ
  have hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, HilbertSU2) ∞ σ U := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_trivial_section_iff (𝓡 n) HilbertSU2 σ x).mp
    apply (hσ' x hx).contMDiffAt (hU.mem_nhds hx)
  exact local_tangentForm_section_contMDiffOn_of_evaluation U hU _
    (hilbertNativeAdjointConnection_evaluation_contMDiffOn A hA hreg U hU σ hs)

run_cmd Lean.logInfo "LOCAL_NATIVE:PREDICATE_NOT_PASS"

/-- Literal original three-dimensional boundary Sobolev connection. -/
theorem normConnection_contMDiffOn
    (K : Representative) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (U : Set (Complement K)) (hU : IsOpen U) :
    ContMDiffCovariantDerivativeOn (F := HilbertSU2) ∞
      (normConnection K A hA).toFun U := by
  exact hilbertNativeAdjointConnection_contMDiffOn A hA hreg U hU

run_cmd Lean.logInfo "LOCAL_NATIVE:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.LocalNativeConnectionRegularity


