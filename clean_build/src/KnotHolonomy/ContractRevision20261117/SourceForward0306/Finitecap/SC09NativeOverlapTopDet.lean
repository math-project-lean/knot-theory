import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeDGlobal
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open ContinuousAlternatingMap SC01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

/-- Native coordinate change of the actual top-form coefficient. Both
charts share the same manifold point and the same derivative used by
SC01, including when the coordinate point is on the true boundary. -/
theorem nativeOverlapTopDet {k : ℕ} (basis : Module.Basis (Fin k) ℝ E)
    (p q : M) (a : PointForms (M := M) I k)
    (z : E) (hz : z ∈ mapDomain I I (id : M → M) p q) :
    nativeCoordinate I k a p z basis =
      (fderivWithin ℝ (coordMap I I (id : M → M) p q) (mapDomain I I (id : M → M) p q) z).det •
        nativeCoordinate I k a q (coordMap I I (id : M → M) p q z) basis := by
  let T := coordMap I I (id : M → M) p q
  let W := mapDomain I I (id : M → M) p q
  let D := fderivWithin ℝ T W z
  have hf : ContMDiff I I ∞ (id : M→M) := contMDiff_id
  have h := nativeCoordinate_rawPullback I I hf p q k a hz
  rw [rawPullback_id] at h
  let B := nativeCoordinate I k a q (T z)
  have h1 := congrArg (fun b : E [⋀^Fin k]→L[ℝ] ℂ => b basis) h
  change nativeCoordinate I k a p z basis = B (D ∘ basis) at h1
  exact h1.trans (IF02.arbitrary_complex_top_form_derivative k basis B.toAlternatingMap D.toLinearMap)

#print axioms nativeOverlapTopDet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
