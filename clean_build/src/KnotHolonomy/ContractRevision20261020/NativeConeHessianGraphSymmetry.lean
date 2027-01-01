import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianGreen
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! The existing actual native three-dimensional Hessian graph is symmetric
in its SAME fixed-cone Hilbert space, and so is its literal graph closure.
The original ordinary cone-volume Green identity supplies the actual core
symmetry. Domain density and self-adjointness remain separate proof steps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.SU2HilbertTrace SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection

theorem nativeSymmetricRelation_closure {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : Set (H × H))
    (hR : ∀ p ∈ R, ∀ q ∈ R, inner ℝ p.2 q.1 = inner ℝ p.1 q.2) :
    ∀ p ∈ closure R, ∀ q ∈ closure R, inner ℝ p.2 q.1 = inner ℝ p.1 q.2 := by
  have hq : ∀ p ∈ R, ∀ q ∈ closure R,
      inner ℝ p.2 q.1 = inner ℝ p.1 q.2 := by
    intro p hp
    apply closure_minimal (hR p hp)
    exact isClosed_eq (continuous_const.inner continuous_fst)
      (continuous_const.inner continuous_snd)
  intro p hp q hqmem
  have hc : IsClosed {r : H × H | inner ℝ r.2 q.1 = inner ℝ r.1 q.2} :=
    isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const)
  exact closure_minimal (fun r hr => hq r hr q hqmem) hc hp

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem nativeCompactHessianGraph_symmetric :
    ∀ p ∈ compactHessianGraph K hnu z₀ A hA hreg,
    ∀ q ∈ compactHessianGraph K hnu z₀ A hA hreg,
      inner ℝ p.2 q.1 = inner ℝ p.1 q.2 := by
  rintro p ⟨u,hu,rfl⟩ q ⟨v,hv,rfl⟩
  change inner ℝ
      (toH K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u))
          (compactHessian_output_memL2 K hnu z₀ A hA hreg u hu))
      (toH K nu z₀ (smoothNativeField K v) (smoothNativeField_memL2 K hnu z₀ v hv)) =
    inner ℝ (toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu))
      (toH K nu z₀ (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg v))
          (compactHessian_output_memL2 K hnu z₀ A hA hreg v hv))
  rw [toH_inner K hnu.ne',toH_inner K hnu.ne']
  exact (nativeConeExtendedHessian_Green K hnu z₀ A hA hreg u v hu hv).2.2

theorem nativeClosedCompactHessianGraph_symmetric :
    ∀ p ∈ closedCompactHessianGraph K hnu z₀ A hA hreg,
    ∀ q ∈ closedCompactHessianGraph K hnu z₀ A hA hreg,
      inner ℝ p.2 q.1 = inner ℝ p.1 q.2 :=
  nativeSymmetricRelation_closure _ (nativeCompactHessianGraph_symmetric K hnu z₀ A hA hreg)

end KnotHolonomy.ContractRevision20261020.NativeFredholm
