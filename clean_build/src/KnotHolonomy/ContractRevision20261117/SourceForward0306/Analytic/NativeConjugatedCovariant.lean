import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.PositiveCoreDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
open NativeCompactCore NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
theorem orderedCovariant_conjugate (C : LocalConnectionCoefficients A V)
    (R : NativeOrderedTensorData A V B q) (w : BaseWeight A)
    (s : Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) (v : Fin (q+1) → A.Model) :
    (w.val (A.projection i x))⁻¹ • orderedCovariantTensor C i ((coreEquiv R.toNativeLinearTransport w s).val i) x v =
      orderedCovariantTensor C i (s.val i) x v +
      ((w.val (A.projection i x))⁻¹ * fderiv ℝ (fun y => w.val (A.projection i y)) x (v 0)) • s.val i x (Fin.tail v) := by
  have h := congrArg (fun t : NativeOrdered A.dimension q (V i) => t (Fin.tail v))
    (coreDerivative R.toNativeLinearTransport w s i x hx (v 0))
  simp only [ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.add_apply] at h
  have hval : (coreEquiv R.toNativeLinearTransport w s).val i x = w.val (A.projection i x) • s.val i x := rfl
  simp only [orderedCovariantTensor_apply,hval,ContinuousMultilinearMap.smul_apply,
    tangentSlotDifferential_bilinear,map_smul,ContinuousLinearMap.smul_apply,
    smul_sub,smul_add,smul_smul,inv_mul_cancel₀ (ne_of_gt (w.pos _)),one_smul]
  rw [h]
  abel
#print axioms orderedCovariant_conjugate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
