import P053ParallelRootProjection
import P026NativeTensorOperator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02JetArrowAndEnergy

/-! A genuine parallel fibre projector commutes with the original I02
covariant tensor derivative, including every Levi-Civita tangent slot. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter
open scoped Topology ContDiff BigOperators InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
namespace P053.NativeParallelRootJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M)
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (C : LocalConnectionCoefficients A (fun _ => V)) (i : A.Chart)
  (H : A.Model → V) (hH : ContDiffOn ℝ ∞ H (A.domain i))
  (hskew : ∀ z ∈ A.domain i, ∀ v a b,
    inner ℝ (C.coefficient i z v a) b + inner ℝ a (C.coefficient i z v b) = 0)
  (hparallel : ∀ z ∈ A.domain i, ∀ v,
    fderiv ℝ H z v + C.coefficient i z v (H z) = 0)

def mapTensor {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V)
    (z : A.Model) : NativeOrdered A.dimension q V :=
  (ParallelRootProjection.value (H z)).compContinuousMultilinearMap (s z)

theorem mapTensor_apply {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V)
    (z : A.Model) (a : Fin q → A.Model) :
    mapTensor A H s z a = ParallelRootProjection.value (H z) (s z a) := rfl

include hH in
theorem mapTensor_smooth {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V)
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) :
    ContDiffOn ℝ ∞ (mapTensor A H s) (A.domain i) := by
  let Q := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin q => A.Model) V V
  exact (Q.contDiff.comp_contDiffOn (ParallelRootProjection.smooth hH)).clm_apply hs

include hH hskew hparallel in
theorem covariant_tensor {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V)
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (z : A.Model) (hz : z ∈ A.domain i)
    (a : Fin (q+1) → A.Model) :
    orderedCovariantTensor C i (mapTensor A H s) z a =
      ParallelRootProjection.value (H z) (orderedCovariantTensor C i s z a) := by
  let t := mapTensor A H s
  have hsd := (hs.contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have htd := ((mapTensor_smooth A i H hH s hs).contDiffAt
    ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have hHd := (hH.contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have hev (f : A.Model → NativeOrdered A.dimension q V) (hf : DifferentiableAt ℝ f z) :
      fderiv ℝ (fun y => f y (Fin.tail a)) z (a 0) = fderiv ℝ f z (a 0) (Fin.tail a) := by
    have he := ((orderedEvaluation (V := V) (Fin.tail a)).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
    exact congrArg (fun L : A.Model →L[ℝ] V => L (a 0)) he
  have hse : DifferentiableAt ℝ (fun y => s y (Fin.tail a)) z :=
    (orderedEvaluation (V := V) (Fin.tail a)).differentiableAt.comp z hsd
  have hc := ParallelRootProjection.covariant_apply (C.coefficient i) H
    (fun y => s y (Fin.tail a)) z hHd hse (hskew z hz) (hparallel z hz) (a 0)
  change fderiv ℝ (fun y => t y (Fin.tail a)) z (a 0) +
    C.coefficient i z (a 0) (t z (Fin.tail a)) =
      ParallelRootProjection.value (H z)
        (fderiv ℝ (fun y => s y (Fin.tail a)) z (a 0) +
          C.coefficient i z (a 0) (s z (Fin.tail a))) at hc
  rw [hev t htd,hev s hsd] at hc
  rw [orderedCovariantTensor_apply,orderedCovariantTensor_apply,
    tangentSlotDifferential_apply,tangentSlotDifferential_apply]
  change fderiv ℝ t z (a 0) (Fin.tail a) +
    C.coefficient i z (a 0) (t z (Fin.tail a)) -
      (∑ j : Fin q, t z (Function.update (Fin.tail a) j (C.christoffel i z (a 0) (a j.succ)))) = _
  rw [hc,map_sub,map_sum]
  rfl

#print axioms mapTensor_smooth
#print axioms covariant_tensor
end P053.NativeParallelRootJets
