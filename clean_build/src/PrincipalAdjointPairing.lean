import GeometryAdjointSlots
import GeometrySourcePairing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
open P038Geometry
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (B : NativeAdjointData A V)

theorem nativeAdjointFirstJet_pairing (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (ξ : A.Model →L[ℝ] ℝ) (a : NativeOrdered A.dimension 1 (V i))
    (p : V i × NativeAlternating A.dimension 2 (V i)) :
    inner ℝ (actualSourceFrame g B i z a)
      (actualSourceFrame g B i z (nativeAdjointFirstJet g i z (ξ.smulRight p))) =
    (∑ k : Fin A.dimension, ξ (actualTangentFrame g i z k) *
      inner ℝ (a (fun _ => actualTangentFrame g i z k)) p.1) -
    Real.sqrt 2 * ∑ j : Fin A.dimension, ∑ k : Fin A.dimension,
      ξ (actualTangentFrame g i z j) *
        inner ℝ (a (fun _ => actualTangentFrame g i z k))
          (p.2 ![actualTangentFrame g i z j, actualTangentFrame g i z k]) := by
  rw [actualSourceFrame_inner g B i z hz]
  simp_rw [nativeAdjointFirstJet_rankOne, inner_sub_right,
    real_inner_smul_right, inner_sum]
  simp_rw [real_inner_smul_right]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_comm]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
