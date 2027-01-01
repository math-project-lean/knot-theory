import GeometrySourcePairing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
open P038Geometry NativeFiniteJets

theorem sum_function_fin_one {ι : Type*} [Fintype ι] (f : (Fin 1 → ι) → ℝ) :
    (∑ a : Fin 1 → ι, f a) = ∑ j : ι, f (fun _ => j) := by
  let e : (Fin 1 → ι) ≃ ι :=
    { toFun := fun a => a 0
      invFun := fun j _ => j
      left_inv := by intro a; funext k; fin_cases k; rfl
      right_inv := by intro j; rfl }
  apply Fintype.sum_equiv e
  intro a
  congr 1
  funext k
  fin_cases k
  rfl

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (g : NativeMetricData A) (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)

include hz in
theorem rankOne_frame_pairing (ξ : A.Model →L[ℝ] ℝ)
    (a : NativeOrdered A.dimension 1 V) (f : V) :
    (∑ j : Fin A.dimension,
      ξ (Geometry.GG37.nativeMetricFrame A g i z j) *
        inner ℝ (a (fun _ => Geometry.GG37.nativeMetricFrame A g i z j)) f) =
      ∑ j : Fin A.dimension, ξ (actualTangentFrame g i z j) *
        inner ℝ (a (fun _ => actualTangentFrame g i z j)) f := by
  let W : NativeOrdered A.dimension 1 V :=
    (continuousMultilinearCurryFin1 ℝ A.Model V).symm (ξ.smulRight f)
  have h := (nativeOrderedPairing_eq_frame (V:=fun _ => V) g i z hz a W).trans
    (actualTangentFrame_pairing g i z hz a W).symm
  rw [sum_function_fin_one, sum_function_fin_one] at h
  simpa only [W, continuousMultilinearCurryFin1_symm_apply,
    ContinuousLinearMap.smulRight_apply, real_inner_smul_right] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
