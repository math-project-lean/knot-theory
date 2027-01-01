import GeometrySourceFrame
import GeometryIntrinsicMetric

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry

theorem flattenEuclidean_norm_sq (r c : ℕ) (f : Fin r → EuclideanSpace ℝ (Fin c)) :
    ‖flattenEuclidean r c f‖ ^ 2 = ∑ j : Fin r, ‖f j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h := Fintype.sum_equiv (finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c))
    (fun p => ‖f p.1 p.2‖ ^ 2) (fun k => ‖flattenEuclidean r c f k‖ ^ 2)
    (by intro p; rw [flattenEuclidean_apply])
  rw [← h, Fintype.sum_prod_type]
  simp only [EuclideanSpace.norm_sq_eq]

section Field
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {r c : ℕ}
  (U : Set X) (g : X → E →L[ℝ] E →L[ℝ] ℝ)
  (hsym : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (hpos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
  (b : Module.Basis (Fin r) ℝ E) (colour : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin c))

theorem sourceFrameField_norm_sq (z : X) (hz : z ∈ U) (T : E [×1]→L[ℝ] V) :
    ‖sourceFrameField U g hsym hpos b colour z T‖ ^ 2 =
      ∑ j : Fin r, ‖T (fun _ => unitFrameField U g hsym hpos b j z)‖ ^ 2 := by
  have h : sourceFrameField U g hsym hpos b colour z T =
      flattenEuclidean r c
        (fun j => colour (T (fun _ => unitFrameField U g hsym hpos b j z))) := by
    ext k
    obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [sourceFrameField_apply U g hsym hpos b colour z hz T,
      flattenEuclidean_apply]
  rw [h, flattenEuclidean_norm_sq]
  simp only [LinearIsometryEquiv.norm_map]
end Field

section Native
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (B : NativeAdjointData A V)

theorem actualSourceFrame_norm_sq (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (T : NativeOrdered A.dimension 1 (V i)) :
    ‖actualSourceFrame g B i z T‖ ^ 2 =
      NativeFiniteJets.orderedCoefficientEnergy (Geometry.GG37.nativeMetricFrame A g i z) T := by
  rw [← actualTangentFrame_energy g i z hz T]
  unfold actualSourceFrame
  rw [sourceFrameField_norm_sq _ _ _ _ _ _ z hz T]
  let e : (Fin 1 → Fin A.dimension) ≃ Fin A.dimension :=
    { toFun := fun f => f 0
      invFun := fun j _ => j
      left_inv := by intro f; funext k; fin_cases k; rfl
      right_inv := by intro j; rfl }
  have h := Fintype.sum_equiv e
    (fun a : Fin 1 → Fin A.dimension => ‖T (fun j => actualTangentFrame g i z (a j))‖ ^ 2)
    (fun j : Fin A.dimension => ‖T (fun _ => actualTangentFrame g i z j)‖ ^ 2)
    (by
      intro a
      apply congrArg (fun v : Fin 1 → A.Model => ‖T v‖ ^ 2)
      funext j
      fin_cases j
      rfl)
  exact h.symm

/-- Literal sqrt-density normalization in the original native source metric. -/
theorem actualSourceFrame_halfDensity_norm_sq (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) (T : NativeOrdered A.dimension 1 (V i)) :
    ‖halfDensity g i z • actualSourceFrame g B i z T‖ ^ 2 =
      I06956.metricDensity g i z *
        NativeFiniteJets.orderedCoefficientEnergy (Geometry.GG37.nativeMetricFrame A g i z) T := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    halfDensity_sq g i z hz, actualSourceFrame_norm_sq g B i z hz]

end Native
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
