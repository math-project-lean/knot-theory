import GeometrySourceMetric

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

theorem flattenEuclidean_inner (r c : ℕ)
    (f g : Fin r → EuclideanSpace ℝ (Fin c)) :
    inner ℝ (flattenEuclidean r c f) (flattenEuclidean r c g) =
      ∑ j : Fin r, inner ℝ (f j) (g j) := by
  rw [PiLp.inner_apply]
  have h := Fintype.sum_equiv (finProdFinEquiv : Fin r × Fin c ≃ Fin (r*c))
    (fun p => inner ℝ (f p.1 p.2) (g p.1 p.2))
    (fun k => inner ℝ (flattenEuclidean r c f k) (flattenEuclidean r c g k))
    (by intro p; rw [flattenEuclidean_apply, flattenEuclidean_apply])
  rw [← h, Fintype.sum_prod_type]
  simp only [PiLp.inner_apply]

section Field
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {r c : ℕ}
  (U : Set X) (g : X → E →L[ℝ] E →L[ℝ] ℝ)
  (hsym : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (hpos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
  (b : Module.Basis (Fin r) ℝ E) (colour : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin c))

theorem sourceFrameField_inner (z : X) (hz : z ∈ U) (T W : E [×1]→L[ℝ] V) :
    inner ℝ (sourceFrameField U g hsym hpos b colour z T)
      (sourceFrameField U g hsym hpos b colour z W) =
      ∑ j : Fin r, inner ℝ (T (fun _ => unitFrameField U g hsym hpos b j z))
        (W (fun _ => unitFrameField U g hsym hpos b j z)) := by
  have h (T : E [×1]→L[ℝ] V) : sourceFrameField U g hsym hpos b colour z T =
      flattenEuclidean r c
        (fun j => colour (T (fun _ => unitFrameField U g hsym hpos b j z))) := by
    ext k
    obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [sourceFrameField_apply U g hsym hpos b colour z hz T, flattenEuclidean_apply]
  rw [h T,h W,flattenEuclidean_inner]
  simp only [LinearIsometryEquiv.inner_map_map]
end Field

section Native
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (B : NativeAdjointData A V)

theorem actualSourceFrame_inner (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (T W : NativeOrdered A.dimension 1 (V i)) :
    inner ℝ (actualSourceFrame g B i z T) (actualSourceFrame g B i z W) =
      ∑ j : Fin A.dimension,
        inner ℝ (T (fun _ => actualTangentFrame g i z j))
          (W (fun _ => actualTangentFrame g i z j)) :=
  sourceFrameField_inner (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i)
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    (Geometry.GG37.nativeColour A V B i) z hz T W

theorem actualSourceFrame_intrinsic_pairing (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (T W : NativeOrdered A.dimension 1 (V i)) :
    inner ℝ (actualSourceFrame g B i z T) (actualSourceFrame g B i z W) =
      NativeFiniteJets.nativeOrderedPairing (V:=V) g i z T W := by
  erw [actualSourceFrame_inner g B i z hz T W,
    ← actualTangentFrame_pairing g i z hz T W]
  let e : (Fin 1 → Fin A.dimension) ≃ Fin A.dimension :=
    { toFun := fun f => f 0
      invFun := fun j _ => j
      left_inv := by intro f; funext k; fin_cases k; rfl
      right_inv := by intro j; rfl }
  exact (Fintype.sum_equiv e
    (fun a : Fin 1 → Fin A.dimension =>
      inner ℝ (T (fun j => actualTangentFrame g i z (a j)))
        (W (fun j => actualTangentFrame g i z (a j))))
    (fun j : Fin A.dimension =>
      inner ℝ (T (fun _ => actualTangentFrame g i z j))
        (W (fun _ => actualTangentFrame g i z j)))
    (by
      intro a
      have ha : (fun j : Fin 1 => actualTangentFrame g i z (a j)) =
          (fun _ : Fin 1 => actualTangentFrame g i z (a 0)) := by
        funext j; fin_cases j; rfl
      rw [ha]
      rfl)).symm
end Native

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
