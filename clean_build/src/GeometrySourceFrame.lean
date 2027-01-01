import GeometryOrientation
import I06956OriginalFramesV2

/-! Actual finite coefficient frames constructed from the original metric and
its fixed colour coordinates. No pointwise arbitrary I06 regularity is used. -/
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

/-- Fixed flattening of tangent and true colour slots, with no metric choice. -/
def flattenEuclidean (r c : ℕ) :
    (Fin r → EuclideanSpace ℝ (Fin c)) ≃L[ℝ] EuclideanSpace ℝ (Fin (r*c)) :=
  ({ toFun := fun f => (EuclideanSpace.equiv (Fin (r*c)) ℝ).symm
        (fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
     invFun := fun w j => (EuclideanSpace.equiv (Fin c) ℝ).symm
        (fun a => w (finProdFinEquiv (j,a)))
     left_inv := by
       intro f; funext j; ext a
       change f (finProdFinEquiv.symm (finProdFinEquiv (j,a))).1
         (finProdFinEquiv.symm (finProdFinEquiv (j,a))).2 = f j a
       rw [Equiv.symm_apply_apply]
     right_inv := by
       intro w; ext k
       change w (finProdFinEquiv (finProdFinEquiv.symm k)) = w k
       rw [Equiv.apply_symm_apply]
     map_add' := by intro f h; ext k; rfl
     map_smul' := by intro t f; ext k; rfl } :
    (Fin r → EuclideanSpace ℝ (Fin c)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (r*c))).toContinuousLinearEquiv

theorem flattenEuclidean_apply (r c : ℕ) (f : Fin r → EuclideanSpace ℝ (Fin c))
    (j : Fin r) (a : Fin c) :
    flattenEuclidean r c f (finProdFinEquiv (j,a)) = f j a := by
  change f (finProdFinEquiv.symm (finProdFinEquiv (j,a))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j,a))).2 = f j a
  rw [Equiv.symm_apply_apply]

theorem flattenEuclidean_inverse_apply (r c : ℕ) (w : EuclideanSpace ℝ (Fin (r*c)))
    (j : Fin r) (a : Fin c) :
    (flattenEuclidean r c).symm w j a = w (finProdFinEquiv (j,a)) := rfl

section Field
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {r c : ℕ}
  (U : Set X) (g : X → E →L[ℝ] E →L[ℝ] ℝ)
  (hsym : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (hpos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
  (b : Module.Basis (Fin r) ℝ E) (colour : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin c))

def sourceFrameField (z : X) :
    (E [×1]→L[ℝ] V) ≃L[ℝ] EuclideanSpace ℝ (Fin (r*c)) :=
  (continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.trans
    ((((coframeField U g hsym hpos b z).trans (EuclideanSpace.equiv (Fin r) ℝ)).arrowCongr
      colour.toContinuousLinearEquiv).trans
        ((ContinuousLinearEquiv.piRing (Fin r)).trans (flattenEuclidean r c)))

theorem coframeField_inverse_basis (z : X) (hz : z ∈ U) (j : Fin r) :
    (coframeField U g hsym hpos b z).symm (EuclideanSpace.basisFun (Fin r) ℝ j) =
      unitFrameField U g hsym hpos b j z := by
  rw [coframeField_inverse_apply U g hsym hpos b z hz]
  simp [EuclideanSpace.basisFun_apply]

theorem sourceFrameField_apply (z : X) (hz : z ∈ U)
    (T : E [×1]→L[ℝ] V) (j : Fin r) (a : Fin c) :
    sourceFrameField U g hsym hpos b colour z T (finProdFinEquiv (j,a)) =
      colour (T (fun _ => unitFrameField U g hsym hpos b j z)) a := by
  unfold sourceFrameField
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, flattenEuclidean_apply]
  change colour ((continuousMultilinearCurryFin1 ℝ E V T)
    ((coframeField U g hsym hpos b z).symm
      ((EuclideanSpace.equiv (Fin r) ℝ).symm (Pi.single j 1)))) a = _
  have hb : (EuclideanSpace.equiv (Fin r) ℝ).symm (Pi.single j 1) =
      EuclideanSpace.basisFun (Fin r) ℝ j := by
    ext k
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [hb, coframeField_inverse_basis U g hsym hpos b z hz j]
  apply congrArg (fun v : Fin 1 → E => colour (T v) a)
  ext k
  fin_cases k
  rfl

theorem sourceFrameField_smooth (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞
      (fun z => (sourceFrameField U g hsym hpos b colour z).toContinuousLinearMap) U := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_injective colour.toLinearMap colour.injective
  letI : FiniteDimensional ℝ (E [×1]→L[ℝ] V) :=
    FiniteDimensional.of_injective (continuousMultilinearCurryFin1 ℝ E V).toLinearMap
      (continuousMultilinearCurryFin1 ℝ E V).injective
  apply contDiffOn_clm_apply.mpr
  intro T
  have h : ContDiffOn ℝ ∞
      (fun z => flattenEuclidean r c
        (fun j => colour (T (fun _ => unitFrameField U g hsym hpos b j z)))) U := by
    apply (flattenEuclidean r c).contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro j
    apply colour.contDiff.comp_contDiffOn
    have ht := (continuousMultilinearCurryFin1 ℝ E V T).contDiff.comp_contDiffOn
      (unitFrameField_smooth U g hsym hpos b hg j)
    convert ht using 1
    ext z
    congr 1
  apply h.congr
  intro z hz
  ext k
  obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective k
  exact (sourceFrameField_apply U g hsym hpos b colour z hz T j a).trans
    (flattenEuclidean_apply r c (fun j => colour (T (fun _ => unitFrameField U g hsym hpos b j z))) j a).symm

/-- Smoothness of the inverse of the constructed geometric source frame. -/
theorem sourceFrameField_inverse_smooth (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞
      (fun z => (sourceFrameField U g hsym hpos b colour z).symm.toContinuousLinearMap) U := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_injective colour.toLinearMap colour.injective
  letI : FiniteDimensional ℝ (E [×1]→L[ℝ] V) :=
    FiniteDimensional.of_injective (continuousMultilinearCurryFin1 ℝ E V).toLinearMap
      (continuousMultilinearCurryFin1 ℝ E V).injective
  intro z hz
  have h := (contDiffAt_map_inverse (sourceFrameField U g hsym hpos b colour z)).comp_contDiffWithinAt
    z ((sourceFrameField_smooth U g hsym hpos b colour hg) z hz)
  have he : (ContinuousLinearMap.inverse ∘
      (fun y => (sourceFrameField U g hsym hpos b colour y).toContinuousLinearMap)) =
      (fun y => (sourceFrameField U g hsym hpos b colour y).symm.toContinuousLinearMap) := by
    funext y
    exact ContinuousLinearMap.inverse_equiv (sourceFrameField U g hsym hpos b colour y)
  rw [he] at h
  exact h

theorem sourceFrameField_finiteJetBound (hg : ContDiffOn ℝ ∞ g U)
    (hU : IsOpen U) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k
        (fun y => (sourceFrameField U g hsym hpos b colour y).toContinuousLinearMap) z‖ ≤ C :=
  smooth_compact_finiteJetBound hU hK hKU (sourceFrameField_smooth U g hsym hpos b colour hg) m

theorem sourceFrameField_inverse_finiteJetBound (hg : ContDiffOn ℝ ∞ g U)
    (hU : IsOpen U) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k
        (fun y => (sourceFrameField U g hsym hpos b colour y).symm.toContinuousLinearMap) z‖ ≤ C :=
  smooth_compact_finiteJetBound hU hK hKU
    (sourceFrameField_inverse_smooth U g hsym hpos b colour hg) m

end Field

section Native
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (B : NativeAdjointData A V)

def actualSourceFrame (i : A.Chart) (z : A.Model) :
    NativeOrdered A.dimension 1 (V i) ≃L[ℝ] EuclideanSpace ℝ (Fin (A.dimension*3)) :=
  sourceFrameField (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i)
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    (Geometry.GG37.nativeColour A V B i) z

theorem actualSourceFrame_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun z => (actualSourceFrame g B i z).toContinuousLinearMap)
      (A.domain i) :=
  sourceFrameField_smooth (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i)
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    (Geometry.GG37.nativeColour A V B i) (g.smooth i)

theorem actualSourceFrame_inverse_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun z => (actualSourceFrame g B i z).symm.toContinuousLinearMap)
      (A.domain i) :=
  sourceFrameField_inverse_smooth (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i)
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    (Geometry.GG37.nativeColour A V B i) (g.smooth i)

end Native
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
