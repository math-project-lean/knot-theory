import GeometrySmoothFrame
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Smooth coframe and its actual inverse, constructed from the same metric.
All maps use the fixed original coordinate norm. -/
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
section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  (g : E →L[ℝ] E →L[ℝ] ℝ)
  (hsym : ∀ v w, g v w = g w v)
  (hpos : ∀ v, v ≠ 0 → 0 < g v v)
  (b : Module.Basis (Fin r) ℝ E)

theorem metricUnitBasis_repr (v : E) (j : Fin r) :
    (metricUnitBasis g hsym hpos b).repr v j =
      g (metricUnitFrame g hsym hpos b j) v := by
  have h := congrArg (fun w : E => g (metricUnitFrame g hsym hpos b j) w)
    ((metricUnitBasis g hsym hpos b).sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, metricUnitBasis_apply,
    metricUnitFrame_orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using h

def metricCoframe : E ≃L[ℝ] EuclideanSpace ℝ (Fin r) := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  exact (metricUnitBasis g hsym hpos b).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin r) ℝ).symm

theorem metricCoframe_apply (v : E) (j : Fin r) :
    metricCoframe g hsym hpos b v j = g (metricUnitFrame g hsym hpos b j) v :=
  metricUnitBasis_repr g hsym hpos b v j

theorem metricCoframe_inverse_apply (w : EuclideanSpace ℝ (Fin r)) :
    (metricCoframe g hsym hpos b).symm w =
      ∑ j : Fin r, w j • metricUnitFrame g hsym hpos b j := by
  change (metricUnitBasis g hsym hpos b).equivFun.symm (fun j => w j) = _
  simp only [Module.Basis.equivFun_symm_apply, metricUnitBasis_apply]

theorem metricCoframe_pairing (v w : E) :
    inner ℝ (metricCoframe g hsym hpos b v) (metricCoframe g hsym hpos b w) =
      g v w := by
  rw [PiLp.inner_apply]
  simp only [metricCoframe_apply, Real.inner_apply]
  have h := congrArg (fun u : E => g u w) ((metricUnitBasis g hsym hpos b).sum_repr v)
  simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    metricUnitBasis_apply, metricUnitBasis_repr, Real.inner_apply] using h

end Algebra

section Field
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  (U : Set X) (g : X → E →L[ℝ] E →L[ℝ] ℝ)
  (hsym : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (hpos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
  (b : Module.Basis (Fin r) ℝ E)

def coframeField (z : X) : E ≃L[ℝ] EuclideanSpace ℝ (Fin r) := by
  classical
  letI : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  exact if hz : z ∈ U then metricCoframe (g z) (hsym z hz) (hpos z hz) b
    else b.equivFun.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin r) ℝ).symm

theorem coframeField_apply (z : X) (hz : z ∈ U) (v : E) (j : Fin r) :
    coframeField U g hsym hpos b z v j =
      g z (unitFrameField U g hsym hpos b j z) v := by
  simp only [coframeField, dif_pos hz, metricCoframe_apply, unitFrameField,
    rawFrameField, metricUnitFrame]

theorem coframeField_inverse_apply (z : X) (hz : z ∈ U)
    (w : EuclideanSpace ℝ (Fin r)) :
    (coframeField U g hsym hpos b z).symm w =
      ∑ j : Fin r, w j • unitFrameField U g hsym hpos b j z := by
  simp only [coframeField, dif_pos hz, metricCoframe_inverse_apply, unitFrameField,
    rawFrameField, metricUnitFrame]

theorem coframeField_smooth (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => (coframeField U g hsym hpos b z).toContinuousLinearMap) U := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  apply contDiffOn_clm_apply.mpr
  intro v
  have h : ContDiffOn ℝ ∞
      (fun z => (EuclideanSpace.equiv (Fin r) ℝ).symm
        (fun j => g z (unitFrameField U g hsym hpos b j z) v)) U :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun j =>
        (hg.clm_apply (unitFrameField_smooth U g hsym hpos b hg j)).clm_apply contDiffOn_const)
  apply h.congr
  intro z hz
  ext j
  exact coframeField_apply U g hsym hpos b z hz v j

theorem coframeField_inverse_smooth (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞
      (fun z => (coframeField U g hsym hpos b z).symm.toContinuousLinearMap) U := by
  apply contDiffOn_clm_apply.mpr
  intro w
  have h : ContDiffOn ℝ ∞
      (fun z => ∑ j : Fin r, w j • unitFrameField U g hsym hpos b j z) U :=
    ContDiffOn.sum (fun j _ => (unitFrameField_smooth U g hsym hpos b hg j).const_smul (w j))
  apply h.congr
  intro z hz
  exact coframeField_inverse_apply U g hsym hpos b z hz w

theorem coframeField_pairing (z : X) (hz : z ∈ U) (v w : E) :
    inner ℝ (coframeField U g hsym hpos b z v)
      (coframeField U g hsym hpos b z w) = g z v w := by
  simp only [coframeField, dif_pos hz]
  exact metricCoframe_pairing (g z) (hsym z hz) (hpos z hz) b v w

theorem coframeField_finiteJetBound (hg : ContDiffOn ℝ ∞ g U)
    (hU : IsOpen U) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k
        (fun y => (coframeField U g hsym hpos b y).toContinuousLinearMap) z‖ ≤ C :=
  smooth_compact_finiteJetBound hU hK hKU (coframeField_smooth U g hsym hpos b hg) m

theorem coframeField_inverse_finiteJetBound (hg : ContDiffOn ℝ ∞ g U)
    (hU : IsOpen U) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k
        (fun y => (coframeField U g hsym hpos b y).symm.toContinuousLinearMap) z‖ ≤ C :=
  smooth_compact_finiteJetBound hU hK hKU (coframeField_inverse_smooth U g hsym hpos b hg) m

end Field
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
