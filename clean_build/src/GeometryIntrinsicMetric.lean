import GeometryCoframe

/-! Equality of the constructed smooth frame metric and the original native
inverse-Gram finite-jet metric, at every ordered degree. -/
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
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  (g : E →L[ℝ] E →L[ℝ] ℝ)
  (hsym : ∀ v w, g v w = g w v)
  (hpos : ∀ v, v ≠ 0 → 0 < g v v)
  (b : Module.Basis (Fin r) ℝ E)

/-- The same inverse Gram is the coordinate contraction of the constructed
orthonormal frame. This avoids any differentiability claim about the old
spectrally chosen inverse-square-root frame. -/
theorem metricUnitFrame_inverseGram :
    (metricGram b g)⁻¹ =
      b.toMatrix (metricUnitBasis g hsym hpos b) *
        (b.toMatrix (metricUnitBasis g hsym hpos b)).transpose := by
  let ub := metricUnitBasis g hsym hpos b
  have hG : metricGram b g = (ub.toMatrix b).transpose * ub.toMatrix b := by
    ext j k
    change g (b j) (b k) = ∑ a : Fin r, (ub.repr (b j)) a * (ub.repr (b k)) a
    have h := metricCoframe_pairing g hsym hpos b (b j) (b k)
    rw [PiLp.inner_apply] at h
    simpa only [metricCoframe_apply, Real.inner_apply,
      metricUnitBasis_repr, ub] using h.symm
  have hi : (ub.toMatrix b)⁻¹ = b.toMatrix ub :=
    Matrix.inv_eq_left_inv (b.toMatrix_mul_toMatrix_flip ub)
  rw [hG, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, hi]

theorem metricUnitFrame_inverseGram_entry (j k : Fin r) :
    (∑ a : Fin r, b.repr (metricUnitFrame g hsym hpos b a) j *
      b.repr (metricUnitFrame g hsym hpos b a) k) = (metricGram b g)⁻¹ j k := by
  rw [metricUnitFrame_inverseGram g hsym hpos b]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply,
    metricUnitBasis_apply]

end Algebra

section Native
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (g : NativeMetricData A) (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)

def actualTangentFrame (j : Fin A.dimension) : A.Model :=
  unitFrameField (A.domain i) (g.tensor i) (g.symmetric i) (g.positive i)
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis j z

theorem actualTangentFrame_on (j : Fin A.dimension) :
    actualTangentFrame g i z j =
      metricUnitFrame (g.tensor i z) (g.symmetric i z hz) (g.positive i z hz)
        (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis j := by
  simp only [actualTangentFrame, unitFrameField, rawFrameField, dif_pos hz, metricUnitFrame]

include hz in
theorem actualTangentFrame_inverseGram (j k : Fin A.dimension) :
    (∑ a : Fin A.dimension,
      NativeFiniteJets.orderedFrameCoordinates (actualTangentFrame g i z) j a *
      NativeFiniteJets.orderedFrameCoordinates (actualTangentFrame g i z) k a) =
    (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.tensor i z))⁻¹ j k := by
  simp only [NativeFiniteJets.orderedFrameCoordinates, actualTangentFrame_on g i z hz]
  exact metricUnitFrame_inverseGram_entry (g.tensor i z) (g.symmetric i z hz) (g.positive i z hz)
    (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis j k

include hz in
theorem actualTangentFrame_pairing {q : ℕ} (T U : NativeOrdered A.dimension q V) :
    (∑ a : Fin q → Fin A.dimension,
      inner ℝ (T (fun j => actualTangentFrame g i z (a j)))
        (U (fun j => actualTangentFrame g i z (a j)))) =
      NativeFiniteJets.nativeOrderedPairing (V := fun _ => V) g i z T U := by
  rw [NativeFiniteJets.ordered_frame_inner_contraction]
  simp only [actualTangentFrame_inverseGram g i z hz, NativeFiniteJets.nativeOrderedPairing]

include hz in
theorem actualTangentFrame_energy [T2Space M] {q : ℕ} (T : NativeOrdered A.dimension q V) :
    NativeFiniteJets.orderedCoefficientEnergy (actualTangentFrame g i z) T =
      NativeFiniteJets.orderedCoefficientEnergy (Geometry.GG37.nativeMetricFrame A g i z) T := by
  rw [NativeFiniteJets.nativeOrderedEnergy_eq_intrinsic (V := fun _ => V) g i z hz T]
  simpa only [NativeFiniteJets.orderedCoefficientEnergy, real_inner_self_eq_norm_sq] using
    actualTangentFrame_pairing g i z hz T T

end Native
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
