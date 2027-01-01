import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Quotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}

/-- Any frame orthonormal for the same actual Gram, including a frame
transported by an actual overlap, gives its same inverse Gram. -/
theorem orthonormalFrame_inverse_Gram (g : NativeMetricData A) (i : A.Chart)
    (x : A.Model) (f : Fin A.dimension → A.Model)
    (hf : ∀ a b, g.tensor i x (f a) (f b) = if a=b then 1 else 0) :
    let basis := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
    (metricGram basis (g.tensor i x))⁻¹ = basis.toMatrix f * (basis.toMatrix f).transpose := by
  classical
  let basis := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  let P := basis.toMatrix f
  let G := metricGram basis (g.tensor i x)
  have hGram : P.transpose * G * P = 1 := by
    ext a b
    have ex (c : Fin A.dimension) : f c = ∑ j, P j c • basis j :=
      (basis.sum_repr (f c)).symm
    have hleft : g.tensor i x (f a) (f b) =
        ∑ j, ∑ k, P j a * P k b * g.tensor i x (basis j) (basis k) := by
      rw [ex a, ex b]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hright : (P.transpose * G * P) a b =
        ∑ j, ∑ k, P j a * P k b * g.tensor i x (basis j) (basis k) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      change P j a * g.tensor i x (basis j) (basis k) * P k b = _
      ring
    rw [hright, ←hleft, hf]
    simp only [Matrix.one_apply]
  have hd := congrArg Matrix.det hGram
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  have hp : P.det ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hd
    exact zero_ne_one hd
  have hu : IsUnit P.transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hp
  have hi : P.transpose⁻¹ * P.transpose = 1 := Matrix.nonsing_inv_mul _ hu
  apply Matrix.inv_eq_right_inv
  change G * (P * P.transpose) = 1
  calc
    _ = (P.transpose⁻¹ * P.transpose) * (G * (P * P.transpose)) := by rw [hi,Matrix.one_mul]
    _ = P.transpose⁻¹ * (P.transpose * G * P) * P.transpose := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hGram,Matrix.mul_one,hi]

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}

theorem pairing_in_any_actual_orthonormalFrame {q : ℕ}
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (f : Fin A.dimension → A.Model)
    (hf : ∀ a b, g.tensor i x (f a) (f b) = if a=b then 1 else 0)
    (T U : NativeOrdered A.dimension q (V i)) :
    (∑ a : Fin q → Fin A.dimension, inner ℝ (T (fun j => f (a j))) (U (fun j => f (a j)))) =
      nativeOrderedPairing g i x T U := by
  classical
  have hP (j k : Fin A.dimension) :
      (∑ s : Fin A.dimension,orderedFrameCoordinates f j s * orderedFrameCoordinates f k s) =
      (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis (g.tensor i x))⁻¹ j k := by
    rw [orthonormalFrame_inverse_Gram g i x f hf]
    rfl
  rw [ordered_frame_inner_contraction]
  simp only [hP,nativeOrderedPairing]

/-- Original all-slot tensor transport preserves the actual intrinsic
pairing on a genuine arrow, for every degree, not just SD order zero. -/
theorem nativeOrderedPairing_actual_arrow {q : ℕ} (R : NativeOrderedTensorData A V B q)
    (g : NativeMetricData A) (t : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain t)
    (T U : NativeOrdered A.dimension q (V (A.sourceChart t))) :
    nativeOrderedPairing g (A.targetChart t) (A.arrow t x)
      (R.toNativeLinearTransport.overlap t x T) (R.toNativeLinearTransport.overlap t x U) =
    nativeOrderedPairing g (A.sourceChart t) x T U := by
  let F := Geometry.GG37.nativeMetricFrame A g (A.sourceChart t) x
  let H := fun a => A.derivative t x (F a)
  have hF := Geometry.GG37.nativeMetricFrame_orthonormal A g (A.sourceChart t) x (A.arrowDomain_subset t hx)
  have hH (a b : Fin A.dimension) :
      g.tensor (A.targetChart t) (A.arrow t x) (H a) (H b) = if a=b then 1 else 0 := by
    change g.tensor (A.targetChart t) (A.arrow t x)
      (A.derivative t x (F a)) (A.derivative t x (F b)) = _
    rw [g.arrow_covariant t x hx]
    exact hF a b
  rw [← pairing_in_any_actual_orthonormalFrame g (A.targetChart t) (A.arrow t x) H hH,
    ← pairing_in_any_actual_orthonormalFrame g (A.sourceChart t) x F hF]
  apply Finset.sum_congr rfl
  intro a _
  rw [R.overlap_apply t x hx,R.overlap_apply t x hx,B.transition_inner t x hx]
  simp [H]

#print axioms nativeOrderedPairing_actual_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
