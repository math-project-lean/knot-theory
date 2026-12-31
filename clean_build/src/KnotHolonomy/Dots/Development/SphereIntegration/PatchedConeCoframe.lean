import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrthonormalFrame

/-! The actual dual orthonormal coframe and intrinsic coefficient norm formula
for the constructed patched native metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold Bundle
open scoped Matrix Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Actual smooth-metric lowering of the constructed orthonormal tangent frame. -/
def patchedConeCoframe (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (i : Fin 3) : TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  patchedConeFlat K nu z₀ p (patchedConeFrame K nu z₀ p i)

theorem patchedConeCoframe_frame (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (i j : Fin 3) :
    patchedConeCoframe K nu z₀ p i (patchedConeFrame K nu z₀ p j) = if i = j then 1 else 0 := by
  rw [patchedConeCoframe, patchedConeFlat_apply, patchedConeFrame_inner K hnu]

theorem patchedConeCoframe_frameMap (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (i : Fin 3) (x : R3) :
    patchedConeCoframe K nu z₀ p i (patchedConeFrameMap K nu z₀ p x) = x i := by
  rw [patchedConeFrameMap_apply, map_sum]
  simp only [map_smul, smul_eq_mul, patchedConeCoframe_frame K hnu]
  simp

/-- Every actual native tangent is reconstructed from its coframe coefficients. -/
theorem patchedConeFrame_reconstruct (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    patchedConeFrameMap K nu z₀ p (fun i => patchedConeCoframe K nu z₀ p i u) = u := by
  obtain ⟨x, rfl⟩ := patchedConeFrameMap_surjective K hnu z₀ p u
  exact congrArg (patchedConeFrameMap K nu z₀ p)
    (funext (fun i => patchedConeCoframe_frameMap K hnu z₀ p i x))

theorem patchedConeFrame_expansion (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (∑ i : Fin 3, patchedConeCoframe K nu z₀ p i u • patchedConeFrame K nu z₀ p i) = u := by
  rw [← patchedConeFrameMap_apply]
  exact patchedConeFrame_reconstruct K hnu z₀ p u

/-- Exact native tangent pairing in the constructed coframe. -/
theorem patchedConeInner_eq_coframe_sum (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u v : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p u v =
      ∑ i : Fin 3, patchedConeCoframe K nu z₀ p i u * patchedConeCoframe K nu z₀ p i v := by
  rw [← patchedConeFrame_reconstruct K hnu z₀ p u, ← patchedConeFrame_reconstruct K hnu z₀ p v,
    patchedConeFrameMap_inner K hnu]
  simp only [patchedConeCoframe_frameMap K hnu]

/-- Every genuine native covector is reconstructed by its values on the actual frame. -/
theorem patchedConeCovector_expansion (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    (∑ i : Fin 3, a (patchedConeFrame K nu z₀ p i) • patchedConeCoframe K nu z₀ p i) = a := by
  ext u
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have h := congrArg a (patchedConeFrame_expansion K hnu z₀ p u)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  calc
    _ = ∑ i : Fin 3, patchedConeCoframe K nu z₀ p i u * a (patchedConeFrame K nu z₀ p i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = _ := h

/-- The dual coframe is orthonormal for the proved intrinsic cotangent inverse. -/
theorem patchedConeCoframe_cometric (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (i j : Fin 3) :
    patchedConeCometric K nu z₀ p (patchedConeCoframe K nu z₀ p i)
      (patchedConeCoframe K nu z₀ p j) = if i = j then 1 else 0 := by
  simp only [patchedConeCoframe]
  rw [patchedConeCometric_eq_apply_sharp, patchedConeSharp_flat K hnu,
    patchedConeFlat_apply, patchedConeFrame_inner K hnu]

/-- The native cometric is exactly the Euclidean coefficient sum in this
actual orthonormal coframe. This is an identity of physical pairings, not
an assertion about the inherited model-space operator norm. -/
theorem patchedConeCometric_eq_frame_sum (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a b : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeCometric K nu z₀ p a b =
      ∑ i : Fin 3, a (patchedConeFrame K nu z₀ p i) * b (patchedConeFrame K nu z₀ p i) := by
  rw [patchedConeCometric_eq_apply_sharp]
  have h := congrArg a (patchedConeFrame_expansion K hnu z₀ p (patchedConeSharp K nu z₀ p b))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  have hi (i : Fin 3) : patchedConeCoframe K nu z₀ p i (patchedConeSharp K nu z₀ p b) =
      b (patchedConeFrame K nu z₀ p i) := by
    rw [patchedConeCoframe, patchedConeFlat_apply, patchedConeInner_symmetric,
      patchedConeInner_sharp K hnu]
  simp_rw [hi] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

end KnotHolonomy.Dots.Development.SphereIntegration
