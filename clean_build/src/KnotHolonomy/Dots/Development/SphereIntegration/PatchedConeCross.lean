import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoframe

/-! Intrinsic native cross product from the positive metric volume and the
proved inverse cotangent metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

def coneHodgeFirst : Fin 3 → Fin 3 := ![1, 2, 0]
def coneHodgeSecond : Fin 3 → Fin 3 := ![2, 0, 1]

def patchedConeCross (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) : TangentSpace (𝓡 3) p :=
  patchedConeSharp K nu z₀ p
    ((patchedConeVolumeForm K nu z₀ p).toContinuousMultilinearMap.toContinuousLinearMap ![u, v, 0] 2)

theorem patchedConeCross_pairing (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u v w : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p (patchedConeCross K nu z₀ p u v) w =
      patchedConeVolumeForm K nu z₀ p ![u, v, w] := by
  rw [patchedConeCross, patchedConeInner_sharp K hnu]
  change patchedConeVolumeForm K nu z₀ p (Function.update ![u, v, 0] 2 w) = _
  congr 1
  funext i
  fin_cases i <;> simp

theorem patchedConeCross_anchor_independent (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ z₁ : Circle) (p : Complement K) (u v : TangentSpace (𝓡 3) p) :
    patchedConeCross K nu z₀ p u v = patchedConeCross K nu z₁ p u v := by
  rw [patchedConeCross, patchedConeCross, patchedConeVolumeForm_anchor_independent K nu z₀ z₁,
    patchedConeSharp_anchor_independent K hnu z₀ z₁]

theorem patchedConeCross_coframe (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u v : TangentSpace (𝓡 3) p) (i : Fin 3) :
    patchedConeCoframe K nu z₀ p i (patchedConeCross K nu z₀ p u v) =
      patchedConeVolumeForm K nu z₀ p ![u, v, patchedConeFrame K nu z₀ p i] := by
  rw [patchedConeCoframe, patchedConeFlat_apply, patchedConeInner_symmetric,
    patchedConeCross_pairing K hnu]

/-- Positive cyclic order is (23,31,12), with no four-dimensional target factor. -/
theorem patchedConeCross_coframe_cyclic (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u v : TangentSpace (𝓡 3) p) (i : Fin 3) :
    patchedConeCoframe K nu z₀ p i (patchedConeCross K nu z₀ p u v) =
      patchedConeCoframe K nu z₀ p (coneHodgeFirst i) u * patchedConeCoframe K nu z₀ p (coneHodgeSecond i) v -
      patchedConeCoframe K nu z₀ p (coneHodgeSecond i) u * patchedConeCoframe K nu z₀ p (coneHodgeFirst i) v := by
  rw [patchedConeCross_coframe K hnu, patchedConeVolumeForm_coframe K hnu, Matrix.det_fin_three]
  fin_cases i
  all_goals simp [coneHodgeFirst, coneHodgeSecond, patchedConeCoframe_frame K hnu]
  all_goals ring

theorem patchedConeCross_self (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    patchedConeCross K nu z₀ p u u = 0 := by
  have hc (i : Fin 3) : patchedConeCoframe K nu z₀ p i (patchedConeCross K nu z₀ p u u) = 0 := by
    rw [patchedConeCross_coframe_cyclic K hnu]
    ring
  have h := patchedConeFrame_expansion K hnu z₀ p (patchedConeCross K nu z₀ p u u)
  simp only [hc, zero_smul, Finset.sum_const_zero] at h
  exact h.symm

end KnotHolonomy.Dots.Development.SphereIntegration
