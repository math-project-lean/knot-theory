import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeMetric

/-! The native product-time extension of the smooth patched cone pairing.
Time has its literal Euclidean dt^2 coefficient; no shared metric or norm
instance is replaced. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold Bundle
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

abbrev coneCylinderModel := 𝓘(ℝ, ℝ).prod (𝓡 3)

/-- Actual time product with the constructed native complement pairing. -/
def patchedCylinderInner (K : Representative) (nu : ℝ) (p : ℝ × Complement K)
    (u v : TangentSpace coneCylinderModel p) : ℝ :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 u.1) *
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 v.1) + patchedConeInner K nu p.2 u.2 v.2

theorem patchedCylinderInner_symmetric (K : Representative) (nu : ℝ) (p : ℝ × Complement K)
    (u v : TangentSpace coneCylinderModel p) :
    patchedCylinderInner K nu p u v = patchedCylinderInner K nu p v u := by
  simp only [patchedCylinderInner, patchedConeInner_symmetric K nu p.2 u.2 v.2, mul_comm]

theorem patchedCylinderInner_add_left (K : Representative) (nu : ℝ) (p : ℝ × Complement K)
    (u v w : TangentSpace coneCylinderModel p) :
    patchedCylinderInner K nu p (u + v) w =
      patchedCylinderInner K nu p u w + patchedCylinderInner K nu p v w := by
  have hf : (u + v).1 = u.1 + v.1 := rfl
  have hs : (u + v).2 = u.2 + v.2 := rfl
  unfold patchedCylinderInner
  rw [hf, hs, map_add, patchedConeInner_add_left K nu p.2 u.2 v.2 w.2]
  ring

theorem patchedCylinderInner_smul_left (K : Representative) (nu c : ℝ) (p : ℝ × Complement K)
    (u v : TangentSpace coneCylinderModel p) :
    patchedCylinderInner K nu p (c • u) v = c * patchedCylinderInner K nu p u v := by
  have hf : (c • u).1 = c • u.1 := rfl
  have hs : (c • u).2 = c • u.2 := rfl
  unfold patchedCylinderInner
  rw [hf, hs, map_smul, patchedConeInner_smul_left K nu c p.2 u.2 v.2]
  change c * (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 u.1) *
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 v.1) +
    c * patchedConeInner K nu p.2 u.2 v.2 = _
  ring

theorem patchedCylinderInner_self_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (p : ℝ × Complement K) (u : TangentSpace coneCylinderModel p) (hu : u ≠ 0) :
    0 < patchedCylinderInner K nu p u u := by
  have htime := mul_self_nonneg (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 u.1)
  by_cases hspace : u.2 = 0
  · have ht : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 u.1 ≠ 0 := by
      intro h
      apply hu
      exact Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective
        (h.trans (map_zero _).symm)) hspace
    have hz : patchedConeInner K nu p.2 0 0 = 0 := by
      simpa only [zero_smul, zero_mul] using
        patchedConeInner_smul_left K nu 0 p.2 (0 : TangentSpace (𝓡 3) p.2) 0
    simpa only [patchedCylinderInner, hspace, hz, add_zero] using mul_self_pos.mpr ht
  · exact add_pos_of_nonneg_of_pos htime (patchedConeInner_self_pos K hnu p.2 u.2 hspace)

/-- Genuine global smoothness on the actual four-dimensional tangent bundle. -/
theorem patchedCylinderInner_quadratic_contMDiff (K : Representative) (nu : ℝ) :
    ContMDiff coneCylinderModel.tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle coneCylinderModel (ℝ × Complement K) =>
        patchedCylinderInner K nu u.proj u.2 u.2) := by
  have hf : ContMDiff coneCylinderModel 𝓘(ℝ, ℝ) ∞
      (Prod.fst : ℝ × Complement K → ℝ) := contMDiff_fst
  have hs : ContMDiff coneCylinderModel (𝓡 3) ∞
      (Prod.snd : ℝ × Complement K → Complement K) := contMDiff_snd
  have ht := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).comp
    (hf.contMDiff_tangentMap (by simp))
  have hp := (patchedConeInner_quadratic_contMDiff K nu).comp
    (hs.contMDiff_tangentMap (by simp))
  convert (ht.mul ht).add hp using 1
  funext u
  simp only [Function.comp_def, tangentMap, mfderiv_fst, mfderiv_snd]
  rfl

/-- The product time term remains exactly dt^2 in the inner conical region. -/
theorem patchedCylinderInner_near (K : Representative) (nu : ℝ) {p : ℝ × Complement K}
    (hp : p.2 ∈ puncturedTube K) (hr : ‖(tubeInverse K p.2).2‖ ≤ innerRadius K)
    (u v : TangentSpace coneCylinderModel p) :
    patchedCylinderInner K nu p u v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 u.1) *
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 v.1) + nativeTubeConeInner K nu p.2 u.2 v.2 := by
  rw [patchedCylinderInner, patchedConeInner_near K nu hp hr]

end KnotHolonomy.Dots.Development.SphereIntegration
