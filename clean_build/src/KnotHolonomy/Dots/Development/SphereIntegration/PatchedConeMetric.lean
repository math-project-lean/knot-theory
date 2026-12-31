import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeConeMetric

/-! A genuine positive symmetric pairing on native complement tangents,
product-conical on the inner tube and smoothly equal to the actual round
pairing outside a strict annular collar. No common metric instance is changed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold Bundle
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- Smooth actual ambient velocity of complement tangents. -/
theorem complementAmbientVelocity_contMDiff (K : Representative) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, E4) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => complementAmbientTangent K u.proj u.2) :=
  (contMDiff_snd_tangentBundle_modelSpace E4 𝓘(ℝ, E4) (n := ∞)).comp
    ((complementAmbientMap_contMDiff K).contMDiff_tangentMap (by simp))

theorem complementRoundInner_quadratic_contMDiff (K : Representative) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => complementRoundInner K u.proj u.2 u.2) := by
  exact (contDiff_inner (𝕜 := ℝ) (E := E4)).comp_contMDiff
    ((complementAmbientVelocity_contMDiff K).prodMk_space (complementAmbientVelocity_contMDiff K))

/-- Radial convex patch using the already constructed genuine smooth cutoff.
The actual product-cone form is unchanged throughout the inner tube. -/
def patchedConeInner (K : Representative) (nu : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) : ℝ := by
  classical
  exact if p ∈ puncturedTube K then
    radialCutoff K (tubeInverse K p).2 * nativeTubeConeInner K nu p u v +
      (1 - radialCutoff K (tubeInverse K p).2) * complementRoundInner K p u v
    else complementRoundInner K p u v

theorem patchedConeInner_near (K : Representative) (nu : ℝ) {p : Complement K}
    (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K)
    (u v : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p u v = nativeTubeConeInner K nu p u v := by
  simp only [patchedConeInner, hp, ↓reduceIte, radialCutoff_eq_one K hr,
    one_mul, sub_self, zero_mul, add_zero]

theorem patchedConeInner_outside_cutoff (K : Representative) (nu : ℝ) {p : Complement K}
    (hp : p ∉ cutoffRegion K) (u v : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p u v = complementRoundInner K p u v := by
  by_cases ht : p ∈ puncturedTube K
  · simp only [patchedConeInner, ht, ↓reduceIte,
      radialCutoff_tubeInverse_eq_zero K ht hp, zero_mul, sub_zero, one_mul, zero_add]
  · simp only [patchedConeInner, ht, ↓reduceIte]

theorem patchedConeInner_symmetric (K : Representative) (nu : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) : patchedConeInner K nu p u v = patchedConeInner K nu p v u := by
  have hr : complementRoundInner K p u v = complementRoundInner K p v u := real_inner_comm _ _
  simp only [patchedConeInner, nativeTubeConeInner_symmetric K nu p u v, hr]

theorem patchedConeInner_add_left (K : Representative) (nu : ℝ) (p : Complement K)
    (u v w : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p (u + v) w = patchedConeInner K nu p u w + patchedConeInner K nu p v w := by
  classical
  simp only [patchedConeInner, nativeTubeConeInner_add_left, complementRoundInner, map_add, inner_add_left]
  split_ifs <;> ring

theorem patchedConeInner_smul_left (K : Representative) (nu c : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p (c • u) v = c * patchedConeInner K nu p u v := by
  classical
  simp only [patchedConeInner, nativeTubeConeInner_smul_left, complementRoundInner, map_smul,
    real_inner_smul_left]
  split_ifs <;> ring

theorem patchedConeInner_self_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) (hu : u ≠ 0) :
    0 < patchedConeInner K nu p u u := by
  have hround := complementRoundInner_self_pos K p u hu
  by_cases hp : p ∈ puncturedTube K
  · have hcone := nativeTubeConeInner_self_pos K hnu hp u hu
    have hlow := radialCutoff_nonneg K (tubeInverse K p).2
    have hupp := radialCutoff_le_one K (tubeInverse K p).2
    simp only [patchedConeInner, hp, ↓reduceIte]
    nlinarith [mul_nonneg hlow hcone.le, mul_nonneg (sub_nonneg.mpr hupp) hround.le]
  · simpa only [patchedConeInner, hp, ↓reduceIte] using hround

/-- Actual global smoothness on the native complement tangent bundle. The
strict cutoff collar removes any need for inverse-tube regularity outside its domain. -/
theorem patchedConeInner_quadratic_contMDiff (K : Representative) (nu : ℝ) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => patchedConeInner K nu u.proj u.2 u.2) := by
  have hproj : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => u.proj) := contMDiff_proj _
  intro u
  by_cases hp : u.proj ∈ puncturedTube K
  · have ho : IsOpen {v : TangentBundle (𝓡 3) (Complement K) | v.proj ∈ puncturedTube K} :=
      (puncturedTube_isOpen K).preimage hproj.continuous
    have hc := (nativeTubeConeInner_quadratic_contMDiffOn K nu u hp).contMDiffAt (ho.mem_nhds hp)
    have hi := (tubeInverse_contMDiffAt K hp).comp u (hproj u)
    have hr := (radialCutoff_contDiff K).contMDiff.contMDiffAt.comp u (contMDiffAt_snd.comp u hi)
    have hround := complementRoundInner_quadratic_contMDiff K u
    have hm := (hr.mul hc).add (((contMDiffAt_const (c := (1 : ℝ))).sub hr).mul hround)
    apply hm.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hp] with v hv
    simp only [patchedConeInner, hv, ↓reduceIte]
    rfl
  · have hc : u.proj ∉ cutoffRegion K := fun h => hp (cutoffRegion_subset_puncturedTube K h)
    have ho : IsOpen {v : TangentBundle (𝓡 3) (Complement K) | v.proj ∉ cutoffRegion K} :=
      (cutoffRegion_isClosed K).isOpen_compl.preimage hproj.continuous
    apply (complementRoundInner_quadratic_contMDiff K u).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hc] with v hv
    exact patchedConeInner_outside_cutoff K nu hv v.2 v.2

end KnotHolonomy.Dots.Development.SphereIntegration
