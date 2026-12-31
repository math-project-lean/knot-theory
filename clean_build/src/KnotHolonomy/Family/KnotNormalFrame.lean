import KnotHolonomy.Unknotting.KnotType
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
import KnotHolonomy.Unknotting.DiagramEquivalence.ManifoldSard
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A genuine first smooth normal for an actual sphere knot

The position and angular tangent are derived from the existing actual smooth
circle embedding into the unit three-sphere. The tangent is smooth, nonzero,
and perpendicular to the position vector. Sard's theorem applied to the
three-dimensional parameter space `Circle × (ℝ × ℝ)` proves that a constant
ambient vector avoids every plane spanned by these two actual vectors.
Projecting that proved constant off the two orthogonal directions gives a
global smooth nonzero normal, which is then normalized.

This unit constructs the first normal only. A second global oriented normal,
a normal disk-bundle embedding, a uniform injective radius, a tubular
neighbourhood, and a compact exterior are not asserted.
-/

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.KnotNormalFrame

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence

abbrev E4 := EuclideanSpace ℝ (Fin 4)

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The ambient `ℝ⁴` position of the actual embedded sphere knot. -/
def ambientPosition (K : Representative) (z : Circle) : E4 := K z

/-- The position map is genuinely smooth into ambient Euclidean space. -/
theorem ambientPosition_contMDiff (K : Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (ambientPosition K) :=
  contMDiff_coe_sphere.comp K.contMDiff

@[simp] theorem ambientPosition_norm (K : Representative) (z : Circle) :
    ‖ambientPosition K z‖ = 1 := norm_eq_of_mem_sphere (K z)

@[simp] theorem ambientPosition_inner_self (K : Representative) (z : Circle) :
    ⟪ambientPosition K z, ambientPosition K z⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, ambientPosition_norm]
  norm_num

/-- The actual ordinary derivative along rotation through the source point. -/
def angularTangent (K : Representative) (z : Circle) : E4 :=
  deriv (fun t : ℝ => ambientPosition K (z * Circle.exp t)) 0

/-- The actual angular tangent is smooth on the source circle. -/
theorem angularTangent_contMDiff (K : Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (angularTangent K) := by
  let F : Circle → ℝ → E4 := fun z t => ambientPosition K (z * Circle.exp t)
  have hF : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E4) ∞ (uncurry F) :=
    (ambientPosition_contMDiff K).comp
      (contMDiff_fst.mul (contMDiff_circleExp.comp contMDiff_snd))
  intro z
  have hd := ContMDiffAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E4))
    (J := 𝓡 1) (m := ∞) (n := ∞) F (fun _ => (0 : ℝ))
    (hF (z, 0)) contMDiffAt_const (by simp)
  simp +unfoldPartialApp only [inTangentCoordinates, inCoordinates_tangent_bundle_core_model_space] at hd
  have he : (fun x => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (F x) 0) =
      (fun x => fderiv ℝ (F x) 0) := by
    funext x
    rw [mfderiv_eq_fderiv]
    rfl
  rw [he] at hd
  convert hd.clm_apply (contMDiffAt_const (c := (1 : ℝ))) using 1
  rfl

/-- Angular differentiation agrees with the manifold derivative in the genuine source direction. -/
theorem angularTangent_eq_mvfderiv (K : Representative) (z : Circle) :
    angularTangent K z = mvfderiv (𝓡 1) (ambientPosition K) z
      (DiagramReparametrization.angularDirection z) := by
  exact DiagramReparametrization.deriv_comp_angularCurve
    (ambientPosition_contMDiff K) z

/-- Its value is the actual sphere-inclusion differential applied to the actual knot tangent. -/
theorem angularTangent_eq_inclusion_derivative (K : Representative) (z : Circle) :
    angularTangent K z =
      mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (K z)
        (mfderiv (𝓡 1) (𝓡 3) K z (DiagramReparametrization.angularDirection z)) := by
  rw [angularTangent_eq_mvfderiv]
  change mvfderiv (𝓡 1) ((Subtype.val : S3 → E4) ∘ K) z _ = _
  rw [mvfderiv_comp z
    ((contMDiff_coe_sphere (m := ∞) (K z)).mdifferentiableAt (by simp))
    ((K.contMDiff z).mdifferentiableAt (by simp))]
  rfl

/-- The actual angular tangent never vanishes, by the embedding's immersion property. -/
theorem angularTangent_ne_zero (K : Representative) (z : Circle) :
    angularTangent K z ≠ 0 := by
  intro hv
  apply DiagramReparametrization.angularDirection_ne_zero z
  apply K.isImmersion.mfderiv_injective (by simp) z
  apply injective_mvfderiv_subtypeVal_sphere (n := 3) (K z)
  simpa only [map_zero, ← angularTangent_eq_inclusion_derivative] using hv

/-- The actual tangent lies in the tangent hyperplane of the actual sphere point. -/
theorem angularTangent_mem_sphere_tangent (K : Representative) (z : Circle) :
    angularTangent K z ∈ (ℝ ∙ ambientPosition K z)ᗮ := by
  rw [show ambientPosition K z = (K z : E4) from rfl,
    ← range_mvfderiv_subtypeVal (n := 3) (K z)]
  exact ⟨mfderiv (𝓡 1) (𝓡 3) K z (DiagramReparametrization.angularDirection z),
    (angularTangent_eq_inclusion_derivative K z).symm⟩

/-- The position and actual angular tangent are orthogonal. -/
theorem inner_position_tangent (K : Representative) (z : Circle) :
    ⟪ambientPosition K z, angularTangent K z⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (angularTangent_mem_sphere_tangent K z)

/-- The same orthogonality with the inner-product arguments reversed. -/
theorem inner_tangent_position (K : Representative) (z : Circle) :
    ⟪angularTangent K z, ambientPosition K z⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_position_tangent]

/-- The union of actual position/tangent planes, parameterized by a genuine 3-manifold. -/
def planeCone (K : Representative) (x : Circle × (ℝ × ℝ)) : E4 :=
  x.2.1 • ambientPosition K x.1 + x.2.2 • angularTangent K x.1

/-- The actual plane-cone parameterization is smooth. -/
theorem planeCone_contMDiff (K : Representative) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E4) ∞ (planeCone K) :=
  ((contDiff_fst.contMDiff.comp contMDiff_snd).smul
    ((ambientPosition_contMDiff K).comp contMDiff_fst)).add
      ((contDiff_snd.contMDiff.comp contMDiff_snd).smul
        ((angularTangent_contMDiff K).comp contMDiff_fst))

/-- A constant ambient vector avoids every actual position/tangent plane, by Sard and `3 < 4`. -/
theorem exists_constant_avoiding (K : Representative) :
    ∃ c : E4, ∀ z : Circle, ∀ a b : ℝ,
      c ≠ a • ambientPosition K z + b • angularTangent K z := by
  have hcrit : ∀ x : Circle × (ℝ × ℝ),
      ¬ Surjective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E4) (planeCone K) x) := by
    intro x hs
    have hle := LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E4) (planeCone K) x).toLinearMap) hs
    change Module.finrank ℝ E4 ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × (ℝ × ℝ)) at hle
    norm_num [E4, Module.finrank_prod] at hle
  obtain ⟨c, hc⟩ := (dense_manifold_regularValues (planeCone_contMDiff K)).nonempty
  refine ⟨c, fun z a b h => ?_⟩
  exact hcrit (z, (a, b)) (hc (z, (a, b)) h.symm)

/-- Choose a constant only after proving that an avoiding constant exists. -/
def avoidingVector (K : Representative) : E4 :=
  Classical.choose (exists_constant_avoiding K)

/-- The chosen constant has the proved actual plane-avoidance property. -/
theorem avoidingVector_spec (K : Representative) (z : Circle) (a b : ℝ) :
    avoidingVector K ≠ a • ambientPosition K z + b • angularTangent K z :=
  Classical.choose_spec (exists_constant_avoiding K) z a b

/-- Subtract the two orthogonal components of a constant ambient vector. -/
def normalProjection (K : Representative) (c : E4) (z : Circle) : E4 :=
  c - ⟪ambientPosition K z, c⟫_ℝ • ambientPosition K z -
    (⟪angularTangent K z, c⟫_ℝ / ⟪angularTangent K z, angularTangent K z⟫_ℝ) •
      angularTangent K z

private theorem inner_contMDiff {f g : Circle → E4}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ f)
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ g) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z => ⟪f z, g z⟫_ℝ) :=
  (contDiff_inner (𝕜 := ℝ) (E := E4)).comp_contMDiff (hf.prodMk_space hg)

/-- The actual orthogonal projection is smooth on the source circle. -/
theorem normalProjection_contMDiff (K : Representative) (c : E4) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (normalProjection K c) :=
  (contMDiff_const.sub
    ((inner_contMDiff (ambientPosition_contMDiff K) contMDiff_const).smul
      (ambientPosition_contMDiff K))).sub
    (((inner_contMDiff (angularTangent_contMDiff K) contMDiff_const).div₀
      (inner_contMDiff (angularTangent_contMDiff K) (angularTangent_contMDiff K))
      (fun z => inner_self_ne_zero.mpr (angularTangent_ne_zero K z))).smul
        (angularTangent_contMDiff K))

/-- The projection is tangent to the sphere at the actual knot point. -/
theorem normalProjection_inner_position (K : Representative) (c : E4) (z : Circle) :
    ⟪ambientPosition K z, normalProjection K c z⟫_ℝ = 0 := by
  simp [normalProjection, inner_sub_right, inner_smul_right, inner_position_tangent]

/-- The projection is perpendicular to the actual knot tangent. -/
theorem normalProjection_inner_tangent (K : Representative) (c : E4) (z : Circle) :
    ⟪angularTangent K z, normalProjection K c z⟫_ℝ = 0 := by
  have hv : ⟪angularTangent K z, angularTangent K z⟫_ℝ ≠ 0 :=
    inner_self_ne_zero.mpr (angularTangent_ne_zero K z)
  simp only [normalProjection, inner_sub_right, inner_smul_right,
    inner_tangent_position, mul_zero, sub_zero]
  rw [div_mul_cancel₀ _ hv, sub_self]

/-- Actual plane avoidance proves nonvanishing of the projection. -/
theorem normalProjection_ne_zero (K : Representative) (c : E4)
    (hc : ∀ z : Circle, ∀ a b : ℝ,
      c ≠ a • ambientPosition K z + b • angularTangent K z) (z : Circle) :
    normalProjection K c z ≠ 0 := by
  intro hn
  apply hc z ⟪ambientPosition K z, c⟫_ℝ
    (⟪angularTangent K z, c⟫_ℝ / ⟪angularTangent K z, angularTangent K z⟫_ℝ)
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hn)).trans (add_comm _ _)

/-- A global first normal, constructed from the actual knot and the proved Sard avoidance. -/
def firstNormal (K : Representative) : Circle → E4 :=
  normalProjection K (avoidingVector K)

/-- The constructed global first normal is genuinely smooth. -/
theorem firstNormal_contMDiff (K : Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (firstNormal K) :=
  normalProjection_contMDiff K (avoidingVector K)

/-- The constructed global first normal never vanishes. -/
theorem firstNormal_ne_zero (K : Representative) (z : Circle) : firstNormal K z ≠ 0 :=
  normalProjection_ne_zero K (avoidingVector K) (avoidingVector_spec K) z

/-- The first normal is tangent to the sphere along the actual embedded knot. -/
theorem firstNormal_inner_position (K : Representative) (z : Circle) :
    ⟪ambientPosition K z, firstNormal K z⟫_ℝ = 0 :=
  normalProjection_inner_position K (avoidingVector K) z

/-- The first normal is perpendicular to the actual embedded knot tangent. -/
theorem firstNormal_inner_tangent (K : Representative) (z : Circle) :
    ⟪angularTangent K z, firstNormal K z⟫_ℝ = 0 :=
  normalProjection_inner_tangent K (avoidingVector K) z

/-- Normalize the already proved nonzero first normal. -/
def unitNormal (K : Representative) (z : Circle) : E4 :=
  ‖firstNormal K z‖⁻¹ • firstNormal K z

/-- The actual normalized first normal is globally smooth. -/
theorem unitNormal_contMDiff (K : Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (unitNormal K) := by
  intro z
  have hn : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun x => ‖firstNormal K x‖) z :=
    (contDiffAt_norm ℝ (firstNormal_ne_zero K z)).comp_contMDiffAt
      (firstNormal_contMDiff K z)
  exact (hn.inv₀ (norm_ne_zero_iff.mpr (firstNormal_ne_zero K z))).smul
    (firstNormal_contMDiff K z)

/-- The normalized first normal has unit length at every actual source point. -/
theorem unitNormal_norm (K : Representative) (z : Circle) : ‖unitNormal K z‖ = 1 := by
  rw [unitNormal, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (firstNormal_ne_zero K z))]

/-- Normalization retains tangency to the actual sphere. -/
theorem unitNormal_inner_position (K : Representative) (z : Circle) :
    ⟪ambientPosition K z, unitNormal K z⟫_ℝ = 0 := by
  simp only [unitNormal, inner_smul_right, firstNormal_inner_position, mul_zero]

/-- Normalization retains perpendicularity to the actual knot tangent. -/
theorem unitNormal_inner_tangent (K : Representative) (z : Circle) :
    ⟪angularTangent K z, unitNormal K z⟫_ℝ = 0 := by
  simp only [unitNormal, inner_smul_right, firstNormal_inner_tangent, mul_zero]

end KnotHolonomy.Family.KnotNormalFrame





