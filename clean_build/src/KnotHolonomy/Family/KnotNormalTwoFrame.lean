import KnotHolonomy.Family.KnotNormalFrame
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# A genuine global two-normal frame of an actual smooth sphere knot

The second normal is a literal four-dimensional cofactor cross product of the
actual sphere position, actual unit tangent, and the already proved first unit
normal. Its orthogonality and Gram identity are polynomial identities. Thus
unit length follows from the three genuine orthonormal input directions; no
normal frame or orientation hypothesis is added to the knot data.

No tubular-neighbourhood radius or global disk embedding is asserted here.
-/

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.KnotNormalTwoFrame

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Normalize the actual nonzero angular tangent. -/
def unitTangent (K : Representative) (z : Circle) : E4 :=
  ‖angularTangent K z‖⁻¹ • angularTangent K z

/-- The actual unit tangent is globally smooth. -/
theorem unitTangent_contMDiff (K : Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (unitTangent K) := by
  intro z
  have hn : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun x => ‖angularTangent K x‖) z :=
    (contDiffAt_norm ℝ (angularTangent_ne_zero K z)).comp_contMDiffAt
      (angularTangent_contMDiff K z)
  exact (hn.inv₀ (norm_ne_zero_iff.mpr (angularTangent_ne_zero K z))).smul
    (angularTangent_contMDiff K z)

/-- The normalized actual tangent has unit length. -/
@[simp] theorem unitTangent_norm (K : Representative) (z : Circle) :
    ‖unitTangent K z‖ = 1 := by
  rw [unitTangent, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (angularTangent_ne_zero K z))]

@[simp] theorem unitTangent_inner_self (K : Representative) (z : Circle) :
    ⟪unitTangent K z, unitTangent K z⟫_ℝ = 1 :=
  inner_self_eq_one_of_norm_eq_one (unitTangent_norm K z)

/-- Recover the actual angular tangent from its normalized direction. -/
theorem angularTangent_eq_norm_smul_unitTangent (K : Representative) (z : Circle) :
    angularTangent K z = ‖angularTangent K z‖ • unitTangent K z := by
  rw [unitTangent, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (angularTangent_ne_zero K z)), one_smul]

/-- Actual position and unit tangent are orthogonal. -/
@[simp] theorem inner_position_unitTangent (K : Representative) (z : Circle) :
    ⟪ambientPosition K z, unitTangent K z⟫_ℝ = 0 := by
  simp only [unitTangent, inner_smul_right, inner_position_tangent, mul_zero]

/-- The actual unit tangent and the proved first normal are orthogonal. -/
@[simp] theorem inner_unitTangent_firstNormal (K : Representative) (z : Circle) :
    ⟪unitTangent K z, unitNormal K z⟫_ℝ = 0 := by
  simp only [unitTangent, inner_smul_left, unitNormal_inner_tangent,
    mul_zero]

/-- The literal three-by-three minor used in the oriented cofactor vector. -/
def minor3 (u v w : E4) (i j k : Fin 4) : ℝ :=
  u i * (v j * w k - v k * w j) -
    u j * (v i * w k - v k * w i) +
      u k * (v i * w j - v j * w i)

/-- The four signed cofactors, with `cross(e₀,e₁,e₂) = e₃`. -/
def cofactorCross (u v w : E4) : E4 :=
  WithLp.toLp 2 ![-minor3 u v w 1 2 3, minor3 u v w 0 2 3,
    -minor3 u v w 0 1 3, minor3 u v w 0 1 2]

private theorem inner_four (u v : E4) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

/-- The cofactor vector is perpendicular to its first input. -/
theorem cofactorCross_inner_left (u v w : E4) : ⟪u, cofactorCross u v w⟫_ℝ = 0 := by
  rw [inner_four]
  simp [cofactorCross, minor3]
  ring

/-- The cofactor vector is perpendicular to its second input. -/
theorem cofactorCross_inner_middle (u v w : E4) : ⟪v, cofactorCross u v w⟫_ℝ = 0 := by
  rw [inner_four]
  simp [cofactorCross, minor3]
  ring

/-- The cofactor vector is perpendicular to its third input. -/
theorem cofactorCross_inner_right (u v w : E4) : ⟪w, cofactorCross u v w⟫_ℝ = 0 := by
  rw [inner_four]
  simp [cofactorCross, minor3]
  ring

/-- The squared length of the cofactor vector is the three-input Gram determinant. -/
theorem cofactorCross_gram (u v w : E4) :
    ⟪cofactorCross u v w, cofactorCross u v w⟫_ℝ =
      ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ * ⟪w, w⟫_ℝ +
        2 * ⟪u, v⟫_ℝ * ⟪v, w⟫_ℝ * ⟪u, w⟫_ℝ -
          ⟪u, u⟫_ℝ * ⟪v, w⟫_ℝ ^ 2 -
            ⟪v, v⟫_ℝ * ⟪u, w⟫_ℝ ^ 2 -
              ⟪w, w⟫_ℝ * ⟪u, v⟫_ℝ ^ 2 := by
  simp only [inner_four]
  simp [cofactorCross, minor3]
  ring

private theorem coordinate_contMDiff {f : Circle → E4}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ f) (i : Fin 4) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z => f z i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 4 => ℝ) i).contMDiff.comp hf

private theorem minor3_contMDiff {f g h : Circle → E4}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ f)
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ g)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ h) (i j k : Fin 4) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z => minor3 (f z) (g z) (h z) i j k) :=
  (((coordinate_contMDiff hf i).mul
    (((coordinate_contMDiff hg j).mul (coordinate_contMDiff hh k)).sub
      ((coordinate_contMDiff hg k).mul (coordinate_contMDiff hh j)))).sub
    ((coordinate_contMDiff hf j).mul
      (((coordinate_contMDiff hg i).mul (coordinate_contMDiff hh k)).sub
        ((coordinate_contMDiff hg k).mul (coordinate_contMDiff hh i))))).add
    ((coordinate_contMDiff hf k).mul
      (((coordinate_contMDiff hg i).mul (coordinate_contMDiff hh j)).sub
        ((coordinate_contMDiff hg j).mul (coordinate_contMDiff hh i))))

/-- The cofactor vector of three genuine smooth fields is smooth. -/
theorem cofactorCross_contMDiff {f g h : Circle → E4}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ f)
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ g)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ h) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z => cofactorCross (f z) (g z) (h z)) := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun z => ![-minor3 (f z) (g z) (h z) 1 2 3,
        minor3 (f z) (g z) (h z) 0 2 3,
          -minor3 (f z) (g z) (h z) 0 1 3,
            minor3 (f z) (g z) (h z) 0 1 2]) := by
    apply contMDiff_pi_space.mpr
    intro i
    fin_cases i
    · exact (minor3_contMDiff hf hg hh 1 2 3).neg
    · exact minor3_contMDiff hf hg hh 0 2 3
    · exact (minor3_contMDiff hf hg hh 0 1 3).neg
    · exact minor3_contMDiff hf hg hh 0 1 2
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap).contMDiff.comp hc

/-- The actual global second normal, constructed by the literal cofactor formula. -/
def secondNormal (K : Representative) (z : Circle) : E4 :=
  cofactorCross (ambientPosition K z) (unitTangent K z) (unitNormal K z)

/-- The actual second normal is globally smooth. -/
theorem secondNormal_contMDiff (K : Representative) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (secondNormal K) :=
  cofactorCross_contMDiff (ambientPosition_contMDiff K)
    (unitTangent_contMDiff K) (unitNormal_contMDiff K)

@[simp] theorem inner_position_secondNormal (K : Representative) (z : Circle) :
    ⟪ambientPosition K z, secondNormal K z⟫_ℝ = 0 :=
  cofactorCross_inner_left _ _ _

@[simp] theorem inner_unitTangent_secondNormal (K : Representative) (z : Circle) :
    ⟪unitTangent K z, secondNormal K z⟫_ℝ = 0 :=
  cofactorCross_inner_middle _ _ _

@[simp] theorem inner_firstNormal_secondNormal (K : Representative) (z : Circle) :
    ⟪unitNormal K z, secondNormal K z⟫_ℝ = 0 :=
  cofactorCross_inner_right _ _ _

/-- The Gram identity and the proved orthonormal inputs give squared length one. -/
@[simp] theorem secondNormal_inner_self (K : Representative) (z : Circle) :
    ⟪secondNormal K z, secondNormal K z⟫_ℝ = 1 := by
  rw [secondNormal, cofactorCross_gram]
  simp only [ambientPosition_inner_self, unitTangent_inner_self,
    inner_self_eq_one_of_norm_eq_one (unitNormal_norm K z),
    inner_position_unitTangent, unitNormal_inner_position,
    inner_unitTangent_firstNormal]
  norm_num

/-- The genuine second normal has unit length. -/
@[simp] theorem secondNormal_norm (K : Representative) (z : Circle) :
    ‖secondNormal K z‖ = 1 := by
  have h := secondNormal_inner_self K z
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (secondNormal K z)]

/-- The actual angular tangent is perpendicular to the second normal as well. -/
@[simp] theorem inner_angularTangent_secondNormal (K : Representative) (z : Circle) :
    ⟪angularTangent K z, secondNormal K z⟫_ℝ = 0 := by
  rw [angularTangent_eq_norm_smul_unitTangent]
  simp only [inner_smul_left, inner_unitTangent_secondNormal, mul_zero]

/-- The actual position, unit tangent, and two normals form a complete ambient frame. -/
def fourFrame (K : Representative) (z : Circle) : Fin 4 → E4 :=
  ![ambientPosition K z, unitTangent K z, unitNormal K z, secondNormal K z]

/-- Every frame vector is an actual proved orthonormal direction. -/
theorem fourFrame_orthonormal (K : Representative) (z : Circle) :
    Orthonormal ℝ (fourFrame K z) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourFrame, unitNormal_norm, unitNormal_inner_position,
      unitNormal_inner_tangent, real_inner_comm]
  all_goals
    rw [real_inner_comm]
    first | exact inner_unitTangent_firstNormal K z | exact inner_unitTangent_secondNormal K z

/-- The actual four-vector frame is a full orthonormal basis of ambient `ℝ⁴`. -/
def frameBasis (K : Representative) (z : Circle) : OrthonormalBasis (Fin 4) ℝ E4 :=
  OrthonormalBasis.mk (fourFrame_orthonormal K z)
    ((fourFrame_orthonormal K z).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [E4])).ge

@[simp] theorem frameBasis_apply (K : Representative) (z : Circle) (i : Fin 4) :
    frameBasis K z i = fourFrame K z i := by
  simp [frameBasis, OrthonormalBasis.coe_mk]

/-- The actual two-dimensional normal plane inside the sphere tangent hyperplane. -/
def normalPlane (K : Representative) (z : Circle) : Submodule ℝ E4 :=
  (Submodule.span ℝ ({ambientPosition K z, angularTangent K z} : Set E4))ᗮ

/-- Normal-plane membership is exactly orthogonality to actual position and actual tangent. -/
theorem normalPlane_mem_iff (K : Representative) (z : Circle) (v : E4) :
    v ∈ normalPlane K z ↔
      ⟪ambientPosition K z, v⟫_ℝ = 0 ∧ ⟪angularTangent K z, v⟫_ℝ = 0 := by
  constructor
  · intro h
    exact ⟨h _ (Submodule.subset_span (by simp)),
      h _ (Submodule.subset_span (by simp))⟩
  · rintro ⟨hp, ht⟩ v hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    simp [inner_add_left, inner_smul_left, hp, ht]

private theorem inner_two (u v : E2) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

/-- The two actual normal directions as a continuous linear map. -/
def normalDirectionsCLM (K : Representative) (z : Circle) : E2 →L[ℝ] E4 :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) 0).smulRight (unitNormal K z) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) 1).smulRight (secondNormal K z)

/-- The actual two-normal map preserves the Euclidean inner product. -/
theorem normalDirectionsCLM_inner (K : Representative) (z : Circle) (x y : E2) :
    ⟪normalDirectionsCLM K z x, normalDirectionsCLM K z y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_two]
  simp [normalDirectionsCLM, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, unitNormal_norm, real_inner_comm]
  ring

/-- The proved actual two-normal map, bundled as a linear isometry. -/
def normalDirections (K : Representative) (z : Circle) : E2 →ₗᵢ[ℝ] E4 :=
  (normalDirectionsCLM K z).toLinearMap.isometryOfInner (normalDirectionsCLM_inner K z)

@[simp] theorem normalDirections_apply (K : Representative) (z : Circle) (x : E2) :
    normalDirections K z x = x 0 • unitNormal K z + x 1 • secondNormal K z := rfl

/-- Jointly varying the actual source point and normal coordinates is genuinely smooth. -/
theorem normalDirections_contMDiff (K : Representative) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E4) ∞
      (fun x : Circle × E2 => normalDirections K x.1 x.2) :=
  (((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) 0).contMDiff.comp
    contMDiff_snd).smul ((unitNormal_contMDiff K).comp contMDiff_fst)).add
    (((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) 1).contMDiff.comp
      contMDiff_snd).smul ((secondNormal_contMDiff K).comp contMDiff_fst))

/-- Every actual coordinate combination belongs to the actual normal plane. -/
theorem normalDirections_mem (K : Representative) (z : Circle) (x : E2) :
    normalDirections K z x ∈ normalPlane K z := by
  rw [normalPlane_mem_iff]
  constructor <;> simp [inner_add_right, inner_smul_right,
    unitNormal_inner_position, unitNormal_inner_tangent]

/-- The full ambient basis gives actual normal coordinates for every normal-plane vector. -/
theorem normalDirections_surjective_normal (K : Representative) (z : Circle) (v : E4)
    (hv : v ∈ normalPlane K z) : ∃ x : E2, normalDirections K z x = v := by
  obtain ⟨hp, ht⟩ := (normalPlane_mem_iff K z v).mp hv
  have hut : ⟪unitTangent K z, v⟫_ℝ = 0 := by
    simp only [unitTangent, inner_smul_left, ht, mul_zero]
  have hs := (frameBasis K z).sum_repr' v
  have hexp : ⟪unitNormal K z, v⟫_ℝ • unitNormal K z +
      ⟪secondNormal K z, v⟫_ℝ • secondNormal K z = v := by
    simpa [Fin.sum_univ_succ, fourFrame, hp, hut] using hs
  exact ⟨WithLp.toLp 2 ![⟪unitNormal K z, v⟫_ℝ, ⟪secondNormal K z, v⟫_ℝ],
    by simpa using hexp⟩

/-- The actual normal directions span exactly the actual normal plane. -/
theorem normalDirections_range (K : Representative) (z : Circle) :
    (normalDirections K z).toLinearMap.range = normalPlane K z := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact normalDirections_mem K z x
  · exact normalDirections_surjective_normal K z v

/-- Equivalently, the two actual unit normals span the actual normal plane. -/
theorem normalPlane_span (K : Representative) (z : Circle) :
    normalPlane K z = Submodule.span ℝ ({unitNormal K z, secondNormal K z} : Set E4) := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := normalDirections_surjective_normal K z v hv
    exact Submodule.mem_span_pair.mpr ⟨x 0, x 1, hx⟩
  · intro hv
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    exact normalDirections_mem K z (WithLp.toLp 2 ![a, b])

/-- The actual isometric frame taking values in the actual normal-plane subtype. -/
def normalDirectionsToPlane (K : Representative) (z : Circle) :
    E2 →ₗᵢ[ℝ] normalPlane K z where
  toLinearMap := (normalDirections K z).toLinearMap.codRestrict (normalPlane K z)
    (normalDirections_mem K z)
  norm_map' x := (normalDirections K z).norm_map x

/-- A genuine Euclidean normal-plane frame for every actual knot point. -/
def normalFrame (K : Representative) (z : Circle) : E2 ≃ₗᵢ[ℝ] normalPlane K z :=
  LinearIsometryEquiv.ofSurjective (normalDirectionsToPlane K z) (by
    intro v
    obtain ⟨x, hx⟩ := normalDirections_surjective_normal K z v v.property
    exact ⟨x, Subtype.ext hx⟩)

@[simp] theorem normalFrame_apply_coe (K : Representative) (z : Circle) (x : E2) :
    (normalFrame K z x : E4) = x 0 • unitNormal K z + x 1 • secondNormal K z := rfl

/-- The actual normal plane has exactly real dimension two. -/
theorem normalPlane_finrank (K : Representative) (z : Circle) :
    Module.finrank ℝ (normalPlane K z) = 2 := by
  rw [← (normalFrame K z).toLinearEquiv.finrank_eq]
  simp [E2]

end KnotHolonomy.Family.KnotNormalTwoFrame



