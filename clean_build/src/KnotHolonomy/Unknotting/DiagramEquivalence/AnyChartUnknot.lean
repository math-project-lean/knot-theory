import KnotHolonomy.Unknotting.DiagramEquivalence.RoundUnknot

/-!
# Unknot normalization for every stereographic chart

Every isometric complex plane cuts out the same ambient knot type in S3.
The proof uses explicit smooth reflection motions. Consequently the standard
coordinate circle in any inverse stereographic chart realizes the existing
standard unknot.
-/

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace

namespace KnotHolonomy.Unknotting.DiagramEquivalence.AnyChartUnknot

open SphereChart SphereMotions

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private theorem exists_nonobtuse_sign (u v : S3) :
    ∃ w : S3, (w = v ∨ w = -v) ∧ 0 ≤ inner ℝ (u : E4) (w : E4) := by
  by_cases h : 0 ≤ inner ℝ (u : E4) (v : E4)
  · exact ⟨v, Or.inl rfl, h⟩
  · refine ⟨-v, Or.inr rfl, ?_⟩
    change 0 ≤ inner ℝ (u : E4) (-(v : E4))
    rw [inner_neg_right]
    exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))

private theorem range_eq_of_involutive {f g : Circle → S3}
    (ρ : Circle → Circle) (hρ : Function.Involutive ρ)
    (h : ∀ z, f z = g (ρ z)) : Set.range f = Set.range g := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨ρ z, (h z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨ρ z, (h (ρ z)).trans (congrArg g (hρ z))⟩

private theorem signed_frame_range {f : Circle → S3} {a b : S3}
    (ha : a = northPole ∨ a = -northPole)
    (hb : b = RoundUnknot.eastPole ∨ b = -RoundUnknot.eastPole)
    (hf : ∀ z, (f z : E4) = (z : ℂ).re • (a : E4) + (z : ℂ).im • (b : E4)) :
    Set.range f = Set.range KnotType.unknotRepresentative := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · apply range_eq_of_involutive id (fun _ => rfl)
    intro z
    apply Subtype.ext
    rw [hf, TauCeti.coe_unknot_apply]
    rfl
  · apply range_eq_of_involutive (fun z => z⁻¹) inv_inv
    intro z
    apply Subtype.ext
    rw [hf, TauCeti.coe_unknot_apply]
    simp only [Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
    change (z : ℂ).re • (northPole : E4) + (z : ℂ).im • (-(RoundUnknot.eastPole : E4)) =
      (z : ℂ).re • (northPole : E4) + (-(z : ℂ).im) • (RoundUnknot.eastPole : E4)
    module
  · apply range_eq_of_involutive (fun z => -z⁻¹) (by intro z; simp)
    intro z
    apply Subtype.ext
    rw [hf, TauCeti.coe_unknot_apply]
    simp only [Circle.coe_neg, Circle.coe_inv_eq_conj, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, neg_neg]
    change (z : ℂ).re • (-(northPole : E4)) + (z : ℂ).im • (RoundUnknot.eastPole : E4) =
      (-(z : ℂ).re) • (northPole : E4) + (z : ℂ).im • (RoundUnknot.eastPole : E4)
    module
  · apply range_eq_of_involutive (fun z => -z) neg_neg
    intro z
    apply Subtype.ext
    rw [hf, TauCeti.coe_unknot_apply]
    simp only [Circle.coe_neg, Complex.neg_re, Complex.neg_im]
    change (z : ℂ).re • (-(northPole : E4)) + (z : ℂ).im • (-(RoundUnknot.eastPole : E4)) =
      (-(z : ℂ).re) • (northPole : E4) + (-(z : ℂ).im) • (RoundUnknot.eastPole : E4)
    module

/-- Every isometric complex plane defines a great circle ambient-isotopic to the standard unknot. -/
theorem greatCircle_ambient_equiv_unknot (ι : ℂ →ₗᵢ[ℝ] E4) :
    KnotType.AmbientEquiv (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι)
      KnotType.unknotRepresentative := by
  let u : S3 := ⟨ι 1, by simp⟩
  let v : S3 := ⟨ι Complex.I, by simp⟩
  have huv : inner ℝ (u : E4) (v : E4) = 0 := by
    change inner ℝ (ι 1) (ι Complex.I) = 0
    rw [ι.inner_map_map]
    simp [Complex.inner]
  obtain ⟨a, ha, hua⟩ := exists_nonobtuse_sign u northPole
  let w : S3 := ⟨reflectionEndpoint u a (v : E4), by simp [norm_eq_of_mem_sphere v]⟩
  have haw : inner ℝ (a : E4) (w : E4) = 0 := by
    change inner ℝ (a : E4) (reflectionEndpoint u a (v : E4)) = 0
    rw [← reflectionEndpoint_apply u a, (reflectionEndpoint u a).inner_map_map]
    exact huv
  obtain ⟨b, hb, hwb⟩ := exists_nonobtuse_sign w RoundUnknot.eastPole
  have hab : inner ℝ (a : E4) (b : E4) = 0 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simpa using RoundUnknot.northPole_orthogonal_eastPole
  let Φ := (reflectionDiffeotopy u a hua).trans (reflectionDiffeotopy w b hwb)
  have hend (z : Circle) :
      (Φ.final (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι z) : E4) =
        (z : ℂ).re • (a : E4) + (z : ℂ).im • (b : E4) := by
    change ((reflectionDiffeotopy w b hwb).final
      ((reflectionDiffeotopy u a hua).final (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι z)) : E4) = _
    rw [reflectionDiffeotopy_final_coe, reflectionDiffeotopy_final_coe,
      TauCeti.SmoothCircleEmbedding.coe_greatCircle_apply]
    have hz : (z : ℂ) = (z : ℂ).re • (1 : ℂ) + (z : ℂ).im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    simp only [map_add, map_smul]
    change (z : ℂ).re • reflectionEndpoint w b (reflectionEndpoint u a (u : E4)) +
      (z : ℂ).im • reflectionEndpoint w b (w : E4) = _
    rw [reflectionEndpoint_apply, reflectionEndpoint_apply]
    rw [reflectionEndpoint_fix w b (a : E4)
      ((real_inner_comm (a : E4) (w : E4)).trans haw)
      ((real_inner_comm (a : E4) (b : E4)).trans hab)]
  refine ⟨Φ, ?_⟩
  rw [← Set.range_comp]
  exact signed_frame_range ha hb hend

/-- Any actual great-circle representative has the existing distinguished unknot type. -/
theorem greatCircle_mk_eq_unknot (ι : ℂ →ₗᵢ[ℝ] E4) :
    KnotType.mk (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι) = KnotType.unknot :=
  (KnotType.mk_eq_mk_iff _ _).2 (greatCircle_ambient_equiv_unknot ι)


/-- The exact orthogonal-complement coordinates selected by the chart at `p`. -/
def poleCoordinates (p : S3) : (ℝ ∙ (p : E4))ᗮ ≃ₗᵢ[ℝ] E3 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere p)).repr

/-- The complex plane selected by the first two coordinates of the chart at `p`. -/
def equatorialPlane (p : S3) : ℂ →ₗᵢ[ℝ] E4 :=
  (ℝ ∙ (p : E4))ᗮ.subtypeₗᵢ.comp
    ((poleCoordinates p).symm.toLinearIsometry.comp RoundUnknot.complexToThree)

theorem equatorialPlane_orthogonal (p : S3) (z : ℂ) :
    inner ℝ (p : E4) (equatorialPlane p z) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((poleCoordinates p).symm (RoundUnknot.complexToThree z)).property

/-- The ordinary coordinate unit circle, mapped by the inverse chart with arbitrary omitted pole. -/
def chartCircleMap (p : S3) (z : Circle) : S3 :=
  embeddingAt p (EndpointEmbedding.standardCircle z)

/-- The same exact latitude formula holds for every omitted pole. -/
theorem chartCircleMap_coe (p : S3) (z : Circle) :
    (chartCircleMap p z : E4) =
      (4 / 5 : ℝ) • equatorialPlane p (z : ℂ) - (3 / 5 : ℝ) • (p : E4) := by
  change ((stereographic' 3 p).symm
    (euclideanCoordinates (EndpointEmbedding.standardCircle z)) : E4) = _
  rw [RoundUnknot.coordinates_standardCircle, stereographic'_symm_apply]
  change (‖((poleCoordinates p).symm (RoundUnknot.complexToThree (z : ℂ)) : E4)‖ ^ 2 + 4)⁻¹ •
      (4 : ℝ) • equatorialPlane p (z : ℂ) +
      (‖((poleCoordinates p).symm (RoundUnknot.complexToThree (z : ℂ)) : E4)‖ ^ 2 + 4)⁻¹ •
      (‖((poleCoordinates p).symm (RoundUnknot.complexToThree (z : ℂ)) : E4)‖ ^ 2 - 4) • (p : E4) = _
  simp only [Submodule.norm_coe, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map,
    Circle.norm_coe]
  norm_num
  module

/-- A concrete ambient boost carries the arbitrary-chart round circle to its equator. -/
theorem boost_chartCircleMap (p : S3) (z : Circle) :
    boost p (1 / 3) (by norm_num) (chartCircleMap p z) =
      TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) (equatorialPlane p) z := by
  apply Subtype.ext
  rw [boost_coe]
  unfold boostVector boostDen
  rw [chartCircleMap_coe]
  have hp : inner ℝ (p : E4) (p : E4) = 1 := by
    simp [norm_eq_of_mem_sphere p]
  simp only [inner_sub_right, inner_smul_right, equatorialPlane_orthogonal, hp]
  change _ = equatorialPlane p (z : ℂ)
  norm_num
  module

/-- The direct chart circle is a smooth embedding, identified with the inverse of the explicit boost. -/
theorem chartCircleMap_isSmoothEmbedding (p : S3) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (chartCircleMap p) := by
  let Φ := boostDiffeotopy p (1 / 3) (by norm_num)
  let K := (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) (equatorialPlane p)).transDiffeomorph Φ.final.symm
  have hfun : chartCircleMap p = (K : Circle → S3) := by
    funext z
    apply Φ.final.injective
    change Φ.final (chartCircleMap p z) =
      Φ.final (Φ.final.symm (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) (equatorialPlane p) z))
    rw [Φ.final.apply_symm_apply]
    change (boostDiffeotopy p (1 / 3) (by norm_num)).final (chartCircleMap p z) = _
    rw [boostDiffeotopy_final]
    exact boost_chartCircleMap p z
  rw [hfun]
  exact K.isSmoothEmbedding

/-- The genuine standard round representative in the inverse stereographic chart at any pole. -/
def chartRound (p : S3) : KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (chartCircleMap p) (chartCircleMap_isSmoothEmbedding p)

@[simp] theorem chartRound_apply (p : S3) (z : Circle) :
    chartRound p z = embeddingAt p (EndpointEmbedding.standardCircle z) := rfl

/-- Exact ambient equivalence to the existing standard unknot for an arbitrary omitted pole. -/
theorem chartRound_ambient_equiv_unknot (p : S3) :
    KnotType.AmbientEquiv (chartRound p) KnotType.unknotRepresentative := by
  apply KnotType.AmbientEquiv.trans (L := TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) (equatorialPlane p))
  · apply KnotType.AmbientEquiv.of_diffeotopy (boostDiffeotopy p (1 / 3) (by norm_num))
    intro z
    rw [boostDiffeotopy_final]
    exact boost_chartCircleMap p z
  · exact greatCircle_ambient_equiv_unknot (equatorialPlane p)

/-- Every actual arbitrary-chart standard circle represents the existing distinguished unknot. -/
theorem chartRound_mk_eq_unknot (p : S3) : KnotType.mk (chartRound p) = KnotType.unknot :=
  (KnotType.mk_eq_mk_iff _ _).2 (chartRound_ambient_equiv_unknot p)

end KnotHolonomy.Unknotting.DiagramEquivalence.AnyChartUnknot



