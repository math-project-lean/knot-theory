import KnotHolonomy.Topology.SphereTwoSimplyConnected
import KnotHolonomy.Family.DoubleTwistComplementCover
import KnotHolonomy.Family.OrientedDoubleTwistEmbedding
import KnotHolonomy.Family.KnotComplementPathConnected
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product

/-! Actual chart-complement maps, compact bounds, and infinity geometry for the
frozen and positive-chart versions of the same spatial DoubleTwist curve. -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.Unknotting KnotHolonomy.Geometry
open SmoothTwistBox DoubleTwistCurve DoubleTwistComplementCover
open KnotHolonomy.Topology.SphereTwoSimplyConnected

local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

abbrev NorthPatch := ({SphereChart.northPole}ᶜ : Set SphereChart.S3)
def southPole : SphereChart.S3 := -SphereChart.northPole

/-- The entire actual R3 chart, as a homeomorphism onto the omitted-north patch. -/
def oldChartHomeomorph : Space ≃ₜ NorthPatch :=
  SphereChart.euclideanCoordinates.toHomeomorph.trans
    (((Homeomorph.setCongr (stereographic'_source SphereChart.northPole).symm).trans
      ((stereographic' 3 SphereChart.northPole).toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target SphereChart.northPole)).trans
          (Homeomorph.Set.univ SphereChart.E3)))).symm)

@[simp] theorem oldChartHomeomorph_apply (x : Space) :
    (oldChartHomeomorph x : SphereChart.S3) = SphereChart.embedding x := rfl

/-- The positive chart has exactly the same omitted pole, with the fixed correction. -/
def positiveChartHomeomorph : Space ≃ₜ NorthPatch :=
  OrientedSphereChart.coordinateChange.toHomeomorph.trans oldChartHomeomorph

@[simp] theorem positiveChartHomeomorph_apply (x : Space) :
    (positiveChartHomeomorph x : SphereChart.S3) = OrientedSphereChart.embedding x := rfl

private theorem chart_not_mem_image (m : ℕ) (K : KnotType.Representative)
    (e : Space ≃ₜ NorthPatch) (hK : ∀ z, (e (circleCurve m z) : SphereChart.S3) = K z)
    (x : SpatialComplement m) : (e x.1 : SphereChart.S3) ∉ range K := by
  rintro ⟨z, hz⟩
  have he : e (circleCurve m z) = e x.1 := Subtype.ext ((hK z).trans hz)
  exact x.2 ⟨z, e.injective he⟩

/-- A chart restricts to the genuine complement; its image omits only north.
The pointwise hypothesis here is the representative's literal chart formula. -/
private def chartComplementMap (m : ℕ) (K : KnotType.Representative)
    (e : Space ≃ₜ NorthPatch) (hK : ∀ z, (e (circleCurve m z) : SphereChart.S3) = K z) :
    C(SpatialComplement m, KnotComplement.Complement K) :=
  ⟨fun x => ⟨e x.1, chart_not_mem_image m K e hK x⟩, by fun_prop⟩

def oldChartComplementMap (m : ℕ) : C(SpatialComplement m,
    KnotComplement.Complement (DoubleTwistEmbedding.actualRepresentative m)) :=
  chartComplementMap m _ oldChartHomeomorph (fun _ => rfl)

def positiveChartComplementMap (m : ℕ) : C(SpatialComplement m,
    KnotComplement.Complement (OrientedDoubleTwistEmbedding.actualRepresentative m)) :=
  chartComplementMap m _ positiveChartHomeomorph (fun _ => rfl)

@[simp] theorem oldChartComplementMap_apply (m : ℕ) (x : SpatialComplement m) :
    (oldChartComplementMap m x : SphereChart.S3) = SphereChart.embedding x.1 := rfl

@[simp] theorem positiveChartComplementMap_apply (m : ℕ) (x : SpatialComplement m) :
    (positiveChartComplementMap m x : SphereChart.S3) = OrientedSphereChart.embedding x.1 := rfl

/-- North is an actual complement point for each literal chart representative. -/
private theorem north_not_mem_image (m : ℕ) (K : KnotType.Representative)
    (e : Space ≃ₜ NorthPatch) (hK : ∀ z, (e (circleCurve m z) : SphereChart.S3) = K z) :
    SphereChart.northPole ∉ range K := by
  rintro ⟨z, hz⟩
  exact (e (circleCurve m z)).2 (by simp [hK z, hz])

theorem north_not_mem_old_image (m : ℕ) :
    SphereChart.northPole ∉ range (DoubleTwistEmbedding.actualRepresentative m) :=
  north_not_mem_image m _ oldChartHomeomorph (fun _ => rfl)

theorem north_not_mem_positive_image (m : ℕ) :
    SphereChart.northPole ∉ range (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  north_not_mem_image m _ positiveChartHomeomorph (fun _ => rfl)

def oldInfinityPoint (m : ℕ) : KnotComplement.Complement
    (DoubleTwistEmbedding.actualRepresentative m) := ⟨_, north_not_mem_old_image m⟩

def positiveInfinityPoint (m : ℕ) : KnotComplement.Complement
    (OrientedDoubleTwistEmbedding.actualRepresentative m) := ⟨_, north_not_mem_positive_image m⟩

private def chartPuncturedComplementHomeomorph (m : ℕ) (K : KnotType.Representative)
    (e : Space ≃ₜ NorthPatch) (hK : ∀ z, (e (circleCurve m z) : SphereChart.S3) = K z) :
    SpatialComplement m ≃ₜ {p : KnotComplement.Complement K //
      (p : SphereChart.S3) ≠ SphereChart.northPole} where
  toFun x := ⟨chartComplementMap m K e hK x, (e x.1).2⟩
  invFun y := ⟨e.symm ⟨y.1.1, y.2⟩, by
    rintro ⟨z, hz⟩
    have he : e (circleCurve m z) = ⟨y.1.1, y.2⟩ := by rw [hz, e.apply_symm_apply]
    exact y.1.2 ⟨z, (hK z).symm.trans (congrArg Subtype.val he)⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    change (e (e.symm ⟨y.1.1, y.2⟩) : SphereChart.S3) = y.1.1
    exact congrArg Subtype.val (e.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Existing spatial complement equals the actual old sphere complement with north removed. -/
def oldPuncturedComplementHomeomorph (m : ℕ) : SpatialComplement m ≃ₜ
    {p : KnotComplement.Complement (DoubleTwistEmbedding.actualRepresentative m) //
      (p : SphereChart.S3) ≠ SphereChart.northPole} :=
  chartPuncturedComplementHomeomorph m _ oldChartHomeomorph (fun _ => rfl)

/-- The separately typed positive representative has its own exact same spatial domain. -/
def positivePuncturedComplementHomeomorph (m : ℕ) : SpatialComplement m ≃ₜ
    {p : KnotComplement.Complement (OrientedDoubleTwistEmbedding.actualRepresentative m) //
      (p : SphereChart.S3) ≠ SphereChart.northPole} :=
  chartPuncturedComplementHomeomorph m _ positiveChartHomeomorph (fun _ => rfl)

@[simp] theorem oldPuncturedComplementHomeomorph_apply (m : ℕ) (x : SpatialComplement m) :
    (oldPuncturedComplementHomeomorph m x).1 = oldChartComplementMap m x := rfl

@[simp] theorem positivePuncturedComplementHomeomorph_apply (m : ℕ) (x : SpatialComplement m) :
    (positivePuncturedComplementHomeomorph m x).1 = positiveChartComplementMap m x := rfl

/-- A proved bound for the actual curve, from compactness rather than a supplied field. -/
theorem exists_curve_radius (m : ℕ) : ∃ R > 1,
    ∀ z : Circle, ‖SphereChart.euclideanCoordinates (circleCurve m z)‖ < R := by
  have hc : IsCompact (range (fun z => SphereChart.euclideanCoordinates (circleCurve m z))) :=
    isCompact_range (SphereChart.euclideanCoordinates.continuous.comp (circleCurve_smooth m).continuous)
  obtain ⟨R, hR, hb⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨R + 2, by linarith, fun z => ?_⟩
  have hz := hb _ ⟨z, rfl⟩
  linarith

def curveRadius (m : ℕ) : ℝ := (exists_curve_radius m).choose

theorem curveRadius_gt_one (m : ℕ) : 1 < curveRadius m := (exists_curve_radius m).choose_spec.1

theorem curve_norm_lt_radius (m : ℕ) (z : Circle) :
    ‖SphereChart.euclideanCoordinates (circleCurve m z)‖ < curveRadius m :=
  (exists_curve_radius m).choose_spec.2 z

/-- A literal outside point above the four proved cut-plane punctures. -/
def outsideSpace (m : ℕ) : Space := ![cutAxis m, 0, curveRadius m + 2]

theorem vertical_not_mem_image (m : ℕ) (h : ℝ) (hh : 0 < h) :
    (![cutAxis m, 0, h] : Space) ∉ range (circleCurve m) := by
  intro hp
  have hc : (![cutAxis m, 0, h] : Space) ∈ range (circleCurve m) ∩ cutPlane m :=
    ⟨hp, by simp [cutPlane]⟩
  rw [circle_image_cut] at hc
  obtain ⟨j, hj⟩ := hc
  have hz := congrFun hj 2
  norm_num [cutPoint] at hz
  linarith

def outsidePoint (m : ℕ) : SpatialComplement m :=
  ⟨outsideSpace m, vertical_not_mem_image m _ (by linarith [curveRadius_gt_one m])⟩

theorem outsidePoint_norm_gt_radius (m : ℕ) :
    curveRadius m < ‖SphereChart.euclideanCoordinates (outsidePoint m).1‖ := by
  have he := PiLp.norm_apply_le (SphereChart.euclideanCoordinates (outsidePoint m).1) (2 : Fin 3)
  change ‖(SphereChart.euclideanCoordinates (outsidePoint m).1) 2‖ ≤ _ at he
  have he' : curveRadius m + 2 ≤ ‖SphereChart.euclideanCoordinates (outsidePoint m).1‖ := by
    simpa [outsidePoint, outsideSpace, SphereChart.euclideanCoordinates,
      Real.norm_eq_abs, abs_of_pos (show 0 < curveRadius m + 2 by linarith [curveRadius_gt_one m])] using he
  linarith

/-- Explicit vertical whisker from the existing spatial-cover basepoint to outside.
Its height stays at least one, hence misses all four height-zero punctures. -/
def outsideWhisker (m : ℕ) : Path (coverBasePoint m) (outsidePoint m) where
  toFun t := ⟨![cutAxis m, 0, 1 + (curveRadius m + 1) * (t : ℝ)],
    vertical_not_mem_image m _ (by
      have ht := t.2.1
      have hR := curveRadius_gt_one m
      positivity)⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp [coverBasePoint, cutBaseSpace]
  target' := by apply Subtype.ext; simp [outsidePoint, outsideSpace]; ring

@[simp] theorem outsideWhisker_apply (m : ℕ) (t : I) :
    (outsideWhisker m t).1 = ![cutAxis m, 0, 1 + (curveRadius m + 1) * (t : ℝ)] := rfl

/-- No duplicate Euclidean curve-avoidance proof is required for the actual spatial complement. -/
theorem spatialComplement_pathConnected (m : ℕ) : PathConnectedSpace (SpatialComplement m) := by
  refine ⟨⟨coverBasePoint m⟩, fun a b => ?_⟩
  let f : Circle → SphereChart.E3 := fun z => SphereChart.euclideanCoordinates (circleCurve m z)
  have hf : ContMDiff (𝓡 1) (𝓡 3) ∞ f :=
    SphereChart.euclideanCoordinates.contDiff.contMDiff.comp (circleCurve_smooth m)
  have ha : SphereChart.euclideanCoordinates a.1 ∉ range f := by
    rintro ⟨z, hz⟩
    exact a.2 ⟨z, SphereChart.euclideanCoordinates.injective hz⟩
  have hb : SphereChart.euclideanCoordinates b.1 ∉ range f := by
    rintro ⟨z, hz⟩
    exact b.2 ⟨z, SphereChart.euclideanCoordinates.injective hz⟩
  obtain ⟨γ, hγ⟩ := KnotComplementPathConnected.euclidean_joinedIn hf ha hb
  have hinv : ∀ t, SphereChart.euclideanCoordinates.symm (γ t) ∉ range (circleCurve m) := by
    intro t ⟨z, hz⟩
    apply hγ t
    exact ⟨z, by dsimp [f]; rw [hz, SphereChart.euclideanCoordinates.apply_symm_apply]⟩
  refine ⟨{ toFun := fun t => ⟨SphereChart.euclideanCoordinates.symm (γ t), hinv t⟩
            continuous_toFun := (SphereChart.euclideanCoordinates.symm.continuous.comp γ.continuous).subtype_mk _
            source' := ?_
            target' := ?_ }⟩
  · apply Subtype.ext; simp
  · apply Subtype.ext; simp




/-- Literal polar coordinates outside the proved ball, using the actual E3 unit sphere. -/
def outsideBallPolarHomeomorph (R : ℝ) (hR : 0 < R) :
    {x : SphereChart.E3 // R < ‖x‖} ≃ₜ (UnitS2 × Ioi R) where
  toFun x :=
    (⟨‖x.1‖⁻¹ • x.1, by
      have hn : 0 < ‖x.1‖ := lt_trans hR x.2
      simp [norm_smul, hn.ne']⟩, ⟨‖x.1‖, x.2⟩)
  invFun p := ⟨p.2.1 • p.1.1, by
    rw [norm_smul, norm_eq_of_mem_sphere p.1, Real.norm_eq_abs, abs_of_pos (lt_trans hR p.2.2), mul_one]
    exact p.2.2⟩
  left_inv x := by
    apply Subtype.ext
    have hn : ‖x.1‖ ≠ 0 := (lt_trans hR x.2).ne'
    simp [smul_smul, hn]
  right_inv p := by
    have hp : 0 < p.2.1 := lt_trans hR p.2.2
    apply Prod.ext
    · apply Subtype.ext
      simp [norm_smul, norm_eq_of_mem_sphere p.1, abs_of_pos hp, smul_smul, hp.ne']
    · apply Subtype.ext
      simp [norm_smul, norm_eq_of_mem_sphere p.1, abs_of_pos hp]
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have hc : Continuous (fun x : {x : SphereChart.E3 // R < ‖x‖} => ‖x.1‖) := continuous_subtype_val.norm
      exact (hc.inv₀ (fun x => (lt_trans hR x.2).ne')).smul continuous_subtype_val
    · fun_prop
  continuous_invFun := by fun_prop

theorem unitS2_radiusProduct_simplyConnected (R : ℝ) : SimplyConnectedSpace (UnitS2 × Ioi R) := by
  let := unitS2_simplyConnected
  let : ContractibleSpace (Ioi R) := (convex_Ioi R).contractibleSpace ⟨R + 1, by simp⟩
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨inferInstance, fun x y => ⟨fun a b => ?_⟩⟩
  calc
    a = Path.Homotopic.prod (Path.Homotopic.projLeft a) (Path.Homotopic.projRight a) :=
      (Path.Homotopic.prod_projLeft_projRight a).symm
    _ = Path.Homotopic.prod (Path.Homotopic.projLeft b) (Path.Homotopic.projRight b) :=
      congrArg₂ Path.Homotopic.prod (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    _ = b := Path.Homotopic.prod_projLeft_projRight b

theorem outsideBall_simplyConnected (R : ℝ) (hR : 0 < R) :
    SimplyConnectedSpace {x : SphereChart.E3 // R < ‖x‖} := by
  let := unitS2_radiusProduct_simplyConnected R
  exact (outsideBallPolarHomeomorph R hR).toHomotopyEquiv.simplyConnectedSpace

/-- Actual first ambient coordinate of an inverse stereographic point. -/
theorem stereographic_pole_inner (p : SphereChart.S3) (q : SphereChart.E3) :
    ⟪(p : SphereChart.E4), ((stereographic' 3 p).symm q : SphereChart.E4)⟫_ℝ =
      (‖q‖ ^ 2 - 4) / (‖q‖ ^ 2 + 4) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3 (ne_zero_of_mem_unit_sphere p)).repr
  have ho : ⟪(p : SphereChart.E4), (U.symm q : SphereChart.E4)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm q).2
  have hn : ‖(U.symm q : SphereChart.E4)‖ = ‖q‖ := U.symm.norm_map q
  rw [stereographic'_symm_apply]
  change ⟪(p : SphereChart.E4),
    (‖(U.symm q : SphereChart.E4)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (U.symm q : SphereChart.E4) +
    (‖(U.symm q : SphereChart.E4)‖ ^ 2 + 4)⁻¹ • (‖(U.symm q : SphereChart.E4)‖ ^ 2 - 4) •
      (p : SphereChart.E4)⟫_ℝ = _
  simp only [inner_add_right, real_inner_smul_right, ho, hn, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere p, one_pow, mul_zero, zero_add, mul_one]
  ring

def capThreshold (R : ℝ) : ℝ := (R ^ 2 - 4) / (R ^ 2 + 4)

def sphereInfinityCap (R : ℝ) : Set SphereChart.S3 :=
  {p | capThreshold R < ⟪(SphereChart.northPole : SphereChart.E4), (p : SphereChart.E4)⟫_ℝ}

theorem capThreshold_lt_one (R : ℝ) : capThreshold R < 1 := by
  have hd : 0 < R ^ 2 + 4 := by positivity
  rw [capThreshold, div_lt_one hd]
  linarith

theorem neg_one_lt_capThreshold (R : ℝ) (hR : 0 < R) : -1 < capThreshold R := by
  have hd : 0 < R ^ 2 + 4 := by positivity
  rw [capThreshold, lt_div_iff₀ hd]
  nlinarith

theorem north_mem_infinityCap (R : ℝ) : SphereChart.northPole ∈ sphereInfinityCap R := by
  simpa [sphereInfinityCap, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere SphereChart.northPole]
    using capThreshold_lt_one R

theorem infinityCap_isOpen (R : ℝ) : IsOpen (sphereInfinityCap R) := by
  exact isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)

theorem north_inverse_mem_cap_iff (R : ℝ) (hR : 0 < R) (q : SphereChart.E3) :
    (stereographic' 3 SphereChart.northPole).symm q ∈ sphereInfinityCap R ↔ R < ‖q‖ := by
  change capThreshold R < _ ↔ _
  rw [stereographic_pole_inner, capThreshold, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hn := norm_nonneg q
  constructor
  · intro h
    by_contra hc
    have hh := le_of_not_gt hc
    nlinarith
  · intro h
    nlinarith

theorem south_inverse_mem_cap_iff (R : ℝ) (hR : 0 < R) (q : SphereChart.E3) :
    (stereographic' 3 southPole).symm q ∈ sphereInfinityCap R ↔ ‖q‖ < 4 / R := by
  have hs := stereographic_pole_inner southPole q
  have he : ⟪(SphereChart.northPole : SphereChart.E4),
      ((stereographic' 3 southPole).symm q : SphereChart.E4)⟫_ℝ =
      (4 - ‖q‖ ^ 2) / (‖q‖ ^ 2 + 4) := by
    rw [show (southPole : SphereChart.E4) = -(SphereChart.northPole : SphereChart.E4) from rfl, inner_neg_left] at hs
    calc
      _ = -((‖q‖ ^ 2 - 4) / (‖q‖ ^ 2 + 4)) := by linarith
      _ = (4 - ‖q‖ ^ 2) / (‖q‖ ^ 2 + 4) := by ring
  change capThreshold R < _ ↔ _
  rw [he, capThreshold, div_lt_div_iff₀ (by positivity) (by positivity), lt_div_iff₀ hR]
  have hq : 0 ≤ ‖q‖ * R := mul_nonneg (norm_nonneg q) hR.le
  have hsq := sq_lt_sq₀ hq (show 0 ≤ (4 : ℝ) by norm_num)
  constructor <;> intro h <;> nlinarith [hsq]

/-- The literal north cap misses the antipodal pole. -/
theorem infinityCap_subset_south_source (R : ℝ) (hR : 0 < R) :
    sphereInfinityCap R ⊆ (stereographic' 3 southPole).source := by
  intro p hp
  simp only [stereographic'_source, mem_compl_iff, mem_singleton_iff]
  intro he
  subst p
  have hs : ⟪(SphereChart.northPole : SphereChart.E4), (southPole : SphereChart.E4)⟫_ℝ = -1 := by
    simp [southPole, inner_neg_right,
      norm_eq_of_mem_sphere SphereChart.northPole]
  have hc : capThreshold R < -1 := by simpa [sphereInfinityCap, hs] using hp
  linarith [neg_one_lt_capThreshold R hR]

theorem infinityCap_south_image (R : ℝ) (hR : 0 < R) :
    (stereographic' 3 southPole) '' sphereInfinityCap R = Metric.ball (0 : SphereChart.E3) (4 / R) := by
  let e := stereographic' 3 southPole
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hcap : e.symm (e p) ∈ sphereInfinityCap R :=
      (e.left_inv (infinityCap_subset_south_source R hR hp)).symm ▸ hp
    simpa only [Metric.mem_ball, dist_zero_right] using (south_inverse_mem_cap_iff R hR (e p)).mp hcap
  · intro hq
    have hcap : e.symm q ∈ sphereInfinityCap R :=
      (south_inverse_mem_cap_iff R hR q).mpr (by simpa using hq)
    exact ⟨e.symm q, hcap, e.right_inv (by simp [e])⟩

/-- An actual homeomorphism of the north cap onto a positive-radius E3 ball. -/
def infinityCapBallHomeomorph (R : ℝ) (hR : 0 < R) :
    sphereInfinityCap R ≃ₜ Metric.ball (0 : SphereChart.E3) (4 / R) :=
  (stereographic' 3 southPole).homeomorphOfImageSubsetSource
    (infinityCap_subset_south_source R hR) (infinityCap_south_image R hR)

theorem infinityCap_contractible (R : ℝ) (hR : 0 < R) : ContractibleSpace (sphereInfinityCap R) := by
  let : ContractibleSpace (Metric.ball (0 : SphereChart.E3) (4 / R)) :=
    (convex_ball _ _).contractibleSpace ⟨0, by simpa using (div_pos (by norm_num : 0 < (4 : ℝ)) hR)⟩
  exact (infinityCapBallHomeomorph R hR).contractibleSpace





/-- The two existing actual representatives stay separately typed. -/
inductive ChartVersion | frozen | positive

def versionRepresentative (v : ChartVersion) (m : ℕ) : KnotType.Representative :=
  match v with
  | .frozen => DoubleTwistEmbedding.actualRepresentative m
  | .positive => OrientedDoubleTwistEmbedding.actualRepresentative m

def versionCoordinates (v : ChartVersion) : Space ≃L[ℝ] SphereChart.E3 :=
  match v with
  | .frozen => SphereChart.euclideanCoordinates
  | .positive => OrientedSphereChart.targetCoordinates

theorem versionCoordinates_norm (v : ChartVersion) (x : Space) :
    ‖versionCoordinates v x‖ = ‖SphereChart.euclideanCoordinates x‖ := by
  cases v
  · rfl
  · change ‖OrientedSphereChart.targetCoordinates x‖ = _
    rw [OrientedSphereChart.targetCoordinates_eq_isometry]
    exact OrientedSphereChart.euclideanCoordinateCorrection.norm_map _

theorem versionRepresentative_stereographic (v : ChartVersion) (m : ℕ) (z : Circle) :
    versionRepresentative v m z =
      (stereographic' 3 SphereChart.northPole).symm (versionCoordinates v (circleCurve m z)) := by
  cases v
  · rfl
  · exact OrientedSphereChart.chartMap_stereographic _

def versionComplementMap (v : ChartVersion) (m : ℕ) :
    C(SpatialComplement m, KnotComplement.Complement (versionRepresentative v m)) :=
  match v with
  | .frozen => oldChartComplementMap m
  | .positive => positiveChartComplementMap m

def versionPuncturedHomeomorph (v : ChartVersion) (m : ℕ) : SpatialComplement m ≃ₜ
    {p : KnotComplement.Complement (versionRepresentative v m) //
      (p : SphereChart.S3) ≠ SphereChart.northPole} :=
  match v with
  | .frozen => oldPuncturedComplementHomeomorph m
  | .positive => positivePuncturedComplementHomeomorph m

@[simp] theorem versionPuncturedHomeomorph_apply (v : ChartVersion) (m : ℕ) (x : SpatialComplement m) :
    (versionPuncturedHomeomorph v m x).1 = versionComplementMap v m x := by cases v <;> rfl

theorem versionComplementMap_stereographic (v : ChartVersion) (m : ℕ) (x : SpatialComplement m) :
    (versionComplementMap v m x : SphereChart.S3) =
      (stereographic' 3 SphereChart.northPole).symm (versionCoordinates v x.1) := by
  cases v
  · rfl
  · exact OrientedSphereChart.chartMap_stereographic _

theorem versionComplementMap_cap_iff (v : ChartVersion) (m : ℕ) (x : SpatialComplement m) :
    (versionComplementMap v m x : SphereChart.S3) ∈ sphereInfinityCap (curveRadius m) ↔
      curveRadius m < ‖SphereChart.euclideanCoordinates x.1‖ := by
  rw [versionComplementMap_stereographic,
    north_inverse_mem_cap_iff _ (by linarith [curveRadius_gt_one m]), versionCoordinates_norm]

theorem infinityCap_avoids_representative (v : ChartVersion) (m : ℕ) :
    sphereInfinityCap (curveRadius m) ⊆ (range (versionRepresentative v m))ᶜ := by
  intro p hp ⟨z, hz⟩
  rw [← hz, versionRepresentative_stereographic] at hp
  have h := (north_inverse_mem_cap_iff _ (by linarith [curveRadius_gt_one m]) _).mp hp
  rw [versionCoordinates_norm] at h
  exact lt_asymm h (curve_norm_lt_radius m z)

/-- Genuine open subsets of the actual sphere-knot complement. -/
def puncturedRegion (v : ChartVersion) (m : ℕ) : Set (KnotComplement.Complement (versionRepresentative v m)) :=
  {p | (p : SphereChart.S3) ≠ SphereChart.northPole}

def infinityRegion (v : ChartVersion) (m : ℕ) : Set (KnotComplement.Complement (versionRepresentative v m)) :=
  {p | (p : SphereChart.S3) ∈ sphereInfinityCap (curveRadius m)}

theorem puncturedRegion_isOpen (v : ChartVersion) (m : ℕ) : IsOpen (puncturedRegion v m) :=
  isClosed_singleton.isOpen_compl.preimage continuous_subtype_val

theorem infinityRegion_isOpen (v : ChartVersion) (m : ℕ) : IsOpen (infinityRegion v m) :=
  (infinityCap_isOpen _).preimage continuous_subtype_val

theorem puncturedRegion_union_infinityRegion (v : ChartVersion) (m : ℕ) :
    puncturedRegion v m ∪ infinityRegion v m = Set.univ := by
  ext p
  simp only [puncturedRegion, infinityRegion, mem_union, mem_ofPred_eq, mem_univ, iff_true]
  by_cases hp : (p : SphereChart.S3) = SphereChart.northPole
  · exact Or.inr (hp.symm ▸ north_mem_infinityCap _)
  · exact Or.inl hp

/-- Removing the redundant complement membership identifies the actual cap subtype. -/
def infinityRegionSphereHomeomorph (v : ChartVersion) (m : ℕ) :
    infinityRegion v m ≃ₜ sphereInfinityCap (curveRadius m) where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p := ⟨⟨p.1, infinityCap_avoids_representative v m p.2⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem infinityRegion_contractible (v : ChartVersion) (m : ℕ) : ContractibleSpace (infinityRegion v m) := by
  let := infinityCap_contractible (curveRadius m) (by linarith [curveRadius_gt_one m])
  exact (infinityRegionSphereHomeomorph v m).contractibleSpace

theorem sphereCap_north_image (R : ℝ) (hR : 0 < R) :
    (stereographic' 3 SphereChart.northPole) ''
      (sphereInfinityCap R ∩ NorthPatch) = {q : SphereChart.E3 | R < ‖q‖} := by
  let e := stereographic' 3 SphereChart.northPole
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hs : p ∈ e.source := by simpa [e] using hp.2
    have hc : e.symm (e p) ∈ sphereInfinityCap R := (e.left_inv hs).symm ▸ hp.1
    exact (north_inverse_mem_cap_iff R hR _).mp hc
  · intro hq
    refine ⟨e.symm q, ⟨(north_inverse_mem_cap_iff R hR q).mpr hq, ?_⟩,
      e.right_inv (by simp [e])⟩
    simpa [e] using e.map_target (show q ∈ e.target by simp [e])

def sphereCapNorthHomeomorph (R : ℝ) (hR : 0 < R) :
    (sphereInfinityCap R ∩ NorthPatch : Set SphereChart.S3) ≃ₜ {q : SphereChart.E3 // R < ‖q‖} :=
  (stereographic' 3 SphereChart.northPole).homeomorphOfImageSubsetSource
    (by intro p hp; simpa using hp.2) (sphereCap_north_image R hR)

def overlapSphereHomeomorph (v : ChartVersion) (m : ℕ) :
    (puncturedRegion v m ∩ infinityRegion v m : Set _) ≃ₜ
      (sphereInfinityCap (curveRadius m) ∩ NorthPatch : Set SphereChart.S3) where
  toFun p := ⟨p.1.1, p.2.2, p.2.1⟩
  invFun p := ⟨⟨p.1, infinityCap_avoids_representative v m p.2.1⟩, p.2.2, p.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Actual intersection is homeomorphic to the simply connected exterior of an E3 ball. -/
def infinityOverlapHomeomorph (v : ChartVersion) (m : ℕ) :
    (puncturedRegion v m ∩ infinityRegion v m : Set _) ≃ₜ
      {q : SphereChart.E3 // curveRadius m < ‖q‖} :=
  (overlapSphereHomeomorph v m).trans
    (sphereCapNorthHomeomorph (curveRadius m) (by linarith [curveRadius_gt_one m]))

theorem infinityOverlap_simplyConnected (v : ChartVersion) (m : ℕ) :
    SimplyConnectedSpace (puncturedRegion v m ∩ infinityRegion v m : Set _) := by
  let := outsideBall_simplyConnected (curveRadius m) (by linarith [curveRadius_gt_one m])
  exact (infinityOverlapHomeomorph v m).toHomotopyEquiv.simplyConnectedSpace

theorem puncturedRegion_pathConnected (v : ChartVersion) (m : ℕ) : PathConnectedSpace (puncturedRegion v m) := by
  let := spatialComplement_pathConnected m
  exact (versionPuncturedHomeomorph v m).pathConnectedSpace

/-- Explicit common point: image of the proved spatial outsidePoint. -/
theorem outside_mem_intersection (v : ChartVersion) (m : ℕ) :
    versionComplementMap v m (outsidePoint m) ∈ puncturedRegion v m ∩ infinityRegion v m := by
  constructor
  · change (versionComplementMap v m (outsidePoint m) : SphereChart.S3) ≠ SphereChart.northPole
    rw [← versionPuncturedHomeomorph_apply]
    exact (versionPuncturedHomeomorph v m (outsidePoint m)).2
  · exact (versionComplementMap_cap_iff v m _).mpr (outsidePoint_norm_gt_radius m)




/-- The elementary group consequence of actual based van Kampen. The hypotheses
are checked below for the explicit cap; no group isomorphism is supplied as data. -/
private def openCoverLeftGroupEquiv {X : Type} [TopologicalSpace X]
    (U V : Set X) (p : X) (hp : p ∈ U ∩ V)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [PathConnectedSpace U] [SimplyConnectedSpace V] [SimplyConnectedSpace (U ∩ V : Set X)] :
    FundamentalGroup U (⟨p, hp.1⟩ : U) ≃* FundamentalGroup X p := by
  let pU : U := ⟨p, hp.1⟩
  let pV : V := ⟨p, hp.2⟩
  let G := FundamentalGroup U pU
  let H := FundamentalGroup X p
  let i : G →* H := FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.ambientMap U) pU
  let fV : FundamentalGroup V pV →* G := 1
  have hc : (MonoidHom.id G).comp
      (FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.leftMap U V) (⟨p, hp⟩ : (U ∩ V : Set X))) =
      fV.comp (FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.rightMap U V)
        (⟨p, hp⟩ : (U ∩ V : Set X))) := by
    ext a
    have ha : a = 1 := Subsingleton.elim _ _
    rw [ha]
    change (FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.leftMap U V)
      (⟨p, hp⟩ : (U ∩ V : Set X))) (1 : FundamentalGroup (U ∩ V : Set X) ⟨p, hp⟩) = (1 : G)
    exact map_one _
  let hex := KnotHolonomy.Topology.BasedVanKampen.basedOpenCoverUniversal
    U V p hp hU hV hUV G (MonoidHom.id G) fV hc
  let h := hex.choose
  have hh := hex.choose_spec.1
  have hl : h.comp i = MonoidHom.id G := hh.1
  have hc' : i.comp
      (FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.leftMap U V) (⟨p, hp⟩ : (U ∩ V : Set X))) =
      (1 : FundamentalGroup V pV →* H).comp
        (FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.rightMap U V)
          (⟨p, hp⟩ : (U ∩ V : Set X))) := by
    ext a
    have ha : a = 1 := Subsingleton.elim _ _
    rw [ha]
    change i ((FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.leftMap U V)
      (⟨p, hp⟩ : (U ∩ V : Set X))) (1 : FundamentalGroup (U ∩ V : Set X) ⟨p, hp⟩)) = (1 : H)
    rw [map_one, map_one]
  let kex := KnotHolonomy.Topology.BasedVanKampen.basedOpenCoverUniversal
    U V p hp hU hV hUV H i 1 hc'
  let k := kex.choose
  have hk := kex.choose_spec.2
  have hid : MonoidHom.id H = k := hk _ (by
    constructor
    · rfl
    · ext a
      have ha : a = 1 := Subsingleton.elim _ _
      rw [ha]
      change (FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.ambientMap V)
        pV) (1 : FundamentalGroup V pV) = (1 : H)
      exact map_one _)
  have hcomp : i.comp h = k := hk _ (by
    constructor
    · ext a
      have hha := DFunLike.congr_fun hl a
      change i (h (i a)) = i a
      change h (i a) = a at hha
      rw [hha]
    · ext a
      have ha : a = 1 := Subsingleton.elim _ _
      rw [ha]
      change i (h ((FundamentalGroup.map (KnotHolonomy.Topology.BasedVanKampen.ambientMap V)
        pV) (1 : FundamentalGroup V pV))) = (1 : H)
      rw [map_one, map_one, map_one])
  have hr : i.comp h = MonoidHom.id H := hcomp.trans hid.symm
  exact { toFun := i, invFun := h
          left_inv := fun a => DFunLike.congr_fun hl a
          right_inv := fun a => DFunLike.congr_fun hr a
          map_mul' := i.map_mul }

/-- Actual north-removal inclusion is a π1 isomorphism at the explicit outside point. -/
def puncturedInfinityGroupEquiv (v : ChartVersion) (m : ℕ) :
    FundamentalGroup (puncturedRegion v m)
      (⟨versionComplementMap v m (outsidePoint m), (outside_mem_intersection v m).1⟩ : puncturedRegion v m) ≃*
    FundamentalGroup (KnotComplement.Complement (versionRepresentative v m))
      (versionComplementMap v m (outsidePoint m)) := by
  let := puncturedRegion_pathConnected v m
  let := infinityRegion_contractible v m
  let := infinityOverlap_simplyConnected v m
  exact openCoverLeftGroupEquiv (puncturedRegion v m) (infinityRegion v m)
    (versionComplementMap v m (outsidePoint m)) (outside_mem_intersection v m)
    (puncturedRegion_isOpen v m) (infinityRegion_isOpen v m) (puncturedRegion_union_infinityRegion v m)

@[simp] theorem puncturedInfinityGroupEquiv_apply (v : ChartVersion) (m : ℕ)
    (a : FundamentalGroup (puncturedRegion v m)
      (⟨versionComplementMap v m (outsidePoint m), (outside_mem_intersection v m).1⟩ : puncturedRegion v m)) :
    puncturedInfinityGroupEquiv v m a = FundamentalGroup.map
      (KnotHolonomy.Topology.BasedVanKampen.ambientMap (puncturedRegion v m))
        (⟨versionComplementMap v m (outsidePoint m), (outside_mem_intersection v m).1⟩ : puncturedRegion v m) a := rfl

/-- Both version branches compose the actual punctured-chart homeomorphism with
actual cap gluing, at the same concrete spatial outside point. -/
def versionInfinityOutsideEquiv (v : ChartVersion) (m : ℕ) :
    FundamentalGroup (SpatialComplement m) (outsidePoint m) ≃*
    FundamentalGroup (KnotComplement.Complement (versionRepresentative v m))
      (versionComplementMap v m (outsidePoint m)) := by
  cases v
  · exact (KnotComplement.groupEquivOfHomeomorph (oldPuncturedComplementHomeomorph m) (outsidePoint m)).trans
      (puncturedInfinityGroupEquiv .frozen m)
  · exact (KnotComplement.groupEquivOfHomeomorph (positivePuncturedComplementHomeomorph m) (outsidePoint m)).trans
      (puncturedInfinityGroupEquiv .positive m)

@[simp] theorem versionInfinityOutsideEquiv_apply (v : ChartVersion) (m : ℕ)
    (a : FundamentalGroup (SpatialComplement m) (outsidePoint m)) :
    versionInfinityOutsideEquiv v m a = FundamentalGroup.map (versionComplementMap v m) (outsidePoint m) a := by
  cases v
  · change puncturedInfinityGroupEquiv .frozen m _ = _
    rw [puncturedInfinityGroupEquiv_apply]
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map a
      ⟨oldPuncturedComplementHomeomorph m, (oldPuncturedComplementHomeomorph m).continuous⟩)
      (KnotHolonomy.Topology.BasedVanKampen.ambientMap (puncturedRegion .frozen m)) = _
    rw [← Path.Homotopic.Quotient.map_comp]
    rfl
  · change puncturedInfinityGroupEquiv .positive m _ = _
    rw [puncturedInfinityGroupEquiv_apply]
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map a
      ⟨positivePuncturedComplementHomeomorph m, (positivePuncturedComplementHomeomorph m).continuous⟩)
      (KnotHolonomy.Topology.BasedVanKampen.ambientMap (puncturedRegion .positive m)) = _
    rw [← Path.Homotopic.Quotient.map_comp]
    rfl

/-- Naturality of native based-point transport for an actual path and actual map. -/
theorem basedPathTransport_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : X} (w : Path a b) (g : FundamentalGroup X a) :
    FundamentalGroup.map f b (FundamentalGroup.fundamentalGroupMulEquivOfPath w g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (w.map f.continuous)
        (FundamentalGroup.map f a g) := by
  let F := FundamentalGroupoid.map f
  let e : FundamentalGroupoid.mk a ≅ FundamentalGroupoid.mk b :=
    (CategoryTheory.Groupoid.isoEquivHom (FundamentalGroupoid.mk a) (FundamentalGroupoid.mk b)).symm ⟦w⟧
  have he : F.mapIso e = (CategoryTheory.Groupoid.isoEquivHom (FundamentalGroupoid.mk (f a)) (FundamentalGroupoid.mk (f b))).symm
      (⟦w.map f.continuous⟧ : FundamentalGroupoid.mk (f a) ⟶ FundamentalGroupoid.mk (f b)) := by
    apply CategoryTheory.Iso.ext
    rfl
  exact (F.map_conj e g).trans (congrArg (fun e => e.conj (FundamentalGroup.map f a g)) he)

/-- Actual infinity bridge at the already existing spatial-cover basepoint,
using only the explicit vertical whisker and its actual chart image. -/
def versionInfinityGroupEquiv (v : ChartVersion) (m : ℕ) :
    FundamentalGroup (SpatialComplement m) (coverBasePoint m) ≃*
    FundamentalGroup (KnotComplement.Complement (versionRepresentative v m))
      (versionComplementMap v m (coverBasePoint m)) :=
  ((FundamentalGroup.fundamentalGroupMulEquivOfPath (outsideWhisker m)).trans
    (versionInfinityOutsideEquiv v m)).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((outsideWhisker m).map (versionComplementMap v m).continuous)).symm

/-- The final bridge's forward homomorphism is precisely the actual chart inclusion. -/
@[simp] theorem versionInfinityGroupEquiv_apply (v : ChartVersion) (m : ℕ)
    (a : FundamentalGroup (SpatialComplement m) (coverBasePoint m)) :
    versionInfinityGroupEquiv v m a = FundamentalGroup.map (versionComplementMap v m) (coverBasePoint m) a := by
  change (FundamentalGroup.fundamentalGroupMulEquivOfPath
    ((outsideWhisker m).map (versionComplementMap v m).continuous)).symm
      (versionInfinityOutsideEquiv v m
        (FundamentalGroup.fundamentalGroupMulEquivOfPath (outsideWhisker m) a)) = _
  rw [versionInfinityOutsideEquiv_apply, basedPathTransport_map]
  exact MulEquiv.symm_apply_apply _ _

def oldInfinityGroupEquiv (m : ℕ) :
    FundamentalGroup (SpatialComplement m) (coverBasePoint m) ≃*
    FundamentalGroup (KnotComplement.Complement (DoubleTwistEmbedding.actualRepresentative m))
      (oldChartComplementMap m (coverBasePoint m)) := versionInfinityGroupEquiv .frozen m

def positiveInfinityGroupEquiv (m : ℕ) :
    FundamentalGroup (SpatialComplement m) (coverBasePoint m) ≃*
    FundamentalGroup (KnotComplement.Complement (OrientedDoubleTwistEmbedding.actualRepresentative m))
      (positiveChartComplementMap m (coverBasePoint m)) := versionInfinityGroupEquiv .positive m

@[simp] theorem oldInfinityGroupEquiv_apply (m : ℕ)
    (a : FundamentalGroup (SpatialComplement m) (coverBasePoint m)) :
    oldInfinityGroupEquiv m a = FundamentalGroup.map (oldChartComplementMap m) (coverBasePoint m) a :=
  versionInfinityGroupEquiv_apply .frozen m a

@[simp] theorem positiveInfinityGroupEquiv_apply (m : ℕ)
    (a : FundamentalGroup (SpatialComplement m) (coverBasePoint m)) :
    positiveInfinityGroupEquiv m a = FundamentalGroup.map (positiveChartComplementMap m) (coverBasePoint m) a :=
  versionInfinityGroupEquiv_apply .positive m a

end KnotHolonomy.Family.DoubleTwistComplementInfinity

