import KnotHolonomy.Family.KnotNormalTwoFrame
import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The actual normalized normal-disk map into the three-sphere

The map is the literal normalized vector `K(s) + normalDirections(s,v)`.
Its sphere membership, smoothness, zero section, fiber injectivity, and
actual differential at the zero section are proved from the existing
actual knot and the proved two-normal frame. Local regularity is derived,
never supplied as an additional field of knot data.

A uniform positive radius and global injectivity across distinct fibers
are separate obligations. No global tubular neighbourhood or compact
exterior is asserted here.
-/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.KnotTubeMap

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotNormalFrame
open KnotHolonomy.Family.KnotNormalTwoFrame

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Source := Circle × E2
abbrev sourceModel := (𝓡 1).prod 𝓘(ℝ, E2)

local instance : ChartedSpace (E1 × E2) Source :=
  inferInstanceAs (ChartedSpace (ModelProd E1 E2) Source)

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The concrete product model is the ordinary normed three-dimensional model. -/
theorem sourceModel_eq : sourceModel = 𝓘(ℝ, E1 × E2) :=
  modelWithCornersSelf_prod.symm

/-- The positive actual radial normalization denominator. -/
def denominator (v : E2) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- The denominator is strictly positive on the entire actual normal plane. -/
theorem denominator_pos (v : E2) : 0 < denominator v :=
  Real.sqrt_pos.mpr (by positivity)

/-- The scalar factor of the literal normalized tube map. -/
def scale (v : E2) : ℝ := (denominator v)⁻¹

theorem scale_pos (v : E2) : 0 < scale v := inv_pos.mpr (denominator_pos v)

/-- Actual normalization is globally smooth in normal coordinates. -/
theorem denominator_contDiff : ContDiff ℝ ∞ denominator :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun v => by positivity)

theorem scale_contDiff : ContDiff ℝ ∞ scale :=
  denominator_contDiff.inv (fun v => (denominator_pos v).ne')

/-- The actual ambient vector formula, before bundling its sphere membership. -/
def ambientTube (K : Representative) (x : Source) : E4 :=
  scale x.2 • (ambientPosition K x.1 + normalDirections K x.1 x.2)

/-- The actual numerator has the precise norm required by the denominator. -/
theorem numerator_norm_sq (K : Representative) (s : Circle) (v : E2) :
    ‖ambientPosition K s + normalDirections K s v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
  have hp := ((normalPlane_mem_iff K s _).mp (normalDirections_mem K s v)).1
  rw [norm_add_sq_real, hp, ambientPosition_norm, (normalDirections K s).norm_map]
  ring

/-- The literal normalized formula lands on the actual unit sphere. -/
theorem ambientTube_norm (K : Representative) (x : Source) : ‖ambientTube K x‖ = 1 := by
  have hs : (denominator x.2) ^ 2 = 1 + ‖x.2‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hn : ‖ambientPosition K x.1 + normalDirections K x.1 x.2‖ = denominator x.2 := by
    nlinarith [numerator_norm_sq K x.1 x.2,
      norm_nonneg (ambientPosition K x.1 + normalDirections K x.1 x.2), denominator_pos x.2]
  rw [ambientTube, norm_smul, scale, norm_inv,
    Real.norm_of_nonneg (denominator_pos x.2).le, hn,
    inv_mul_cancel₀ (denominator_pos x.2).ne']

/-- The actual normalized ambient map has genuine unit-sphere membership. -/
theorem ambientTube_mem_sphere (K : Representative) (x : Source) :
    ambientTube K x ∈ Metric.sphere (0 : E4) 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using ambientTube_norm K x

/-- The actual smooth normal-disk map into the existing actual three-sphere. -/
def tubeMap (K : Representative) (x : Source) : S3 :=
  ⟨ambientTube K x, ambientTube_mem_sphere K x⟩

@[simp] theorem tubeMap_coe (K : Representative) (x : Source) :
    (tubeMap K x : E4) = ambientTube K x := rfl

/-- The literal ambient formula is genuinely jointly smooth. -/
theorem ambientTube_contMDiff (K : Representative) :
    ContMDiff sourceModel 𝓘(ℝ, E4) ∞ (ambientTube K) :=
  (scale_contDiff.contMDiff.comp contMDiff_snd).smul
    (((ambientPosition_contMDiff K).comp contMDiff_fst).add
      (normalDirections_contMDiff K))

/-- The actual sphere-valued map is genuinely jointly smooth. -/
theorem tubeMap_contMDiff (K : Representative) :
    ContMDiff sourceModel (𝓡 3) ∞ (tubeMap K) :=
  (ambientTube_contMDiff K).codRestrict_sphere (ambientTube_mem_sphere K)

@[simp] theorem ambientTube_zero (K : Representative) (s : Circle) :
    ambientTube K (s, 0) = ambientPosition K s := by
  simp [ambientTube, scale, denominator]

/-- The actual zero section is exactly the original actual embedded knot. -/
@[simp] theorem tubeMap_zero (K : Representative) (s : Circle) : tubeMap K (s, 0) = K s := by
  apply Subtype.ext
  exact ambientTube_zero K s

/-- Dotting the actual normalized map with its actual center recovers the radial scale. -/
theorem ambientTube_inner_position (K : Representative) (s : Circle) (v : E2) :
    ⟪ambientPosition K s, ambientTube K (s, v)⟫_ℝ = scale v := by
  have hp := ((normalPlane_mem_iff K s _).mp (normalDirections_mem K s v)).1
  simp only [ambientTube, inner_smul_right, inner_add_right,
    ambientPosition_inner_self, hp, add_zero, mul_one]

/-- Every individual actual normal fiber is injective on all of `ℝ²`. -/
theorem fiber_injective (K : Representative) (s : Circle) :
    Injective (fun v : E2 => tubeMap K (s, v)) := by
  intro u v huv
  have ha : ambientTube K (s, u) = ambientTube K (s, v) := congrArg Subtype.val huv
  have hscale : scale u = scale v := by
    have hh := congrArg (fun w : E4 => ⟪ambientPosition K s, w⟫_ℝ) ha
    simpa only [ambientTube_inner_position] using hh
  have hh := congrArg (fun w : E4 => (scale u)⁻¹ • w) ha
  have hnum : ambientPosition K s + normalDirections K s u =
      ambientPosition K s + normalDirections K s v := by
    simpa only [ambientTube, ← hscale, smul_smul,
      inv_mul_cancel₀ (scale_pos u).ne', one_smul] using hh
  exact (normalDirections K s).injective (add_left_cancel hnum)

/-- The actual fiber differential at zero is the proved actual two-normal map. -/
theorem ambientTube_hasFDerivAt_fiber_zero (K : Representative) (s : Circle) :
    HasFDerivAt (fun v : E2 => ambientTube K (s, v)) (normalDirectionsCLM K s) 0 := by
  have hsq : HasFDerivAt (fun v : E2 => 1 + ‖v‖ ^ 2) (0 : E2 →L[ℝ] ℝ) 0 := by
    convert (hasFDerivAt_const (1 : ℝ) (0 : E2)).add
      (hasStrictFDerivAt_norm_sq (0 : E2)).hasFDerivAt using 1
    first | rfl | simp
  have hden : HasFDerivAt denominator (0 : E2 →L[ℝ] ℝ) 0 := by
    convert hsq.sqrt (by simp) using 1 <;> first | rfl | simp
  have hscale : HasFDerivAt scale (0 : E2 →L[ℝ] ℝ) 0 := by
    convert (hasFDerivAt_inv (by simp [denominator] : denominator (0 : E2) ≠ 0)).comp (0 : E2) hden using 1 <;> first | rfl | simp
  have hnum : HasFDerivAt
      (fun v : E2 => ambientPosition K s + normalDirections K s v) (normalDirectionsCLM K s) 0 := by
    convert (hasFDerivAt_const (ambientPosition K s) (0 : E2)).add
      ((normalDirectionsCLM K s).hasFDerivAt) using 1 <;> first | rfl | simp
  convert hscale.smul hnum using 1 <;> first | rfl | simp [scale, denominator]

/-- The actual total differential at zero is the actual knot differential plus the normal map. -/
theorem ambientTube_mvfderiv_zero (K : Representative) (s : Circle)
    (w : TangentSpace sourceModel (s, (0 : E2))) :
    mvfderiv sourceModel (ambientTube K) (s, 0) w =
      mvfderiv (𝓡 1) (ambientPosition K) s w.1 + normalDirections K s w.2 := by
  change mfderiv sourceModel 𝓘(ℝ, E4) (ambientTube K) (s, 0) w = _
  rw [mfderiv_prod_eq_add_apply ((ambientTube_contMDiff K (s, 0)).mdifferentiableAt (by simp))]
  have hzero : (fun z : Circle => ambientTube K (z, (0 : E2))) = ambientPosition K :=
    funext (ambientTube_zero K)
  rw [hzero]
  have hfiber : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) (fun v : E2 => ambientTube K (s, v)) 0 =
      normalDirectionsCLM K s := by
    rw [mfderiv_eq_fderiv, (ambientTube_hasFDerivAt_fiber_zero K s).fderiv]
    rfl
  rw [hfiber]
  rfl

/-- In actual angular coordinates the zero differential has the three proved frame directions. -/
theorem ambientTube_mvfderiv_zero_angular (K : Representative) (s : Circle) (a : ℝ) (v : E2) :
    mvfderiv sourceModel (ambientTube K) (s, (0 : E2))
        (a • DiagramReparametrization.angularDirection s, v) =
      (a * ‖angularTangent K s‖) • unitTangent K s +
        (v 0 • unitNormal K s + v 1 • secondNormal K s) := by
  conv_lhs => rw [ambientTube_mvfderiv_zero, map_smul, ← angularTangent_eq_mvfderiv,
    angularTangent_eq_norm_smul_unitTangent, smul_smul, normalDirections_apply]

/-- The actual zero-section ambient derivative is injective by the proved actual frame. -/
theorem ambientTube_mvfderiv_zero_injective (K : Representative) (s : Circle) :
    Injective (mvfderiv sourceModel (ambientTube K) (s, (0 : E2))) := by
  have hzero : ∀ w : TangentSpace sourceModel (s, (0 : E2)),
      mvfderiv sourceModel (ambientTube K) (s, 0) w = 0 → w = 0 := by
    intro w hw
    rw [ambientTube_mvfderiv_zero] at hw
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one
      (by change Module.finrank ℝ E1 = 1; simp [E1])
      (DiagramReparametrization.angularDirection_ne_zero s) w.1
    have ht : mvfderiv (𝓡 1) (ambientPosition K) s w.1 = a • angularTangent K s := by
      rw [← ha, map_smul, ← angularTangent_eq_mvfderiv]
    rw [ht] at hw
    have horth := ((normalPlane_mem_iff K s _).mp (normalDirections_mem K s w.2)).2
    have hh := congrArg (fun v : E4 => ⟪angularTangent K s, v⟫_ℝ) hw
    simp only [inner_add_right, inner_smul_right, horth, inner_zero_right, add_zero] at hh
    have ha0 : a = 0 := (mul_eq_zero.mp hh).resolve_right
      (inner_self_ne_zero.mpr (angularTangent_ne_zero K s))
    have hw1 : w.1 = 0 := by rw [← ha, ha0, zero_smul]
    have hw2 : w.2 = 0 := by
      apply (normalDirections K s).injective
      simpa only [ha0, zero_smul, zero_add, map_zero] using hw
    exact Prod.ext hw1 hw2
  intro u v huv
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, huv, sub_self]

/-- The actual sphere-valued tube differential at zero is bijective. -/
theorem tubeMap_mfderiv_zero_bijective (K : Representative) (s : Circle) :
    Bijective (mfderiv sourceModel (𝓡 3) (tubeMap K) (s, (0 : E2))) := by
  have hambi := ambientTube_mvfderiv_zero_injective K s
  change Injective (mvfderiv sourceModel ((Subtype.val : S3 → E4) ∘ tubeMap K) (s, (0 : E2))) at hambi
  rw [mvfderiv_comp (s, (0 : E2))
    ((contMDiff_coe_sphere (m := ∞) (tubeMap K (s, 0))).mdifferentiableAt (by simp))
    ((tubeMap_contMDiff K (s, 0)).mdifferentiableAt (by simp))] at hambi
  have hi : Injective (mfderiv sourceModel (𝓡 3) (tubeMap K) (s, (0 : E2))) := Injective.of_comp hambi
  have hdim : Module.finrank ℝ (TangentSpace sourceModel (s, (0 : E2))) =
      Module.finrank ℝ (TangentSpace (𝓡 3) (tubeMap K (s, 0))) := by
    change Module.finrank ℝ (E1 × E2) = Module.finrank ℝ E3
    simp [E1, E2, E3, Module.finrank_prod]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

/-- The actual zero-section differential, bundled only after proving its bijectivity. -/
def zeroDifferentialEquiv (K : Representative) (s : Circle) :
    TangentSpace sourceModel (s, (0 : E2)) ≃L[ℝ] TangentSpace (𝓡 3) (tubeMap K (s, 0)) :=
  (LinearEquiv.ofBijective (mfderiv sourceModel (𝓡 3) (tubeMap K) (s, (0 : E2))).toLinearMap
    (tubeMap_mfderiv_zero_bijective K s)).toContinuousLinearEquiv

@[simp] theorem zeroDifferentialEquiv_apply (K : Representative) (s : Circle)
    (w : TangentSpace sourceModel (s, (0 : E2))) :
    zeroDifferentialEquiv K s w = mfderiv sourceModel (𝓡 3) (tubeMap K) (s, (0 : E2)) w := rfl

section ActualChartInverse

variable {A B M N : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace M] [ChartedSpace A M]
  [TopologicalSpace N] [ChartedSpace B N]

/-- The actual normed inverse-function theorem transported through actual full-target charts. -/
private theorem local_diff_of_full_charts (f : M → N)
    (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f) (x : M)
    (hbij : Bijective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) f x))
    (c : OpenPartialHomeomorph M A) (d : OpenPartialHomeomorph N B)
    (hcT : c.target = univ) (hdT : d.target = univ) (hcx : x ∈ c.source)
    (hdx : f x ∈ d.source)
    (hc : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ d d.source)
    (hdi : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ d.symm d.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f x := by
  let a : A := c x
  let g : A → B := d ∘ f ∘ c.symm
  have hcig : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ c.symm := by
    rw [← contMDiffOn_univ, ← hcT]
    exact hci
  have hinside : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ (f ∘ c.symm) := hf.comp hcig
  let U : Set A := (f ∘ c.symm) ⁻¹' d.source
  have hU : IsOpen U := d.open_source.preimage hinside.continuous
  have haU : a ∈ U := by simpa [U, a, c.left_inv hcx] using hdx
  have hg : ContDiffOn ℝ ∞ g U :=
    (hd.comp hinside.contMDiffOn (fun _ hz => hz)).contDiffOn
  have hcD : c.MDifferentiable 𝓘(ℝ, A) 𝓘(ℝ, A) :=
    ⟨hc.mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩
  have hdD : d.MDifferentiable 𝓘(ℝ, B) 𝓘(ℝ, B) :=
    ⟨hd.mdifferentiableOn (by simp), hdi.mdifferentiableOn (by simp)⟩
  have hca : a ∈ c.target := c.map_source hcx
  have hda : f (c.symm a) ∈ d.source := haU
  have hcf : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, A) c.symm a :=
    hcD.mdifferentiableAt_symm hca
  have hff : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, B) f (c.symm a) :=
    hf.mdifferentiable (by simp) _
  have hdf : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B) d (f (c.symm a)) :=
    hdD.mdifferentiableAt hda
  have hgb : Bijective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) g a) := by
    change Bijective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) (d ∘ (f ∘ c.symm)) a)
    rw [mfderiv_comp a hdf (hff.comp a hcf), mfderiv_comp a hff hcf]
    have hfb : Bijective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) f (c.symm a)) := by
      have hx0 : c.symm a = x := c.left_inv hcx
      rw [hx0]
      exact hbij
    exact (hdD.mfderiv_bijective hda).comp (hfb.comp (hcD.symm.mfderiv_bijective hca))
  have hgf : Bijective (fderiv ℝ g a) := by
    rw [mfderiv_eq_fderiv] at hgb
    convert hgb using 1 <;> rfl
  let L : A ≃L[ℝ] B :=
    (LinearEquiv.ofBijective (fderiv ℝ g a).toLinearMap hgf).toContinuousLinearEquiv
  obtain ⟨G, hG, -, hGg⟩ :=
    hg.exists_contDiff_eventuallyEq_of_finiteDimensional (hU.mem_nhds haU)
  have hGD : HasFDerivAt G (L : A →L[ℝ] B) a := by
    have hh := (hG.differentiable (by simp) a).hasFDerivAt
    rw [hGg.fderiv_eq] at hh
    exact hh
  obtain ⟨e, he, hea, hes, het⟩ := exists_smooth_inverse_chart hG L hGD
  have hgood : {y : A | G y = g y} ∩ U ∈ 𝓝 a :=
    inter_mem hGg (hU.mem_nhds haU)
  obtain ⟨V, hVsub, hVopen, haV⟩ := mem_nhds_iff.mp hgood
  let e' := e.restrOpen V hVopen
  let pc : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, A) M A ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := hc
      contMDiffOn_invFun := hci }
  let pe : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B) A B ∞ :=
    { toPartialEquiv := e'.toPartialEquiv
      open_source := e'.open_source
      open_target := e'.open_target
      contMDiffOn_toFun := (hes.mono (fun _ hy => hy.1)).contMDiffOn
      contMDiffOn_invFun := (het.mono (fun _ hy => hy.1)).contMDiffOn }
  let pd : PartialDiffeomorph 𝓘(ℝ, B) 𝓘(ℝ, B) N B ∞ :=
    { toPartialEquiv := d.toPartialEquiv
      open_source := d.open_source
      open_target := d.open_target
      contMDiffOn_toFun := hd
      contMDiffOn_invFun := hdi }
  let Φ := pc.trans (pe.trans pd.symm)
  refine ⟨Φ, ?_, ?_⟩
  · change x ∈ c.source ∧ c x ∈ e'.source ∧ e' (c x) ∈ d.target
    exact ⟨hcx, ⟨hea, haV⟩, by rw [hdT]; trivial⟩
  · intro p hp
    change p ∈ c.source ∧ c p ∈ e'.source ∧ e' (c p) ∈ d.target at hp
    have hVp := hVsub hp.2.1.2
    have hfp : f p ∈ d.source := by
      have hh : f (c.symm (c p)) ∈ d.source := hVp.2
      rw [c.left_inv hp.1] at hh
      exact hh
    change f p = d.symm (e' (c p))
    rw [show e' (c p) = G (c p) from he _, hVp.1]
    change f p = d.symm (d (f (c.symm (c p))))
    rw [c.left_inv hp.1]
    exact (d.left_inv hfp).symm

end ActualChartInverse

/-- The actual tube map has a smooth local inverse at every actual zero-section point. -/
theorem tubeMap_zero_isLocalDiffeomorphAt (K : Representative) (s : Circle) :
    IsLocalDiffeomorphAt sourceModel (𝓡 3) ∞ (tubeMap K) (s, (0 : E2)) := by
  let : IsManifold 𝓘(ℝ, E1 × E2) ∞ Source := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod Circle E2
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  rw [sourceModel_eq]
  let c : OpenPartialHomeomorph Source (E1 × E2) := chartAt (E1 × E2) (s, (0 : E2))
  let d : OpenPartialHomeomorph S3 E3 := chartAt E3 (tubeMap K (s, 0))
  have hcT : c.target = univ := by
    change ((stereographic' (E := ℂ) 1 (-s)).prod (OpenPartialHomeomorph.refl E2)).target = univ
    simp
  have hdT : d.target = univ := by
    change (stereographic' 3 (-(tubeMap K (s, 0)))).target = univ
    simp
  have hf : ContMDiff 𝓘(ℝ, E1 × E2) (𝓡 3) ∞ (tubeMap K) := by
    simpa only [sourceModel_eq] using tubeMap_contMDiff K
  have hb : Bijective (mfderiv 𝓘(ℝ, E1 × E2) (𝓡 3) (tubeMap K) (s, (0 : E2))) := by
    have h := tubeMap_mfderiv_zero_bijective K s
    rw [sourceModel_eq] at h
    exact h
  exact local_diff_of_full_charts (tubeMap K) hf (s, (0 : E2)) hb c d hcT hdT
    (mem_chart_source (E1 × E2) (s, (0 : E2)))
    (mem_chart_source E3 (tubeMap K (s, 0)))
    contMDiffOn_chart contMDiffOn_chart_symm contMDiffOn_chart contMDiffOn_chart_symm

/-- A chosen actual local diffeomorphism chart, after proving its existence by the inverse theorem. -/
def zeroLocalChart (K : Representative) (s : Circle) :
    PartialDiffeomorph sourceModel (𝓡 3) Source S3 ∞ :=
  Classical.choose (tubeMap_zero_isLocalDiffeomorphAt K s)

/-- The chosen actual local chart contains the actual zero-section point. -/
theorem zeroLocalChart_mem_source (K : Representative) (s : Circle) :
    (s, (0 : E2)) ∈ (zeroLocalChart K s).source :=
  (Classical.choose_spec (tubeMap_zero_isLocalDiffeomorphAt K s)).1

/-- On its actual open source the proved local chart is exactly the actual tube map. -/
theorem zeroLocalChart_eqOn (K : Representative) (s : Circle) :
    EqOn (tubeMap K) (zeroLocalChart K s) (zeroLocalChart K s).source :=
  (Classical.choose_spec (tubeMap_zero_isLocalDiffeomorphAt K s)).2

end KnotHolonomy.Family.KnotTubeMap
