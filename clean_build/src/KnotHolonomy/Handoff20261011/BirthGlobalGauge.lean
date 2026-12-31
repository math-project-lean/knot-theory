import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthNativeCollarFamily
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarScalarExtension
import KnotHolonomy.Dots.Development.FlatCorrespondence.GaugePullbackNaturality

/-!
The relative birth collar gauge extends to the whole actual complement by
cutting off its parameter, rather than its SU2 value. Its actual identity at
birth is the gluing value. A sufficiently small real radial support avoids
the given basepoint, so the extension is based without a constant correction.

The statements below concern ordinary smooth gauges. They do not assert
membership in the singular gauge group, a Fredholm family, or a CS lift.
-/
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence

namespace KnotHolonomy.Handoff20261011.BirthGlobalGauge

/-- A given actual complement point avoids some strictly smaller closed tube. -/
theorem exists_small_radialTube_avoiding (K : Representative) (b : Complement K) :
    ∃ a : ℝ, 0 < a ∧ a < tubeRadius K ∧
      (b : S3) ∉ tubeMap K '' closedRadialDomain a := by
  by_cases hb : b ∈ puncturedTube K
  · have hn : 0 < ‖(tubeInverse K b).2‖ :=
      norm_pos_iff.mpr (tubeInverse_normal_ne_zero K hb)
    let a := min (tubeRadius K) ‖(tubeInverse K b).2‖ / 2
    have hmin : 0 < min (tubeRadius K) ‖(tubeInverse K b).2‖ :=
      lt_min (tubeRadius_pos K) hn
    have ha : 0 < a := half_pos hmin
    have haR : a < tubeRadius K :=
      (half_lt_self hmin).trans_le (min_le_left _ _)
    have han : a < ‖(tubeInverse K b).2‖ :=
      (half_lt_self hmin).trans_le (min_le_right _ _)
    refine ⟨a, ha, haR, ?_⟩
    rintro ⟨q, hq, hqb⟩
    change ‖q.2‖ ≤ a at hq
    have hqR : q ∈ closedRadialDomain (tubeRadius K) := hq.trans haR.le
    have hiR : tubeInverse K b ∈ closedRadialDomain (tubeRadius K) :=
      (show ‖(tubeInverse K b).2‖ < tubeRadius K from tubeInverse_mem_domain K hb).le
    have heq : q = tubeInverse K b :=
      tubeMap_injOn_closed K hqR hiR (hqb.trans (tubeInverse_right_inv K hb).symm)
    have hnle : ‖(tubeInverse K b).2‖ ≤ a := by
      rw [← heq]
      exact hq
    exact (not_lt_of_ge hnle) han
  · let a := tubeRadius K / 2
    have ha : 0 < a := half_pos (tubeRadius_pos K)
    have haR : a < tubeRadius K := half_lt_self (tubeRadius_pos K)
    refine ⟨a, ha, haR, ?_⟩
    rintro ⟨q, hq, hqb⟩
    apply hb
    change (b : S3) ∈ tubeMap K '' (tubeDomainOpen K : Set Source)
    exact ⟨q, hq.trans_lt haR, hqb⟩

def innerSupportRadius (K : Representative) (L : ℝ) : ℝ := innerRadius K / L
def outerSupportRadius (K : Representative) (L : ℝ) : ℝ := outerRadius K / L
def parameterCutoff (K : Representative) (L : ℝ) (z : E2) : ℝ := radialCutoff K (L • z)

theorem parameterCutoff_contDiff (K : Representative) (L : ℝ) :
    ContDiff ℝ ∞ (parameterCutoff K L) :=
  (radialCutoff_contDiff K).comp (by fun_prop)

theorem parameterCutoff_bounds (K : Representative) (L : ℝ) (z : E2) :
    parameterCutoff K L z ∈ Icc (0 : ℝ) 1 :=
  ⟨radialCutoff_nonneg K _, radialCutoff_le_one K _⟩

theorem innerSupportRadius_pos (K : Representative) {L : ℝ} (hL : 4 ≤ L) :
    0 < innerSupportRadius K L := div_pos (innerRadius_pos K) (by linarith)

theorem outerSupportRadius_lt_inner (K : Representative) {L : ℝ} (hL : 4 ≤ L) :
    outerSupportRadius K L < innerRadius K := by
  have hp : 0 < L := by linarith
  apply (div_lt_iff₀ hp).mpr
  dsimp [innerRadius, outerRadius]
  nlinarith [tubeRadius_pos K]

theorem innerSupportRadius_le_extension (K : Representative) {L : ℝ} (hL : 4 ≤ L) :
    innerSupportRadius K L ≤ collarExtensionInnerRadius K := by
  dsimp [innerSupportRadius, collarExtensionInnerRadius]
  exact div_le_div_of_nonneg_left (innerRadius_pos K).le (by norm_num) hL

theorem parameterCutoff_one (K : Representative) {L : ℝ} (hL : 4 ≤ L) {z : E2}
    (hz : ‖z‖ ≤ innerSupportRadius K L) : parameterCutoff K L z = 1 := by
  apply radialCutoff_eq_one K
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < L)]
  simpa only [mul_comm] using (le_div_iff₀ (by linarith : 0 < L)).mp hz

theorem parameterCutoff_zero (K : Representative) {L : ℝ} (hL : 4 ≤ L) {z : E2}
    (hz : outerSupportRadius K L ≤ ‖z‖) : parameterCutoff K L z = 0 := by
  apply radialCutoff_eq_zero K
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < L)]
  simpa only [mul_comm] using (div_le_iff₀ (by linarith : 0 < L)).mp hz

def supportRegion (K : Representative) (L : ℝ) : Set (Complement K) :=
  ((↑) : Complement K → S3) ⁻¹' (tubeMap K '' closedRadialDomain (outerSupportRadius K L))

theorem supportRegion_isClosed (K : Representative) (L : ℝ) : IsClosed (supportRegion K L) :=
  (((closedRadialDomain_isCompact (outerSupportRadius K L)).image
    (tubeMap_contMDiff K).continuous).isClosed).preimage continuous_subtype_val

theorem supportRegion_subset_domain (K : Representative) {L : ℝ} (hL : 4 ≤ L) :
    supportRegion K L ⊆ collarExtensionDomain K := by
  rintro x ⟨y, hy, he⟩
  have hyt : y ∈ (tubeDomainOpen K : Set Source) :=
    hy.trans_lt ((outerSupportRadius_lt_inner K hL).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)))
  have hx : x ∈ puncturedTube K := by
    change (x : S3) ∈ (tubeImageOpen K : Set S3)
    rw [← he]
    exact (tubularHomeomorph K).map_source hyt
  have hi : tubeInverse K x = y := by
    change (tubularHomeomorph K).symm (x : S3) = y
    rw [← he]
    exact (tubularHomeomorph K).left_inv hyt
  refine ⟨hx, ?_⟩
  change ‖(tubeInverse K x).2‖ < innerRadius K
  simpa only [hi] using hy.trans_lt (outerSupportRadius_lt_inner K hL)

theorem parameterCutoff_zero_outside_region (K : Representative) {L : ℝ} (hL : 4 ≤ L)
    {x : Complement K} (hx : x ∈ puncturedTube K) (hc : x ∉ supportRegion K L) :
    parameterCutoff K L (tubeInverse K x).2 = 0 := by
  apply parameterCutoff_zero K hL
  by_contra h
  exact hc ⟨tubeInverse K x, (lt_of_not_ge h).le, tubeInverse_right_inv K hx⟩

/-- The support scale is chosen from actual inverse-tube geometry. -/
theorem exists_supportScale_avoiding (K : Representative) (b : Complement K) :
    ∃ L : ℝ, 4 ≤ L ∧ b ∉ supportRegion K L := by
  obtain ⟨a, ha, _, hb⟩ := exists_small_radialTube_avoiding K b
  let L := max 4 (outerRadius K / a + 1)
  have hL : 4 ≤ L := le_max_left _ _
  have hp : 0 < L := by linarith
  have hr : outerSupportRadius K L ≤ a := by
    apply (div_le_iff₀ hp).mpr
    have hh : outerRadius K / a ≤ L := by
      exact (by linarith : outerRadius K / a ≤ outerRadius K / a + 1).trans (le_max_right _ _)
    have he := (div_le_iff₀ ha).mp hh
    nlinarith
  refine ⟨L, hL, ?_⟩
  rintro ⟨q, hq, hqb⟩
  exact hb ⟨q, hq.trans hr, hqb⟩

section Extension
variable (K : Representative) (L : ℝ) (hL : 4 ≤ L)
  (S : TopologicalSpace.Opens ℝ) (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
  (g : collarSourceOpen (innerRadius K) × S → SU2)

/-- This is a genuine parameter in the same convex interval. -/
def cutParameter (z : E2) (t : S) : S :=
  ⟨parameterCutoff K L z * t.val, by
    change parameterCutoff K L z * t.val ∈ (S : Set ℝ)
    simpa only [smul_eq_mul] using hS.smul_mem_of_zero_mem h0 t.property
      (parameterCutoff_bounds K L z)⟩

theorem cutParameter_contMDiff :
    ContMDiff ((𝓘(ℝ, E2)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : E2 × S => cutParameter K L S hS h0 z.1 z.2) := by
  apply (ContMDiff.subtypeVal_comp_iff S _).mp
  exact ((parameterCutoff_contDiff K L).contMDiff.comp contMDiff_fst).mul
    (contMDiff_subtype_val.comp contMDiff_snd)

@[simp] theorem cutParameter_zero (z : E2) :
    cutParameter K L S hS h0 z ⟨0, h0⟩ = ⟨0, h0⟩ := by
  apply Subtype.ext
  simp [cutParameter]

theorem cutParameter_eq_initial {z : E2} (hz : parameterCutoff K L z = 0) (t : S) :
    cutParameter K L S hS h0 z t = ⟨0, h0⟩ := by
  apply Subtype.ext
  simp [cutParameter, hz]

include hL in
theorem cutParameter_eq_self {z : E2} (hz : ‖z‖ ≤ innerSupportRadius K L) (t : S) :
    cutParameter K L S hS h0 z t = t := by
  apply Subtype.ext
  simp [cutParameter, parameterCutoff_one K hL hz]

/-- The only piecewise operation is gluing the actual identity at birth. -/
def extendRelativeGauge (z : Complement K × S) : SU2 := by
  classical
  exact if hx : z.1 ∈ collarExtensionDomain K then
    g (⟨tubeInverse K z.1, tubeInverse_mem_collarSourceDomain K hx⟩,
      cutParameter K L S hS h0 (tubeInverse K z.1).2 z.2) else 1

theorem extendRelativeGauge_eq_inside {x : Complement K} (hx : x ∈ collarExtensionDomain K) (t : S) :
    extendRelativeGauge K L S hS h0 g (x, t) =
      g (⟨tubeInverse K x, tubeInverse_mem_collarSourceDomain K hx⟩,
        cutParameter K L S hS h0 (tubeInverse K x).2 t) := by
  simp only [extendRelativeGauge, hx, ↓reduceDIte]

include hL in
theorem extendRelativeGauge_eq_one_outside_region
    (hg0 : ∀ x, g (x, ⟨0, h0⟩) = 1) {x : Complement K} (hx : x ∉ supportRegion K L) (t : S) :
    extendRelativeGauge K L S hS h0 g (x, t) = 1 := by
  by_cases hd : x ∈ collarExtensionDomain K
  · rw [extendRelativeGauge_eq_inside K L S hS h0 g hd,
      cutParameter_eq_initial K L S hS h0 (parameterCutoff_zero_outside_region K hL hd.1 hx)]
    exact hg0 _
  · simp only [extendRelativeGauge, hd, ↓reduceDIte]

@[simp] theorem extendRelativeGauge_initial
    (hg0 : ∀ x, g (x, ⟨0, h0⟩) = 1) (x : Complement K) :
    extendRelativeGauge K L S hS h0 g (x, ⟨0, h0⟩) = 1 := by
  by_cases hd : x ∈ collarExtensionDomain K
  · rw [extendRelativeGauge_eq_inside K L S hS h0 g hd, cutParameter_zero]
    exact hg0 _
  · simp only [extendRelativeGauge, hd, ↓reduceDIte]

include hL in
/-- Smoothness is proved locally from the actual tube inverse and identity germ. -/
theorem extendRelativeGauge_contMDiff
    (hg : ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (g z : Matrix2)))
    (hg0 : ∀ x, g (x, ⟨0, h0⟩) = 1) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z => (extendRelativeGauge K L S hS h0 g z : Matrix2)) := by
  intro z
  by_cases hx : z.1 ∈ collarExtensionDomain K
  · let U : TopologicalSpace.Opens (Complement K × S) :=
      ⟨Prod.fst ⁻¹' collarExtensionDomain K,
        (collarExtensionDomain_isOpen K).preimage continuous_fst⟩
    let inverse : U → collarSourceOpen (innerRadius K) :=
      fun w => ⟨tubeInverse K w.val.1, tubeInverse_mem_collarSourceDomain K w.property⟩
    have hfst : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun w : U => w.val.1) := contMDiff_fst.comp contMDiff_subtype_val
    have hiv : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) sourceModel ∞
        (fun w : U => tubeInverse K w.val.1) := by
      intro w
      exact (tubeInverse_contMDiffAt K (p := w.val.1) w.property.1).comp
        (f := fun u : U => u.val.1) w (hfst w)
    have hi : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) sourceModel ∞ inverse :=
      (ContMDiff.subtypeVal_comp_iff (collarSourceOpen (innerRadius K)) _).mp hiv
    have hn : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ∞
        (fun w : U => (tubeInverse K w.val.1).2) :=
      (contMDiff_snd : ContMDiff sourceModel 𝓘(ℝ, E2) ∞ Prod.snd).comp hiv
    have htime : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun w : U => w.val.2) := contMDiff_snd.comp contMDiff_subtype_val
    have ht : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun w : U => cutParameter K L S hS h0 (tubeInverse K w.val.1).2 w.val.2) :=
      (cutParameter_contMDiff K L S hS h0).comp
        (f := fun w : U => ((tubeInverse K w.val.1).2, w.val.2)) (hn.prodMk htime)
    have hf := hg.comp
      (f := fun w : U => (inverse w,
        cutParameter K L S hS h0 (tubeInverse K w.val.1).2 w.val.2)) (hi.prodMk ht)
    have hh : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
        (fun w : U => (extendRelativeGauge K L S hS h0 g w.val : Matrix2))
        ⟨z, hx⟩ := by
      convert hf.contMDiffAt using 1
      funext w
      exact congrArg (fun A : SU2 => (A : Matrix2))
        (extendRelativeGauge_eq_inside K L S hS h0 g w.property w.val.2)
    exact (contMDiffAt_subtype_iff
      (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Matrix2))
      (U := U) (f := fun w => (extendRelativeGauge K L S hS h0 g w : Matrix2))
      (x := ⟨z, hx⟩)).mp hh
  · have hc : z.1 ∉ supportRegion K L := fun h => hx (supportRegion_subset_domain K hL h)
    apply contMDiffAt_const.congr_of_eventuallyEq
    have he : ∀ᶠ w : Complement K × S in 𝓝 z, w.1 ∉ supportRegion K L :=
      continuous_fst.continuousAt.preimage_mem_nhds
        ((supportRegion_isClosed K L).isOpen_compl.mem_nhds hc)
    filter_upwards [he] with w hw
    exact congrArg (fun U : SU2 => (U : Matrix2))
      (extendRelativeGauge_eq_one_outside_region K L hL S hS h0 g hg0 hw w.2)

include hL in
theorem extendRelativeGauge_tube (x : collarSourceOpen (innerRadius K))
    (hx : ‖x.val.2‖ ≤ innerSupportRadius K L) (t : S) :
    extendRelativeGauge K L S hS h0 g (collarTubeMap K x, t) = g (x, t) := by
  have hp : collarTubeMap K x ∈ puncturedTube K :=
    nativeTubeParam_mem_puncturedTube K (collarTubeInclusion K x)
  have hi : tubeInverse K (collarTubeMap K x) = x.val :=
    tubeInverse_nativeTubeParam K (collarTubeInclusion K x)
  have hd : collarTubeMap K x ∈ collarExtensionDomain K := by
    refine ⟨hp, ?_⟩
    change ‖(tubeInverse K (collarTubeMap K x)).2‖ < innerRadius K
    simpa only [hi] using x.property.2
  rw [extendRelativeGauge_eq_inside K L S hS h0 g hd]
  apply congrArg g
  apply Prod.ext
  · exact Subtype.ext hi
  · change cutParameter K L S hS h0 (tubeInverse K (collarTubeMap K x)).2 t = t
    rw [hi]
    exact cutParameter_eq_self K L hL S hS h0 hx t

include hL in
/-- Equality on an entire open collar germ carries the actual native derivative. -/
theorem extendRelativeGauge_tube_germ (t : S) {x : collarSourceOpen (innerRadius K)}
    (hx : ‖x.val.2‖ < innerSupportRadius K L) :
    (fun y => extendRelativeGauge K L S hS h0 g (collarTubeMap K y, t)) =ᶠ[𝓝 x]
      (fun y => g (y, t)) := by
  have hc : Continuous (fun y : collarSourceOpen (innerRadius K) => ‖y.val.2‖) :=
    continuous_norm.comp (continuous_snd.comp continuous_subtype_val)
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hx] with y hy
  exact extendRelativeGauge_tube K L hL S hS h0 g y hy.le t

end Extension

/-- Equality of actual gauge germs gives equality of native gauge transforms. -/
theorem manifoldGaugeTransform_congr_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    (A : TangentMatrixForm I (M := M)) (g h : M → SU2) {x : M}
    (he : g =ᶠ[𝓝 x] h) (v : TangentSpace I x) :
    manifoldGaugeTransform I A g x v = manifoldGaugeTransform I A h x v := by
  have hm : (fun y => (g y : Matrix2)) =ᶠ[𝓝 x] (fun y => (h y : Matrix2)) :=
    he.fun_comp (fun U : SU2 => (U : Matrix2))
  have hv : g x = h x := he.eq_of_nhds
  have hd : mvfderiv I (fun y => (g y : Matrix2)) x =
      mvfderiv I (fun y => (h y : Matrix2)) x := by
    unfold mvfderiv
    rw [hm.mfderiv_eq]
    rw [hm.eq_of_nhds]
    apply ContinuousLinearMap.ext
    intro w
    rfl
  simp only [manifoldGaugeTransform_apply, hv, hd]

/-- An actual open neighborhood of birth contains a smaller convex real
interval. The local gauge is restricted; its original parameter is retained. -/
theorem exists_convex_birthRestriction (m : ℕ) (hm : 2 ≤ m)
    (V : TopologicalSpace.Opens (birthParameterOpen m hm))
    (h0V : birthParameterZero m hm ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (-δ) δ ⊆
      Subtype.val '' (V : Set (birthParameterOpen m hm)) := by
  have ho : IsOpen (Subtype.val '' (V : Set (birthParameterOpen m hm))) :=
    (birthParameterOpen m hm).isOpen.isOpenMap_subtype_val _ V.isOpen
  have hz : (0 : ℝ) ∈ Subtype.val '' (V : Set (birthParameterOpen m hm)) :=
    ⟨birthParameterZero m hm, h0V, rfl⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  refine ⟨δ, hδ, ?_⟩
  intro u hu
  apply hb
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Set.mem_Ioo] using hu

/-- The actual globally flat signed birth family supplies the local gauge.
The global extension is constructed, based at the given point and identity
at birth. Its genuine native pullback has the literal collar normal form.
The two remaining geometric inputs are the original group presentation and
its positive-meridian identification, rather than conclusions about gauges. -/
theorem exists_birth_globalBasedCollarGauge (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
    (hμ : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) = Family.CPresentation.meridian m) :
    ∃ A : birthParameterOpen m hm → TangentMatrixForm (𝓡 3) (M := Complement K),
    ∃ hA : ∀ t x v, A t x v ∈ su2,
    ∃ hreg : ∀ t, ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A t z.proj z.2),
    ∃ hflat : ∀ t x, complementCurvature K (A t) x = 0,
      ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) × birthParameterOpen m hm => A z.2 z.1.proj z.1.2) ∧
      (∀ t, complementFlatHolonomy K (A t) (hA t) (hreg t) (hflat t) b =
        birthComplementRepresentation K b m hm e t) ∧
      ∃ S : TopologicalSpace.Opens ℝ, ∃ h0 : (0 : ℝ) ∈ S,
      ∃ f : S → birthParameterOpen m hm,
      ∃ β : S → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
      ∃ G : Complement K × S → SU2, ∃ R : ℝ,
        0 < R ∧
        (∀ t, (f t).val = t.val) ∧
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f ∧
        f ⟨0, h0⟩ = birthParameterZero m hm ∧
        ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle × S => β z.2 z.1.proj z.1.2) ∧
        ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (G z : Matrix2)) ∧
        (∀ t, G (b, t) = 1) ∧
        (∀ x, G (x, ⟨0, h0⟩) = 1) ∧
        ∀ (t : S) (x : collarSourceOpen (innerRadius K)), ‖x.val.2‖ < R →
          ∀ v : TangentSpace sourceModel x,
          manifoldPullback sourceModel (𝓡 3)
            (manifoldGaugeTransform (𝓡 3) (A (f t)) (fun y => G (y, t))) (collarTubeMap K) x v =
            manifoldPullback sourceModel sourceModel
              (sourceReferenceForm K (birthPhaseAngle m t.val / (2 * Real.pi)))
              (fun y : collarSourceOpen (innerRadius K) => y.val) x v +
            β t (collarClock (innerRadius K) x)
              (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x v) • H := by
  obtain ⟨A, hA, hreg, hflat, hjoint, hhol, V, h0V, β0, βV, gV,
    hβ0, hβV, hβV0, hgv, hgv0, hnormal⟩ :=
    exists_birth_nativeCollarFamily K b p m hm e hμ
  obtain ⟨δ, hδ, hδV⟩ := exists_convex_birthRestriction m hm V h0V
  let S : TopologicalSpace.Opens ℝ := ⟨Ioo (-δ) δ, isOpen_Ioo⟩
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith, hδ⟩
  have hS : Convex ℝ (S : Set ℝ) := convex_Ioo _ _
  have hmem : ∀ t : S, ∃ v : birthParameterOpen m hm, v ∈ V ∧ v.val = t.val := by
    intro t
    exact hδV t.property
  let q : S → V := fun t => ⟨(hmem t).choose, (hmem t).choose_spec.1⟩
  have hqval : ∀ t, (q t).val.val = t.val := fun t => (hmem t).choose_spec.2
  have hq0 : q ⟨0, h0⟩ = ⟨birthParameterZero m hm, h0V⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    exact hqval _
  have hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ q := by
    apply (ContMDiff.subtypeVal_comp_iff V _).mp
    apply (ContMDiff.subtypeVal_comp_iff (birthParameterOpen m hm) _).mp
    have he : (fun t : S => (q t).val.val) = Subtype.val := funext hqval
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : S => (q t).val.val)
    rw [he]
    exact contMDiff_subtype_val
  let f : S → birthParameterOpen m hm := fun t => (q t).val
  let β : S → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ := fun t => βV (q t)
  let g : collarSourceOpen (innerRadius K) × S → SU2 := fun z => gV (z.1, q z.2)
  have hg : ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (g z : Matrix2)) :=
    hgv.comp (contMDiff_fst.prodMk (hq.comp contMDiff_snd))
  have hg0 : ∀ x, g (x, ⟨0, h0⟩) = 1 := by
    intro x
    dsimp [g]
    rw [hq0]
    exact hgv0 x
  obtain ⟨L, hL, hb⟩ := exists_supportScale_avoiding K b
  let G := extendRelativeGauge K L S hS h0 g
  have hG := extendRelativeGauge_contMDiff K L hL S hS h0 g hg hg0
  let R := innerSupportRadius K L
  refine ⟨A, hA, hreg, hflat, hjoint, hhol, S, h0, f, β, G, R,
    innerSupportRadius_pos K hL, hqval,
    contMDiff_subtype_val.comp hq, ?_, ?_, hG, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val hq0
  · exact hβV.comp (contMDiff_fst.prodMk (hq.comp contMDiff_snd))
  · intro t
    exact extendRelativeGauge_eq_one_outside_region K L hL S hS h0 g hg0 hb t
  · exact extendRelativeGauge_initial K L S hS h0 g hg0
  · intro t x hx v
    have hGt : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun y => (G (y, t) : Matrix2)) :=
      hG.comp (contMDiff_id.prodMk contMDiff_const)
    rw [manifoldGaugeTransform_pullback sourceModel (𝓡 3) _ _ _
      (hGt _ |>.mdifferentiableAt (by simp))
      ((collarTubeMap_contMDiff K x).mdifferentiableAt (by simp))]
    dsimp only [Function.comp_def, G]
    rw [manifoldGaugeTransform_congr_germ sourceModel _ _ _
      (extendRelativeGauge_tube_germ K L hL S hS h0 g t hx)]
    have hxe : ‖x.val.2‖ < collarExtensionInnerRadius K :=
      hx.trans_le (innerSupportRadius_le_extension K hL)
    simpa only [f, β, g, hqval] using hnormal (q t) x hxe v

/-- Ordinary native gauge covariance proves actual flatness of each globally
normalized member. Flatness of the original member is retained explicitly. -/
theorem globalNormalizedMember_flat (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (G : Complement K → SU2)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (G x : Matrix2)))
    (x : Complement K) : complementCurvature K (manifoldGaugeTransform (𝓡 3) A G) x = 0 :=
  (complementCurvature_manifoldGaugeTransform_eq_zero_iff K A hA hreg G hG x).mpr (hflat x)

/-- Because the actual global extension is based, its ordinary recovered
representation is equal, including central values, with no conjugation. -/
theorem globalNormalizedMember_holonomy (K : Representative) (b : Complement K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (G : Complement K → SU2)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (G x : Matrix2)))
    (hbase : G b = 1) :
    complementFlatHolonomy K (manifoldGaugeTransform (𝓡 3) A G)
      (fun x v => manifoldGaugeTransform_mem_su2 (𝓡 3) A G x v (hA x v)
        ((hG x).mdifferentiableAt (by simp)))
      (manifoldGaugeTransform_contMDiff (𝓡 3) A G hreg hG)
      (globalNormalizedMember_flat K A hA hreg hflat G hG) b =
    complementFlatHolonomy K A hA hreg hflat b := by
  exact (complementFlatHolonomy_basedGauge K A hA hreg hflat _
    (fun x v => manifoldGaugeTransform_mem_su2 (𝓡 3) A G x v (hA x v)
      ((hG x).mdifferentiableAt (by simp)))
    (manifoldGaugeTransform_contMDiff (𝓡 3) A G hreg hG)
    (globalNormalizedMember_flat K A hA hreg hflat G hG)
    G (hG.mdifferentiable (by simp)) rfl b hbase).symm

end KnotHolonomy.Handoff20261011.BirthGlobalGauge
