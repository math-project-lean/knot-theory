import KnotHolonomy.ProofExecution20261113.OriginalGaussNormalCircleInputsFromItsOwnClock
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped Topology InnerProductSpace ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Unknotting.SphereChart (euclideanCoordinates)
open KnotHolonomy.Dots.Development.SphereIntegration
  (rotatedChart rotatedChartInverse rotatedChart_right_inv rotatedChartInverse_contMDiffAt)

local notation "E" => EuclideanSpace ℝ (Fin 3)

namespace KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartLocallyExactNotGlobally

open scoped BigOperators
open ContinuousLinearMap
open KnotHolonomy.ProofExecution20261113.OriginalGaussNormalCircleInputsFromItsOwnClock
  (actual_representative_has_a_small_native_normal_circle_with_positive_period)

local notation "C" => E →L[ℝ] ℝ
local notation "T" => (2*Real.pi)
local notation "I" => Icc (0 : ℝ) T

private abbrev endNorm : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
private abbrev covNorm : NormedAddCommGroup C := inferInstance
private abbrev covSpace : NormedSpace ℝ C := inferInstance
attribute [local instance] endNorm covNorm covSpace
private abbrev bilNorm : NormedAddCommGroup (E →L[ℝ] C) := inferInstance
private abbrev bilSpace : NormedSpace ℝ (E →L[ℝ] C) := inferInstance
attribute [local instance] bilNorm bilSpace
private abbrev triNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] C) := inferInstance
attribute [local instance] triNorm

private def term (i j k : Fin 3) : E →L[ℝ] E →L[ℝ] C :=
  (EuclideanSpace.proj i).smulRight ((EuclideanSpace.proj j).smulRight (EuclideanSpace.proj k))

private def triple : E →L[ℝ] E →L[ℝ] C :=
  term 0 1 2 - term 0 2 1 - term 1 0 2 + term 1 2 0 + term 2 0 1 - term 2 1 0

private theorem triple_coords (a b c : E) :
    triple a b c =
      a 0*b 1*c 2 - a 0*b 2*c 1 - a 1*b 0*c 2 +
      a 1*b 2*c 0 + a 2*b 0*c 1 - a 2*b 1*c 0 := by
  simp [triple, term, mul_assoc, smul_eq_mul]

private theorem triple_det (a b c : E) :
    triple a b c = Matrix.det (fun i j : Fin 3 => ![a j,b j,c j] i) := by
  rw [triple_coords, Matrix.det_fin_three]
  simp

private def rad (y : E) : E := (‖y‖⁻¹)^3 • y

private def dRad (y : E) : E →L[ℝ] E :=
  (‖y‖⁻¹)^3 • ContinuousLinearMap.id ℝ E -
    (3*(‖y‖⁻¹)^5) • (innerSL ℝ y).smulRight y

private theorem rad_hasFDerivAt (y : E) (hy : y ≠ 0) : HasFDerivAt rad (dRad y) y := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have h0 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp_rw [Real.sqrt_sq (norm_nonneg _)] at h0
  have hN : HasFDerivAt (fun z : E => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    apply h0.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_apply, smul_eq_mul, two_smul]
    field_simp [hn]
    ring
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt y hN
  have hPower : HasFDerivAt (fun z : E => (‖z‖⁻¹)^3)
      (-(3*(‖y‖⁻¹)^5) • innerSL ℝ y) y := by
    apply (hi.pow 3).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_apply,smul_eq_mul,nsmul_eq_mul]
    field_simp [hn]
  have hp := hPower.smul (hasFDerivAt_id y)
  change HasFDerivAt rad _ y at hp
  refine hp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [dRad, sub_eq_add_neg, smul_smul, smul_eq_mul]

private def e (i : Fin 3) : E := EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem coordinate_image (D : E →L[ℝ] E) (w : E) (i : Fin 3) :
    D w i = ∑ j : Fin 3, w j * D (e j) i := by
  have hw : (∑ j : Fin 3, w j • e j) = w :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  let P : E →L[ℝ] ℝ := (EuclideanSpace.proj i).comp D
  change P w = _
  conv_lhs => rw [← hw]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

private theorem dRad_trace (y : E) (hy : y ≠ 0) :
    ∑ i : Fin 3, dRad y (e i) i = 0 := by
  have hk (i : Fin 3) :
      dRad y (e i) i = (‖y‖⁻¹)^3 - (3*(‖y‖⁻¹)^5) * (y i)^2 := by
    simp [dRad,e,sq,mul_assoc,EuclideanSpace.inner_single_right]
  simp_rw [hk,Finset.sum_sub_distrib,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have hny := norm_ne_zero_iff.mpr hy
  field_simp
  ring

private theorem trace_det (D : E →L[ℝ] E) (a u v : E) :
    triple (D u) a v - triple (D v) a u =
      (∑ i : Fin 3, D (e i) i) * triple u a v + triple (D a) u v := by
  simp only [triple_coords]
  simp_rw [coordinate_image D u,coordinate_image D v,coordinate_image D a,Fin.sum_univ_three]
  ring

private def kernel (c : ℝ → E) (x : E) (s : ℝ) : C :=
  triple (rad (c s-x)) (deriv c s)

private def dk (c : ℝ → E) (x : E) (s : ℝ) : E →L[ℝ] C :=
  (triple.flip (deriv c s)).comp (-dRad (c s-x))

private def form (c : ℝ → E) (x : E) : C :=
  (4*Real.pi)⁻¹ • ∫ s in I, kernel c x s

private def away (c : ℝ → E) : Set E := (range c)ᶜ

private theorem diff_kernel (c : ℝ → E) {x : E} (hx : x ∈ away c) (s : ℝ) :
    HasFDerivAt (fun y => kernel c y s) (dk c x s) x := by
  have hne : c s-x ≠ 0 := sub_ne_zero.mpr (fun h => hx ⟨s,h⟩)
  have h := (rad_hasFDerivAt _ hne).comp x ((hasFDerivAt_id x).const_sub (c s))
  have H := (triple.flip (deriv c s)).hasFDerivAt.comp x h
  change HasFDerivAt (fun y => kernel c y s) _ x at H
  apply H.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  simp [dk]

private theorem kernel_continuous (c : ℝ → E) (hc : ContDiff ℝ 1 c) :
    ContinuousOn (fun z : E × ℝ => kernel c z.1 z.2) (away c ×ˢ univ) ∧
    ContinuousOn (fun z : E × ℝ => dk c z.1 z.2) (away c ×ˢ univ) := by
  let U := away c ×ˢ (univ : Set ℝ)
  let b : E × ℝ → E := fun z => c z.2 - z.1
  have hb : Continuous b := (hc.continuous.comp continuous_snd).sub continuous_fst
  have hn : ContinuousOn (fun z => ‖b z‖⁻¹) U :=
    hb.norm.continuousOn.inv₀ (fun z hz => norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (fun h => hz.1 ⟨z.2,h⟩)))
  have hvel := hc.continuous_deriv_one.comp (continuous_snd : Continuous (Prod.snd : E × ℝ → ℝ))
  have hra : ContinuousOn (fun z => rad (b z)) U := (hn.pow 3).smul hb.continuousOn
  have hrank : Continuous (fun z => (innerSL ℝ (b z)).smulRight (b z)) := by
    have hEq : (fun z => (innerSL ℝ (b z)).smulRight (b z)) =
        fun z => smulRightL ℝ E E (innerSL ℝ (b z)) (b z) := by
      funext z
      apply ContinuousLinearMap.ext
      intro w
      simp only [ContinuousLinearMap.smulRightL_apply_apply,ContinuousLinearMap.smulRight_apply]
    rw [hEq]
    exact ((smulRightL ℝ E E).continuous.comp ((innerSL ℝ).continuous.comp hb)).clm_apply hb
  have hd : ContinuousOn (fun z => dRad (b z)) U :=
    ((hn.pow 3).smul continuous_const.continuousOn).sub
      ((continuous_const.continuousOn.mul (hn.pow 5)).smul hrank.continuousOn)
  refine ⟨(triple.continuous.comp_continuousOn hra).clm_apply hvel.continuousOn, ?_⟩
  exact (triple.flip.continuous.comp hvel).continuousOn.clm_comp hd.neg

private theorem time_section {F : Type} [TopologicalSpace F] {c : ℝ → E}
    {g : E × ℝ → F} (hg : ContinuousOn g (away c ×ˢ (univ : Set ℝ)))
    {x : E} (hx : x ∈ away c) :
    Continuous (fun s : ℝ => g (x,s)) :=
  continuousOn_univ.mp (hg.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun s _ => ⟨hx,mem_univ s⟩))

private theorem form_hasFDerivAt (c : ℝ → E) (hc : ContDiff ℝ 1 c)
    (ho : IsOpen (away c)) (x : E) (hx : x ∈ away c) :
    HasFDerivAt (form c) ((4*Real.pi)⁻¹ • ∫ s in I, dk c x s) x := by
  obtain ⟨r,hr,hrs⟩ := Metric.isOpen_iff.mp ho x hx
  let B := Metric.ball x (r/2)
  let Q := Metric.closedBall x (r/2) ×ˢ I
  let μ : Measure ℝ := volume.restrict I
  have hb : B ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hr)
  have hclosed : Metric.closedBall x (r/2) ⊆ away c := by
    intro y hy
    exact hrs (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr)))
  have hQ : Q ⊆ away c ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨hclosed hz.1,mem_univ z.2⟩
  have hcK := kernel_continuous c hc
  have hDb : IsCompact Q := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨M,hM⟩ := hDb.bddAbove_image (hcK.2.mono hQ).norm
  have hI : ∀ᵐ s ∂μ, s ∈ I := ae_restrict_mem measurableSet_Icc
  have hb' (y : E) (hy : y ∈ B) : y ∈ away c :=
    hclosed (Metric.ball_subset_closedBall hy)
  have h0 : Integrable (kernel c x) μ :=
    (time_section hcK.1 hx).continuousOn.integrableOn_compact isCompact_Icc
  have h1 : AEStronglyMeasurable (dk c x) μ :=
    (time_section hcK.2 hx).aestronglyMeasurable
  have hBound : Integrable (fun _ : ℝ => M) μ := by
    dsimp only [μ]
    exact integrable_const _
  have hder : HasFDerivAt (fun y => ∫ s, kernel c y s ∂μ) (∫ s, dk c x s ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y s => kernel c y s) (F' := fun y s => dk c y s)
      (bound := fun _ => M) hb
      (Filter.mem_of_superset hb fun y hy => (time_section hcK.1 (hb' y hy)).aestronglyMeasurable)
      h0 h1
      (hI.mono fun s hs y hy => hM ⟨(y,s),⟨Metric.ball_subset_closedBall hy,hs⟩,rfl⟩)
      hBound (hI.mono fun s _ y hy => diff_kernel c (hb' y hy) s)
  exact hder.const_smul ((4*Real.pi)⁻¹ : ℝ)

private theorem literal_form (c : ℝ → E) (hc : ContDiff ℝ 1 c) {x : E}
    (hx : x ∈ away c) (v : E) :
    form c x v = (4*Real.pi)⁻¹ * ∫ s in I,
      (‖c s-x‖⁻¹)^3 * Matrix.det (fun i j : Fin 3 => ![(c s-x) j,deriv c s j,v j] i) := by
  have hInt : IntegrableOn (kernel c x) I volume :=
    (time_section (kernel_continuous c hc).1 hx).continuousOn.integrableOn_compact isCompact_Icc
  rw [form, smul_apply, smul_eq_mul, ContinuousLinearMap.integral_apply hInt]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with s
  change triple ((‖c s-x‖⁻¹)^3 • (c s-x)) (deriv c s) v = _
  rw [map_smul,smul_apply,smul_apply,smul_eq_mul,triple_det]

private theorem form_closed (c : ℝ → E) (hc : ContDiff ℝ 1 c)
    (hper : c T = c 0) (ho : IsOpen (away c)) (x : E) (hx : x ∈ away c) :
    DifferentiableAt ℝ (form c) x ∧
      ∀ u v : E, fderiv ℝ (form c) x u v = fderiv ℝ (form c) x v u := by
  have hF := form_hasFDerivAt c hc ho x hx
  refine ⟨hF.differentiableAt, ?_⟩
  intro u v
  let H : ℝ → ℝ := fun s => triple (rad (c s-x)) u v
  let H' : ℝ → ℝ := fun s => triple (dRad (c s-x) (deriv c s)) u v
  have hH (s : ℝ) : HasDerivAt H (H' s) s := by
    have hne : c s-x ≠ 0 := sub_ne_zero.mpr (fun he => hx ⟨s,he⟩)
    let D : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp (triple.flip u)
    have hc' : HasDerivAt (fun t : ℝ => c t-x) (deriv c s) s :=
      (hc.differentiable_one s).hasDerivAt.sub_const x
    have hv := rad_hasFDerivAt (c s-x) hne
    have hR := (hv.comp s hc'.hasFDerivAt).hasDerivAt
    change HasDerivAt (fun t : ℝ => rad (c t-x))
      (dRad (c s-x) ((ContinuousLinearMap.toSpanSingleton ℝ (deriv c s)) 1)) s at hR
    rw [ContinuousLinearMap.toSpanSingleton_apply_one] at hR
    exact D.hasFDerivAt.comp_hasDerivAt s hR
  have hdk : Continuous (dk c x) := time_section (kernel_continuous c hc).2 hx
  let eval₂ (a b : E) : (E →L[ℝ] C) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ C a)
  have hC (a b : E) : Continuous (fun s => dk c x s a b) :=
    (eval₂ a b).continuous.comp hdk
  have hTerm (s : ℝ) : dk c x s u v - dk c x s v u = -H' s := by
    have ht := trace_det (dRad (c s-x)) (deriv c s) u v
    rw [dRad_trace _ (sub_ne_zero.mpr (fun he => hx ⟨s,he⟩)),zero_mul,zero_add] at ht
    simp only [dk,ContinuousLinearMap.comp_apply,neg_apply,flip_apply,map_neg,H']
    linarith
  have hH' : Continuous H' := by
    have he : H' = fun t => dk c x t v u - dk c x t u v := by
      funext t
      linarith [hTerm t]
    rw [he]
    exact (hC v u).sub (hC u v)
  have hz : (∫ s in I, H' s) = 0 := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hH s) (hH'.intervalIntegrable 0 T)
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,← integral_Icc_eq_integral_Ioc] at hh
    simpa only [H,hper,sub_self] using hh
  have hInt (a b : E) : IntegrableOn (fun s => dk c x s a b) I volume :=
    (hC a b).continuousOn.integrableOn_compact isCompact_Icc
  have heq : (∫ s in I, dk c x s u v) = ∫ s in I, dk c x s v u := by
    apply sub_eq_zero.mp
    rw [← integral_sub (hInt u v) (hInt v u)]
    simp_rw [hTerm, integral_neg, hz, neg_zero]
  have hDI : IntegrableOn (dk c x) I volume :=
    hdk.continuousOn.integrableOn_compact isCompact_Icc
  have hEval (a b : E) : (∫ s in I, dk c x s) a b = ∫ s in I, dk c x s a b :=
    ((eval₂ a b).integral_comp_comm hDI).symm
  rw [hF.fderiv]
  simp only [smul_apply,hEval,heq]

private def readPole (p x : S3) : E := euclideanCoordinates (rotatedChartInverse p x)

private theorem pole_smooth (p : S3) (J : Circle → S3)
    (hJ : ContMDiff (𝓡 1) (𝓡 3) ∞ J) (hp : ∀ z, J z ≠ p) :
    ContDiff ℝ ∞ (fun s => readPole p (J (Circle.exp s))) := by
  let f : Circle → E := fun z => readPole p (J z)
  have h : ContMDiff (𝓡 1) 𝓘(ℝ,E) ∞ f := by
    intro z
    exact euclideanCoordinates.contDiff.contMDiff.contMDiffAt.comp z
      ((rotatedChartInverse_contMDiffAt p (J z) (hp z)).comp z (hJ z))
  exact (h.comp contMDiff_circleExp).contDiff

private theorem knot_away_open (K : Representative) (p : S3) (hk : ∀ z, K z ≠ p) :
    IsOpen (away (fun s => readPole p (K (Circle.exp s)))) := by
  let k : Circle → E := fun z => readPole p (K z)
  have hkc : Continuous k := by
    refine continuous_iff_continuousAt.mpr (fun z => ?_)
    exact euclideanCoordinates.continuous.continuousAt.comp
      ((rotatedChartInverse_contMDiffAt p (K z) (hk z)).continuousAt.comp K.contMDiff.continuous.continuousAt)
  have hEq : range (fun s => readPole p (K (Circle.exp s))) = range k := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨Circle.exp s,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨s,rfl⟩ := Circle.exp_surjective z
      exact ⟨s,rfl⟩
  unfold away
  rw [hEq]
  exact (isCompact_range hkc).isClosed.isOpen_compl

private theorem period_is_rectangle (c d : ℝ → E) (hc : ContDiff ℝ 1 c) (hd : ContDiff ℝ 1 d)
    (hsub : range d ⊆ away c) :
    (∫ t in I, form c (d t) (deriv d t)) =
      (4*Real.pi)⁻¹ * ∫ q : ℝ × ℝ in I ×ˢ I,
        (‖d q.2-c q.1‖⁻¹)^3 * Matrix.det (fun i j : Fin 3 =>
          ![(c q.1-d q.2) j,deriv c q.1 j,deriv d q.2 j] i) := by
  let g : ℝ × ℝ → ℝ := fun q => kernel c (d q.2) q.1 (deriv d q.2)
  have hφ : Continuous (fun q : ℝ × ℝ => (d q.2,q.1)) :=
    (hd.continuous.comp continuous_snd).prodMk continuous_fst
  have hg : Continuous g := continuousOn_univ.mp
    (((kernel_continuous c hc).1.comp hφ.continuousOn
      (fun q _ => ⟨hsub ⟨q.2,rfl⟩, mem_univ q.1⟩)).clm_apply
        (hd.continuous_deriv_one.comp continuous_snd).continuousOn)
  have hI : IntegrableOn g (I ×ˢ I) volume :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hIP : Integrable g ((volume.restrict I).prod (volume.restrict I)) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod,IntegrableOn] using hI
  have hFub : (∫ q in I ×ˢ I,g q) = ∫ t in I,∫ s in I,g (s,t) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using integral_prod_symm g hIP
  have he (t : ℝ) : form c (d t) (deriv d t) =
      (4*Real.pi)⁻¹ * ∫ s in I, g (s,t) := by
    have hKi : IntegrableOn (kernel c (d t)) I volume :=
      (time_section (kernel_continuous c hc).1 (hsub ⟨t,rfl⟩)).continuousOn.integrableOn_compact
        isCompact_Icc
    rw [form,smul_apply,smul_eq_mul,ContinuousLinearMap.integral_apply hKi]
  simp_rw [he]
  rw [integral_const_mul,← hFub]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with q
  have hn : ‖c q.1-d q.2‖ = ‖d q.2-c q.1‖ := norm_sub_rev _ _
  simp only [g,kernel,rad,map_smul,smul_apply,smul_eq_mul,hn,triple_det]

private theorem primitive_period_zero (α : E → C) {V : Set E}
    (hα : ∀ x ∈ V, DifferentiableAt ℝ α x) (d : ℝ → E) (hd : ContDiff ℝ 1 d)
    (hs : range d ⊆ V) (hperiod : d T = d 0) (f : E → ℝ)
    (hf : ∀ x ∈ V, HasFDerivAt f (α x) x) :
    (∫ t in I, α (d t) (deriv d t)) = 0 := by
  have hc : Continuous (fun t => α (d t)) := continuous_iff_continuousAt.mpr fun t =>
    (hα (d t) (hs ⟨t,rfl⟩)).continuousAt.comp hd.continuous.continuousAt
  have hi := (hc.clm_apply hd.continuous_deriv_one).intervalIntegrable (μ := volume) 0 T
  have hder (t : ℝ) : HasDerivAt (fun t => f (d t)) (α (d t) (deriv d t)) t :=
    (hf (d t) (hs ⟨t,rfl⟩)).comp_hasDerivAt t ((hd.differentiable_one t).hasDerivAt)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hi
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,← integral_Icc_eq_integral_Ioc] at hh
  simpa only [hperiod,sub_self] using hh

/-- The normalized covector of the actual pole clock is exact on every
disjoint open ball, but its own calibrated normal circles obstruct a global primitive. -/
theorem actual_pole_biot_savart_form_locally_exact_not_globally :
  ∀ (K : Representative) (p : S3) (_hK : ∀ z : Circle, K z ≠ p),
    let c : ℝ → E := fun s => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))
    let U : Set E := (range c)ᶜ
    ∃ α : E → E →L[ℝ] ℝ,
      IsOpen U ∧
      (∀ x ∈ U, ∀ v : E, α x v =
        (4*Real.pi)⁻¹ * ∫ s in Icc 0 (2*Real.pi),
          (‖c s-x‖⁻¹)^3 * Matrix.det (fun i j : Fin 3 => ![(c s-x) j,deriv c s j,v j] i)) ∧
      (∀ x ∈ U, DifferentiableAt ℝ α x ∧
        ∀ u v : E, fderiv ℝ α x u v = fderiv ℝ α x v u) ∧
      (∀ (a : E) (ρ : ℝ), Metric.ball a ρ ⊆ U →
        ∃ f : E → ℝ, ∀ x ∈ Metric.ball a ρ, HasFDerivAt f (α x) x) ∧
      (¬ ∃ f : E → ℝ, ∀ x ∈ U, HasFDerivAt f (α x) x) ∧
      ∃ u v : E, ∃ R : ℝ, 0 < R ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫_ℝ = 0 ∧
        ⟪deriv c 0,u⟫_ℝ = 0 ∧ ⟪deriv c 0,v⟫_ℝ = 0 ∧ deriv c 0 ≠ 0 ∧
        ∀ r ∈ Ioo 0 R,
          let J : Circle → S3 := fun z => rotatedChart p (euclideanCoordinates.symm
            (c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)))
          let d : ℝ → E := fun t => euclideanCoordinates (rotatedChartInverse p (J (Circle.exp t)))
          ContMDiff (𝓡 1) (𝓡 3) ∞ J ∧ Injective J ∧ (∀ z, J z ≠ p) ∧
          Disjoint (range K) (range J) ∧ ContDiff ℝ 1 d ∧ d (2*Real.pi) = d 0 ∧
          range d ⊆ U ∧ 1/54 ≤ ∫ t in Icc 0 (2*Real.pi), α (d t) (deriv d t) := by
  intro K p hK
  let c : ℝ → E := fun s => readPole p (K (Circle.exp s))
  let U := away c
  have hc : ContDiff ℝ 1 c := (pole_smooth p K K.contMDiff hK).of_le (by simp)
  have hp : c T = c 0 := by simp [c, readPole]
  have ho : IsOpen U := knot_away_open K p hK
  have hcl := form_closed c hc hp ho
  obtain ⟨u,v,R,hR,hu,hv,huv,htu,htv,hreg,hsmall⟩ :=
    actual_representative_has_a_small_native_normal_circle_with_positive_period K p hK
  have hcircles (r : ℝ) (hr : r ∈ Ioo 0 R) :
      let J : Circle → S3 := fun z => rotatedChart p (euclideanCoordinates.symm
        (c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)))
      let d : ℝ → E := fun t => readPole p (J (Circle.exp t))
      ContMDiff (𝓡 1) (𝓡 3) ∞ J ∧ Injective J ∧ (∀ z, J z ≠ p) ∧
        Disjoint (range K) (range J) ∧ ContDiff ℝ 1 d ∧ d T = d 0 ∧
        range d ⊆ U ∧ 1/54 ≤ ∫ t in I, form c (d t) (deriv d t) := by
    dsimp only
    let J : Circle → S3 := fun z => rotatedChart p (euclideanCoordinates.symm
      (c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)))
    let d : ℝ → E := fun t => readPole p (J (Circle.exp t))
    obtain ⟨hJ,hJinj,hJp,hdis,hpos⟩ := hsmall r hr
    have hd : ContDiff ℝ 1 d := (pole_smooth p J hJ hJp).of_le (by simp)
    have hdper : d T = d 0 := by simp [d]
    have hsub : range d ⊆ U := by
      rintro x ⟨t,rfl⟩ ⟨s,hs⟩
      have hh := congrArg (fun x : E => rotatedChart p (euclideanCoordinates.symm x)) hs
      have hkJ : K (Circle.exp s) = J (Circle.exp t) := by
        change rotatedChart p (euclideanCoordinates.symm (readPole p (K (Circle.exp s)))) =
          rotatedChart p (euclideanCoordinates.symm (readPole p (J (Circle.exp t)))) at hh
        simp only [readPole,ContinuousLinearEquiv.symm_apply_apply] at hh
        rwa [rotatedChart_right_inv p (K (Circle.exp s)) (hK (Circle.exp s)),
          rotatedChart_right_inv p (J (Circle.exp t)) (hJp (Circle.exp t))] at hh
      exact Set.disjoint_left.mp hdis ⟨Circle.exp s,hkJ⟩ ⟨Circle.exp t,rfl⟩
    refine ⟨hJ,hJinj,hJp,hdis,hd,hdper,hsub,?_⟩
    rw [period_is_rectangle c d hc hd hsub]
    exact hpos
  refine ⟨form c,ho,fun x hx v => literal_form c hc hx v,hcl,?_,?_,
    u,v,R,hR,hu,hv,huv,htu,htv,hreg,hcircles⟩
  · intro a ρ hρ
    refine (convex_ball a ρ).exists_forall_hasFDerivAt_of_fderiv_symmetric Metric.isOpen_ball
      (fun x hx => ((hcl x (hρ hx)).1).differentiableWithinAt) ?_
    exact fun x hx => (hcl x (hρ hx)).2
  · rintro ⟨f,hf⟩
    have hr : R/2 ∈ Ioo 0 R := ⟨half_pos hR,half_lt_self hR⟩
    obtain ⟨_,_,_,_,hd,hp',hsub,hpos⟩ := hcircles (R/2) hr
    rw [primitive_period_zero (form c) (fun x hx => (hcl x hx).1) _ hd hsub hp' f hf] at hpos
    norm_num at hpos

end KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartLocallyExactNotGlobally
