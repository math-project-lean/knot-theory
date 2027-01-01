import KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths

/-! Actual coordinate velocity and angular form of the original positive meridian. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDNormalConventions ASDGeometry
namespace KnotHolonomy.ContractRevision20261025.NativeNormalMeridianTangent
open NativeNormalMeridianPaths

def coordinateVelocity (r t : ℝ) : Model 4 :=
  (-r * Real.sin t) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
    (r * Real.cos t) • EuclideanSpace.basisFun (Fin 4) ℝ 3

theorem velocity_two (r t : ℝ) : coordinateVelocity r t 2 = -r * Real.sin t := by
  simp [coordinateVelocity, EuclideanSpace.basisFun_apply]

theorem velocity_three (r t : ℝ) : coordinateVelocity r t 3 = r * Real.cos t := by
  simp [coordinateVelocity, EuclideanSpace.basisFun_apply]

theorem velocity_base (r t : ℝ) : baseCoordinates (coordinateVelocity r t) = 0 := by
  rw [base_formula]
  simp [coordinateVelocity,EuclideanSpace.basisFun_apply]

theorem radius_coordinates (x : Model 2) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    normalRadius (nativeMeridianCoordinates x r t) = r := by
  unfold normalRadius
  rw [coordinate_two,coordinate_three]
  have he : (r * Real.cos t)^2 + (r * Real.sin t)^2 = r^2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg hr]

theorem angular_velocity (x : Model 2) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    angularCoefficient (nativeMeridianCoordinates x r t) (coordinateVelocity r t) = 1 := by
  unfold angularCoefficient
  rw [coordinate_two,coordinate_three,velocity_two,velocity_three]
  have he : (r * Real.cos t)^2 + (r * Real.sin t)^2 = r^2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [he]
  apply (div_eq_iff (pow_ne_zero 2 hr.ne')).mpr
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem coordinates_hasDerivAt (x : Model 2) (r t : ℝ) :
    HasDerivAt (nativeMeridianCoordinates x r) (coordinateVelocity r t) t := by
  change HasDerivAt (fun y : ℝ => axisCoordinates x +
    (r * Real.cos y) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
    (r * Real.sin y) • EuclideanSpace.basisFun (Fin 4) ℝ 3) _ t
  have hc := ((Real.hasDerivAt_cos t).const_mul r).smul_const
    (EuclideanSpace.basisFun (Fin 4) ℝ 2)
  have hs := ((Real.hasDerivAt_sin t).const_mul r).smul_const
    (EuclideanSpace.basisFun (Fin 4) ℝ 3)
  convert! ((hasDerivAt_const t (axisCoordinates x)).add hc).add hs using 1 <;>
    first | rfl | simp only [coordinateVelocity,mul_neg,neg_mul,zero_add]

theorem coordinates_mfderiv (x : Model 2) (r t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) (nativeMeridianCoordinates x r) t 1 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (nativeMeridianCoordinates x r t)).symm
        (coordinateVelocity r t) := by
  rw [mfderiv_eq_fderiv, (coordinates_hasDerivAt x r t).hasFDerivAt.fderiv]
  change (1 : ℝ) •
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (nativeMeridianCoordinates x r t)).symm
      (coordinateVelocity r t) = _
  exact one_smul ℝ _

theorem coordinates_zero (x : Model 2) (t : ℝ) :
    nativeMeridianCoordinates x 0 t = axisCoordinates x := by
  rw [coordinates_formula]
  simp only [zero_mul,zero_smul,add_zero]

theorem velocity_smul (r t : ℝ) : coordinateVelocity r t = r • coordinateVelocity 1 t := by
  simp only [coordinateVelocity,smul_add,smul_smul,one_mul,neg_one_mul]
  congr 1
  congr 1
  ring

theorem coordinates_joint_smooth (x : Model 2) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => nativeMeridianCoordinates x z.1 z.2) := by
  change ContDiff ℝ ∞ (fun z : ℝ × ℝ => axisCoordinates x +
    (z.1 * Real.cos z.2) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
    (z.1 * Real.sin z.2) • EuclideanSpace.basisFun (Fin 4) ℝ 3)
  fun_prop

theorem velocity_joint_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => coordinateVelocity z.1 z.2) := by
  change ContDiff ℝ ∞ (fun z : ℝ × ℝ =>
    (-z.1 * Real.sin z.2) • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
    (z.1 * Real.cos z.2) • EuclideanSpace.basisFun (Fin 4) ℝ 3)
  fun_prop

/-- A single radius works for the whole literal circle, including the axis
at radius zero. The compact parameter rectangle is therefore genuine. -/
theorem coordinates_small_radius (x : Model 2) (U : Set (Model 4)) (hU : IsOpen U)
    (hx : axisCoordinates x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, |r| ≤ R → ∀ t : ℝ,
      nativeMeridianCoordinates x r t ∈ U := by
  obtain ⟨epsilon,hepsilon,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let N : ℝ := ‖EuclideanSpace.basisFun (Fin 4) ℝ 2‖ +
    ‖EuclideanSpace.basisFun (Fin 4) ℝ 3‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hN1 : 0 < N + 1 := by linarith
  let R := epsilon / (2 * (N + 1))
  have hR : 0 < R := div_pos hepsilon (mul_pos (by norm_num) hN1)
  have hRE : R * (2 * (N + 1)) = epsilon := div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) hN1))
  refine ⟨R,hR,?_⟩
  intro r hr t
  apply hball
  change ‖nativeMeridianCoordinates x r t - axisCoordinates x‖ < epsilon
  have hb := displacement_bound x r t
  have hn : |r| * N ≤ R * N := mul_le_mul_of_nonneg_right hr hN
  exact hb.trans_lt (lt_of_le_of_lt hn (by nlinarith))

universe u
variable {K : Representative} {d : ImmersedDisk K}

/-- The actual open inclusion has an invertible derivative, proved from its
local inverse; no replacement tangent identification is assumed. -/
theorem inclusion_mfderiv_invertible (G : Completion.Geometry d) (q : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : Complement G → Completion.Ambient d) q).IsInvertible := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  let inc : Complement G → Completion.Ambient d := Subtype.val
  let inv : Completion.Ambient d → Complement G := fun p =>
    if hp : p ∈ G.complementOpen then ⟨p,hp⟩ else q
  have hv (p : Complement G) : inv (inc p) = p := by
    have h : inv (inc p) = (⟨p.val,p.property⟩ : Complement G) := dite_eq_left p.property
    exact h.trans (Subtype.ext rfl)
  have hg : inc ∘ inv =ᶠ[𝓝 q.val] id := by
    filter_upwards [G.complementOpen.isOpen.mem_nhds q.property] with p hp
    have h : inv p = (⟨p,hp⟩ : Complement G) := dite_eq_left hp
    exact congrArg (fun z : Complement G => z.val) h
  have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞ inv q.val := by
    apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen inv q.val).mp
    exact contMDiffAt_id.congr_of_eventuallyEq hg
  have hc : ContMDiff (𝓡 4) (𝓡 4) ∞ inc := contMDiff_subtype_val
  have he : inv ∘ inc = id := funext hv
  have hleft := mfderiv_comp q (hi.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  rw [he,mfderiv_id] at hleft
  have hright := mfderiv_comp q.val
    ((hc (inv q.val)).mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hd := hg.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [hd,mfderiv_id] at hright
  rw [show inv q.val = q from hv q] at hright
  exact ContinuousLinearMap.IsInvertible.of_inverse hright.symm hleft.symm

/-- Chain rule for the literal original curve and actual normal chart. -/
theorem path_velocity (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) (r : ℝ) (gamma : ℝ → Complement G)
    (hcoords : ∀ t, nativeMeridianCoordinates x r t ∈ C.chart.source ∧
      (gamma t).val = C.chart (nativeMeridianCoordinates x r t)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma → ∀ t,
      mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1 =
        inclusionDerivativeInverse G (gamma t)
          (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (nativeMeridianCoordinates x r t)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (nativeMeridianCoordinates x r t)).symm
              (coordinateVelocity r t))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hs t
  have he : (Subtype.val : Complement G → Completion.Ambient d) ∘ gamma =
      C.chart ∘ nativeMeridianCoordinates x r := funext fun y => (hcoords y).2
  have hc := (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds (hcoords t).1)).mdifferentiableAt (by simp)
  have hz : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model 4) (nativeMeridianCoordinates x r) t :=
    (coordinates_smooth x r).contMDiff.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : Complement G → Completion.Ambient d) (gamma t) :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞)).mdifferentiableAt (by simp)
  have hgamma : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 4) gamma t := hs.mdifferentiableAt (by simp)
  symm
  apply (inclusion_mfderiv_invertible G (gamma t)).inverse_apply_eq.mpr
  have hchain := mfderiv_comp_apply t hi hgamma (1 : ℝ)
  rw [he,mfderiv_comp_apply t hc hz,coordinates_mfderiv] at hchain
  exact hchain

theorem path_angular_form {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (p : Completion.Surface d)
    (x : Model 2) {r : ℝ} (hr : 0 < r) (gamma : ℝ → Complement S.completion)
    (hcoords : ∀ t, nativeMeridianCoordinates x r t ∈ (S.metricData.normalCharts p).chart.source ∧
      (gamma t).val = (S.metricData.normalCharts p).chart (nativeMeridianCoordinates x r t)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma → ∀ t,
      S.angularForm (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) = S.cutoff r := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hs t
  let C := S.metricData.normalCharts p
  let z := nativeMeridianCoordinates x r t
  have hz : z ∈ C.chart.source := (hcoords t).1
  have hn : ¬ (z 2 = 0 ∧ z 3 = 0) := coordinates_off_axis x hr t
  have hq : gamma t = normalChartPoint S.completion C z hz hn :=
    Subtype.ext (hcoords t).2
  have hv := path_velocity S.completion C x r gamma hcoords hs t
  rw [hv,hq]
  change S.angularForm (normalChartPoint S.completion C z hz hn)
    (normalChartVector S.completion C z hz hn (coordinateVelocity r t)) = _
  rw [hS.angular.2.2.2.2.2 p z hz hn (coordinateVelocity r t),
    radius_coordinates x hr.le t, angular_velocity x hr t,velocity_base,map_zero,add_zero,mul_one]

/-- The original cutoff supplies one positive radius on which every actual
positive normal meridian has angular speed exactly one. -/
theorem original_small_angular_form {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ R : ℝ, 0 < R ∧ ∀ (p : Completion.Surface d) (F : NativeLocalFrame S)
      (r : ℝ), 0 < r → r < R → ∀ gamma : ℝ → Complement S.completion,
      NativeMeridianRealizes S F p r gamma → ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma → ∀ t : ℝ,
        S.angularForm (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1) = 1 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨R,hR,hcut⟩ := hS.angular.2.2.1
  refine ⟨R,hR,?_⟩
  intro p F r hr hrR gamma hreal hs t
  let C := S.metricData.normalCharts p
  let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
  have hcoords : ∀ t, nativeMeridianCoordinates x r t ∈ C.chart.source ∧
      (gamma t).val = C.chart (nativeMeridianCoordinates x r t) :=
    fun t => ⟨(hreal t).1,(hreal t).2.1⟩
  rw [path_angular_form S hS p x hr gamma hcoords hs t,hcut r hr.le hrR.le]

end KnotHolonomy.ContractRevision20261025.NativeNormalMeridianTangent
