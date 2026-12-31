import KnotHolonomy.Geometry.NeatDiskNormAnnulus

/-!
# Actual regularity of radial sphere annuli

The radial direction is detected by pairing with the actual unit sphere value.
Its angular complement is the actual differential of a fixed norm-level circle.
No regularity conclusion for a modified disk is an input.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Geometry.NeatDiskCollarRegularity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.NeatDiskBoundaryCollar
open KnotHolonomy.Geometry.NeatDiskNormCoordinates
open KnotHolonomy.Geometry.NeatDiskNormAnnulus
open KnotHolonomy.Geometry.CollaredCrossingAttachment

/-- The actual radial extension of an ambient sphere family. -/
def radialCylinder (F : ℝ × Circle → E4) (x : ℝ × Circle) : E4 := x.1 • F x

/-- Local unit norm forces the actual differential to be tangent to the sphere. -/
theorem family_deriv_orthogonal (F : ℝ × Circle → E4) (x : ℝ × Circle)
    (hF : ContMDiffAt cylinderModel 𝓘(ℝ,E4) ∞ F x)
    (hUnit : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1)
    (v : TangentSpace cylinderModel x) :
    ⟪F x, mvfderiv cylinderModel F x v⟫_ℝ = 0 := by
  have hEq : (fun y : ℝ × Circle => ‖F y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hUnit] with y hy
    simp only [hy, one_pow]
  have hZero : mvfderiv cylinderModel (fun y : ℝ × Circle => ‖F y‖ ^ 2) x = 0 := by
    unfold mvfderiv
    rw [hEq.mfderiv_eq, mfderiv_const]
    simp
  have hChain := mvfderiv_comp x
    ((hasStrictFDerivAt_norm_sq (F x)).hasFDerivAt.differentiableAt.mdifferentiableAt)
    (hF.mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv, fderiv_norm_sq_apply] at hChain
  have hv := congrArg (fun L => L v) (hChain.symm.trans hZero)
  simp only [ContinuousLinearMap.comp_apply, zero_apply, two_smul] at hv
  change ⟪F x, mvfderiv cylinderModel F x v⟫_ℝ +
    ⟪F x, mvfderiv cylinderModel F x v⟫_ℝ = 0 at hv
  linarith

/-- Actual product rule, including the radial direction. -/
theorem radialCylinder_mvfderiv_apply (F : ℝ × Circle → E4) (x : ℝ × Circle)
    (hF : ContMDiffAt cylinderModel 𝓘(ℝ,E4) ∞ F x)
    (v : TangentSpace cylinderModel x) :
    mvfderiv cylinderModel (radialCylinder F) x v =
      x.1 • mvfderiv cylinderModel F x v + v.1 • F x := by
  change mvfderiv cylinderModel (fun q : ℝ × Circle => q.1 • F q) x v = _
  rw [mvfderiv_fun_smul mdifferentiableAt_fst (hF.mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  unfold mvfderiv
  rw [mfderiv_fst]
  rfl

/-- The actual sphere pairing reads off the radial tangent coefficient. -/
theorem radialCylinder_deriv_pairing (F : ℝ × Circle → E4) (x : ℝ × Circle)
    (hF : ContMDiffAt cylinderModel 𝓘(ℝ,E4) ∞ F x)
    (hUnit : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1)
    (v : TangentSpace cylinderModel x) :
    ⟪F x, mvfderiv cylinderModel (radialCylinder F) x v⟫_ℝ = v.1 := by
  have hn : ‖F x‖ = 1 := (mem_of_mem_nhds hUnit :)
  rw [radialCylinder_mvfderiv_apply F x hF, inner_add_right, real_inner_smul_right,
    family_deriv_orthogonal F x hF hUnit, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn]
  ring

/-- Zero radial component leaves precisely the actual fixed-circle derivative. -/
theorem family_mvfderiv_zero_radial (F : ℝ × Circle → E4) (x : ℝ × Circle)
    (hF : ContMDiffAt cylinderModel 𝓘(ℝ,E4) ∞ F x)
    (v : TangentSpace cylinderModel x) (hv : v.1 = 0) :
    mvfderiv cylinderModel F x v =
      mvfderiv (𝓡 1) (fun z : Circle => F (x.1,z)) x.2 v.2 := by
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply]
  rw [mfderiv_prod_eq_add_apply (hF.mdifferentiableAt (by simp)), hv, map_zero, zero_add]

/-- Actual angular injectivity and positive radial coordinate prove rank two. -/
theorem radialCylinder_mvfderiv_injective (F : ℝ × Circle → E4) (x : ℝ × Circle)
    (hF : ContMDiffAt cylinderModel 𝓘(ℝ,E4) ∞ F x)
    (hUnit : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1) (hr : 0 < x.1)
    (hAngular : Injective (mvfderiv (𝓡 1) (fun z : Circle => F (x.1,z)) x.2)) :
    Injective (mvfderiv cylinderModel (radialCylinder F) x) := by
  have hker : ∀ v : TangentSpace cylinderModel x,
      mvfderiv cylinderModel (radialCylinder F) x v = 0 → v = 0 := by
    intro v hv
    have hPair := radialCylinder_deriv_pairing F x hF hUnit v
    rw [hv, inner_zero_right] at hPair
    have ht : v.1 = 0 := hPair.symm
    rw [radialCylinder_mvfderiv_apply F x hF, ht, zero_smul, add_zero,
      family_mvfderiv_zero_radial F x hF v ht] at hv
    have hs : v.2 = 0 := hAngular
      (by simpa only [map_zero] using (smul_eq_zero_iff_right hr.ne').mp hv)
    exact Prod.ext ht hs
  intro u v huv
  exact sub_eq_zero.mp (hker (u-v) (by rw [map_sub, huv, sub_self]))

/-- The actual ambient norm-level family after a scalar profile. -/
def normLevelFamily (f : E2 → E4) (a b : ℝ) (τ : ℝ → ℝ) (x : ℝ × Circle) : E4 :=
  normalizedLevel f a b (τ x.1,x.2)

/-- The literal annulus map in Euclidean source coordinates. -/
def normLevelAnnulus (f : E2 → E4) (a b : ℝ) (τ : ℝ → ℝ) (p : E2) : E4 :=
  ‖p‖ • normalizedLevel f a b (τ ‖p‖,polarCircle p)

/-- Actual joint smoothness survives a smooth scalar profile on its true levels. -/
theorem normLevelFamily_contMDiffAt (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hEnds : ∀ z : Circle, radialNorm f (a,z)<c ∧ d<radialNorm f (b,z))
    (hBound : ∀ p : E2, a≤‖p‖ → ‖p‖≤b → 0<‖f p‖ ∧ 0<radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t,z)) (Icc a b))
    {τ : ℝ→ℝ} (hτ : ContDiff ℝ ∞ τ) (x : ℝ×Circle) (hx : τ x.1∈Ioo c d) :
    ContMDiffAt cylinderModel 𝓘(ℝ,E4) ∞ (normLevelFamily f a b τ) x :=
  (normalizedLevel_contMDiffAt f hf ha hab hEnds hBound hMono (τ x.1,x.2) hx
    (hc.trans hx.1)).comp x
      ((hτ.contMDiff.contMDiffAt.comp x contMDiffAt_fst).prodMk contMDiffAt_snd)

/-- Local normalization to the actual unit sphere follows from actual root equations. -/
theorem normLevelFamily_eventually_unit (f : E2 → E4) (hf : Continuous f)
    {a b c d : ℝ} (hab : a≤b) (hc : 0<c)
    (hEnds : ∀ z : Circle, radialNorm f (a,z)<c ∧ d<radialNorm f (b,z))
    {τ : ℝ→ℝ} (hτ : Continuous τ) (x : ℝ×Circle) (hx : τ x.1∈Ioo c d) :
    ∀ᶠ y in 𝓝 x, ‖normLevelFamily f a b τ y‖=1 := by
  have hN : {y : ℝ×Circle | τ y.1∈Ioo c d}∈𝓝 x :=
    (isOpen_Ioo.preimage (hτ.comp continuous_fst)).mem_nhds hx
  filter_upwards [hN] with y hy
  exact normalizedLevel_norm f (τ y.1,y.2) (hc.trans hy.1)
    (normLevelRadius_spec_on_target f hf hab hEnds hy y.2).2

/-- Actual local smoothness of the Euclidean annulus, also outside the closed disk. -/
theorem normLevelAnnulus_contDiffAt (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hEnds : ∀ z : Circle, radialNorm f (a,z)<c ∧ d<radialNorm f (b,z))
    (hBound : ∀ p : E2, a≤‖p‖ → ‖p‖≤b → 0<‖f p‖ ∧ 0<radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t,z)) (Icc a b))
    {τ : ℝ→ℝ} (hτ : ContDiff ℝ ∞ τ) {p : E2} (hp : p≠0) (hx : τ ‖p‖∈Ioo c d) :
    ContDiffAt ℝ ∞ (normLevelAnnulus f a b τ) p := by
  have hF := normLevelFamily_contMDiffAt f hf ha hab hc hEnds hBound hMono hτ (polarData p) hx
  exact ((contMDiffAt_fst.smul hF).comp p (polarData_contMDiffAt hp)).contDiffAt

/-- Actual regularity on levels at most one uses the proved circle immersion. -/
theorem normLevelAnnulus_fderiv_injective (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) {a b c d : ℝ} (ha : 0<a) (ha1 : a<1) (hb1 : 1<b) (hc : 0<c)
    (hRegular : ∀ p∈closedD2, Injective (fderiv ℝ f p))
    (hBoundary : ∀ z : Circle, f (circlePoint z)=ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a,z)<c ∧ d<radialNorm f (b,z))
    (hBound : ∀ p : E2, a≤‖p‖ → ‖p‖≤b → 0<‖f p‖ ∧ 0<radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t,z)) (Icc a b))
    {τ : ℝ→ℝ} (hτ : ContDiff ℝ ∞ τ) {p : E2} (hp : p≠0)
    (hx : τ ‖p‖∈Ioo c d) (hx1 : τ ‖p‖≤1) :
    Injective (fderiv ℝ (normLevelAnnulus f a b τ) p) := by
  have hab : a≤b := (ha1.trans hb1).le
  let F := normLevelFamily f a b τ
  have hF := normLevelFamily_contMDiffAt f hf ha hab hc hEnds hBound hMono hτ (polarData p) hx
  have hUnit := normLevelFamily_eventually_unit f hf.continuous hab hc hEnds hτ.continuous (polarData p) hx
  have hA : Injective (mvfderiv (𝓡 1) (fun z : Circle => F (‖p‖,z)) (polarCircle p)) := by
    have hImm := normalizedLevel_circle_isDiffImmersionAt K f hf ha ha1 hb1 hc
      hRegular hBoundary hEnds hBound hMono hx hx1 (polarCircle p)
    exact (NormedSpace.fromTangentSpace (𝕜:=ℝ) (F (‖p‖,polarCircle p))).injective.comp
      hImm.mfderiv_injective
  have hR : MDifferentiableAt cylinderModel 𝓘(ℝ,E4) (radialCylinder F) (polarData p) :=
    (contMDiffAt_fst.smul hF).mdifferentiableAt (by simp)
  have hP := (polarData_contMDiffAt hp).mdifferentiableAt (by simp)
  have hInj : Injective (mvfderiv 𝓘(ℝ,E2) (normLevelAnnulus f a b τ) p) := by
    change Injective (mvfderiv 𝓘(ℝ,E2) (radialCylinder F ∘ polarData) p)
    rw [mvfderiv_comp p hR hP]
    exact (radialCylinder_mvfderiv_injective F (polarData p) hF hUnit (norm_pos_iff.mpr hp) hA).comp
      (polarData_mfderiv_injective hp)
  rw [mvfderiv_eq_fderiv] at hInj
  intro u v huv
  have ht := hInj (a₁:=(NormedSpace.fromTangentSpace p).symm u)
    (a₂:=(NormedSpace.fromTangentSpace p).symm v) (by simpa using huv)
  exact (NormedSpace.fromTangentSpace p).symm.injective ht

end KnotHolonomy.Geometry.NeatDiskCollarRegularity
