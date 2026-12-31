import KnotHolonomy.Dots.Development.ImmersedCobordism.RadialTubeDifferential

/-! # Genuine inverse-function charts for radial ambient and source coordinates -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame hiding E4
open KnotHolonomy.Family.KnotTubeMap

/-- Linear coordinates only: the actual balls continue to use the Euclidean four-norm. -/
abbrev radialCoordinates : E4 ≃L[ℝ] ℝ × (ℝ × E2) :=
  (HalfspaceAtlas.firstCoordinateEquiv 3).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (HalfspaceAtlas.firstCoordinateEquiv 2))

@[simp] theorem radialCoordinates_first (v : E4) : (radialCoordinates v).1 = v 0 := rfl

@[simp] theorem radialCoordinates_second (v : E4) : (radialCoordinates v).2.1 = v 1 := rfl

@[simp] theorem radialCoordinates_sourcePlane (u : E2) :
    radialCoordinates (sourcePlane u) = (u 0, (u 1, 0)) := by
  rw [sourcePlane_coordinates]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> rfl

/-- The actual radial tube written in the fixed Euclidean four-coordinates. -/
def radialAmbient (K : Representative) (z : Circle) (a ε : ℝ) : E4 → E4 :=
  radialTube K z a ε ∘ radialCoordinates

theorem radialAmbient_contDiff (K : Representative) (z : Circle) (a ε : ℝ) :
    ContDiff ℝ ∞ (radialAmbient K z a ε) :=
  (radialTube_contDiff K z a ε).comp radialCoordinates.contDiff

@[simp] theorem radialAmbient_zero (K : Representative) (z : Circle) (a ε : ℝ) :
    radialAmbient K z a ε 0 = a • ambientPosition K z := by
  change radialTube K z a ε (radialCoordinates 0) = _
  rw [map_zero, radialTube_zero]

theorem radialAmbient_norm (K : Representative) (z : Circle) (a ε : ℝ) (v : E4) :
    ‖radialAmbient K z a ε v‖ = |a + ε * v 0| := radialTube_norm K z a ε _

/-- Injectivity follows from the actual tube differential and the genuine linear coordinate change. -/
theorem radialAmbient_fderiv_zero_injective (K : Representative) (z : Circle)
    {a ε : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    Injective (fderiv ℝ (radialAmbient K z a ε) 0) := by
  rw [radialAmbient, fderiv_comp 0
    ((radialTube_contDiff K z a ε).differentiable (by simp) _)
    (radialCoordinates.differentiableAt), radialCoordinates.map_zero,
    radialCoordinates.fderiv]
  exact (radialTube_fderiv_zero_injective K z ha hε).comp radialCoordinates.injective

/-- The actual inverse-function theorem supplies local smooth inverse coordinates.
The chart's forward function is the literal global radial tube formula. -/
theorem exists_radial_ambient_chart (K : Representative) (z : Circle)
    {a ε : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    ∃ e : OpenPartialHomeomorph E4 E4,
      (∀ v, e v = radialAmbient K z a ε v) ∧ (0 : E4) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hi := radialAmbient_fderiv_zero_injective K z ha hε
  have hb : Bijective (fderiv ℝ (radialAmbient K z a ε) 0) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  let L : E4 ≃L[ℝ] E4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (radialAmbient K z a ε) 0).toLinearMap hb).toContinuousLinearEquiv
  obtain ⟨e, he, h0, hs, hi'⟩ :=
    KnotHolonomy.Unknotting.DiagramEquivalence.exists_smooth_inverse_chart
      (radialAmbient_contDiff K z a ε) L
      ((radialAmbient_contDiff K z a ε).differentiable (by simp) 0).hasFDerivAt
  exact ⟨e, he, h0, hs, hi'⟩

/-- Actual source radial/angular coordinates about an arbitrary center. -/
def radialSource (p : E2) (z : Circle) (a ε : ℝ) (u : E2) : E2 :=
  p + (a + ε * u 0) • circlePoint (z * Circle.exp (u 1))

theorem radialSource_contDiff (p : E2) (z : Circle) (a ε : ℝ) :
    ContDiff ℝ ∞ (radialSource p z a ε) := by
  have hp1 : ContDiff ℝ ∞ (fun u : E2 => u 1) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : E2 →L[ℝ] ℝ).contDiff
  have hang : ContMDiff 𝓘(ℝ, E2) (𝓡 1) ∞ (fun u : E2 => z * Circle.exp (u 1)) :=
    contMDiff_const.mul (contMDiff_circleExp.comp
      hp1.contMDiff)
  exact contDiff_const.add ((contDiff_const.add
    (contDiff_const.mul (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).contDiff)).smul
      (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.comp hang).contDiff)

@[simp] theorem radialSource_zero (p : E2) (z : Circle) (a ε : ℝ) :
    radialSource p z a ε 0 = p + a • circlePoint z := by simp [radialSource]

/-- The actual standard-unknot tube restricts on its zero normal plane to the
literal radial source formula, pointwise and at every parameter value. -/
theorem radialAmbient_unknot_sourcePlane (z : Circle) (a ε : ℝ) (u : E2) :
    radialAmbient unknotRepresentative z a ε (sourcePlane u) =
      sourcePlane (radialSource 0 z a ε u) := by
  simp only [radialAmbient, Function.comp_apply, radialCoordinates_sourcePlane,
    radialTube, angularTube, ambientTube_zero, radialSource, zero_add,
    map_smul, sourcePlane_circlePoint]
  rfl

/-- On the source plane, the general knot tube has its actual radial knot value. -/
theorem radialAmbient_sourcePlane (K : Representative) (z : Circle) (a ε : ℝ) (u : E2) :
    radialAmbient K z a ε (sourcePlane u) =
      (a + ε * u 0) • ambientPosition K (z * Circle.exp (u 1)) := by
  simp only [radialAmbient, Function.comp_apply, radialCoordinates_sourcePlane,
    radialTube, angularTube, ambientTube_zero]

theorem radialSource_dist (p : E2) (z : Circle) (a ε : ℝ) (u : E2) :
    dist (radialSource p z a ε u) p = |a + ε * u 0| := by
  simp [radialSource, dist_eq_norm, norm_smul]

/-- The radial source differential is injective because its actual plane image
is the restriction of the proved invertible standard-unknot ambient differential. -/
theorem radialSource_fderiv_zero_injective (p : E2) (z : Circle)
    {a ε : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    Injective (fderiv ℝ (radialSource p z a ε) 0) := by
  have hplanei : Injective sourcePlane := by
    intro u v h
    have hh := congrArg splitFour h
    simpa only [splitFour_sourcePlane, Prod.mk.injEq, and_true] using hh
  have heq : radialAmbient unknotRepresentative z a ε ∘ sourcePlane =
      sourcePlane ∘ radialSource 0 z a ε := funext (radialAmbient_unknot_sourcePlane z a ε)
  have hder : (fderiv ℝ (radialAmbient unknotRepresentative z a ε) 0).comp sourcePlane =
      sourcePlane.comp (fderiv ℝ (radialSource 0 z a ε) 0) := by
    have hh := congrArg (fun f : E2 → E4 => fderiv ℝ f 0) heq
    rw [fderiv_comp 0 ((radialAmbient_contDiff unknotRepresentative z a ε).differentiable
      (by simp) _) sourcePlane.differentiableAt, map_zero,
      ContinuousLinearMap.fderiv, fderiv_comp 0 sourcePlane.differentiableAt
      ((radialSource_contDiff 0 z a ε).differentiable (by simp) _), ContinuousLinearMap.fderiv] at hh
    exact hh
  have hi : Injective (fderiv ℝ (radialSource 0 z a ε) 0) := by
    have hh := (radialAmbient_fderiv_zero_injective unknotRepresentative z ha hε).comp hplanei
    change Injective ((fderiv ℝ (radialAmbient unknotRepresentative z a ε) 0).comp sourcePlane) at hh
    rw [hder] at hh
    change Injective (sourcePlane ∘ fderiv ℝ (radialSource 0 z a ε) 0) at hh
    exact Injective.of_comp hh
  have hp : radialSource p z a ε = fun u => p + radialSource 0 z a ε u := by
    funext u
    simp only [radialSource, zero_add]
  rw [hp, fderiv_const_add]
  exact hi

/-- The actual source radial/angular map has a genuine smooth local inverse. -/
theorem exists_radial_source_chart (p : E2) (z : Circle)
    {a ε : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    ∃ e : OpenPartialHomeomorph E2 E2,
      (∀ u, e u = radialSource p z a ε u) ∧ (0 : E2) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hi := radialSource_fderiv_zero_injective p z ha hε
  have hb : Bijective (fderiv ℝ (radialSource p z a ε) 0) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  let L : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofBijective (fderiv ℝ (radialSource p z a ε) 0).toLinearMap hb).toContinuousLinearEquiv
  obtain ⟨e, he, h0, hs, hi'⟩ :=
    KnotHolonomy.Unknotting.DiagramEquivalence.exists_smooth_inverse_chart
      (radialSource_contDiff p z a ε) L
      ((radialSource_contDiff p z a ε).differentiable (by simp) 0).hasFDerivAt
  exact ⟨e, he, h0, hs, hi'⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
