import KnotHolonomy.Dots.Development.SphereIntegration.ConeDivergenceGeometry
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoordinates
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Classical
open scoped Manifold ContDiff ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration

run_cmd Lean.logInfo "SOURCE_COORDINATE_DENSITY_BEGIN_NOT_PASS"

noncomputable section
namespace KnotHolonomy.ProofExecution20261113.SourceCoordinateDensity

abbrev E := EuclideanSpace ℝ (Fin 3)

def coordinates (K : Representative) (z₀ : Circle) : Complement K → E :=
  fun p => WithLp.toLp 2 (complementCoordinates K z₀ p)

def domain (K : Representative) (z₀ : Circle) : Set E :=
  (fun x : E => WithLp.ofLp x) ⁻¹' (complementCoordinateOpen K z₀ : Set R3)

def density (K : Representative) (nu : ℝ) (z₀ : Circle) : E → ℝ := by
  classical
  exact fun x => if hx : WithLp.ofLp x ∈ complementCoordinateOpen K z₀ then
    nativeConeCoordinateDensity K nu z₀ ((complementCoordinateDiffeomorph K z₀).symm ⟨WithLp.ofLp x, hx⟩)
  else 0

theorem coordinates_full_value (K : Representative) (z₀ : Circle) :
    coordinates K z₀ = (fun p => WithLp.toLp 2 (complementCoordinates K z₀ p)) := rfl

theorem domain_full_value (K : Representative) (z₀ : Circle) :
    domain K z₀ = ((fun x : E => WithLp.ofLp x) ⁻¹' (complementCoordinateOpen K z₀ : Set R3)) := rfl

theorem density_full_value (K : Representative) (nu : ℝ) (z₀ : Circle) :
    density K nu z₀ = (fun x => if hx : WithLp.ofLp x ∈ complementCoordinateOpen K z₀ then
      nativeConeCoordinateDensity K nu z₀ ((complementCoordinateDiffeomorph K z₀).symm ⟨WithLp.ofLp x, hx⟩)
    else 0) := by
  classical
  rfl

theorem domain_open (K : Representative) (z₀ : Circle) : IsOpen (domain K z₀) := by
  exact (complementCoordinateOpen K z₀).isOpen.preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous

theorem density_pos (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (z₀ : Circle)
    (x : E) (hx : x ∈ domain K z₀) : 0 < density K nu z₀ x := by
  classical
  change WithLp.ofLp x ∈ complementCoordinateOpen K z₀ at hx
  simp only [density, dite_eq_left hx]
  exact nativeConeCoordinateDensity_pos K hnu z₀ _

run_cmd Lean.logInfo "SOURCE_COORDINATE_DENSITY_VALUE_BOUNDARY_NOT_PASS"

theorem density_contDiffOn (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (z₀ : Circle) :
    ContDiffOn ℝ ∞ (density K nu z₀) (domain K z₀) := by
  classical
  let D : R3 → ℝ := fun y => if hy : y ∈ complementCoordinateOpen K z₀ then
    nativeConeCoordinateDensity K nu z₀ ((complementCoordinateDiffeomorph K z₀).symm ⟨y, hy⟩)
    else 0
  have hsub : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, ℝ) ∞
      (fun y : complementCoordinateOpen K z₀ => D y) := by
    have h : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, ℝ) ∞
        (fun y : complementCoordinateOpen K z₀ =>
          nativeConeCoordinateDensity K nu z₀ ((complementCoordinateDiffeomorph K z₀).symm y)) :=
      (nativeConeCoordinateDensity_contMDiff K hnu z₀).comp
        (complementCoordinateDiffeomorph K z₀).symm.contMDiff
    convert h using 1
    funext y
    simp [D]
  have hD : ContDiffOn ℝ ∞ D (complementCoordinateOpen K z₀ : Set R3) := by
    intro y hy
    have h := (contMDiffAt_subtype_iff (I := 𝓘(ℝ, R3)) (I' := 𝓘(ℝ, ℝ))
      (U := complementCoordinateOpen K z₀) (f := D) (x := ⟨y, hy⟩)).mp (hsub ⟨y, hy⟩)
    exact h.contDiffAt.contDiffWithinAt
  have hcomp := hD.comp
    (s := domain K z₀) (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff.contDiffOn
    (fun x hx => hx)
  change ContDiffOn ℝ ∞ (fun x : E => D (WithLp.ofLp x)) (domain K z₀) at hcomp
  convert hcomp using 1
  funext x
  rfl

run_cmd Lean.logInfo "SOURCE_COORDINATE_DENSITY_SMOOTH_BOUNDARY_NOT_PASS"

theorem map_measure_eq (K : Representative) (nu : ℝ) (z₀ : Circle) :
    Measure.map (coordinates K z₀) (patchedConeMeasure K nu) =
      ((volume : Measure E).restrict (domain K z₀)).withDensity
        (fun x => ENNReal.ofReal (density K nu z₀ x)) := by
  classical
  have hto : Measurable (fun x : R3 => WithLp.toLp 2 x) :=
    (PiLp.volume_preserving_toLp (Fin 3)).measurable
  have hof : Measurable (fun x : E => WithLp.ofLp x) :=
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable
  have hc := (complementCoordinates_measurableEmbedding K z₀).measurable
  have hd : (fun x : E => ENNReal.ofReal (density K nu z₀ x)) =
      (fun x : E => patchedConeCoordinateVolumeDensity K nu z₀ (WithLp.ofLp x)) := by
    funext x
    by_cases hx : WithLp.ofLp x ∈ complementCoordinateOpen K z₀
    · simp only [density, patchedConeCoordinateVolumeDensity, dite_eq_left hx]
      rw [nativeConeCoordinateDensity_eq_sqrt_det]
    · simp [density, patchedConeCoordinateVolumeDensity, hx]
  have hind : (domain K z₀).indicator (fun x => ENNReal.ofReal (density K nu z₀ x)) =
      (fun x => ENNReal.ofReal (density K nu z₀ x)) := by
    funext x
    by_cases hx : x ∈ domain K z₀
    · simp [hx]
    · have hx' : WithLp.ofLp x ∉ complementCoordinateOpen K z₀ := hx
      simp only [Set.indicator_of_notMem hx, density, dite_eq_right hx', ENNReal.ofReal_zero]
  rw [← withDensity_indicator (domain_open K z₀).measurableSet, hind, hd]
  apply Measure.ext_of_lintegral
  intro f hf
  have hden := patchedConeCoordinateVolumeDensity_measurable K nu z₀
  change (∫⁻ x, f x ∂Measure.map ((fun x : R3 => WithLp.toLp 2 x) ∘ complementCoordinates K z₀) (patchedConeMeasure K nu)) = _
  rw [lintegral_map hf (hto.comp hc)]
  change (∫⁻ p, f (WithLp.toLp 2 (complementCoordinates K z₀ p)) ∂patchedConeMeasure K nu) = _
  have hmap : (∫⁻ p, f (WithLp.toLp 2 (complementCoordinates K z₀ p)) ∂patchedConeMeasure K nu) =
      (∫⁻ y : R3, f (WithLp.toLp 2 y) ∂Measure.map (complementCoordinates K z₀) (patchedConeMeasure K nu)) :=
    (lintegral_map (f := fun y : R3 => f (WithLp.toLp 2 y)) (hf.comp hto) hc).symm
  rw [hmap, patchedConeMeasure_map_coordinates,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun y : R3 => f (WithLp.toLp 2 y)) hden (hf.comp hto),
    lintegral_withDensity_eq_lintegral_mul _ (f := fun x : E => patchedConeCoordinateVolumeDensity K nu z₀ (WithLp.ofLp x)) (hden.comp hof) hf]
  have ht := (PiLp.volume_preserving_ofLp (Fin 3)).lintegral_comp
    (hden.mul (hf.comp hto))
  simpa using ht.symm

run_cmd Lean.logInfo "SOURCE_COORDINATE_DENSITY_SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SourceCoordinateDensity
