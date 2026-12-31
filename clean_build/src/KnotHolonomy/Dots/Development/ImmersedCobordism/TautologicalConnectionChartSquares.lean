import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalUnitaryCoefficients

/-! # Actual global connection and its two genuine local unit sections -/
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
attribute [local instance] Classical.propDecidable

theorem tautologicalNorthUnitValue_mem_at (s : BlowupSphere) (hs : blowupHeight s ≠ -1) :
    tautologicalNorthUnitValue (northSlope s) ∈ tautologicalFiber s := by
  have h := tautologicalNorthUnitValue_mem (northSlope s)
  rwa [northSphere_northSlope s hs] at h

def tautologicalNorthUnitSection (s : BlowupSphere) : tautologicalFiber s :=
  if hs : blowupHeight s ≠ -1 then
    ⟨tautologicalNorthUnitValue (northSlope s), tautologicalNorthUnitValue_mem_at s hs⟩ else 0

@[simp] theorem tautologicalNorthUnitSection_chart (z : ℂ) :
    tautologicalSectionValue tautologicalNorthUnitSection (northSphere z) = tautologicalNorthUnitValue z := by
  unfold tautologicalSectionValue tautologicalNorthUnitSection
  split_ifs with hn
  · simp only [northSlope_northSphere]
  · exact (hn (northSphere_height_ne_neg_one z)).elim

theorem tautologicalNorthUnitSection_smoothAt (s : BlowupSphere) (hs : blowupHeight s ≠ -1) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (tautologicalSectionTotal tautologicalNorthUnitSection) s := by
  apply ((tautologicalTrivialization false).contMDiffAt_iff
    (show tautologicalSectionTotal tautologicalNorthUnitSection s ∈ (tautologicalTrivialization false).source from hs)).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have hc := (contMDiffOn_of_mem_maximalAtlas northSphereChart_mem_maximalAtlas).contMDiffAt
    (northSphereChart.open_source.mem_nhds hs)
  have ha := (Complex.ofRealCLM.contDiff.comp tautologicalFrameScale_smooth).contMDiff.contMDiffAt.comp s hc
  apply ha.congr_of_eventuallyEq
  filter_upwards [northSphereChart.open_source.mem_nhds hs] with t ht
  simp [tautologicalTrivialization, tautologicalNorthTrivialization_apply, tautologicalSectionTotal,
    tautologicalNorthUnitSection, show blowupHeight t ≠ -1 from ht, tautologicalNorthUnitValue]
  rfl

theorem tautologicalSouthUnitValue_mem_at (s : BlowupSphere) (hs : blowupHeight s ≠ 1) :
    tautologicalSouthUnitValue (southSlope s) ∈ tautologicalFiber s := by
  have h := tautologicalSouthUnitValue_mem (southSlope s)
  rwa [southSphere_southSlope s hs] at h

def tautologicalSouthUnitSection (s : BlowupSphere) : tautologicalFiber s :=
  if hs : blowupHeight s ≠ 1 then
    ⟨tautologicalSouthUnitValue (southSlope s), tautologicalSouthUnitValue_mem_at s hs⟩ else 0

@[simp] theorem tautologicalSouthUnitSection_chart (z : ℂ) :
    tautologicalSectionValue tautologicalSouthUnitSection (southSphere z) = tautologicalSouthUnitValue z := by
  simp [tautologicalSectionValue, tautologicalSouthUnitSection, southSphere_height_ne_one]

theorem tautologicalSouthUnitSection_smoothAt (s : BlowupSphere) (hs : blowupHeight s ≠ 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (tautologicalSectionTotal tautologicalSouthUnitSection) s := by
  apply ((tautologicalTrivialization true).contMDiffAt_iff
    (show tautologicalSectionTotal tautologicalSouthUnitSection s ∈ (tautologicalTrivialization true).source from hs)).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have hc := (contMDiffOn_of_mem_maximalAtlas southSphereChart_mem_maximalAtlas).contMDiffAt
    (southSphereChart.open_source.mem_nhds hs)
  have ha := (Complex.ofRealCLM.contDiff.comp tautologicalFrameScale_smooth).contMDiff.contMDiffAt.comp s hc
  apply ha.congr_of_eventuallyEq
  filter_upwards [southSphereChart.open_source.mem_nhds hs] with t ht
  simp [tautologicalTrivialization, tautologicalSouthTrivialization_apply, tautologicalSectionTotal,
    tautologicalSouthUnitSection, show blowupHeight t ≠ 1 from ht, tautologicalSouthUnitValue]
  rfl

/-- The actual tangent-vector adapter and actual manifold chain rule are explicit. -/
theorem tautologicalProjectedDerivative_chart_square
    (σ : ∀ s : BlowupSphere, tautologicalFiber s) (φ : ℂ → BlowupSphere) (z h : ℂ)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (tautologicalSectionValue σ) (φ z))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) :
    (tautologicalProjectedDerivative σ (φ z)
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm h))).val =
      tautologicalProjection (φ z) (fderiv ℝ (tautologicalSectionValue σ ∘ φ) z h) := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  have hc := congrArg (fun L => L (e.symm h)) (mvfderiv_comp z hσ hφ)
  rw [mvfderiv_eq_fderiv] at hc
  have hid : e.toContinuousLinearMap (e.symm h) = h := e.apply_symm_apply h
  change (fderiv ℝ (tautologicalSectionValue σ ∘ φ) z) (e.toContinuousLinearMap (e.symm h)) =
    (mvfderiv 𝓘(ℝ, ℂ) (tautologicalSectionValue σ) (φ z))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) (e.symm h)) at hc
  rw [hid] at hc
  exact congrArg (tautologicalProjection (φ z)) hc.symm

theorem tautologicalConnection_north_unit_coefficient (z h : ℂ) :
    physicalHermitian (tautologicalNorthUnitValue z)
      ((tautologicalConnection tautologicalNorthUnitSection (northSphere z)
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) northSphere z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm h))).val) =
      Complex.I * (tautologicalLocalConnectionForm z h : ℂ) := by
  have hσ := tautologicalSectionValue_mdifferentiableAt tautologicalNorthUnitSection (northSphere z)
    ((tautologicalNorthUnitSection_smoothAt _ (northSphere_height_ne_neg_one z)).mdifferentiableAt (by simp))
  have hφ := (northSphere_smooth z).mdifferentiableAt (by simp)
  change physicalHermitian (tautologicalNorthUnitValue z)
    ((tautologicalProjectedDerivative tautologicalNorthUnitSection (northSphere z)
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) northSphere z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm h))).val) = _
  rw [tautologicalProjectedDerivative_chart_square _ _ z h hσ hφ]
  have he : tautologicalSectionValue tautologicalNorthUnitSection ∘ northSphere = tautologicalNorthUnitValue :=
    funext tautologicalNorthUnitSection_chart
  rw [he]
  exact tautologicalNorthProjectedCoefficient_unitary z h

theorem tautologicalConnection_south_unit_coefficient (z h : ℂ) :
    physicalHermitian (tautologicalSouthUnitValue z)
      ((tautologicalConnection tautologicalSouthUnitSection (southSphere z)
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) southSphere z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm h))).val) =
      Complex.I * (tautologicalLocalConnectionForm z h : ℂ) := by
  have hσ := tautologicalSectionValue_mdifferentiableAt tautologicalSouthUnitSection (southSphere z)
    ((tautologicalSouthUnitSection_smoothAt _ (southSphere_height_ne_one z)).mdifferentiableAt (by simp))
  have hφ := (southSphere_smooth z).mdifferentiableAt (by simp)
  change physicalHermitian (tautologicalSouthUnitValue z)
    ((tautologicalProjectedDerivative tautologicalSouthUnitSection (southSphere z)
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) southSphere z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm h))).val) = _
  rw [tautologicalProjectedDerivative_chart_square _ _ z h hσ hφ]
  have he : tautologicalSectionValue tautologicalSouthUnitSection ∘ southSphere = tautologicalSouthUnitValue :=
    funext tautologicalSouthUnitSection_chart
  rw [he]
  exact tautologicalSouthProjectedCoefficient_unitary z h

end KnotHolonomy.Dots.Development.ImmersedCobordism
