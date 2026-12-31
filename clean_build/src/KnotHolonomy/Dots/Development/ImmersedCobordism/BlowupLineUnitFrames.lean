import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCurvatureRegularity
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCompactFormNativeCharts

/-! # Actual local unit frames used by the global line gluing -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
attribute [local instance] Classical.propDecidable

def blowupLocalUnitSection (b : Bool) (x : LocalBlowup) : BlowupLineFiber x :=
  if b then tautologicalSouthUnitSection (localBlowupSphere x)
    else tautologicalNorthUnitSection (localBlowupSphere x)

theorem blowupLocalUnitSection_unit (b : Bool) (x : LocalBlowup)
    (hx : x ∈ (compactFormLocalChart b).source) :
    physicalHermitian (blowupLocalUnitSection b x).val (blowupLocalUnitSection b x).val = 1 := by
  cases b
  · have hn : blowupHeight (localBlowupSphere x) ≠ -1 := hx
    change physicalHermitian (tautologicalNorthUnitSection (localBlowupSphere x)).val
      (tautologicalNorthUnitSection (localBlowupSphere x)).val = 1
    simp only [tautologicalNorthUnitSection, dite_eq_left hn]
    rw [physicalHermitian_self, tautologicalNorthUnitValue_norm, Complex.ofReal_one]
  · have hs : blowupHeight (localBlowupSphere x) ≠ 1 := hx
    change physicalHermitian (tautologicalSouthUnitSection (localBlowupSphere x)).val
      (tautologicalSouthUnitSection (localBlowupSphere x)).val = 1
    simp only [tautologicalSouthUnitSection, dite_eq_left hs]
    rw [physicalHermitian_self, tautologicalSouthUnitValue_norm, Complex.ofReal_one]

theorem blowupLocalUnitSection_value_smoothAt (b : Bool) (x : LocalBlowup)
    (hx : x ∈ (compactFormLocalChart b).source) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (blowupLineSectionValue (blowupLocalUnitSection b)) x := by
  cases b
  · have hn : blowupHeight (localBlowupSphere x) ≠ -1 := hx
    have hs := (tautologicalTotal_vector_smooth _).comp (localBlowupSphere x)
      (tautologicalNorthUnitSection_smoothAt (localBlowupSphere x) hn)
    exact hs.comp x (localBlowupSphere_smooth x)
  · have hn : blowupHeight (localBlowupSphere x) ≠ 1 := hx
    have hs := (tautologicalTotal_vector_smooth _).comp (localBlowupSphere x)
      (tautologicalSouthUnitSection_smoothAt (localBlowupSphere x) hn)
    exact hs.comp x (localBlowupSphere_smooth x)

theorem tautological_unit_transition_product (s : BlowupSphere)
    (u v w : tautologicalFiber s) (hv : physicalHermitian v.val v.val = 1) :
    physicalHermitian w.val v.val * physicalHermitian v.val u.val = physicalHermitian w.val u.val := by
  have he := congrArg (fun z : tautologicalFiber s => physicalHermitian w.val z.val)
    (tautological_unit_reconstruct s v hv u)
  change physicalHermitian w.val (physicalHermitian v.val u.val • v.val) = _ at he
  rw [physicalHermitian_smul_right] at he
  exact (mul_comm _ _).trans he

theorem tautological_unit_transition_normSq (s : BlowupSphere)
    (u v : tautologicalFiber s)
    (hu : physicalHermitian u.val u.val = 1) (hv : physicalHermitian v.val v.val = 1) :
    Complex.normSq (physicalHermitian v.val u.val) = 1 := by
  have he := tautological_unit_transition_product s u v u hv
  rw [hu, ← physicalHermitian_conjugate] at he
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
  exact he

end KnotHolonomy.Dots.Development.ImmersedCobordism
