import KnotHolonomy.Dots.FamilyInterface
import KnotHolonomy.Geometry.CollaredSliceDisk

/-! Actual numerical and collared-disk applications, conditional on the displayed
A/B/C proofs and an actual upper disk. No family identification or analytic result
is hidden in a typeclass or inferred from a model calculation. -/
noncomputable section
namespace KnotHolonomy.Dots.FamilyReceiver
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.FamilyInterface
open KnotHolonomy.Geometry.ClaspNumber
open KnotHolonomy.Geometry.CollaredSliceDisk

theorem family_disk_lower_bound
    (family : ℕ → Knot) (Γ : GammaOne) (hfinite : FamilyFinite family Γ)
    (hspectral : FamilyFixedGradeSpectral family Γ) (hcost : FamilyDiskCost family Γ)
    (m : ℕ) (hm : 2 ≤ m) (upperK : Representative) (hupperK : mk upperK = family m)
    (upperDisk : ImmersedDisk upperK) (hupper : positiveDoublePointCount upperDisk ≤ m)
    (K : Representative) (hK : mk K = family m) (d : ImmersedDisk K) :
    Nat.ceil ((m : ℝ) / 87) ≤ positiveDoublePointCount d := by
  obtain ⟨ell, hell⟩ := hspectral m hm
  apply (concretePhaseModel m hm).crossing_lower_bound
    (by exact_mod_cast hm) ell (positiveDoublePointCount d)
    (spectralParameters m) (spectralParameters_dense m hm)
    (fun x => (Γ (family m) (parameterHolonomy m hm x)).toReal) hell
  · intro x hx
    have hb := hcost m hm upperK hupperK upperDisk x hx
    have hbR := (ENNReal.toReal_le_toReal (hfinite m hm x hx) ENNReal.ofReal_ne_top).2 hb
    rw [ENNReal.toReal_ofReal (by positivity)] at hbR
    have hn : (positiveDoublePointCount upperDisk : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hupper
    exact ⟨ENNReal.toReal_nonneg, hbR.trans (by gcongr)⟩
  · intro x hx
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hcost m hm K hK d x hx)

theorem family_positiveCost_lower_bound
    (family : ℕ → Knot) (Γ : GammaOne) (hfinite : FamilyFinite family Γ)
    (hspectral : FamilyFixedGradeSpectral family Γ) (hcost : FamilyDiskCost family Γ)
    (m : ℕ) (hm : 2 ≤ m) (upperK : Representative) (hupperK : mk upperK = family m)
    (upperDisk : ImmersedDisk upperK) (hupper : positiveDoublePointCount upperDisk ≤ m) :
    (Nat.ceil ((m : ℝ) / 87) : ℕ∞) ≤ collaredPositiveClaspCost (family m) := by
  apply (le_positiveCost_iff _ _).mpr
  intro K hK d
  exact ENat.natCast_le_natCast.mpr
    (family_disk_lower_bound family Γ hfinite hspectral hcost m hm upperK hupperK
      upperDisk hupper K hK d)

theorem family_collared_clasp_bounds
    (family : ℕ → Knot) (Γ : GammaOne) (hfinite : FamilyFinite family Γ)
    (hspectral : FamilyFixedGradeSpectral family Γ) (hcost : FamilyDiskCost family Γ)
    (m : ℕ) (hm : 2 ≤ m) (upperK : Representative) (hupperK : mk upperK = family m)
    (upperDisk : ImmersedDisk upperK) (hupper : totalDoublePointCount upperDisk ≤ m) :
    (Nat.ceil ((m : ℝ) / 87) : ℕ∞) ≤ collaredPositiveClaspCost (family m) ∧
      collaredPositiveClaspCost (family m) ≤ collaredClaspCost (family m) ∧
      collaredClaspCost (family m) ≤ (m : ℕ∞) := by
  refine ⟨family_positiveCost_lower_bound family Γ hfinite hspectral hcost m hm upperK
    hupperK upperDisk ((positiveDoublePointCount_le_total upperDisk).trans hupper),
    collaredPositiveClaspCost_le_collaredClaspCost _, ?_⟩
  exact (totalCost_le_of_disk upperK hupperK upperDisk).trans
    (ENat.natCast_le_natCast.mpr hupper)

/-- Conditional obstruction to an actual embedded collared disk. The comparison
with the standard smooth-slice definition remains a separate geometric theorem. -/
theorem family_not_collaredSlice
    (family : ℕ → Knot) (Γ : GammaOne) (hfinite : FamilyFinite family Γ)
    (hspectral : FamilyFixedGradeSpectral family Γ) (hcost : FamilyDiskCost family Γ)
    (m : ℕ) (hm : 2 ≤ m) (upperK : Representative) (hupperK : mk upperK = family m)
    (upperDisk : ImmersedDisk upperK) (hupper : positiveDoublePointCount upperDisk ≤ m) :
    ¬ CollaredSlice (family m) := by
  rintro ⟨K, hK, D, hD⟩
  have ht := (totalDoublePointCount_eq_zero_iff_injOn D).mpr hD
  have hl := (family_disk_lower_bound family Γ hfinite hspectral hcost m hm upperK
    hupperK upperDisk hupper K hK D).trans (positiveDoublePointCount_le_total D)
  rw [ht] at hl
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc : 0 < Nat.ceil ((m : ℝ) / 87) := Nat.ceil_pos.mpr (by positivity)
  exact (not_le_of_gt hc) hl

end KnotHolonomy.Dots.FamilyReceiver
