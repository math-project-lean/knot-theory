import KnotHolonomy.ContractRevision20261020.NativeFourierCompactKernel
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The actual restriction of the SAME Euclidean L2 class to a subset,
first as a restricted measure and then through the actual subtype map.
It decreases norm and preserves the original representative a.e. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeRellich

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def nativeLpRestrictMeasure (S : Set V) :
    Lp ℂ 2 (volume : Measure V) →L[ℝ] Lp ℂ 2 (volume.restrict S) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self (μ := (volume : Measure V)) (s := S)))

theorem nativeLpRestrictMeasure_norm_le (S : Set V) (u : Lp ℂ 2 (volume : Measure V)) :
    ‖nativeLpRestrictMeasure S u‖ ≤ ‖u‖ := by
  have h : ‖nativeLpRestrictMeasure S‖ ≤ 1 := by
    simpa only [nativeLpRestrictMeasure,ENNReal.toReal_one,Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℂ) (p := (2 : ℝ≥0∞))
        (μ := volume.restrict S) (ν := (volume : Measure V)) (c := 1)
        (by simp) (by simpa only [one_smul] using
          (Measure.restrict_le_self (μ := (volume : Measure V)) (s := S)))
  exact ((nativeLpRestrictMeasure S).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg u)).trans_eq (one_mul _))

theorem nativeLpRestrictMeasure_ae (S : Set V) (u : Lp ℂ 2 (volume : Measure V)) :
    (nativeLpRestrictMeasure S u : V → ℂ) =ᵐ[volume.restrict S] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ u

def nativeSubsetVolumePreserving (S : Set V) (hS : MeasurableSet S) :
    MeasurePreserving ((↑) : S → V) (nativeCompactSubsetVolume S) (volume.restrict S) where
  measurable := measurable_subtype_coe
  map_eq := map_comap_subtype_coe hS volume

def nativeLpSubsetRestriction (S : Set V) (hS : MeasurableSet S) :
    Lp ℂ 2 (volume : Measure V) →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume S) :=
  (Lp.compMeasurePreservingₗᵢ ℝ ((↑) : S → V)
    (nativeSubsetVolumePreserving S hS)).toContinuousLinearMap ∘L nativeLpRestrictMeasure S

theorem nativeLpSubsetRestriction_norm_le (S : Set V) (hS : MeasurableSet S)
    (u : Lp ℂ 2 (volume : Measure V)) :
    ‖nativeLpSubsetRestriction S hS u‖ ≤ ‖u‖ := by
  change ‖Lp.compMeasurePreserving ((↑) : S → V)
    (nativeSubsetVolumePreserving S hS) (nativeLpRestrictMeasure S u)‖ ≤ ‖u‖
  rw [Lp.norm_compMeasurePreserving]
  exact nativeLpRestrictMeasure_norm_le S u

theorem nativeLpSubsetRestriction_ae (S : Set V) (hS : MeasurableSet S)
    (u : Lp ℂ 2 (volume : Measure V)) :
    (nativeLpSubsetRestriction S hS u : S → ℂ) =ᵐ[nativeCompactSubsetVolume S]
      (fun x => u x.val) := by
  have h := Lp.coeFn_compMeasurePreserving (nativeLpRestrictMeasure S u)
    (nativeSubsetVolumePreserving S hS)
  have h' := (ae_restrict_iff_subtype hS).mp (nativeLpRestrictMeasure_ae S u)
  exact h.trans h'

end KnotHolonomy.ContractRevision20261020.NativeRellich
