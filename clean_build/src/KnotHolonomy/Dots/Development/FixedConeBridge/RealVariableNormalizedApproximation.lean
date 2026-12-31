import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableFixedSupportGraphApproximation
import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableWeakDistribution
import KnotHolonomy.Dots.Development.EuclideanDirac.NormalizedMollifier
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Actual normalized compact graph approximation from the real weak equation

The kernel is the supplied genuine normalized compact bump, and the scales
are exactly 1/(n+1). Neither a kernel normalization assumption nor an auxiliary
approximating sequence remains in the theorem hypotheses. Native coordinate
and graph consumers still use their actual weak equation and genuine plateau.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

/-- Actual real compact Schwartz graph approximation with a fixed supplied
normalized mollifier and a fixed explicit sequence of positive scales. -/
theorem exists_real_variable_compact_graph_sequence
    (chi : 𝓢(Spatial, ℂ)) (hchi : HasCompactSupport (chi : Spatial → ℂ))
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U G : RealSpatialL2)
    (hw : RealVariableWeakPairing a b U G)
    (hfix : schwartzL2Product chi (complexifyRealL2 U) = complexifyRealL2 U) :
    ∃ f : ℕ → 𝓢(Spatial, RealForm),
      (∀ n, HasCompactSupport (f n : Spatial → RealForm)) ∧
      (∀ n, tsupport (f n) ⊆ tsupport chi) ∧
      Tendsto (fun n => ((f n).toLp 2 volume,realVariableSchwartzOutput a b (f n)))
        atTop (𝓝 (U,G)) := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨f,hc,hs,hlim⟩ := exists_real_variable_compact_weak_graph_sequence_of_fixed_value
    chi hchi a b normalizedMollifier normalizedMollifier_compact normalizedMollifier_integral
    e he ht (complexifyRealL2 U) (complexifyRealL2 G)
    (real_variable_weak_pairing_distribution a b U G hw) hfix
  refine ⟨f,hc,hs,?_⟩
  simpa only [spatialRealRecoveryL2_complexifyRealL2] using hlim

/-- A genuine real plateau fixing the real representative fixes the actual
complexified L2 input exactly. -/
theorem real_cutoff_complexify_fixed_value
    (chi : 𝓢(Spatial, ℝ)) (U : RealSpatialL2)
    (hfix : ∀ᵐ x : Spatial ∂volume, chi x • U x = U x) :
    schwartzL2Product (realSchwartz chi) (complexifyRealL2 U) = complexifyRealL2 U := by
  apply Lp.ext
  filter_upwards [schwartzL2Product_ae (realSchwartz chi) (complexifyRealL2 U),
    complexifyRealL2_ae U,hfix] with x hp hu hx
  rw [hp,hu]
  have he := congrArg realEmbedding hx
  rw [map_smul] at he
  simpa only [realSchwartz_apply,RCLike.real_smul_eq_coe_smul (K := ℂ)] using! he

/-- The final generic real approximation consumer for the literal real weak
equation and the actual real cutoff used by native coordinate transport. -/
theorem exists_real_variable_compact_graph_sequence_of_real_cutoff
    (chi : 𝓢(Spatial, ℝ)) (hchi : HasCompactSupport (chi : Spatial → ℝ))
    (a : Fin 3 → 𝓢(Spatial, RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial, RealForm →L[ℝ] RealForm)) (U G : RealSpatialL2)
    (hw : RealVariableWeakPairing a b U G)
    (hfix : ∀ᵐ x : Spatial ∂volume, chi x • U x = U x) :
    ∃ f : ℕ → 𝓢(Spatial, RealForm),
      (∀ n, HasCompactSupport (f n : Spatial → RealForm)) ∧
      (∀ n, tsupport (f n) ⊆ tsupport chi) ∧
      Tendsto (fun n => ((f n).toLp 2 volume,realVariableSchwartzOutput a b (f n)))
        atTop (𝓝 (U,G)) := by
  have hc : HasCompactSupport (realSchwartz chi : Spatial → ℂ) :=
    hchi.comp_left Complex.ofReal_zero
  have hs : tsupport (realSchwartz chi) ⊆ tsupport chi :=
    tsupport_comp_subset Complex.ofReal_zero chi
  obtain ⟨f,hf,hfs,hlim⟩ := exists_real_variable_compact_graph_sequence
    (realSchwartz chi) hc a b U G hw (real_cutoff_complexify_fixed_value chi U hfix)
  exact ⟨f,hf,fun n => (hfs n).trans hs,hlim⟩

end KnotHolonomy.Dots.Development.FixedConeBridge
