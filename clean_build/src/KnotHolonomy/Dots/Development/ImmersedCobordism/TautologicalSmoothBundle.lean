import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalUnitaryClutching
import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereAtlas
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! # Actual real smooth vector-bundle atlas on the same complex line bundle -/
noncomputable section
open Set Function Topology Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

instance tautologicalNorthTrivialization_isLinear_real : tautologicalNorthTrivialization.IsLinear ℝ where
  linear s _ := (((LinearMap.fst ℂ ℂ ℂ).comp (tautologicalFiber s).subtype).restrictScalars ℝ).isLinear

instance tautologicalSouthTrivialization_isLinear_real : tautologicalSouthTrivialization.IsLinear ℝ where
  linear s _ := (((LinearMap.snd ℂ ℂ ℂ).comp (tautologicalFiber s).subtype).restrictScalars ℝ).isLinear

instance tautologicalTrivialization_isLinear_real (b : Bool) : (tautologicalTrivialization b).IsLinear ℝ := by
  cases b
  · exact tautologicalNorthTrivialization_isLinear_real
  · exact tautologicalSouthTrivialization_isLinear_real

def tautologicalRealTransition (a b : Bool) (s : BlowupSphere) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.lsmul ℝ ℂ (tautologicalTransitionCoefficient a b s)

theorem tautological_real_coordChangeL (a b : Bool) (s : BlowupSphere)
    (hs : s ∈ (tautologicalTrivialization a).baseSet ∩ (tautologicalTrivialization b).baseSet) :
    ((tautologicalTrivialization a).coordChangeL ℝ (tautologicalTrivialization b) s).toContinuousLinearMap =
      tautologicalRealTransition a b s := by
  apply ContinuousLinearMap.ext
  intro u
  change (tautologicalTrivialization a).coordChangeL ℝ (tautologicalTrivialization b) s u = _
  rw [Bundle.Trivialization.coordChangeL_apply' (R := ℝ) _ _ hs]
  cases a <;> cases b
  · change u = (1 : ℂ) * u
    simp
  · change u * northSlope s = northSlope s * u
    ring
  · rfl
  · change u = (1 : ℂ) * u
    simp

theorem tautologicalTransitionCoefficient_smoothOn (a b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (tautologicalTransitionCoefficient a b)
      ((tautologicalTrivialization a).baseSet ∩ (tautologicalTrivialization b).baseSet) := by
  cases a <;> cases b
  · exact contMDiffOn_const
  · exact (contMDiffOn_of_mem_maximalAtlas northSphereChart_mem_maximalAtlas).mono inter_subset_left
  · exact (contMDiffOn_of_mem_maximalAtlas southSphereChart_mem_maximalAtlas).mono inter_subset_left
  · exact contMDiffOn_const

theorem tautologicalRealTransition_smoothOn (a b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (tautologicalRealTransition a b)
      ((tautologicalTrivialization a).baseSet ∩ (tautologicalTrivialization b).baseSet) :=
  (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)).contDiff.contMDiff.comp_contMDiffOn
    (tautologicalTransitionCoefficient_smoothOn a b)

theorem tautological_real_coordChangeL_smoothOn (a b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (fun s => ((tautologicalTrivialization a).coordChangeL ℝ (tautologicalTrivialization b) s).toContinuousLinearMap)
      ((tautologicalTrivialization a).baseSet ∩ (tautologicalTrivialization b).baseSet) :=
  (tautologicalRealTransition_smoothOn a b).congr (fun s hs => tautological_real_coordChangeL a b s hs)

instance tautologicalRealVectorBundle : VectorBundle ℝ ℂ (fun s : BlowupSphere => tautologicalFiber s) where
  trivialization_linear' := by
    intro e he
    obtain ⟨b, rfl⟩ := (show e ∈ range tautologicalTrivialization from MemTrivializationAtlas.out (e := e))
    exact tautologicalTrivialization_isLinear_real b
  continuousOn_coordChange' := by
    intro e e' he he'
    obtain ⟨a, rfl⟩ := (show e ∈ range tautologicalTrivialization from MemTrivializationAtlas.out (e := e))
    obtain ⟨b, rfl⟩ := (show e' ∈ range tautologicalTrivialization from MemTrivializationAtlas.out (e := e'))
    exact (tautological_real_coordChangeL_smoothOn a b).continuousOn

instance tautologicalContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ ℂ (fun s : BlowupSphere => tautologicalFiber s) 𝓘(ℝ, ℂ) where
  contMDiffOn_coordChangeL := by
    intro e e' he he'
    obtain ⟨a, rfl⟩ := (show e ∈ range tautologicalTrivialization from MemTrivializationAtlas.out (e := e))
    obtain ⟨b, rfl⟩ := (show e' ∈ range tautologicalTrivialization from MemTrivializationAtlas.out (e := e'))
    exact tautological_real_coordChangeL_smoothOn a b

end KnotHolonomy.Dots.Development.ImmersedCobordism
