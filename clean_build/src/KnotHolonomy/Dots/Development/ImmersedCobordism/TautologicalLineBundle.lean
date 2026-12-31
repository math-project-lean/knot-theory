import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalTrivializations

/-! # The actual complex line-bundle structure and exact fiber transition direction -/
noncomputable section
open Set Function Topology Bundle
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
attribute [local instance] Classical.propDecidable

instance tautologicalFiberBundle : FiberBundle ℂ (fun s : BlowupSphere => tautologicalFiber s) where
  totalSpaceMk_isInducing' := tautologicalTotal_mk_isInducing
  trivializationAtlas' := range tautologicalTrivialization
  trivializationAt' s := if blowupHeight s ≠ -1 then tautologicalTrivialization false else tautologicalTrivialization true
  mem_baseSet_trivializationAt' s := by
    split_ifs with hn
    · exact hn
    · have hs : blowupHeight s ≠ 1 := by rw [not_not.mp hn]; norm_num
      exact hs
  trivialization_mem_atlas' s := by
    split_ifs
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

instance tautologicalTrivialization_memAtlas (b : Bool) : MemTrivializationAtlas (tautologicalTrivialization b) :=
  ⟨⟨b, rfl⟩⟩

def tautologicalTransitionCoefficient (a b : Bool) (s : BlowupSphere) : ℂ :=
  if a = b then 1 else if a then southSlope s else northSlope s

/-- These are changes of fiber coordinates, inverse to changes of unit frames. -/
theorem tautological_coordChangeL (a b : Bool) (s : BlowupSphere)
    (hs : s ∈ (tautologicalTrivialization a).baseSet ∩ (tautologicalTrivialization b).baseSet) :
    ((tautologicalTrivialization a).coordChangeL ℂ (tautologicalTrivialization b) s).toContinuousLinearMap =
      tautologicalTransitionCoefficient a b s • ContinuousLinearMap.id ℂ ℂ := by
  apply ContinuousLinearMap.ext
  intro u
  change (tautologicalTrivialization a).coordChangeL ℂ (tautologicalTrivialization b) s u = _
  rw [Bundle.Trivialization.coordChangeL_apply' (R := ℂ) _ _ hs]
  cases a <;> cases b
  · change u = (1 : ℂ) * u
    simp
  · change u * northSlope s = northSlope s * u
    ring
  · rfl
  · change u = (1 : ℂ) * u
    simp

theorem tautologicalTransitionCoefficient_continuousOn (a b : Bool) :
    ContinuousOn (tautologicalTransitionCoefficient a b)
      ((tautologicalTrivialization a).baseSet ∩ (tautologicalTrivialization b).baseSet) := by
  cases a <;> cases b
  · exact continuousOn_const
  · exact northSlope_continuousOn.mono inter_subset_left
  · exact southSlope_continuousOn.mono inter_subset_left
  · exact continuousOn_const

theorem tautological_coordChangeL_continuousOn (a b : Bool) :
    ContinuousOn (fun s => ((tautologicalTrivialization a).coordChangeL ℂ
      (tautologicalTrivialization b) s).toContinuousLinearMap)
      ((tautologicalTrivialization a).baseSet ∩ (tautologicalTrivialization b).baseSet) := by
  exact ((tautologicalTransitionCoefficient_continuousOn a b).smul continuousOn_const).congr
    (fun s hs => tautological_coordChangeL a b s hs)

instance tautologicalComplexVectorBundle : VectorBundle ℂ ℂ (fun s : BlowupSphere => tautologicalFiber s) where
  trivialization_linear' := by
    intro e he
    obtain ⟨b, rfl⟩ := (show e ∈ range tautologicalTrivialization from MemTrivializationAtlas.out (e := e))
    exact tautologicalTrivialization_isLinear b
  continuousOn_coordChange' := by
    intro e e' he he'
    obtain ⟨a, rfl⟩ := (show e ∈ range tautologicalTrivialization from MemTrivializationAtlas.out (e := e))
    obtain ⟨b, rfl⟩ := (show e' ∈ range tautologicalTrivialization from MemTrivializationAtlas.out (e := e'))
    exact tautological_coordChangeL_continuousOn a b

end KnotHolonomy.Dots.Development.ImmersedCobordism
