import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExceptionalEmbeddings

/-! # The unique actual exceptional/perturbed-sphere intersection after global gluing -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

@[simp] theorem globalExceptionalPerturbation_south_zero (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    globalExceptionalPerturbation d y ε hε (southSphere 0) = globalExceptionalMap d y (southSphere 0) := by
  apply congrArg (globalLocalSiteInclusion d y)
  apply Subtype.ext
  exact exceptionalPerturbation_south_zero ε

/-- Both actual sphere parameters at the global intersection are uniquely determined. -/
theorem globalExceptionalPerturbation_eq_exceptional_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (hε0 : ε ≠ 0) (s t : BlowupSphere) :
    globalExceptionalPerturbation d y ε hε s = globalExceptionalMap d y t ↔
      s = southSphere 0 ∧ t = southSphere 0 := by
  constructor
  · intro h
    have he : exceptionalPerturbation ε s = exceptionalPoint t :=
      congrArg Subtype.val ((globalLocalSiteInclusion_isOpenEmbedding d y).injective h)
    have hm : exceptionalPerturbation ε s ∈ exceptionalFiber := by
      rw [he]
      rfl
    have hs := (exceptionalPerturbation_mem_exceptional_iff ε hε0 s).mp hm
    have ht : s = t := congrArg localBlowupSphere he
    exact ⟨hs, ht.symm.trans hs⟩
  · rintro ⟨rfl, rfl⟩
    exact globalExceptionalPerturbation_south_zero d y ε hε

/-- The actual globally glued sphere ranges have exactly one common point. -/
theorem globalExceptionalPerturbation_inter_exceptional (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (hε0 : ε ≠ 0) :
    range (globalExceptionalPerturbation d y ε hε) ∩ range (globalExceptionalMap d y) =
      {globalExceptionalMap d y (southSphere 0)} := by
  ext x
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have h := (globalExceptionalPerturbation_eq_exceptional_iff d y ε hε hε0 s t).mp (hs.trans ht.symm)
    exact ht.symm.trans (congrArg (globalExceptionalMap d y) h.2)
  · intro hx
    have heq : x = globalExceptionalMap d y (southSphere 0) := hx
    subst x
    exact ⟨⟨southSphere 0, globalExceptionalPerturbation_south_zero d y ε hε⟩, ⟨southSphere 0, rfl⟩⟩

/-- No other site's exceptional sphere enters this actual local perturbation. -/
theorem globalExceptionalPerturbation_disjoint_other (d : ImmersedDisk K) (y z : ActualDoublePoint d)
    (hyz : y ≠ z) (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    Disjoint (range (globalExceptionalPerturbation d y ε hε)) (range (globalExceptionalMap d z)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s, hs⟩ ⟨t, ht⟩
  have he := globalLocalInclusion_injective d (hs.trans ht.symm)
  exact hyz (congrArg Sigma.fst he)

end KnotHolonomy.Dots.Development.ImmersedCobordism
