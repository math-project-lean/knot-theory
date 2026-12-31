import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineCover

/-! # Actual unitary frame transition functions and their cocycle identities -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

/-- Coordinates from frame i to frame j: the target frame is the first Hermitian argument. -/
def globalSiteLineTransitionCoefficient (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i j : Option Bool) (q : GlobalBlowup d) : ℂ :=
  if i = none ∧ j = none then 1 else
    physicalHermitian (globalSiteLineFrame d y j q).val (globalSiteLineFrame d y i q).val

theorem globalSiteLineTransitionCoefficient_local (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i j : Option Bool) (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (hi : q ∈ globalSiteLineBaseSet d y i) (hj : q ∈ globalSiteLineBaseSet d y j) :
    globalSiteLineTransitionCoefficient d y i j q =
      physicalHermitian (globalSiteLineFrame d y j q).val (globalSiteLineFrame d y i q).val := by
  unfold globalSiteLineTransitionCoefficient
  split_ifs with he
  · rcases he with ⟨rfl,rfl⟩
    exact (globalSiteLineFrame_unit d y none q hq hi).symm
  · rfl

theorem globalSiteLineBaseSet_off_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hq : q ∉ globalLocalSiteImage d y)
    (hi : q ∈ globalSiteLineBaseSet d y i) : i = none := by
  cases i with
  | none => rfl
  | some s => exact (hq (globalCompactFormNativeChart_source_subset d y s hi)).elim

theorem globalSiteLineTransitionCoefficient_self (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hi : q ∈ globalSiteLineBaseSet d y i) :
    globalSiteLineTransitionCoefficient d y i i q = 1 := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineTransitionCoefficient_local d y i i q hq hi hi]
    exact globalSiteLineFrame_unit d y i q hq hi
  · rw [globalSiteLineBaseSet_off_image d y i q hq hi]
    simp [globalSiteLineTransitionCoefficient]

theorem globalSiteLineTransitionCoefficient_comp (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i j k : Option Bool) (q : GlobalBlowup d)
    (hi : q ∈ globalSiteLineBaseSet d y i) (hj : q ∈ globalSiteLineBaseSet d y j)
    (hk : q ∈ globalSiteLineBaseSet d y k) :
    globalSiteLineTransitionCoefficient d y j k q * globalSiteLineTransitionCoefficient d y i j q =
      globalSiteLineTransitionCoefficient d y i k q := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineTransitionCoefficient_local d y j k q hq hj hk,
      globalSiteLineTransitionCoefficient_local d y i j q hq hi hj,
      globalSiteLineTransitionCoefficient_local d y i k q hq hi hk]
    exact tautological_unit_transition_product (localBlowupSphere (globalFormSiteInverse d y q))
      (globalSiteLineFrame d y i q) (globalSiteLineFrame d y j q) (globalSiteLineFrame d y k q)
      (globalSiteLineFrame_unit d y j q hq hj)
  · rw [globalSiteLineBaseSet_off_image d y i q hq hi,
      globalSiteLineBaseSet_off_image d y j q hq hj,
      globalSiteLineBaseSet_off_image d y k q hq hk]
    simp [globalSiteLineTransitionCoefficient]

theorem globalSiteLineTransitionCoefficient_normSq (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i j : Option Bool) (q : GlobalBlowup d)
    (hi : q ∈ globalSiteLineBaseSet d y i) (hj : q ∈ globalSiteLineBaseSet d y j) :
    Complex.normSq (globalSiteLineTransitionCoefficient d y i j q) = 1 := by
  by_cases hq : q ∈ globalLocalSiteImage d y
  · rw [globalSiteLineTransitionCoefficient_local d y i j q hq hi hj]
    exact tautological_unit_transition_normSq (localBlowupSphere (globalFormSiteInverse d y q))
      (globalSiteLineFrame d y i q) (globalSiteLineFrame d y j q)
      (globalSiteLineFrame_unit d y i q hq hi) (globalSiteLineFrame_unit d y j q hq hj)
  · rw [globalSiteLineBaseSet_off_image d y i q hq hi,
      globalSiteLineBaseSet_off_image d y j q hq hj]
    simp [globalSiteLineTransitionCoefficient]

theorem globalSiteLineTransitionCoefficient_smoothOn (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i j : Option Bool) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ (globalSiteLineTransitionCoefficient d y i j)
      (globalSiteLineBaseSet d y i ∩ globalSiteLineBaseSet d y j) := by
  intro q hq
  by_cases he : i = none ∧ j = none
  · rcases he with ⟨rfl,rfl⟩
    have hf : globalSiteLineTransitionCoefficient d y none none = (fun _ => (1 : ℂ)) := by
      funext z
      simp [globalSiteLineTransitionCoefficient]
    rw [hf]
    exact contMDiffWithinAt_const
  · have hloc : q ∈ globalLocalSiteImage d y := by
      by_contra hn
      exact he ⟨globalSiteLineBaseSet_off_image d y i q hn hq.1,
        globalSiteLineBaseSet_off_image d y j q hn hq.2⟩
    have hfi := globalSiteLineFrame_value_smoothAt d y i q hloc hq.1
    have hfj := globalSiteLineFrame_value_smoothAt d y j q hloc hq.2
    have hc := (physicalHermitianBilinear.contDiff.contMDiff.contMDiffAt.comp q hfj).clm_apply hfi
    have hf : globalSiteLineTransitionCoefficient d y i j =
        fun z => physicalHermitian (globalSiteLineFrame d y j z).val (globalSiteLineFrame d y i z).val := by
      funext z
      simp only [globalSiteLineTransitionCoefficient, he, ite_false]
    rw [hf]
    exact hc.contMDiffWithinAt

end KnotHolonomy.Dots.Development.ImmersedCobordism
