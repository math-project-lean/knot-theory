import SC25RationalImageCycle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

/-- Original coefficient localization transports injectivity for any
continuous relative map. The proof uses the actual denominator-clearing
and torsion-kernel theorems for the retained rationalization map. -/
theorem rationalMap_injective_of_integral
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) {A : Set X} {B : Set Y} (f : C(X,Y)) (hf : MapsTo (⇑f) A B)
    (hinj : Function.Injective (integralRelativeHomologyMap k f hf)) :
    Function.Injective (HomologicalComplex.homologyMap
      (DG01.RationalCap.qSubsetMap f hf) k).hom := by
  let L := (HomologicalComplex.homologyMap (DG01.RationalCap.qSubsetMap f hf) k).hom
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro y hy
  have gy : L y = 0 := LinearMap.mem_ker.mp hy
  obtain ⟨m,hm,z,hz⟩ := (PD04.actual_relative_integer_to_rational A k).1 y
  have hz0 : (DG01.RationalCap.integerToRationalRelativeH B k).hom
      (integralRelativeHomologyMap k f hf z) = 0 := by
    rw [rationalImageClass_natural,← hz]
    change L (m • y) = 0
    rw [map_nsmul,gy,nsmul_zero]
  obtain ⟨l,hl,hT⟩ := (PD04.actual_relative_integer_to_rational B k).2
    (integralRelativeHomologyMap k f hf z) hz0
  have hZ : l • z = 0 := by
    apply hinj
    rw [map_nsmul,hT,map_zero]
  have hY : l • (m • y) = 0 := by
    exact (congrArg (fun t => l • t) hz).trans
      ((map_nsmul (DG01.RationalCap.integerToRationalRelativeH A k).hom l z).symm.trans
        ((congrArg (DG01.RationalCap.integerToRationalRelativeH A k).hom hZ).trans
          (map_zero (DG01.RationalCap.integerToRationalRelativeH A k).hom)))
  have clearPositive : ∀ (j : ℕ), 0 < j →
      ∀ v : ((DG01.RationalCap.qSubsetPair A).chainComplex DG01.coeff).homology k,
        j • v = 0 → v = 0 := by
    intro j hj v hv
    apply (smul_eq_zero.mp (show (j : ℚ) • v = 0 by
      simpa only [Nat.cast_smul_eq_nsmul] using hv)).resolve_left
    exact Nat.cast_ne_zero.mpr hj.ne'
  exact show y = 0 from clearPositive m hm y (clearPositive l hl (m • y) hY)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
