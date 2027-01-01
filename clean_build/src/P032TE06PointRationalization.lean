import P032TE06PointNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open DG01 DG01.RationalCap TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

def originalPointComparison (X : TopCat.{0}) (x : X) (r : ℕ) :
    (((qSubsetPair (puncture X x)).chainComplex coeff).homology r) ≃ₗ[ℚ]
      ((originalPunctureRelative X x).homology r) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) r).mapIso
    (originalPuncturePairComparison X x)).toLinearEquiv

def originalPointFromInteger (X : TopCat.{0}) (x : X) (r : ℕ) :
    integralLocalHomology r x →+ ((originalPunctureRelative X x).homology r) :=
  (originalPointComparison X x r).toAddMonoidHom.comp
    (integerToRationalRelativeH (puncture X x) r).hom.toAddMonoidHom

theorem originalPointFromInteger_natural {X Y : TopCat.{0}} (x : X) (y : Y)
    (f : X ⟶ Y) (h : Set.MapsTo f (puncture X x) (puncture Y y)) (r : ℕ)
    (z : integralLocalHomology r x) :
    HomologicalComplex.homologyMap (originalPunctureMap x y f h) r
      (originalPointFromInteger X x r z) =
      originalPointFromInteger Y y r (integralRelativeHomologyMap r f.hom h z) := by
  have he : (originalPuncturePairComparison X x).hom ≫ originalPunctureMap x y f h =
      qSubsetMap f.hom h ≫ (originalPuncturePairComparison Y y).hom := by
    simp [originalPunctureMap]
  have hm := congrArg (fun t => HomologicalComplex.homologyMap t r) he
  simp only [HomologicalComplex.homologyMap_comp] at hm
  have hv := ConcreteCategory.congr_hom hm
    ((integerToRationalRelativeH (puncture X x) r).hom z)
  change HomologicalComplex.homologyMap (originalPunctureMap x y f h) r
    (originalPointFromInteger X x r z) =
    HomologicalComplex.homologyMap (originalPuncturePairComparison Y y).hom r
      (HomologicalComplex.homologyMap (qSubsetMap f.hom h) r
        ((integerToRationalRelativeH (puncture X x) r).hom z)) at hv
  have hz := actual_integral_pair_map_readback f.hom h r z
  exact hv.trans (congrArg
    (HomologicalComplex.homologyMap (originalPuncturePairComparison Y y).hom r) hz)

theorem originalPointFromInteger_clears (X : TopCat.{0}) (x : X) (r : ℕ)
    (a : (originalPunctureRelative X x).homology r) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : integralLocalHomology r x,
      m • a = originalPointFromInteger X x r z := by
  obtain ⟨m,hm,z,hz⟩ := (PD04.actual_relative_integer_to_rational (puncture X x) r).1
    ((originalPointComparison X x r).symm a)
  refine ⟨m,hm,z,?_⟩
  have h := congrArg (originalPointComparison X x r) hz
  rw [map_nsmul, LinearEquiv.apply_symm_apply] at h
  exact h

theorem originalPointFromInteger_torsion (X : TopCat.{0}) (x : X) (r : ℕ)
    (z : integralLocalHomology r x) (hz : originalPointFromInteger X x r z = 0) :
    ∃ m : ℕ, 0 < m ∧ m • z = 0 := by
  apply (PD04.actual_relative_integer_to_rational (puncture X x) r).2 z
  apply (originalPointComparison X x r).injective
  exact hz.trans (map_zero _).symm

/-- Injectivity of the actual integral point map transfers through the fixed
coefficient comparison; no rational local equivalence is assumed. -/
theorem originalPunctureMap_injective_of_integral {X Y : TopCat.{0}} (x : X) (y : Y)
    (f : X ⟶ Y) (h : Set.MapsTo f (puncture X x) (puncture Y y)) (r : ℕ)
    (inj : Function.Injective (integralRelativeHomologyMap r f.hom h)) :
    Function.Injective (HomologicalComplex.homologyMap (originalPunctureMap x y f h) r) := by
  let F := (HomologicalComplex.homologyMap (originalPunctureMap x y f h) r).hom
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro a ha
  have ha0 : F a = 0 := LinearMap.mem_ker.mp ha
  obtain ⟨m,hm,z,hz⟩ := originalPointFromInteger_clears X x r a
  have hz0 : originalPointFromInteger Y y r (integralRelativeHomologyMap r f.hom h z) = 0 := by
    rw [← originalPointFromInteger_natural, ← hz]
    change F (m • a) = 0
    rw [map_nsmul, ha0, nsmul_zero]
  obtain ⟨k,hk,hkz⟩ := originalPointFromInteger_torsion Y y r _ hz0
  have zzero : k • z = 0 := inj ((map_nsmul _ k z).trans (hkz.trans (map_zero _).symm))
  have azero : k • (m • a) = 0 := by
    rw [hz, ← map_nsmul, zzero, map_zero]
  have clear (i : ℕ) (hi : 0 < i) (v : (originalPunctureRelative X x).homology r)
      (hv : i • v = 0) : v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℚ] at hv
    exact (smul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hi.ne')
  exact clear m hm a (clear k hk _ azero)

#print axioms originalPointFromInteger_natural
#print axioms originalPunctureMap_injective_of_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
