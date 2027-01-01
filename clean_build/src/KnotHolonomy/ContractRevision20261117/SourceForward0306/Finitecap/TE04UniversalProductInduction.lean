import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductIdentity

/-! Source-only CP010. The all-degree original unnormalized product equation.
Every helper ultimately consumes the given, unchanged TE03 AW and shuffle. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
open TE03.PureAW
open AD07.UniversalSingular
open KnotHolonomy.Topology.SingularLoopClass

private theorem originalPush_id_f (Z : TopCat.{0}) (k : ℕ) :
    (originalChainPush (𝟙 Z)).f k = 𝟙 _ := by
  apply shuffleOriginalChainHom_ext_units
  intro s
  rw [originalChainPush_unit]
  exact congrArg (originalUnit Z) (mapOriginalSimplex_id Z s)

private theorem originalPush_boundary {Z W : TopCat.{0}} (g : Z ⟶ W) (k : ℕ)
    (z : (chainComplexQ Z).X (k + 1)) :
    (chainComplexQ W).d (k + 1) k ((originalChainPush g).f (k + 1) z) =
      (originalChainPush g).f k ((chainComplexQ Z).d (k + 1) k z) :=
  congrArg (fun v : (chainComplexQ Z).X (k + 1) ⟶ (chainComplexQ W).X k => v z)
    ((originalChainPush g).comm (k + 1) k)

private theorem originalShAW_boundary (X Y : TopCat.{0}) (k : ℕ)
    (z : (chainComplexQ (actualProduct X Y)).X (k + 1)) :
    (chainComplexQ (actualProduct X Y)).d (k + 1) k ((originalShAWMap X Y).f (k + 1) z) =
      (originalShAWMap X Y).f k ((chainComplexQ (actualProduct X Y)).d (k + 1) k z) :=
  congrArg (fun v : (chainComplexQ (actualProduct X Y)).X (k + 1) ⟶
    (chainComplexQ (actualProduct X Y)).X k => v z)
    ((originalShAWMap X Y).comm (k + 1) k)

private theorem originalPush_universal_unit (X Y : TopCat.{0}) (k : ℕ)
    (s : originalSimplex (actualProduct X Y) k) :
    (originalChainPush (realizedCoordinatePair X Y k s)).f k
        (originalUnit (universalTop k) (realizePair (universalIdentityPair k))) =
      originalUnit (actualProduct X Y) s := by
  rw [originalChainPush_unit]
  exact congrArg (originalUnit (actualProduct X Y))
    (realizedCoordinatePair_universalIdentity X Y k s)

private theorem originalPush_universal_shAW (X Y : TopCat.{0}) (k : ℕ)
    (s : originalSimplex (actualProduct X Y) k) :
    (originalChainPush (realizedCoordinatePair X Y k s)).f k
        (formalRealize k k (formalUniversalShAW k)) =
      (originalShAWMap X Y).f k (originalUnit (actualProduct X Y) s) := by
  rw [universalShAW_realized_exact]
  let U := originalUnit (universalTop k) (realizePair (universalIdentityPair k))
  let f := realization X k (mapOriginalSimplex (actualProductFst X Y) s)
  let g := realization Y k (mapOriginalSimplex (actualProductSnd X Y) s)
  have h := congrArg (fun v : (chainComplexQ (universalTop k)).X k ⟶
      (chainComplexQ (actualProduct X Y)).X k => v U) (originalShAWMap_natural_f f g k)
  change (originalShAWMap X Y).f k
      ((originalChainPush (realizedCoordinatePair X Y k s)).f k U) =
    (originalChainPush (realizedCoordinatePair X Y k s)).f k
      ((originalShAWMap (standardTop k) (standardTop k)).f k U) at h
  rw [originalPush_universal_unit] at h
  exact h.symm

theorem originalShAW_degreeZero (X Y : TopCat.{0}) :
    (originalShAWMap X Y).f 0 = 𝟙 _ := by
  apply shuffleOriginalChainHom_ext_units
  intro s
  have h := originalPush_universal_shAW X Y 0 s
  rw [formalUniversalShAW_zero, formalRealize_unit, originalPush_universal_unit] at h
  exact h.symm

theorem originalKAdj_degreeZero (X Y : TopCat.{0}) :
    originalKAdj X Y 0 = 0 := by
  apply shuffleOriginalChainHom_ext_units
  intro s
  change originalKAdj X Y 0 (originalUnit (actualProduct X Y) s) = 0
  refine (originalKAdj_unit X Y 0 s).trans ?_
  change (originalChainPush (realizedCoordinatePair X Y 0 s)).f 1
    (formalRealize 0 1 0) = 0
  simp only [map_zero]

def universalResidual (k : ℕ) : FormalChain (k + 1) (k + 1) :=
  formalUnit (universalIdentityPair (k + 1)) - formalUniversalShAW (k + 1) -
    formalLowerFaceSum k (formalUniversalFiller k)

/-- Local induction interface, not an extra premise of the final result.
The previous-degree equation is carried out on a literal boundary. -/
private theorem residual_cycle_from_previous (k : ℕ)
    (hPrev : ∀ (X Y : TopCat.{0}) (z : (chainComplexQ (actualProduct X Y)).X (k + 1)),
      let C := chainComplexQ (actualProduct X Y)
      let dz := C.d (k + 1) k z
      dz - (originalShAWMap X Y).f k dz = C.d (k + 1) k (originalKAdj X Y k dz)) :
    formalBoundary (k + 1) k (universalResidual k) = 0 := by
  let Z := standardTop (k + 1)
  let C := chainComplexQ (actualProduct Z Z)
  let e : originalSimplex (actualProduct Z Z) (k + 1) :=
    realizePair (universalIdentityPair (k + 1))
  let z : C.X (k + 1) := originalUnit (actualProduct Z Z) e
  let v : C.X (k + 1) :=
    formalRealize (k + 1) (k + 1) (formalLowerFaceSum k (formalUniversalFiller k))
  have hL0 := originalKAdj_on_actual_boundary Z Z k e
  change originalKAdj Z Z k (C.d (k + 1) k z) =
    (originalChainPush (realizedCoordinatePair Z Z (k + 1) e)).f (k + 1) v at hL0
  have hE : realizedCoordinatePair Z Z (k + 1) e = 𝟙 (actualProduct Z Z) :=
    realizedCoordinatePair_universalSelf (k + 1)
  have hF : (originalChainPush (realizedCoordinatePair Z Z (k + 1) e)).f (k + 1) =
      𝟙 (C.X (k + 1)) :=
    (congrArg (fun f : actualProduct Z Z ⟶ actualProduct Z Z =>
      (originalChainPush f).f (k + 1)) hE).trans (originalPush_id_f (actualProduct Z Z) (k + 1))
  have hL : originalKAdj Z Z k (C.d (k + 1) k z) = v :=
    hL0.trans (congrArg (fun f : C.X (k + 1) ⟶ C.X (k + 1) => f v) hF)
  have hP := hPrev Z Z z
  apply formalRealize_injective (k + 1) k
  rw [map_zero, ← originalBoundary_formalRealize]
  rw [universalResidual]
  simp only [map_sub, formalRealize_unit, universalShAW_realized_exact]
  change C.d (k + 1) k (z - (originalShAWMap Z Z).f (k + 1) z) -
    C.d (k + 1) k v = 0
  rw [← hL]
  have hδ : C.d (k + 1) k (z - (originalShAWMap Z Z).f (k + 1) z) =
      C.d (k + 1) k z - (originalShAWMap Z Z).f k (C.d (k + 1) k z) := by
    exact (map_sub (C.d (k + 1) k).hom z _).trans
      (congrArg (fun b : C.X k => C.d (k + 1) k z - b)
        (originalShAW_boundary Z Z k z))
  rw [hδ]
  exact sub_eq_zero.mpr hP

private theorem originalKAdj_unit_of_cycle (k : ℕ)
    (hc : formalBoundary (k + 1) k (universalResidual k) = 0)
    (X Y : TopCat.{0}) (s : originalSimplex (actualProduct X Y) (k + 1)) :
    let C := chainComplexQ (actualProduct X Y)
    let z := originalUnit (actualProduct X Y) s
    z - (originalShAWMap X Y).f (k + 1) z =
      originalKAdj X Y k (C.d (k + 1) k z) +
        C.d (k + 2) (k + 1) (originalKAdj X Y (k + 1) z) := by
  let C := chainComplexQ (actualProduct X Y)
  let z := originalUnit (actualProduct X Y) s
  let P := originalChainPush (realizedCoordinatePair X Y (k + 1) s)
  have hfill : formalBoundary (k + 1) (k + 1) (formalUniversalFiller (k + 1)) =
      universalResidual k := by
    change formalBoundary (k + 1) (k + 1) (formalCone (k + 1) (k + 1) (universalResidual k)) = _
    rw [formalBoundary_cone_succ, hc, map_zero, sub_zero]
  have hD : C.d (k + 2) (k + 1) (originalKAdj X Y (k + 1) z) =
      P.f (k + 1) (formalRealize (k + 1) (k + 1) (universalResidual k)) := by
    rw [originalKAdj_unit, originalKOnUnit, actualUniversalKChain, originalPush_boundary,
      originalBoundary_formalRealize, hfill]
  change z - (originalShAWMap X Y).f (k + 1) z =
    originalKAdj X Y k (C.d (k + 1) k z) + C.d (k + 2) (k + 1) (originalKAdj X Y (k + 1) z)
  rw [hD, universalResidual]
  simp only [map_sub, formalRealize_unit]
  change z - (originalShAWMap X Y).f (k + 1) z =
    originalKAdj X Y k (C.d (k + 1) k z) +
      (P.f (k + 1) (originalUnit (universalTop (k + 1)) (realizePair (universalIdentityPair (k + 1)))) -
        P.f (k + 1) (formalRealize (k + 1) (k + 1) (formalUniversalShAW (k + 1))) -
        P.f (k + 1) (formalRealize (k + 1) (k + 1) (formalLowerFaceSum k (formalUniversalFiller k))))
  rw [show P = originalChainPush (realizedCoordinatePair X Y (k + 1) s) from rfl]
  rw [originalPush_universal_unit, originalPush_universal_shAW, ← originalKAdj_on_actual_boundary]
  abel

theorem original_unscaled_id_sub_shAW_succ (k : ℕ) (X Y : TopCat.{0})
    (z : (chainComplexQ (actualProduct X Y)).X (k + 1)) :
    let C := chainComplexQ (actualProduct X Y)
    z - (originalShAWMap X Y).f (k + 1) z =
      originalKAdj X Y k (C.d (k + 1) k z) +
        C.d (k + 2) (k + 1) (originalKAdj X Y (k + 1) z) := by
  induction k generalizing X Y with
  | zero =>
    have hc := residual_cycle_from_previous 0 (by
      intro X Y z
      simp [originalShAW_degreeZero, originalKAdj_degreeZero])
    let C := chainComplexQ (actualProduct X Y)
    have he : 𝟙 (C.X 1) - (originalShAWMap X Y).f 1 =
        C.d 1 0 ≫ originalKAdj X Y 0 + originalKAdj X Y 1 ≫ C.d 2 1 := by
      apply shuffleOriginalChainHom_ext_units
      intro s
      exact originalKAdj_unit_of_cycle 0 hc X Y s
    exact congrArg (fun a : C.X 1 ⟶ C.X 1 => a z) he
  | succ k ih =>
    have hc := residual_cycle_from_previous (k + 1) (by
      intro U V y
      let C := chainComplexQ (actualProduct U V)
      let dy := C.d (k + 2) (k + 1) y
      have h := ih U V dy
      have hdd : C.d (k + 1) k dy = 0 :=
        congrArg (fun a : C.X (k + 2) ⟶ C.X k => a y)
          (C.d_comp_d (k + 2) (k + 1) k)
      change dy - (originalShAWMap U V).f (k + 1) dy =
        originalKAdj U V k (C.d (k + 1) k dy) +
          C.d (k + 2) (k + 1) (originalKAdj U V (k + 1) dy) at h
      rw [hdd, map_zero, zero_add] at h
      exact h)
    let C := chainComplexQ (actualProduct X Y)
    have he : 𝟙 (C.X (k + 2)) - (originalShAWMap X Y).f (k + 2) =
        C.d (k + 2) (k + 1) ≫ originalKAdj X Y (k + 1) +
          originalKAdj X Y (k + 2) ≫ C.d (k + 3) (k + 2) := by
      apply shuffleOriginalChainHom_ext_units
      intro s
      exact originalKAdj_unit_of_cycle (k + 1) hc X Y s
    exact congrArg (fun a : C.X (k + 2) ⟶ C.X (k + 2) => a z) he

#print axioms originalShAW_degreeZero
#print axioms originalKAdj_degreeZero
#print axioms original_unscaled_id_sub_shAW_succ

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
