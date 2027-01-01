import Mathlib.LinearAlgebra.Isomorphisms

/-! The actual cocycle/coboundary quotient is the dual of the image of a
constructed chain projection. All hypotheses below are algebraic equations
of the projection and homotopy, supplied by the B/H/L construction. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05.QuotientDuality

variable {V₁ V₂ V₃ E : Type}
  [AddCommGroup V₁] [Module ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂]
  [AddCommGroup V₃] [Module ℚ V₃]
  [AddCommGroup E] [Module ℚ E]

def precompose (f : V₂ →ₗ[ℚ] V₁) :
    (V₁ →ₗ[ℚ] E) →ₗ[ℚ] (V₂ →ₗ[ℚ] E) where
  toFun a := a.comp f
  map_add' a b := by ext x; rfl
  map_smul' c a := by ext x; rfl

def cocycles (g : V₃ →ₗ[ℚ] V₂) : Submodule ℚ (V₂ →ₗ[ℚ] E) :=
  LinearMap.ker (precompose (E := E) g)

theorem cocycle_vanishes (g : V₃ →ₗ[ℚ] V₂) (a : cocycles (E := E) g) (z : V₃) :
    a.val (g z) = 0 :=
  congrArg (fun L : V₃ →ₗ[ℚ] E => L z) (LinearMap.mem_ker.mp a.property)

def coboundaryToCycles (f : V₂ →ₗ[ℚ] V₁) (g : V₃ →ₗ[ℚ] V₂)
    (hfg : ∀ z, f (g z) = 0) :
    (V₁ →ₗ[ℚ] E) →ₗ[ℚ] cocycles (E := E) g :=
  (precompose (E := E) f).codRestrict _ (fun a => by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    change a (f (g z)) = 0
    rw [hfg, map_zero])

def coboundaries (f : V₂ →ₗ[ℚ] V₁) (g : V₃ →ₗ[ℚ] V₂)
    (hfg : ∀ z, f (g z) = 0) : Submodule ℚ (cocycles (E := E) g) :=
  LinearMap.range (coboundaryToCycles (E := E) f g hfg)

abbrev cohomology (f : V₂ →ₗ[ℚ] V₁) (g : V₃ →ₗ[ℚ] V₂)
    (hfg : ∀ z, f (g z) = 0) :=
  cocycles (E := E) g ⧸ coboundaries (E := E) f g hfg

structure ProjectionContraction (f : V₂ →ₗ[ℚ] V₁) (g : V₃ →ₗ[ℚ] V₂) where
  P : V₂ →ₗ[ℚ] V₂
  Hlow : V₁ →ₗ[ℚ] V₂
  Hhigh : V₂ →ₗ[ℚ] V₃
  idempotent : ∀ z, P (P z) = P z
  d_projection : ∀ z, f (P z) = 0
  projection_d : ∀ z, P (g z) = 0
  homotopy : ∀ z, Hlow (f z) + g (Hhigh z) = z - P z

variable {f : V₂ →ₗ[ℚ] V₁} {g : V₃ →ₗ[ℚ] V₂}

def restriction (D : ProjectionContraction f g) :
    cocycles (E := E) g →ₗ[ℚ] (LinearMap.range D.P →ₗ[ℚ] E) where
  toFun a := a.val.comp (LinearMap.range D.P).subtype
  map_add' a b := by ext x; rfl
  map_smul' c a := by ext x; rfl

theorem boundaries_le_ker_restriction (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    coboundaries (E := E) f g hfg ≤ LinearMap.ker (restriction (E := E) D) := by
  rintro a ⟨b, rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  rintro ⟨z, v, rfl⟩
  change b (f (D.P v)) = 0
  rw [D.d_projection, map_zero]

theorem ker_restriction_le_boundaries (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    LinearMap.ker (restriction (E := E) D) ≤ coboundaries (E := E) f g hfg := by
  intro a ha
  refine ⟨a.val.comp D.Hlow, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change a.val (D.Hlow (f z)) = a.val z
  have hp : a.val (D.P z) = 0 :=
    congrArg (fun L : LinearMap.range D.P →ₗ[ℚ] E => L ⟨D.P z, ⟨z,rfl⟩⟩)
      (LinearMap.mem_ker.mp ha)
  have hd := cocycle_vanishes g a (D.Hhigh z)
  have hh := congrArg a.val (D.homotopy z)
  simpa only [map_add, map_sub, hp, hd, add_zero, sub_zero] using hh

def extendFromProjection (D : ProjectionContraction f g)
    (b : LinearMap.range D.P →ₗ[ℚ] E) : cocycles (E := E) g :=
  ⟨b.comp D.P.rangeRestrict, by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    change b (D.P.rangeRestrict (g z)) = 0
    have hz : D.P.rangeRestrict (g z) = 0 := by
      apply Subtype.ext
      exact D.projection_d z
    rw [hz, map_zero]⟩

theorem restriction_extend (D : ProjectionContraction f g)
    (b : LinearMap.range D.P →ₗ[ℚ] E) :
    restriction D (extendFromProjection D b) = b := by
  apply LinearMap.ext
  rintro ⟨z, v, rfl⟩
  change b (D.P.rangeRestrict (D.P v)) = b ⟨D.P v, ⟨v,rfl⟩⟩
  congr 1
  apply Subtype.ext
  exact D.idempotent v

def quotientRestriction (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    cohomology (E := E) f g hfg →ₗ[ℚ] (LinearMap.range D.P →ₗ[ℚ] E) :=
  (coboundaries (E := E) f g hfg).liftQ (restriction D)
    (boundaries_le_ker_restriction D hfg)

theorem quotientRestriction_injective (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    Function.Injective (quotientRestriction (E := E) D hfg) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot _ _ _ (ker_restriction_le_boundaries D hfg)

theorem quotientRestriction_surjective (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    Function.Surjective (quotientRestriction (E := E) D hfg) := by
  intro b
  refine ⟨(coboundaries (E := E) f g hfg).mkQ (extendFromProjection D b), ?_⟩
  exact restriction_extend D b

/-- Actual cocycle restriction gives the quotient-dual equivalence; no
finite-dimensionality or universal-coefficient assumption is used. -/
def cohomologyEquivProjectionDual (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    cohomology (E := E) f g hfg ≃ₗ[ℚ] (LinearMap.range D.P →ₗ[ℚ] E) :=
  LinearEquiv.ofBijective (quotientRestriction D hfg)
    ⟨quotientRestriction_injective D hfg, quotientRestriction_surjective D hfg⟩

theorem cohomologyEquivProjectionDual_mk (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) (a : cocycles (E := E) g)
    (z : LinearMap.range D.P) :
    cohomologyEquivProjectionDual D hfg ((coboundaries f g hfg).mkQ a) z = a.val z := rfl

def boundaryToCycles (f : V₂ →ₗ[ℚ] V₁) (g : V₃ →ₗ[ℚ] V₂)
    (hfg : ∀ z, f (g z) = 0) : V₃ →ₗ[ℚ] LinearMap.ker f :=
  g.codRestrict _ hfg

abbrev homologyQuotient (f : V₂ →ₗ[ℚ] V₁) (g : V₃ →ₗ[ℚ] V₂)
    (hfg : ∀ z, f (g z) = 0) :=
  LinearMap.ker f ⧸ LinearMap.range (boundaryToCycles f g hfg)

def cycleProjection (D : ProjectionContraction f g) :
    LinearMap.ker f →ₗ[ℚ] LinearMap.range D.P :=
  D.P.rangeRestrict.comp (LinearMap.ker f).subtype

theorem boundaries_le_ker_cycleProjection (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    LinearMap.range (boundaryToCycles f g hfg) ≤ LinearMap.ker (cycleProjection D) := by
  rintro a ⟨b,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  exact D.projection_d b

theorem ker_cycleProjection_le_boundaries (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    LinearMap.ker (cycleProjection D) ≤ LinearMap.range (boundaryToCycles f g hfg) := by
  intro z hz
  refine ⟨D.Hhigh z.val, ?_⟩
  apply Subtype.ext
  change g (D.Hhigh z.val) = z.val
  have hp : D.P z.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
  have hd : f z.val = 0 := z.property
  simpa only [hd, map_zero, zero_add, hp, sub_zero] using D.homotopy z.val

def homologyProjectionMap (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    homologyQuotient f g hfg →ₗ[ℚ] LinearMap.range D.P :=
  (LinearMap.range (boundaryToCycles f g hfg)).liftQ (cycleProjection D)
    (boundaries_le_ker_cycleProjection D hfg)

theorem homologyProjectionMap_injective (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) : Function.Injective (homologyProjectionMap D hfg) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot _ _ _ (ker_cycleProjection_le_boundaries D hfg)

theorem homologyProjectionMap_surjective (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) : Function.Surjective (homologyProjectionMap D hfg) := by
  rintro ⟨z,v,rfl⟩
  refine ⟨(LinearMap.range (boundaryToCycles f g hfg)).mkQ ⟨D.P v,D.d_projection v⟩, ?_⟩
  apply Subtype.ext
  exact D.idempotent v

def homologyEquivProjection (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    homologyQuotient f g hfg ≃ₗ[ℚ] LinearMap.range D.P :=
  LinearEquiv.ofBijective (homologyProjectionMap D hfg)
    ⟨homologyProjectionMap_injective D hfg,homologyProjectionMap_surjective D hfg⟩

/-- The universal coefficient equivalence is derived from the constructed
contraction on the actual cycles/boundaries quotients. -/
def actualQuotientUCT (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) :
    cohomology (E := E) f g hfg ≃ₗ[ℚ] (homologyQuotient f g hfg →ₗ[ℚ] E) :=
  (cohomologyEquivProjectionDual D hfg).trans
    (LinearEquiv.arrowCongr (homologyEquivProjection D hfg).symm (LinearEquiv.refl ℚ E))

theorem actualQuotientUCT_mk_mk (D : ProjectionContraction f g)
    (hfg : ∀ z, f (g z) = 0) (a : cocycles (E := E) g) (z : LinearMap.ker f) :
    actualQuotientUCT D hfg ((coboundaries f g hfg).mkQ a)
      ((LinearMap.range (boundaryToCycles f g hfg)).mkQ z) = a.val z.val := by
  change a.val (D.P z.val) = a.val z.val
  have hd : f z.val = 0 := z.property
  have hg := cocycle_vanishes g a (D.Hhigh z.val)
  have hh := congrArg a.val (D.homotopy z.val)
  rw [hd, map_zero, zero_add, hg, map_sub] at hh
  exact (sub_eq_zero.mp hh.symm).symm

#print axioms cohomologyEquivProjectionDual
#print axioms actualQuotientUCT

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05.QuotientDuality
