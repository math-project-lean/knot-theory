import KnotHolonomy.Handoff20261011.BirthMeridionalCohomology
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Native meridional cohomology transport through an actual group equivalence

All cocycles use the original real su2 adjoint representation.  The H1 map is
Mathlib's map induced by the group equivalence and the identity on that same
carrier.  Its commutation with the actual H1 quotient is proved before the
meridional image is restricted.  No dimension, kernel, or analytical input is
assumed by this transport.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.BirthMeridionalTransport

open CategoryTheory
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open BirthMeridionalCohomology
attribute [local instance] LieRing.ofAssociativeRing
local instance transportSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

variable {G L : Type} [Group G] [Group L]

/-- Reindex actual adjoint cocycles through the group equivalence, keeping
the coefficient carrier and its real-linear operations literally fixed. -/
def adjointCocyclesCompEquiv (ρ : L →* SU2) (e : G ≃* L) :
    groupCohomology.cocycles₁ (adjointRep (ρ.comp e.toMonoidHom)) ≃ₗ[ℝ]
      groupCohomology.cocycles₁ (adjointRep ρ) where
  toFun τ := ⟨fun g => τ (e.symm g), by
    apply (groupCohomology.mem_cocycles₁_iff _).mpr
    intro g h
    have hτ := (groupCohomology.mem_cocycles₁_iff
      (A := adjointRep (ρ.comp e.toMonoidHom)) τ).mp τ.property (e.symm g) (e.symm h)
    change τ (e.symm g * e.symm h) =
      adjointLinear (ρ (e (e.symm g))) (τ (e.symm h)) + τ (e.symm g) at hτ
    change τ (e.symm (g * h)) = adjointLinear (ρ g) (τ (e.symm h)) + τ (e.symm g)
    simpa only [map_mul, MulEquiv.apply_symm_apply] using hτ⟩
  invFun τ := ⟨fun g => τ (e g), by
    apply (groupCohomology.mem_cocycles₁_iff _).mpr
    intro g h
    have hτ := (groupCohomology.mem_cocycles₁_iff (A := adjointRep ρ) τ).mp
      τ.property (e g) (e h)
    change τ (e g * e h) = adjointLinear (ρ (e g)) (τ (e h)) + τ (e g) at hτ
    change τ (e (g * h)) = adjointLinear (ρ (e g)) (τ (e h)) + τ (e g)
    simpa only [map_mul] using hτ⟩
  left_inv τ := by
    apply groupCohomology.cocycles₁_ext
    intro g
    exact congrArg τ (e.symm_apply_apply g)
  right_inv τ := by
    apply groupCohomology.cocycles₁_ext
    intro g
    exact congrArg τ (e.apply_symm_apply g)
  map_add' τ σ := rfl
  map_smul' r τ := rfl

@[simp] theorem adjointCocyclesCompEquiv_apply (ρ : L →* SU2) (e : G ≃* L)
    (τ : groupCohomology.cocycles₁ (adjointRep (ρ.comp e.toMonoidHom))) (g : L) :
    adjointCocyclesCompEquiv ρ e τ g = τ (e.symm g) := rfl

/-- The native ordinary H1 isomorphism induced by e and the identity on su2. -/
def adjointH1CompEquiv (ρ : L →* SU2) (e : G ≃* L) :
    groupCohomology.H1 (adjointRep (ρ.comp e.toMonoidHom)) ≃ₗ[ℝ]
      groupCohomology.H1 (adjointRep ρ) :=
  (groupCohomology.mapIso (A := adjointRep ρ)
    (B := adjointRep (ρ.comp e.toMonoidHom)) e (LinearEquiv.refl ℝ su2)
    (fun g => by rfl) 1).toLinearEquiv

/-- The native H1 map agrees with the explicitly reindexed genuine cocycle. -/
theorem adjointH1CompEquiv_H1π (ρ : L →* SU2) (e : G ≃* L)
    (τ : groupCohomology.cocycles₁ (adjointRep (ρ.comp e.toMonoidHom))) :
    adjointH1CompEquiv ρ e
        (groupCohomology.H1π (adjointRep (ρ.comp e.toMonoidHom)) τ) =
      groupCohomology.H1π (adjointRep ρ) (adjointCocyclesCompEquiv ρ e τ) := by
  let φ : Rep.res e.symm.toMonoidHom (adjointRep (ρ.comp e.toMonoidHom)) ⟶ adjointRep ρ :=
    Rep.ofHom ⟨(LinearEquiv.refl ℝ su2).toLinearMap, fun g => by
      apply LinearMap.ext
      intro X
      change adjointLinear (ρ (e (e.symm g))) X = adjointLinear (ρ g) X
      rw [e.apply_symm_apply]⟩
  change groupCohomology.map e.symm.toMonoidHom φ 1
      (groupCohomology.H1π (adjointRep (ρ.comp e.toMonoidHom)) τ) = _
  exact groupCohomology.H1π_comp_map_apply e.symm.toMonoidHom φ τ

/-- Meridian tangency is transported using the same meridian element under e. -/
theorem adjointCocyclesCompEquiv_mem_meridional_iff (ρ : L →* SU2) (e : G ≃* L)
    (μ : G) (τ : groupCohomology.cocycles₁ (adjointRep (ρ.comp e.toMonoidHom))) :
    adjointCocyclesCompEquiv ρ e τ ∈ meridionalCocycles ρ (e μ) ↔
      τ ∈ meridionalCocycles (ρ.comp e.toMonoidHom) μ := by
  rw [mem_meridionalCocycles, mem_meridionalCocycles]
  change τ (e.symm (e μ)) ∈ LinearMap.range (adjointDifference (ρ (e μ))) ↔
    τ μ ∈ LinearMap.range (adjointDifference (ρ (e μ)))
  rw [e.symm_apply_apply]

/-- Restrict the actual cocycle reindexing to the actual meridional submodules. -/
def adjointMeridionalCocyclesCompEquiv (ρ : L →* SU2) (e : G ≃* L) (μ : G) :
    meridionalCocycles (ρ.comp e.toMonoidHom) μ ≃ₗ[ℝ]
      meridionalCocycles ρ (e μ) where
  toFun τ := ⟨adjointCocyclesCompEquiv ρ e τ.val,
    (adjointCocyclesCompEquiv_mem_meridional_iff ρ e μ τ.val).mpr τ.property⟩
  invFun τ := ⟨(adjointCocyclesCompEquiv ρ e).symm τ.val, by
    apply (adjointCocyclesCompEquiv_mem_meridional_iff ρ e μ _).mp
    simpa only [LinearEquiv.apply_symm_apply] using τ.property⟩
  left_inv τ := by
    apply Subtype.ext
    exact (adjointCocyclesCompEquiv ρ e).symm_apply_apply τ.val
  right_inv τ := by
    apply Subtype.ext
    exact (adjointCocyclesCompEquiv ρ e).apply_symm_apply τ.val
  map_add' τ σ := by
    apply Subtype.ext
    exact (adjointCocyclesCompEquiv ρ e).map_add τ.val σ.val
  map_smul' r τ := by
    apply Subtype.ext
    exact (adjointCocyclesCompEquiv ρ e).map_smul r τ.val

/-- The induced native H1 map preserves exactly the actual meridional image. -/
theorem adjointH1CompEquiv_mem_meridionalImage_iff (ρ : L →* SU2) (e : G ≃* L)
    (μ : G) (x : groupCohomology.H1 (adjointRep (ρ.comp e.toMonoidHom))) :
    adjointH1CompEquiv ρ e x ∈ meridionalH1Image ρ (e μ) ↔
      x ∈ meridionalH1Image (ρ.comp e.toMonoidHom) μ := by
  constructor
  · rintro ⟨σ, hσ⟩
    let τ := (adjointMeridionalCocyclesCompEquiv ρ e μ).symm σ
    refine ⟨τ, (adjointH1CompEquiv ρ e).injective ?_⟩
    change adjointH1CompEquiv ρ e
      (groupCohomology.H1π (adjointRep (ρ.comp e.toMonoidHom)) τ.val) = _
    rw [adjointH1CompEquiv_H1π]
    have he : adjointCocyclesCompEquiv ρ e τ.val = σ.val :=
      congrArg Subtype.val ((adjointMeridionalCocyclesCompEquiv ρ e μ).apply_symm_apply σ)
    rw [he]
    exact hσ
  · rintro ⟨τ, rfl⟩
    refine ⟨adjointMeridionalCocyclesCompEquiv ρ e μ τ, ?_⟩
    exact (adjointH1CompEquiv_H1π ρ e τ.val).symm

/-- Restriction of the native ordinary H1 isomorphism, with no replacement quotient. -/
def adjointMeridionalH1CompEquiv (ρ : L →* SU2) (e : G ≃* L) (μ : G) :
    meridionalH1Image (ρ.comp e.toMonoidHom) μ ≃ₗ[ℝ]
      meridionalH1Image ρ (e μ) where
  toFun x := ⟨adjointH1CompEquiv ρ e x.val,
    (adjointH1CompEquiv_mem_meridionalImage_iff ρ e μ x.val).mpr x.property⟩
  invFun x := ⟨(adjointH1CompEquiv ρ e).symm x.val, by
    apply (adjointH1CompEquiv_mem_meridionalImage_iff ρ e μ _).mp
    simpa only [LinearEquiv.apply_symm_apply] using x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (adjointH1CompEquiv ρ e).symm_apply_apply x.val
  right_inv x := by
    apply Subtype.ext
    exact (adjointH1CompEquiv ρ e).apply_symm_apply x.val
  map_add' x y := by
    apply Subtype.ext
    exact (adjointH1CompEquiv ρ e).map_add x.val y.val
  map_smul' r x := by
    apply Subtype.ext
    exact (adjointH1CompEquiv ρ e).map_smul r x.val

@[simp] theorem adjointMeridionalH1CompEquiv_val (ρ : L →* SU2) (e : G ≃* L) (μ : G)
    (x : meridionalH1Image (ρ.comp e.toMonoidHom) μ) :
    (adjointMeridionalH1CompEquiv ρ e μ x).val = adjointH1CompEquiv ρ e x.val := rfl

end KnotHolonomy.Handoff20261011.BirthMeridionalTransport
