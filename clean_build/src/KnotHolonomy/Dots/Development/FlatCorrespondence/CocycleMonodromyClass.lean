import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleCoverTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveMonodromyCohomology

/-! Exact native H1 class of the constructed affine correction cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance cocycleClassSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- The original native cocycle changes under an actual group conjugation by
this explicit coboundary term, with the actual Ad rho convention. -/
theorem cocycle_adjoint_conjugation {G : Type} [Group G] (ρ : G →* SU2)
    (c : groupCohomology.cocycles₁ (adjointRep ρ)) (q g : G) :
    adjointLinear (ρ q) (c (q⁻¹ * g * q)) =
      c g + (adjointLinear (ρ g) (c q) - c q) := by
  have hc (a d : G) : c (a * d) = adjointLinear (ρ a) (c d) + c a :=
    (groupCohomology.mem_cocycles₁_iff c).mp c.property a d
  have hi : adjointLinear (ρ q) (c q⁻¹) = -c q :=
    groupCohomology.cocycles₁_map_inv c q
  rw [mul_assoc, hc q⁻¹ (g * q), map_add, map_inv, adjointLinear_apply_inv_cancel, hi, hc g q]
  abel

variable {M : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (c : groupCohomology.cocycles₁ (adjointRep ρ))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  (σ : ContMDiffSection I (su2 × ℝ) ∞ (cocycleExtensionBundleCore C p ρ c).Fiber)
  (hσ : ∀ x, (σ x).2 = 1)

/-- The actual extracted cover cocycle is the supplied cocycle plus an
explicit native coboundary caused by the existing base path frame. -/
theorem cocyclePrimitiveMonodromyCocycle_apply (γ : FundamentalGroup M b) :
    primitiveMonodromyCocycle C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ) γ =
      c γ + (adjointLinear (ρ γ) (c (bundlePathFrame C p b)) - c (bundlePathFrame C p b)) := by
  let q : FundamentalGroup M b := bundlePathFrame C p b
  have hq : basedLoop (bundlePathFrame C p) γ = q⁻¹ * γ * q :=
    Path.Homotopic.Quotient.trans_assoc q γ q.symm
  change adjointLinear (show SU2 from representationBaseFrame C p ρ)⁻¹
    (primitiveMonodromy C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ) γ
      (adjointLinear (show SU2 from representationBaseFrame C p ρ) 0)) = _
  rw [map_zero, cocyclePrimitiveMonodromy C p ρ c I σ hσ]
  change adjointLinear (((ρ q)⁻¹)⁻¹)
    (adjointLinear (ρ (basedLoop (bundlePathFrame C p) γ)) 0 +
      c (basedLoop (bundlePathFrame C p) γ)) = _
  rw [map_zero, zero_add, inv_inv, hq]
  exact cocycle_adjoint_conjugation ρ c q γ

/-- The native H1 class of the genuinely constructed covering is exactly the
supplied class. This identifies covering monodromy, not yet a de Rham representative. -/
theorem cocyclePrimitiveMonodromy_H1 :
    groupCohomology.H1π (adjointRep ρ) (primitiveMonodromyCocycle C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ)) =
      groupCohomology.H1π (adjointRep ρ) c := by
  apply (groupCohomology.H1π_eq_iff _ c).mpr
  refine ⟨c (bundlePathFrame C p b), funext fun γ => ?_⟩
  change adjointLinear (ρ γ) (c (bundlePathFrame C p b)) - c (bundlePathFrame C p b) =
    primitiveMonodromyCocycle C p ρ (cocycleLocalPrimitive C p ρ c I σ) (cocycleLocalPrimitive_shift_locallyConstant C p ρ c I σ hσ) γ - c γ
  rw [cocyclePrimitiveMonodromyCocycle_apply C p ρ c I σ hσ]
  abel

section Complement
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
variable (K : Representative) (base : Complement K)
  (paths : (x : Complement K) → Path.Homotopic.Quotient base x)
  (rep : FundamentalGroup (Complement K) base →* SU2)
  (cocycle : groupCohomology.cocycles₁ (adjointRep rep))
local instance monodromyClassComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- Every genuine adjoint group cocycle is realized as the native monodromy
class of this constructed smooth-section correction cover on the actual Complement.
The actual closed-one-form realization remains a subsequent theorem. -/
theorem exists_complementCocycleCover_H1 :
    ∃ σ : ContMDiffSection (𝓡 3) (su2 × ℝ) ∞
        (cocycleExtensionBundleCore (complementSimplyConnectedOpenCover K) paths rep cocycle).Fiber,
      ∃ hσ : ∀ x, (σ x).2 = 1,
        groupCohomology.H1π (adjointRep rep)
          (primitiveMonodromyCocycle (complementSimplyConnectedOpenCover K) paths rep
            (cocycleLocalPrimitive (complementSimplyConnectedOpenCover K) paths rep cocycle (𝓡 3) σ)
            (cocycleLocalPrimitive_shift_locallyConstant (complementSimplyConnectedOpenCover K)
              paths rep cocycle (𝓡 3) σ hσ)) =
        groupCohomology.H1π (adjointRep rep) cocycle := by
  obtain ⟨σ, hσ⟩ := exists_complementCocycleSmoothSection K base paths rep cocycle
  exact ⟨σ, hσ, cocyclePrimitiveMonodromy_H1 (complementSimplyConnectedOpenCover K)
    paths rep cocycle (𝓡 3) σ hσ⟩

end Complement

end KnotHolonomy.Dots.Development.FlatCorrespondence
