import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05OriginalTwoPhysicalFiniteReadback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 DG01 DG01.RationalCap

private theorem primitive_not_in_torsion_kernel {M N : ModuleCat ℤ}
    (f : M ⟶ N) (h : TorsionKernel f) (v : M)
    (k : M →ₗ[ℤ] ℤ) (hk : k v = 1) : f.hom v ≠ 0 := by
  intro zero
  obtain ⟨m,hm,eq⟩ := h v zero
  have ee := congrArg k eq
  rw [map_nsmul,map_zero,hk] at ee
  have hz : (m:ℤ) = 0 := by simpa using ee
  exact (Nat.ne_of_gt hm) (by exact_mod_cast hz)

private theorem primitive_iso_not_in_torsion_kernel {L M N : ModuleCat ℤ}
    (e : L ≅ M) (f : L ⟶ N) (h : TorsionKernel f) (v : M)
    (k : M →ₗ[ℤ] ℤ) (hk : k v = 1) : f.hom (e.inv.hom v) ≠ 0 :=
  primitive_not_in_torsion_kernel f h (e.inv.hom v) (k.comp e.hom.hom)
    ((congrArg k (ConcreteCategory.congr_hom e.inv_hom_id v)).trans hk)

/-- The true local positive rational class is nonzero by its original
integer primitive, the same chart isomorphism, and literal coefficient map. -/
theorem ct08_true_two_point_orientation_ne_zero {X : Type} [TopologicalSpace X] [T2Space X]
    (a : X → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)))
    (h : ∀ p, p ∈ (a p).source) (p : X) : trueTwoPointOrientation a h p ≠ 0 := by
  unfold trueTwoPointOrientation primitivePointOrientation
  exact primitive_iso_not_in_torsion_kernel (actualPhysicalChartNormalizingIso 2 (a p) p (h p))
    (integerToRationalRelativeH ({p}ᶜ) 2) (actual_relative_integer_to_rational ({p}ᶜ) 2).2
    literalPlaneTwo orientedPlaneClock.toLinearMap literal_plane_cube_positive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06.ct08_true_two_point_orientation_ne_zero
