import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ChartNormalizationReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04AnyDimensionPrimitiveStar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PhysicalRationalRestrictionInjective
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open PD04 DG01 DG01.RationalCap
variable {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def actualPhysicalChartNormalizingIso (n : ℕ) (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source) :
    integralLocalHomology n p ≅ integralLocalHomology n (0:E) :=
  integralLocalHomologyOpenPartialHomeomorphIso n (recenteredLocalChart e p) p
    (recenteredLocalChart_mem e p hp) ≪≫
  eqToIso (congrArg (integralLocalHomology n) (recenteredLocalChart_point e p))

theorem actualPhysicalChartNormalizingIso_hom (n : ℕ) (e : OpenPartialHomeomorph X E) (p : X)
    (hp : p ∈ e.source) :
    (actualPhysicalChartNormalizingIso n e p hp).hom.hom = physicalChartToZero n e p hp := rfl

/-- The actual chart inverse transfers the chosen primitive class; at every
support point the literal relative restriction has exactly that orientation. -/
theorem actualPhysicalPrimitiveStar (n : ℕ) (μ : integralLocalHomology n (0:E))
    (e0 : integralLocalHomology n (0:E) ≃ₗ[ℤ] ℤ) (cal : e0 μ = 1)
    (e : OpenPartialHomeomorph X E) {K : Set X} (Kc : IsCompact K) (Ks : K ⊆ e.source)
    (center : (0:E) ∈ e '' K) (star : StarConvex ℝ 0 (e '' K)) :
    ∃ z : integralRelativeHomology n Kᶜ,
      (∀ p : K, physicalChartToZero n e p.val (Ks p.property)
        (integralSupportRestriction n (singleton_subset_iff.mpr p.property) z) = μ) ∧
      ∃ F : (supportH n K) ≃ₗ[ℚ] ℚ, F ((integerToRationalRelativeH Kᶜ n).hom z) = 1 := by
  let L := e '' K
  have Lc : IsCompact L := Kc.image_of_continuousOn (e.continuousOn.mono Ks)
  have Ls : L ⊆ e.target := by rintro _ ⟨p,hp,rfl⟩; exact e.map_source (Ks hp)
  have back : e.symm '' L = K := by
    ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      simpa [e.left_inv (Ks hp)] using hp
    · intro h
      exact ⟨e x,⟨x,h,rfl⟩,e.left_inv (Ks h)⟩
  have gen := normalized_genuine_star n μ e0 cal center star Lc
  let A := integralRelativeHomologyOpenPartialHomeomorphIso n e L Lc Ls
  obtain ⟨z,⟨g,hg⟩,hloc,_⟩ := gen
  suffices P : ∀ Ks' : K ⊆ e.source, ∃ w : integralRelativeHomology n Kᶜ,
      (∀ p : K, physicalChartToZero n e p.val (Ks' p.property)
        (integralSupportRestriction n (singleton_subset_iff.mpr p.property) w) = μ) ∧
      ∃ F : (supportH n K) ≃ₗ[ℚ] ℚ, F ((integerToRationalRelativeH Kᶜ n).hom w) = 1
    from P Ks
  rw [←back]
  intro Kss
  refine ⟨A.inv.hom z,?_,?_⟩
  · intro p
    have ep : e p.val ∈ L := by
      rcases p.property with ⟨q,hq,eq⟩
      rw [←eq,e.right_inv (Ls hq)]
      exact hq
    have H := LinearMap.congr_fun
      (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction n e L Lc Ls p.val p.property)
      (A.inv.hom z)
    have ft : p.val ∈ e.source := by
      rcases p.property with ⟨q,hq,eq⟩
      exact eq ▸ e.map_target (Ls hq)
    change (integralLocalHomologyOpenPartialHomeomorphIso n e p.val ft).hom.hom
        (integralSupportRestriction n (singleton_subset_iff.mpr p.property) (A.inv.hom z)) =
      restrictZ n (singleton_subset_iff.mpr ep) (A.hom.hom (A.inv.hom z)) at H
    have Az : A.hom.hom (A.inv.hom z) = z :=
      congrArg (fun f => f.hom z) A.inv_hom_id
    rw [Az] at H
    rw [physicalChartToZero_readback n e p.val ft,H]
    exact (hloc ⟨e p.val,ep⟩).1
  · let f : integralRelativeHomology n ((e.symm '' L)ᶜ) →+ supportH n (e.symm '' L) :=
      (integerToRationalRelativeH ((e.symm '' L)ᶜ) n).hom.toAddMonoidHom
    have den := actual_relative_integer_to_rational ((e.symm '' L)ᶜ) n
    let I := A.toLinearEquiv.trans g
    let Q := actual_rational_line f den.1 den.2 I
    refine ⟨Q,?_⟩
    apply Q.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change f (A.inv.hom z) = (1:ℚ) • f (I.symm 1)
    rw [one_smul,←hg]
    exact congrArg f (congrArg A.toLinearEquiv.symm (g.symm_apply_apply z).symm)

#print axioms actualPhysicalPrimitiveStar
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
