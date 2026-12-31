import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalRegularInversePieces

/-! # Genuine global diffeomorphism away from the original double images

Smoothness of the actual inverse is proved from the actual exterior and local
piece formulas. It is not inferred from a bijective smooth map alone.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalRegularInverseValue_exterior_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
      (fun q : regularInverseExteriorOpen d => globalRegularInverseValue d q.val) :=
  ((globalExteriorInclusion_smooth d).comp (regularInverseExteriorPoint_smooth d)).congr
    (fun q => (regularInverseExteriorPoint_inclusion d q).symm)

theorem globalRegularInverseValue_local_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
      (fun q : regularInverseLocalOpen d y => globalRegularInverseValue d q.val) :=
  ((globalLocalSiteInclusion_smooth d y).comp (regularInverseLocalPoint_smooth d y)).congr
    (fun q => (regularInverseLocalPoint_inclusion d y q).symm)

/-- The actual global inverse is smooth on its entire actual regular domain. -/
theorem globalRegularInverseValue_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (globalRegularInverseValue d) := by
  intro q
  obtain ⟨a, ha⟩ := globalBlowupQuotient_surjective d (globalRegularInverseValue d q)
  cases a with
  | inl p =>
    have hq : q ∈ regularInverseExteriorOpen d := ⟨p, ha⟩
    exact (contMDiffAt_subtype_iff (U := regularInverseExteriorOpen d) (x := ⟨q, hq⟩)).mp
      (globalRegularInverseValue_exterior_smooth d ⟨q, hq⟩)
  | inr p =>
    obtain ⟨y, p⟩ := p
    have hq : q ∈ regularInverseLocalOpen d y := ⟨p, ha⟩
    exact (contMDiffAt_subtype_iff (U := regularInverseLocalOpen d y) (x := ⟨q, hq⟩)).mp
      (globalRegularInverseValue_local_smooth d y ⟨q, hq⟩)

theorem globalRegularHomeomorph_inverse_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (globalRegularHomeomorph d).symm :=
  (ContMDiff.subtypeVal_comp_iff (globalRegularSource d) _).mp (globalRegularInverseValue_smooth d)

theorem globalRegularBlowdown_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (globalRegularBlowdown d) :=
  (ContMDiff.subtypeVal_comp_iff (globalRegularTarget d) _).mp
    ((globalBlowdownToShell_smooth d).comp (contMDiff_subtype_val (U := globalRegularSource d)))

/-- A genuine Diffeomorph on the actual blowdown preimage of the old shell minus original doubleImages. -/
def globalRegularDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph (𝓡∂ 4) (𝓡∂ 4) (globalRegularSource d) (globalRegularTarget d) ∞ where
  toEquiv := (globalRegularHomeomorph d).toEquiv
  contMDiff_toFun := globalRegularBlowdown_smooth d
  contMDiff_invFun := globalRegularHomeomorph_inverse_smooth d

@[simp] theorem globalRegularDiffeomorph_value (d : ImmersedDisk K) (x : globalRegularSource d) :
    (globalRegularDiffeomorph d x).val = globalBlowdownToShell d x.val := rfl

@[simp] theorem globalRegularDiffeomorph_inverse_value (d : ImmersedDisk K) (q : globalRegularTarget d) :
    ((globalRegularDiffeomorph d).symm q).val = globalRegularInverseValue d q := rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
