import CT03IntegralFiniteMV
noncomputable section
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory CategoryTheory.Limits
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalFiniteMV
open CT03IntegralFiniteMV

private theorem biprod_finite (M N : ModuleCat ℚ)
    [Module.Finite ℚ M] [Module.Finite ℚ N] : Module.Finite ℚ ↥(M ⊞ N) := by
  let e := (ModuleCat.biprodIsoProd M N).toLinearEquiv
  exact Module.Finite.of_injective e.toLinearMap e.injective

/-- Actual rational MV finiteness in degree zero. -/
theorem mv_rational_finite_zero {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ)
    [Module.Finite ℚ (HC U 0)] [Module.Finite ℚ (HC V 0)] :
    Module.Finite ℚ (HC X 0) := by
  let A : ModuleCat ℚ := (HC U 0) ⊞ (HC V 0)
  letI : Module.Finite ℚ A := biprod_finite (HC U 0) (HC V 0)
  let b : A ⟶ HC X 0 := mvG U V 0
  have hb : Epi b := TopCat.epi_mayerVietorisFromBiprod_zero rationalCoefficient ho hp hu
  exact Module.Finite.of_surjective b.hom ((ModuleCat.epi_iff_surjective b).mp hb)

/-- Actual rational MV finiteness in every higher degree. -/
theorem mv_rational_finite_succ {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ) (j : ℕ)
    [Module.Finite ℚ (HC U (j+1))] [Module.Finite ℚ (HC V (j+1))]
    [Module.Finite ℚ (HC ↥(U ∩ V) j)] : Module.Finite ℚ (HC X (j+1)) := by
  let A : ModuleCat ℚ := (HC U (j+1)) ⊞ (HC V (j+1))
  letI : Module.Finite ℚ A := biprod_finite (HC U (j+1)) (HC V (j+1))
  let a : A ⟶ HC X (j+1) := mvG U V (j+1)
  let b : HC X (j+1) ⟶ HC ↥(U ∩ V) j := mvD ho hp hu (j+1) j rfl
  have hz : a ≫ b = 0 :=
    TopCat.mayerVietorisFromBiprod_δ rationalCoefficient ho hp hu (j+1) j rfl
  have he : (ShortComplex.mk a b hz).Exact :=
    TopCat.mayerVietoris_exact₃ rationalCoefficient ho hp hu (j+1) j rfl
  exact exact_middle_finite (ShortComplex.mk a b hz) he

#print axioms mv_rational_finite_zero
#print axioms mv_rational_finite_succ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalFiniteMV
