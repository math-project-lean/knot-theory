import CT01SigmaEulerMVLinear
import KnotHolonomy.ContractRevision20261027.NativeActualAmbientTopologyBundle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Finsupp

set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03IntegralFiniteMV

/-- The literal integral singular homology objects of the actual spaces. -/
abbrev HZ (X : Type) [TopologicalSpace X] (n : ℕ) : ModuleCat ℤ :=
  (TopCat.toSSet.obj (TopCat.of X)).homology integralSingularCoefficients n

/-- A finite extension of two finite integral modules is finite. The right
map need not be onto: its actual image is a submodule of a finite Z-module. -/
theorem exact_middle_finite {R : Type} [CommRing R] [IsNoetherianRing R]
    (S : ShortComplex (ModuleCat R))
    [Module.Finite R S.X₁] [Module.Finite R S.X₃] (h : S.Exact) :
    Module.Finite R S.X₂ := by
  have he : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp h
  exact Module.Finite.of_exact he.linearMap_rangeRestrict S.g.hom.surjective_rangeRestrict

private theorem biprod_finite {R : Type} [CommRing R] [IsNoetherianRing R]
    (M N : ModuleCat R)
    [Module.Finite R M] [Module.Finite R N] : Module.Finite R ↥(M ⊞ N) := by
  let e := (ModuleCat.biprodIsoProd M N).toLinearEquiv
  exact Module.Finite.of_injective e.toLinearMap e.injective

/-- Degree zero is a quotient of the actual two-piece degree-zero module. -/
theorem mv_integral_finite_zero {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ)
    [Module.Finite ℤ (HZ U 0)] [Module.Finite ℤ (HZ V 0)] :
    Module.Finite ℤ (HZ X 0) := by
  letI := biprod_finite (HZ U 0) (HZ V 0)
  let b := SSet.mayerVietorisFromBiprod integralSingularCoefficients
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 0
  have hb : Epi b := TopCat.epi_mayerVietorisFromBiprod_zero integralSingularCoefficients ho hp hu
  exact Module.Finite.of_surjective b.hom ((ModuleCat.epi_iff_surjective b).mp hb)

/-- Higher degrees are finite by the actual adjacent MV triple, with no
finiteness of the closed attachment assumed. -/
theorem mv_integral_finite_succ {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ) (n : ℕ)
    [Module.Finite ℤ (HZ U (n+1))] [Module.Finite ℤ (HZ V (n+1))]
    [Module.Finite ℤ (HZ ↥(U ∩ V) n)] : Module.Finite ℤ (HZ X (n+1)) := by
  letI := biprod_finite (HZ U (n+1)) (HZ V (n+1))
  exact exact_middle_finite _
    (TopCat.mayerVietoris_exact₃ integralSingularCoefficients ho hp hu (n+1) n rfl)

#print axioms exact_middle_finite
#print axioms mv_integral_finite_zero
#print axioms mv_integral_finite_succ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03IntegralFiniteMV
