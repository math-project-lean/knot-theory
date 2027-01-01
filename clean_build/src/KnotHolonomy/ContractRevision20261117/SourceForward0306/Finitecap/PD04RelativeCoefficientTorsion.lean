import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainCokernelElements
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ActualRationalChainDenominators
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegerCoefficientDetection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
theorem actual_q_rel_zero (A : Set X) (n : ℕ) (b : (awQChains (TopCat.of X)).X n)
    (hb : ((qSubsetπ A).f n).hom b = 0) :
    ∃ c, ((qPush (TopCat.ofHom (singularSubspaceInclusion A))).f n).hom c = b := by
  let S := (qSubsetPair A).chainComplexShortComplex coeff
  let F := HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) n
  have h := ((qSubsetPair A).shortExact_chainComplexShortComplex coeff).map F
  exact (ShortComplex.moduleCat_exact_iff _).mp h.exact b hb
theorem relative_coefficient_kernel_torsion (A : Set X) (n : ℕ) (v : (integralRelativeChains A).X n)
    (hv : ((rationalizeRelative A).f n).hom v = 0) :
    ∃ m : ℕ,0 < m ∧ m • v = 0 := by
  let i := singularSubspaceInclusion A
  let π := (integralRelativeChainSequence A).g.f n
  obtain ⟨b,rfl⟩ := chainCokernelπ_surjective (integralSingularChainMap i) n v
  have hb := congrArg (fun f : integralSingularChains X ⟶ asIntegerComplex.obj ((qSubsetPair A).chainComplex coeff) =>
    (f.f n).hom b) (rationalizeRelative_proj A)
  have hz : ((qSubsetπ A).f n).hom (fromIntegerBasis n b) = 0 := hb.symm.trans hv
  obtain ⟨u,hu⟩ := actual_q_rel_zero A n _ hz
  obtain ⟨m,hm,c,hc⟩ := absolute_chain_denominator n u
  let f := ((qPush (TopCat.ofHom i)).f n).hom
  have h : fromIntegerBasis n (m • b) = fromIntegerBasis n (((integralSingularChainMap i).f n).hom c) := by
    rw [map_nsmul,← fromIntegerBasis_natural]
    change m • fromIntegerBasis n b = f (fromIntegerBasis n c)
    rw [← hc,f.map_smul,show f u = _ from hu,Nat.cast_smul_eq_nsmul]
  have eq := integer_coefficient_injective n h
  refine ⟨m,hm,?_⟩
  change m • π.hom b = 0
  rw [← map_nsmul π.hom,eq]
  exact ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f n) (integralRelativeChainSequence A).zero) c
#print axioms actual_q_rel_zero
#print axioms relative_coefficient_kernel_torsion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
