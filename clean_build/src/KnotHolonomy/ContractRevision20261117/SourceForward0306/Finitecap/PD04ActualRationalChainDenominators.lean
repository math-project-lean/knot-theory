import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RationalDenominatorSubmodule
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC01 DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
theorem absolute_chain_denominator (n : ℕ) (v : (awQChains (TopCat.of X)).X n) :
    ∃ m : ℕ,0 < m ∧ ∃ c : Chain n X, (m:ℚ) • v = fromIntegerBasis n c := by
  let D := fractionSpan (fromIntegerBasis (X:=X) n)
  let V := (awQChains (TopCat.of X)).X n
  let π : V ⟶ ModuleCat.of ℚ (V ⧸ D) := ModuleCat.ofHom D.mkQ
  have eq : π = 0 := by
    apply (TopCat.toSSet.obj (TopCat.of X)).chainComplex_hom_ext
    intro σ
    ext a
    have h : (unitQ n σ) ∈ D := (fromIntegerBasis_simplex n σ) ▸ (fromInteger_fraction (fromIntegerBasis n) (integralSimplexChain n σ))
    let i : coeff ⟶ V := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ
    have ha : i.hom a = a.down • unitQ n σ := by
      change i.hom a = a.down • i.hom (ULift.up (1:ℚ))
      rw [← map_smul]
      apply congrArg i.hom
      apply ULift.ext
      change a.down = a.down * 1
      simp
    change D.mkQ (i.hom a) = 0
    rw [ha]
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact D.smul_mem _ h
  have hv : v ∈ D := by
    have hv := ConcreteCategory.congr_hom eq v
    change D.mkQ v = 0 at hv
    have hk := LinearMap.mem_ker.mpr hv
    rwa [Submodule.ker_mkQ] at hk
  exact hv
theorem relative_chain_denominator (A : Set X) (n : ℕ) (v : ((qSubsetPair A).chainComplex coeff).X n) :
    ∃ m : ℕ,0 < m ∧ ∃ c : (integralRelativeChains A).X n, (m:ℚ) • v = ((rationalizeRelative A).f n).hom c := by
  let π := (qSubsetπ A).f n
  obtain ⟨u,rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance v
  obtain ⟨m,hm,b,hb⟩ := absolute_chain_denominator n u
  refine ⟨m,hm,((integralRelativeChainSequence A).g.f n).hom b,?_⟩
  have h := congrArg (fun f : integralSingularChains X ⟶ asIntegerComplex.obj ((qSubsetPair A).chainComplex coeff) =>
    (f.f n).hom b) (rationalizeRelative_proj A)
  exact ((π.hom.map_smul _ _).symm.trans (congrArg π.hom hb)).trans h.symm
#print axioms absolute_chain_denominator
#print axioms relative_chain_denominator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
