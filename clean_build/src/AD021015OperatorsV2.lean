import AD021015AffineFactorV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open SC20Actual AD01Reentry1013 TauCeti
variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
abbrev chains := K.toSSet.chainComplex rationalCoeff
abbrev inclusion := SSet.chainComplexMap K.ι rationalCoeff

def subdivisionX (n : ℕ) : (chains K).X n ⟶ (chains K).X n :=
  Sigma.desc (fun s : K.obj (Opposite.op ⦋n⦌) => ∑ π : Equiv.Perm (Fin (n+1)),
    Equiv.Perm.sign π • K.toSSet.ιChainComplex
      ⟨originalAffineSingular s.val (BarycentricSubdivision.vertex π),
        hK s.val s.property _⟩)

def prismX (n : ℕ) : (chains K).X n ⟶ (chains K).X (n+1) :=
  Sigma.desc (fun s : K.obj (Opposite.op ⦋n⦌) =>
    admissibleAffineChain K hK s (n+1) (AffineChain.prismModel n))

@[reassoc] theorem generator_subdivision (n : ℕ) (s : K.obj (Opposite.op ⦋n⦌)) :
    K.toSSet.ιChainComplex s ≫ subdivisionX K hK n =
      ∑ π : Equiv.Perm (Fin (n+1)), Equiv.Perm.sign π • K.toSSet.ιChainComplex
        ⟨originalAffineSingular s.val (BarycentricSubdivision.vertex π),hK s.val s.property _⟩ := by
  simp [subdivisionX,SSet.ιChainComplex]

@[reassoc] theorem generator_prism (n : ℕ) (s : K.obj (Opposite.op ⦋n⦌)) :
    K.toSSet.ιChainComplex s ≫ prismX K hK n =
      admissibleAffineChain K hK s (n+1) (AffineChain.prismModel n) := by
  simp [prismX,SSet.ιChainComplex]

theorem subdivision_inclusion (n : ℕ) :
    subdivisionX K hK n ≫ (inclusion K).f n =
      (inclusion K).f n ≫ singularSubdivisionX rationalCoeff (TopCat.of Y) n := by
  apply K.toSSet.chainComplex_hom_ext
  intro s
  rw [generator_subdivision_assoc]
  simp only [inclusion,← Category.assoc,SSet.ι_chainComplexMap_f]
  rw [ιChainComplex_singularSubdivisionX]
  simp only [Preadditive.sum_comp,Units.smul_def,Preadditive.zsmul_comp,SSet.ι_chainComplexMap_f]
  rfl

theorem prism_inclusion (n : ℕ) :
    prismX K hK n ≫ (inclusion K).f (n+1) =
      (inclusion K).f n ≫ singularPrismX rationalCoeff (TopCat.of Y) n := by
  apply K.toSSet.chainComplex_hom_ext
  intro s
  rw [generator_prism_assoc,admissibleAffineChain_inclusion]
  simp only [inclusion,← Category.assoc,SSet.ι_chainComplexMap_f]
  rw [ιChainComplex_singularPrismX]
  rfl
#print axioms subdivision_inclusion
#print axioms prism_inclusion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
