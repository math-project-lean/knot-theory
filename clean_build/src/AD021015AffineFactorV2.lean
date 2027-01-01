import AD021015AffineReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open SC20Actual AD01Reentry1013 TauCeti
variable {Y : Type} [TopologicalSpace Y]
abbrev Singular := TopCat.toSSet.obj (TopCat.of Y)
def AffineClosed (K : (Singular (Y:=Y)).Subcomplex) : Prop :=
  ∀ {m k : ℕ} (s : (Singular (Y:=Y)).obj (Opposite.op ⦋m⦌)),
    s ∈ K.obj (Opposite.op ⦋m⦌) → ∀ v : Fin (k+1) → StdSimplex ℝ (Fin (m+1)),
      originalAffineSingular s v ∈ K.obj (Opposite.op ⦋k⦌)

variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
def admissibleAffineChain {m : ℕ} (s : K.obj (Opposite.op ⦋m⦌)) (k : ℕ) :
    ((Fin (k+1) → StdSimplex ℝ (Fin (m+1))) →₀ ℤ) →ₗ[ℤ]
      (rationalCoeff ⟶ (K.toSSet.chainComplex rationalCoeff).X k) :=
  Finsupp.linearCombination ℤ (fun v => K.toSSet.ιChainComplex
    ⟨originalAffineSingular s.val v,hK s.val s.property v⟩)

theorem admissibleAffineChain_inclusion {m k : ℕ} (s : K.obj (Opposite.op ⦋m⦌))
    (c : (Fin (k+1) → StdSimplex ℝ (Fin (m+1))) →₀ ℤ) :
    admissibleAffineChain K hK s k c ≫ (SSet.chainComplexMap K.ι rationalCoeff).f k =
      AffineChain.singularChain rationalCoeff
        (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋m⦌) s.val) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add,Preadditive.add_comp,hc,hd]
  | single v a =>
    simp only [admissibleAffineChain,AffineChain.singularChain,Finsupp.linearCombination_single,
      Preadditive.zsmul_comp,SSet.ι_chainComplexMap_f]
    rfl
#print axioms admissibleAffineChain_inclusion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
