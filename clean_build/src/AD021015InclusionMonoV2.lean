import AD021015OriginalGate
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open SC20Actual
variable {Y : Type} [TopologicalSpace Y]
variable (K : (TopCat.toSSet.obj (TopCat.of Y)).Subcomplex)
/-- Degreewise generator retraction, not a chain retraction or homology assumption. -/
def degreeRetraction (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex rationalCoeff).X n ⟶
      (K.toSSet.chainComplex rationalCoeff).X n :=
  by
  classical
  exact Sigma.desc (fun s => if h : s ∈ K.obj (Opposite.op ⦋n⦌) then
    K.toSSet.ιChainComplex ⟨s,h⟩ else 0)

theorem inclusion_retraction (n : ℕ) :
    (SSet.chainComplexMap K.ι rationalCoeff).f n ≫ degreeRetraction K n = 𝟙 _ := by
  apply K.toSSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc,SSet.ι_chainComplexMap_f]
  change (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex s.val ≫ degreeRetraction K n = _
  simp [degreeRetraction,SSet.ιChainComplex,s.property]

instance inclusion_mono (n : ℕ) : Mono ((SSet.chainComplexMap K.ι rationalCoeff).f n) where
  right_cancellation := by
    intro Z f g h
    have h' := congrArg (fun t => t ≫ degreeRetraction K n) h
    simpa only [Category.assoc,inclusion_retraction,Category.comp_id] using h'
#print axioms inclusion_retraction
#print axioms inclusion_mono
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
