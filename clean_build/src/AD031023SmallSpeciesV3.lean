import AD031023OriginalJointV3
import AD031023IteratedSupport
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015 SC20Actual
variable {Y : Type} [TopologicalSpace Y] {ι : Type}
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K) (U : ι → Set Y)

def smallSpecies := K ⊓ (TopCat.of Y).smallSingularSubcomplex U

theorem smallSpecies_affine_closed (hK : AffineClosed K) : AffineClosed (smallSpecies K U) := by
  intro m k s hs v
  refine ⟨hK s hs.1 v,?_⟩
  obtain ⟨i,hi⟩ := hs.2
  refine ⟨i,?_⟩
  rintro y ⟨w,rfl⟩
  apply hi
  refine ⟨(Convexity.StdSimplex.continuousAffineMapMk v) w,?_⟩
  rfl

def smallForget : (smallSpecies K U).toSSet ⟶ K.toSSet :=
  SSet.Subcomplex.homOfLE inf_le_left
abbrev smallChainForget := SSet.chainComplexMap (smallForget K U) rationalCoeff
/-- Only a degreewise retraction; no unproved small-chain homology inverse. -/
def smallDegreeRetraction (n : ℕ) :
    (((TopCat.of Y).smallSingularSubcomplex U).toSSet.chainComplex rationalCoeff).X n ⟶
      (chains (smallSpecies K U)).X n := by
  classical
  exact Sigma.desc (fun s => if h : s.val ∈ K.obj (Opposite.op ⦋n⦌) then
    (smallSpecies K U).toSSet.ιChainComplex ⟨s.val,⟨h,s.property⟩⟩ else 0)

theorem smallDegreeRetraction_forget (n : ℕ) :
    smallDegreeRetraction K U n ≫ (smallChainForget K U).f n =
      (inclusion ((TopCat.of Y).smallSingularSubcomplex U)).f n ≫ degreeRetraction K n := by
  classical
  apply ((TopCat.of Y).smallSingularSubcomplex U).toSSet.chainComplex_hom_ext
  intro s
  simp only [AD02Reentry1015.inclusion,← Category.assoc,SSet.ι_chainComplexMap_f]
  have hl : ((TopCat.of Y).smallSingularSubcomplex U).toSSet.ιChainComplex s ≫
      smallDegreeRetraction K U n =
      if h : s.val ∈ K.obj (Opposite.op ⦋n⦌) then
        (smallSpecies K U).toSSet.ιChainComplex ⟨s.val,⟨h,s.property⟩⟩ else 0 := by
    simp [smallDegreeRetraction,SSet.ιChainComplex]
  rw [hl]
  by_cases h : s.val ∈ K.obj (Opposite.op ⦋n⦌)
  · simp only [dite_eq_left h,smallChainForget,SSet.ι_chainComplexMap_f]
    simp [degreeRetraction,SSet.ιChainComplex,h]
    rfl
  · simp [h,degreeRetraction,SSet.ιChainComplex]
#print axioms smallSpecies_affine_closed
#print axioms smallDegreeRetraction_forget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
