import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentActualComplexChains
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentTensorSingularHomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology
open scoped TensorProduct Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
open KnotHolonomy.Geometry.SurfaceHomology

abbrev coefficientTensorOne : complexify.obj rationalCoefficient.{0} :=
  (1 : ℂ) ⊗ₜ[ℚ] ULift.up (1 : ℚ)

def simplexTensorOne (X : SSet.{0}) {n : ℕ} (s : X _⦋n⦌) :
    (complexifyChain.obj (X.chainComplex rationalCoefficient.{0})).X n :=
  complexify.map (X.ιChainComplex s) coefficientTensorOne

private theorem coefficientTensorOne_spans (q : complexify.obj rationalCoefficient.{0}) :
    ∃ c : ℂ, q = c • coefficientTensorOne := by
  refine ⟨(complexUnitIso.hom q).down,?_⟩
  have h := congrArg (fun f : complexify.obj rationalCoefficient.{0} ⟶
      complexify.obj rationalCoefficient.{0} => f q) complexUnitIso.hom_inv_id
  exact h.symm

/-- An extension map out of the actual singular chains is uniquely
determined already by the `1 ⊗ 1` simplex generators. -/
theorem tensorSimplexUnit_hom_ext (X : SSet.{0}) {K : ChainComplex (ModuleCat.{0} ℂ) ℕ}
    {g h : complexifyChain.obj (X.chainComplex rationalCoefficient.{0}) ⟶ K}
    (hread : ∀ (n : ℕ) (s : X _⦋n⦌), g.f n (simplexTensorOne X s) = h.f n (simplexTensorOne X s)) :
    g = h := by
  ext n : 1
  let E := tensorSimplexDegree X rationalCoefficient.{0} n
  apply (cancel_epi E.hom).mp
  apply X.chainComplex_hom_ext
  intro s
  simp only [←Category.assoc]
  change (X.ιChainComplex s ≫ E.hom) ≫ g.f n =
    (X.ιChainComplex s ≫ E.hom) ≫ h.f n
  unfold E
  rw [tensorSimplexDegree_inclusion]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨c, rfl⟩ := coefficientTensorOne_spans q
  change g.f n (complexify.map (X.ιChainComplex s) (c • coefficientTensorOne)) =
    h.f n (complexify.map (X.ιChainComplex s) (c • coefficientTensorOne))
  simp only [map_smul]
  exact congrArg (fun v => c • v) (hread n s)

theorem actualTensorChainNatIso_unit (X : TopCat.{0}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (actualTensorChainNatIso.app X).hom.f n (simplexTensorOne (TopCat.toSSet.obj X) s) =
      (TopCat.toSSet.obj X).ιChainComplex (R := complexCoefficient) s (ULift.up (1:ℂ)) := by
  have h := congrArg (fun f : complexify.obj rationalCoefficient.{0} ⟶ (actualComplexChains.obj X).X n =>
    f coefficientTensorOne) (actualTensorChainNatIso_simplex X s)
  change (actualTensorChainNatIso.app X).hom.f n (simplexTensorOne (TopCat.toSSet.obj X) s) =
    (TopCat.toSSet.obj X).ιChainComplex (R:=complexCoefficient) s (complexUnitIso.hom coefficientTensorOne) at h
  rw [h,complexUnitIso_one]
  norm_num

/-- Boundary for any claim about an archived comparison: a candidate
with the same *typed* tensor and chain objects is this current chain
map if it sends each actual simplex's unit tensor to its complex unit.
This does not identify an inaccessible archived proof or provider. -/
theorem actualTensorChain_hom_unique (X : TopCat.{0})
    (g : complexifyChain.obj (actualRationalChains.obj X) ⟶ actualComplexChains.obj X)
    (hg : ∀ (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌),
      g.f n (simplexTensorOne (TopCat.toSSet.obj X) s) =
        (TopCat.toSSet.obj X).ιChainComplex (R:=complexCoefficient) s (ULift.up (1:ℂ))) :
    g = (actualTensorChainNatIso.app X).hom := by
  apply tensorSimplexUnit_hom_ext (TopCat.toSSet.obj X)
  intro n s
  exact (hg n s).trans (actualTensorChainNatIso_unit X n s).symm

#print axioms tensorSimplexUnit_hom_ext
#print axioms actualTensorChain_hom_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
