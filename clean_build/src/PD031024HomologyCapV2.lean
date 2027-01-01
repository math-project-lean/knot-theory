import PD031024GradedHomologyV5
import PD031024CapBoundaryV3
import PD031024PublicReadbackV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
variable (p : ℕ)
variable (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
variable (hα : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ α = 0)

/-- Genuine homology cap on the small-denominator pair. Only the neighboring
short-complex maps carry (-1)^p; its middle map is the original quotient cap. -/
def smallHomologyCap : ∀ q : ℕ,
    ((unionSmallPair Y A B).chainComplex coeff).homology (p+q) ⟶
      ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).homology q
  | 0 => gradedZeroHomologyMap _ _ p (fun q => unionCap Y A B D C S p q α)
      (fun q => unionCap_boundary Y A B D C S p q α hα)
  | q+1 => gradedPositiveHomologyMap _ _ p (fun q => unionCap Y A B D C S p q α)
      (fun q => unionCap_boundary Y A B D C S p q α hα) q

/-- Public union-relative cap uses the actual inverse of H(j), never a chain inverse. -/
def publicHomologyCap (hA : IsOpen A) (hB : IsOpen B) (q : ℕ) :
    ((fullUnionPair Y A B).chainComplex coeff).homology (p+q) ⟶
      ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).homology q :=
  (publicUnionHomologyIso Y A B hA hB (p+q)).inv ≫ smallHomologyCap Y A B D C S p α hα q

/-- Exact public comparison readback for the newly constructed cap map. -/
theorem publicHomologyCap_comparison (hA : IsOpen A) (hB : IsOpen B) (q : ℕ) :
    HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff) (p+q) ≫
      publicHomologyCap Y A B D C S p α hα hA hB q =
        smallHomologyCap Y A B D C S p α hα q := by
  rw [publicHomologyCap,← publicUnionHomologyIso_hom Y A B hA hB (p+q),← Category.assoc,
    Iso.hom_inv_id,Category.id_comp]
#print axioms smallHomologyCap
#print axioms publicHomologyCap
#print axioms publicHomologyCap_comparison
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
