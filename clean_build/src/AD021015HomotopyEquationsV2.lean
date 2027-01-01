import AD021015ChainMapV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open SC20Actual TauCeti
variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)

theorem prism_zero : prismX K hK 0 = 0 := by
  apply (cancel_mono ((inclusion K).f 1)).1
  rw [prism_inclusion,singularPrismX_zero,Limits.comp_zero,Limits.zero_comp]

theorem subdivision_zero : subdivisionX K hK 0 = 𝟙 _ := by
  apply (cancel_mono ((inclusion K).f 0)).1
  rw [subdivision_inclusion,singularSubdivisionX_zero,Category.comp_id,Category.id_comp]

theorem homotopy_zero : prismX K hK 0 ≫ (chains K).d 1 0 = 𝟙 _ - subdivisionX K hK 0 := by
  rw [prism_zero,subdivision_zero]
  simp

theorem homotopy_succ (n : ℕ) :
    (chains K).d (n+1) n ≫ prismX K hK n +
      prismX K hK (n+1) ≫ (chains K).d (n+2) (n+1) =
    𝟙 _ - subdivisionX K hK (n+1) := by
  apply (cancel_mono ((inclusion K).f (n+1))).1
  have leftPath : ((chains K).d (n+1) n ≫ prismX K hK n) ≫ (inclusion K).f (n+1) =
      (inclusion K).f (n+1) ≫
        (((Singular (Y:=Y)).chainComplex rationalCoeff).d (n+1) n ≫
          singularPrismX rationalCoeff (TopCat.of Y) n) := by
    rw [Category.assoc,prism_inclusion,← Category.assoc,← (inclusion K).comm,Category.assoc]
  have rightPath : (prismX K hK (n+1) ≫ (chains K).d (n+2) (n+1)) ≫
      (inclusion K).f (n+1) = (inclusion K).f (n+1) ≫
        (singularPrismX rationalCoeff (TopCat.of Y) (n+1) ≫
          ((Singular (Y:=Y)).chainComplex rationalCoeff).d (n+2) (n+1)) := by
    rw [Category.assoc,← (inclusion K).comm,← Category.assoc,prism_inclusion,Category.assoc]
  rw [Preadditive.add_comp,leftPath,rightPath,← Preadditive.comp_add,
    singularPrismX_boundary_add_boundary_singularPrismX,Preadditive.comp_sub,
    Category.comp_id,← subdivision_inclusion,Preadditive.sub_comp,Category.id_comp]
#print axioms homotopy_zero
#print axioms homotopy_succ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
