import AD031023IteratedBoundaryV2
import AD031023OriginalJointV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015 SC20Actual TauCeti
variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)

theorem power_f_apply (C : ChainComplex (ModuleCat ℚ) ℕ) (f : C ⟶ C)
    (N n : ℕ) (c : C.X n) :
    (((End.of f)^N).asHom.f n).hom c = ((f.f n).hom : C.X n → C.X n)^[N] c := by
  induction N generalizing c with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ]
    change (((End.of f)^N).asHom.f n).hom ((f.f n).hom c) = _
    rw [ih]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem sdIter_readback (P : SubdivisionPacket K hK) (n N : ℕ) (c : (chains K).X n) :
    ((inclusion K).f n).hom (sdIter K hK n N c) =
      (((End.of (singularSubdivisionChainMap rationalCoeff (TopCat.of Y)))^N).asHom.f n).hom
        (((inclusion K).f n).hom c) := by
  rw [power_f_apply]
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sdIter,Function.iterate_succ_apply'] at ih ⊢
    have h := ConcreteCategory.congr_hom (P.sd_readback n)
      (((subdivisionX K hK n).hom : _ → _)^[N] c)
    change ((inclusion K).f n).hom ((subdivisionX K hK n).hom _) =
      (singularSubdivisionX rationalCoeff (TopCat.of Y) n).hom
        (((inclusion K).f n).hom _) at h
    rw [h,ih]
    rfl
#print axioms power_f_apply
#print axioms sdIter_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
