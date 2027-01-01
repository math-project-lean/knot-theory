import PD031024CapBoundaryV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
def complexCast (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) {i j : ℕ} (h : i=j) : K.X i ⟶ K.X j :=
  eqToHom (congrArg K.X h)

theorem complexCast_natural {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : K ⟶ L)
    {i j : ℕ} (h : i=j) : f.f i ≫ complexCast L h = complexCast K h ≫ f.f j := by
  subst j
  simp [complexCast]

theorem complexCast_d (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) {i j : ℕ} (h : i=j) (k : ℕ) :
    complexCast K h ≫ K.d j k = K.d i k := by
  subst j
  simp [complexCast]

variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)

include S

theorem coboundary_cap (p q : ℕ) (ell : (awQChains Y).X p ⟶ coeff) :
    PD02Reentry1012.chainCast Y (by omega : p+q+1=(p+1)+q) ≫ C.cap Y (p+1) q ((awQChains Y).d (p+1) p ≫ ell) =
      (awQChains Y).d (p+q+1) (p+q) ≫ C.cap Y p q ell -
      ((-1:ℤ)^p) • (C.cap Y p (q+1) ell ≫ (awQChains Y).d (q+1) q) := by
  have hs : ((-1:ℤ)^p)*((-1:ℤ)^p) = 1 := by rw [← mul_pow]; simp
  have hh := congrArg (fun f => ((-1:ℤ)^p) • f) (S.boundary Y p q ell)
  rw [← mul_smul,hs,one_smul] at hh
  apply eq_sub_iff_add_eq.mpr
  exact (add_comm _ _).trans (eq_sub_iff_add_eq.mp hh)


end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
