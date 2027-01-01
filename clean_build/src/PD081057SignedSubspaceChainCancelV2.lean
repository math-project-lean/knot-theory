import PD081057FourCellSumMap

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- Invert precisely the original cap sign and cancel the literal ambient
inclusion on chains. For the two boundary legs use J=U∩V and T=U or T=V. -/
theorem actual_signed_subspace_chain_cancel
    (Y : TopCat.{0}) (J T : Set Y) (hJT : J ⊆ T) (p q : ℕ)
    (b : (awQChains (subsetPair Y J).left).X q)
    (x : (awQChains (subsetPair Y T).left).X q)
    (hb : ((qPush (subsetPair Y J).hom).f q).hom b =
      -(((-1 : ℤ)^p) • (((qPush (subsetPair Y T).hom).f q).hom x))) :
    x = ((qPush (TopCat.ofHom (ContinuousMap.inclusion hJT))).f q).hom
      (((-1 : ℤ)^(p+1)) • b) := by
  let j : (subsetPair Y J).left ⟶ (subsetPair Y T).left :=
    TopCat.ofHom (ContinuousMap.inclusion hJT)
  let t : ℤ := (-1)^p
  let iJ := ((qPush (subsetPair Y J).hom).f q).hom
  let iT := ((qPush (subsetPair Y T).hom).f q).hom
  let f := ((qPush j).f q).hom
  have htop : j ≫ (subsetPair Y T).hom = (subsetPair Y J).hom := rfl
  let G := TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff
  have hchain : qPush j ≫ qPush (subsetPair Y T).hom =
      qPush (subsetPair Y J).hom :=
    (G.map_comp j (subsetPair Y T).hom).symm.trans (congrArg (fun g => qPush g) htop)
  have hcomp (z : (awQChains (subsetPair Y J).left).X q) : iT (f z) = iJ z := by
    exact ConcreteCategory.congr_hom (congrArg (fun g => g.f q) hchain) z
  have htt : t * t = 1 := by
    change ((-1 : ℤ)^p) * ((-1 : ℤ)^p) = 1
    rw [← mul_pow]
    simp
  have hs : (-1 : ℤ)^(p+1) = -t := by
    change (-1 : ℤ)^(p+1) = -((-1 : ℤ)^p)
    rw [pow_succ, mul_neg, mul_one]
  change iJ b = -(t • iT x) at hb
  have hh := congrArg (fun z : (awQChains Y).X q => -(t • z)) hb
  change -(t • iJ b) = -(t • -(t • iT x)) at hh
  rw [smul_neg, neg_neg, ← mul_smul, htt, one_smul] at hh
  apply actual_subspace_chain_injective Y T q
  change iT x = iT (f (((-1 : ℤ)^(p+1)) • b))
  calc
    iT x = -(t • iJ b) := hh.symm
    _ = ((-1 : ℤ)^(p+1)) • iJ b := by rw [hs, neg_smul]
    _ = iJ (((-1 : ℤ)^(p+1)) • b) := (map_zsmul iJ ((-1 : ℤ)^(p+1)) b).symm
    _ = iT (f (((-1 : ℤ)^(p+1)) • b)) := (hcomp _).symm

#print axioms actual_signed_subspace_chain_cancel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
