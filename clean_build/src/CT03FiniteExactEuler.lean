import CT01SigmaEulerMVLinear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts

set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03FiniteExactEuler

private theorem zero_of_exact {S : ShortComplex (ModuleCat ℚ)} (_ : S.Exact) : S.f ≫ S.g = 0 := S.zero

/-- Rank-nullity for a four-term exact sequence, with finiteness proved at both ends. -/
theorem four_term_rank_nullity {M V W N : ModuleCat ℚ}
    [Module.Finite ℚ V] [Module.Finite ℚ W]
    (a : M ⟶ V) (f : V ⟶ W) (b : W ⟶ N)
    (za : a ≫ f = 0) (zb : f ≫ b = 0)
    (hV : (ShortComplex.mk a f za).Exact)
    (hW : (ShortComplex.mk f b zb).Exact)
    (ia : Mono a) (eb : Epi b) :
    Module.Finite ℚ M ∧ Module.Finite ℚ N ∧
      (Module.finrank ℚ M : ℤ) - Module.finrank ℚ V +
        Module.finrank ℚ W - Module.finrank ℚ N = 0 := by
  have im := (ModuleCat.mono_iff_injective a).mp ia
  have sn := (ModuleCat.epi_iff_surjective b).mp eb
  letI : Module.Finite ℚ M := Module.Finite.of_injective a.hom im
  letI : Module.Finite ℚ N := Module.Finite.of_surjective b.hom sn
  refine ⟨inferInstance, inferInstance, ?_⟩
  have ha := (LinearEquiv.ofInjective a.hom im).finrank_eq
  have ep := LinearMap.range_eq_top.mpr sn
  have hf := f.hom.finrank_range_add_finrank_ker
  have hb := b.hom.finrank_range_add_finrank_ker
  rw [← hV.moduleCat_range_eq_ker, ← ha] at hf
  rw [← hW.moduleCat_range_eq_ker, ep, finrank_top] at hb
  dsimp only [ShortComplex.mk] at hf hb
  omega

/-- Actual open-cover MV maps: the two connecting-adjacent exact triples,
    with the original singular-chain inclusion maps, give the Euler block. -/
theorem mv_rank_difference {X : TopCat} {U V : Set X}
    (ho : IsOpen U) (hp : IsOpen V) (hu : U ∪ V = Set.univ)
    (n m : ℕ) (hmn : m + 1 = n)
    [Module.Finite ℚ (HC ↥(U ∩ V) m)]
    [Module.Finite ℚ (HC U m)] [Module.Finite ℚ (HC V m)]
    (hd : Mono (mvD ho hp hu n m hmn)) (hg : Epi (mvG U V m)) :
    Module.Finite ℚ (HC X n) ∧ Module.Finite ℚ (HC X m) ∧
      (Module.finrank ℚ (HC X n) : ℤ) - Module.finrank ℚ (HC X m) =
        Module.finrank ℚ (HC ↥(U ∩ V) m) -
          Module.finrank ℚ (HC U m) - Module.finrank ℚ (HC V m) := by
  let e := (ModuleCat.biprodIsoProd (HC U m) (HC V m)).toLinearEquiv
  letI : Module.Finite ℚ ↥((HC U m) ⊞ (HC V m)) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  have za : mvD ho hp hu n m hmn ≫ mvF U V m = 0 :=
    TopCat.mayerVietorisδ_toBiprod rationalCoefficient ho hp hu n m hmn
  have zb : mvF U V m ≫ mvG U V m = 0 :=
    zero_of_exact (TopCat.mayerVietoris_exact₂ rationalCoefficient ho hp hu m)
  have hex1 : (ShortComplex.mk (mvD ho hp hu n m hmn) (mvF U V m) za).Exact :=
    TopCat.mayerVietoris_exact₁ rationalCoefficient ho hp hu n m hmn
  have hex2 : (ShortComplex.mk (mvF U V m) (mvG U V m) zb).Exact :=
    TopCat.mayerVietoris_exact₂ rationalCoefficient ho hp hu m
  obtain ⟨hm, hn, he⟩ := four_term_rank_nullity (M := HC X n) (V := HC ↥(U ∩ V) m)
    (W := (HC U m) ⊞ (HC V m)) (N := HC X m) _ _ _ za zb hex1 hex2 hd hg
  refine ⟨hm, hn, ?_⟩
  have hb : Module.finrank ℚ ↥((HC U m) ⊞ (HC V m)) =
      Module.finrank ℚ (HC U m) + Module.finrank ℚ (HC V m) := by
    rw [e.finrank_eq, Module.finrank_prod]
  rw [hb] at he
  omega

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03FiniteExactEuler
