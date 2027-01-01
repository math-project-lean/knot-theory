import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PairDegreeQuotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Opposite
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05 DG01 DG01.RationalCap
variable (X : Type) [TopologicalSpace X]
local notation "P" => qSubsetPair ((univ : Set X)ᶜ)
theorem emptyDenomQZero (n : ℕ) (v : (QF.obj (P).left).X n) : v = 0 := by
  have h : 𝟙 ((QF.obj (P).left).X n) = 0 := by
    apply Sigma.hom_ext
    intro σ
    let p := (TopCat.toSSetObjEquiv (TopCat.of ↥((univ : Set X)ᶜ)) (op ⦋n⦌) σ) (Convexity.StdSimplex.single (0:Fin (n+1)))
    exact False.elim (p.property (mem_univ _))
  exact ConcreteCategory.congr_hom h v
def univProjDegreeIso (n : ℕ) : (QF.obj (P).right).X n ≅ ((P).chainComplex coeff).X n := by
  let π := ((P).chainComplexπ coeff).f n
  apply LinearEquiv.toModuleIso (LinearEquiv.ofBijective π.hom ⟨?_,pairDegreeProjection_surjective (P) n⟩)
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  obtain ⟨v,hv⟩ := (pairDegreeProjection_zero_iff (P) n a).mp ha
  rw [←hv,emptyDenomQZero X n v,map_zero]
def univProjChainIso : QF.obj (P).right ≅ (P).chainComplex coeff :=
  HomologicalComplex.Hom.isoOfComponents (univProjDegreeIso X) (fun i j _ => ((P).chainComplexπ coeff).comm i j)
def absoluteToUnivSupport (n : ℕ) : (QF.obj (P).right).homology n ≅ supportH n (univ : Set X) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (univProjChainIso X)
theorem absoluteToUnivSupport_is_projection (n : ℕ) :
    (absoluteToUnivSupport X n).hom = HomologicalComplex.homologyMap ((P).chainComplexπ coeff) n := by
  rfl
#print axioms absoluteToUnivSupport_is_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
