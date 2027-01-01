import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PhysicalRationalRestrictionInjective
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04PhysicalRationalChartRanks
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05FiniteSupportInduction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05
variable {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem actualChart_eachPointRestrictionInjective (e : OpenPartialHomeomorph X E)
    {K : Set X} (inChart : K ⊆ e.source) (comp : IsCompact K)
    (star : StarConvex ℝ 0 (e '' K)) (n : ℕ) (p : K) :
    Injective (supportRestriction n (singleton_subset_iff.mpr p.property)) := by
  intro a b h
  have he : K.Nonempty := ⟨p.val,p.property⟩
  let J := e '' K
  have cJ : IsCompact J := comp.image_of_continuousOn (e.continuousOn.mono inChart)
  have jT : J ⊆ e.target := by rintro _ ⟨p,hp,rfl⟩; exact e.map_source (inChart hp)
  have back : e.symm '' J = K := by
    ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      simpa [e.left_inv (inChart hp)] using hp
    · intro hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (inChart hx)⟩
  apply physicalRestriction_Q_injective_of_Z n (singleton_subset_iff.mpr p.property) _ h
  have ip : ∀ q : e.symm '' J,
      Injective (integralSupportRestriction n (singleton_subset_iff.mpr q.property)) := by
    intro q u v huv
    let c := integralRelativeHomologyOpenPartialHomeomorphIso n e J cJ jT
    have qJ : e q.val ∈ J := by
      rcases q.property with ⟨y,hy,hq⟩
      rw [←hq,e.right_inv (jT hy)]
      exact hy
    let g := restrictZ n (singleton_subset_iff.mpr qJ)
    have nat := integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction n e J cJ jT q.val q.property
    have eu := LinearMap.congr_fun nat u
    have ev := LinearMap.congr_fun nat v
    apply c.toLinearEquiv.injective
    have eInj := (restrictZ_all_points n (star.mem (he.image e)) star cJ.isBounded ⟨e q.val,qJ⟩).injective
    apply eInj
    let eLoc := integralLocalHomologyOpenPartialHomeomorphIso n e q.val (by
      rcases q.property with ⟨y,hy,hyq⟩
      exact hyq ▸ e.map_target (jT hy))
    change eLoc.hom.hom (integralSupportRestriction n (singleton_subset_iff.mpr q.property) u) =
      g (c.toLinearEquiv u) at eu
    change eLoc.hom.hom (integralSupportRestriction n (singleton_subset_iff.mpr q.property) v) =
      g (c.toLinearEquiv v) at ev
    exact eu.symm.trans ((congrArg eLoc.hom.hom huv).trans ev)
  have hh := ip
  rw [back] at hh
  exact hh p


#print axioms actualChart_eachPointRestrictionInjective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
