import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08NativePointRestriction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06AbsolutePointNormalization
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05
variable {X E J : Type} [TopologicalSpace X] [T2Space X]
   [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Componentwise detection for the actual singular class on a finite cover:
agreement at one point of a chart-star patch forces agreement on the
entire patch, hence the locus of agreement is clopen. -/
theorem support_point_agreement_isClopen
    (n : ℕ) (A K : J → Set X) (op : ∀ j, IsOpen (A j)) (inc : ∀ j, A j ⊆ K j)
    (s : Finset J) (co : (⋃ j ∈ s,A j) = univ) (kc : ∀ j, IsCompact (K j))
    (a : X → OpenPartialHomeomorph X E) (geom : SignedFiniteChartGeometry a K)
    (u v : supportH n (univ : Set X)) :
    IsClopen {p : X | supportRestriction n (subset_univ ({p} : Set X)) u =
      supportRestriction n (subset_univ ({p} : Set X)) v} := by
  classical
  let same := {p : X | supportRestriction n (subset_univ ({p} : Set X)) u =
    supportRestriction n (subset_univ ({p} : Set X)) v}
  change IsClopen same
  have agrees {j : J} {p q : X} (hp : p ∈ K j) (hq : q ∈ K j) (he : p ∈ same) : q ∈ same := by
    have inter : closedStarIntersection K {j} = K j := by ext z; simp [closedStarIntersection]
    have ne : (closedStarIntersection K {j}).Nonempty := inter.symm ▸ ⟨p,hp⟩
    obtain ⟨e,ins,star,_⟩ := geom {j} (Finset.singleton_nonempty _) ne
    rw [inter] at ins star
    let f : K j ⊆ univ := subset_univ _
    let g : ({p} : Set X) ⊆ K j := singleton_subset_iff.mpr hp
    let h : ({q} : Set X) ⊆ K j := singleton_subset_iff.mpr hq
    have he' : supportRestriction n g (supportRestriction n f u) =
      supportRestriction n g (supportRestriction n f v) := by
      rw [supportRestriction_comp,supportRestriction_comp]
      exact he
    have ee := actualChart_eachPointRestrictionInjective e ins (kc j) star n ⟨p,hp⟩ he'
    exact (supportRestriction_comp n f h u).symm.trans
      ((congrArg (supportRestriction n h) ee).trans (supportRestriction_comp n f h v))
  have idx (p : X) : ∃ j ∈ s, p ∈ A j := by
    obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp (co.symm ▸ mem_univ p)
    exact ⟨j,hj,hy⟩
  have openSame : IsOpen same := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨j,_,hj⟩ := idx p
    exact Filter.mem_of_superset ((op j).mem_nhds hj) (fun _ hq => agrees (inc j hj) (inc j hq) hp)
  have openDiff : IsOpen sameᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨j,_,hj⟩ := idx p
    exact Filter.mem_of_superset ((op j).mem_nhds hj)
      (fun _ hq he => hp (agrees (inc j hq) (inc j hj) he))
  exact ⟨isOpen_compl_iff.mp openDiff,openSame⟩

theorem positive_class_detected_on_component_seeds
    (n : ℕ) (A K : J → Set X) (op : ∀ j, IsOpen (A j)) (inc : ∀ j, A j ⊆ K j)
    (s : Finset J) (co : (⋃ j ∈ s,A j) = univ) (kc : ∀ j, IsCompact (K j))
    (a : X → OpenPartialHomeomorph X E) (geom : SignedFiniteChartGeometry a K)
    (inj : allPointRestrictionInjective n (univ : Set X))
    (u v : AbsoluteH X n)
    (seed : ∀ p : X, ∃ q ∈ connectedComponent p,
      (absoluteRestriction X n {q}).hom u = (absoluteRestriction X n {q}).hom v) :
    u = v := by
  let e := (absoluteToUnivSupport X n).toLinearEquiv
  apply e.injective
  apply inj
  have h := support_point_agreement_isClopen n A K op inc s co kc a geom (e u) (e v)
  intro p
  let T := {q : X | supportRestriction n (subset_univ ({q} : Set X)) (e u) =
    supportRestriction n (subset_univ ({q} : Set X)) (e v)}
  change IsClopen T at h
  change p.val ∈ T
  obtain ⟨q,hq,he⟩ := seed p.val
  have qT : q ∈ T := he
  by_contra notp
  have inc' : connectedComponent p.val ⊆ T ∪ Tᶜ := by rw [union_compl_self]; exact subset_univ _
  obtain ⟨w,_,hwT,hwN⟩ := (isPreconnected_connectedComponent (x:=p.val)) T Tᶜ
    h.2 h.1.isOpen_compl inc' ⟨q,hq,qT⟩ ⟨p.val,mem_connectedComponent,notp⟩
  exact hwN hwT
#print axioms support_point_agreement_isClopen
#print axioms positive_class_detected_on_component_seeds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
