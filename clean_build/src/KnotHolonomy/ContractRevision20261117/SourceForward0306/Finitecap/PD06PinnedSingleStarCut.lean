import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualGC11FourPositiveCover
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open PD04
variable {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem sameStar_onePointInjective (e : OpenPartialHomeomorph X E)
    {K : Set X} (inChart : K ⊆ e.source) (comp : IsCompact K)
    (star : StarConvex ℝ 0 (e '' K)) (he : K.Nonempty) (n : ℕ) (p : K) : Injective (supportRestriction n (singleton_subset_iff.mpr p.property)) := by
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
  apply physicalRestriction_Q_injective_of_Z n (singleton_subset_iff.mpr p.property)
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

open GC01 GC02 GC03 GC05 GC07 GC11 PD04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "E" => RawDoubleCoords
local notation "I" => 𝓘(ℝ,RawDoubleCoords)
local notation "sgn" => actualDoubleGeneratorCalibration x d n hn

/-- Feed the canonical GC11 closed pieces of the actual auxiliary double into
the original four-cube positive gluing. The overlap sign is derived from the
native GC01 signed calibrations and the actual GC11 normalized charts. -/
theorem pinned_boundary_star
    [A : ChartedSpace RawDoubleCoords (ActualAuxiliaryDouble x d n hn)]
    [IsManifold 𝓘(ℝ,RawDoubleCoords) ∞ (ActualAuxiliaryDouble x d n hn)]
    [CompactSpace (ActualAuxiliaryDouble x d n hn)] [T2Space (ActualAuxiliaryDouble x d n hn)]
    {L : (E) ≃L[ℝ] Coord 4} {G : FibreTensor («M»:=(M)) 𝓘(ℝ,RawDoubleCoords)}
    {F N B : Set (M)} {ht : (M) → ℝ} {R : (M) → (E) →L[ℝ] (E)}
    (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (M) (E))
    (laws : ProducedGeneratorOrientationLaws x d n hn Gen (inferInstance : ChartedSpace (E) (M)))
    (ind : (M) → ActualDoubleGenerator x d n hn) (indAt : ∀ p, Gen (ind p) = chartAt (E) p)
    (D : GC11Data L G F N B ht R (fun p q => sgn (ind p) (Gen (ind p) q)))
    (sm : ChartSmoothTensorOn (I) G univ) (sy : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v) (rn : ∀ p, (R p).det ≠ 0)
    (Fc : IsClosed F) (p : M) (pf : p ∈ F) (O : Set (M)) (po : p ∈ O) (op : IsOpen O) :
    ∃ T : Set (M),IsCompact T ∧ T ⊆ F ∧ T ⊆ O ∧
      (∃ V : Set (M),IsOpen V ∧ p ∈ V ∧ V ∩ F ⊆ T) ∧
      ∀ q : T, Injective (supportRestriction 4 (singleton_subset_iff.mpr q.property)) := by
  classical
  let K : Set (M) := {p}
  let pp : K := ⟨p,rfl⟩
  have fK : K ⊆ F := singleton_subset_iff.mpr pf
  have oK (j : K) : j.val ∈ O := (show j.val=p from j.property) ▸ po
  obtain ⟨P,s,fit,_,_,geom,_⟩ := actual_GC11_original_four_positive_cover x d n hn Gen laws ind indAt D sm sy pos rn K isCompact_singleton fK Fc
    (fun _ => O) (fun _ => univ) (fun _ => op) (fun _ => isOpen_univ) (fun j => ⟨oK j,trivial⟩)
  let T := (P pp).carrier ∩ F
  have c : IsCompact T := (P pp).carrier_compact.inter_right Fc
  have pin : p ∈ (P pp).inside := (fit pp).1
  have hp : p ∈ T := ⟨(P pp).inside_sub pin,pf⟩
  have eq : closedStarIntersection (fun j => (P j).carrier ∩ F) {pp} = T := by ext y;simp [closedStarIntersection,T]
  obtain ⟨e,sub,star,_⟩ := geom {pp} (Finset.singleton_nonempty _) (eq.symm ▸ (show T.Nonempty from ⟨p,hp⟩))
  rw [eq] at sub star
  refine ⟨T,c,inter_subset_right,fun y h => ((fit pp).2 h.1).1,⟨(P pp).inside,(P pp).inside_open,pin,fun y h => ⟨(P pp).inside_sub h.1,h.2⟩⟩,?_⟩
  exact sameStar_onePointInjective e sub c star ⟨p,hp⟩ 4
#print axioms pinned_boundary_star
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
