import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalStarConvex
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalTwoCubeRadius
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K B : Set E}
def restrictZ (n : ℕ) {K L : Set E} (h : L ⊆ K) :
    integralRelativeHomology n Kᶜ →ₗ[ℤ] integralRelativeHomology n Lᶜ :=
  integralRelativeHomologyMap n (ContinuousMap.id E) (fun _ hx hh => hx (h hh))
theorem restrictZ_comp (n : ℕ) {L : Set E} (bk : K ⊆ B) (kl : L ⊆ K) :
    (restrictZ n kl).comp (restrictZ n bk) = restrictZ n (kl.trans bk) := by
  exact (integralRelativeHomologyMap_comp n (ContinuousMap.id E) (ContinuousMap.id E) _ _).symm
theorem restrictZ_star_center (n : ℕ) {c : E} (hc : c ∈ K) (hs : StarConvex ℝ c K) (hb : Bornology.IsBounded K) :
    Bijective (restrictZ n (singleton_subset_iff.mpr hc)) := by
  let e := integralBoundedStarConvexLocalHomologyIso n hc hs hb
  have he := integralBoundedStarConvexLocalHomologyIso_hom n hc hs hb
  change Bijective (integralRelativeHomologyMap n (ContinuousMap.id E) _)
  rw [← he]
  exact (e.toLinearEquiv).bijective
theorem restrictZ_all_points (n : ℕ) {c : E} (hc : c ∈ K) (hs : StarConvex ℝ c K)
    (hb : Bornology.IsBounded K) (p : K) :
    Bijective (restrictZ n (singleton_subset_iff.mpr p.property)) := by
  obtain ⟨r,hr⟩ := hb.subset_closedBall c
  let B := closedBall c r
  have star (z : B) : StarConvex ℝ z.val B := (convex_closedBall c r).starConvex z.property
  have CB : c ∈ B := hr hc
  have PB : p.val ∈ B := hr p.property
  have eC := restrictZ_star_center n CB (star ⟨c,CB⟩) (isBounded_closedBall (x:=c) (r:=r))
  have eP := restrictZ_star_center n PB (star ⟨p.val,PB⟩) (isBounded_closedBall (x:=c) (r:=r))
  have eK := restrictZ_star_center n hc hs hb
  let bk := restrictZ n hr
  let kc := restrictZ n (singleton_subset_iff.mpr hc)
  let kp := restrictZ n (singleton_subset_iff.mpr p.property)
  have ccomp : Bijective (kc ∘ bk) := by
    change Bijective ((kc.comp bk) : _ → _)
    rw [show kc.comp bk = _ from restrictZ_comp n hr (singleton_subset_iff.mpr hc)]
    exact eC
  have pcomp : Bijective (kp ∘ bk) := by
    change Bijective ((kp.comp bk) : _ → _)
    rw [show kp.comp bk = _ from restrictZ_comp n hr (singleton_subset_iff.mpr p.property)]
    exact eP
  have bs : Surjective bk := by
    intro y; obtain ⟨x,hx⟩ := ccomp.surjective (kc y)
    exact ⟨x,eK.injective hx⟩
  refine ⟨?_,pcomp.surjective.of_comp⟩
  intro a b h
  obtain ⟨x,rfl⟩ := bs a
  obtain ⟨y,rfl⟩ := bs b
  exact congrArg bk (pcomp.injective h)
#print axioms restrictZ_all_points
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
