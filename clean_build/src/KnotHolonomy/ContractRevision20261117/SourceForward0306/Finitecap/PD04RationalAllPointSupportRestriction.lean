import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RationalHomotopyInvariant
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04AllPointSupportRestriction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K B : Set E}
open GC01 DG01 DG01.RationalCap
def restrictQMap {K L : Set E} (h : L ⊆ K) :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of E)) (show Kᶜ ⊆ Lᶜ from compl_subset_compl.mpr h)
def restrictQ (n : ℕ) {K L : Set E} (h : L ⊆ K) := (TopPair.singularHomologyMap (restrictQMap h) coeff n).hom
theorem restrictQ_comp (n : ℕ) {L : Set E} (bk : K ⊆ B) (kl : L ⊆ K) :
    (restrictQ n kl).comp (restrictQ n bk) = restrictQ n (kl.trans bk) := by
  let F := TopPair.singularHomologyFunctor coeff n
  have pair : restrictQMap bk ≫ restrictQMap kl = restrictQMap (kl.trans bk) := by ext <;> rfl
  exact congrArg ModuleCat.Hom.hom ((F.map_comp _ _).symm.trans (congrArg F.map pair))
theorem restrictQ_star_center (n : ℕ) {c : E} (hc : c ∈ K) (hs : StarConvex ℝ c K) (hb : Bornology.IsBounded K) :
    Bijective (restrictQ n (singleton_subset_iff.mpr hc)) := by
  let f := restrictQMap (singleton_subset_iff.mpr hc)
  let e := boundedStarConvexComplementHomotopyEquiv hc hs hb
  have h1 (i : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) coeff i) :=
    absoluteSupportEquiv (ContinuousMap.HomotopyEquiv.refl E) i
  have h2 (i : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) coeff i) := by
    have h := absoluteSupportEquiv e i
    rw [boundedStarConvexComplementHomotopyEquiv_toFun hc hs hb] at h
    exact h
  letI := TopPair.isIso_singularHomologyMap_of_isIso coeff f n (h1 n) (h2 n) (fun i _ => h1 i) (fun i _ => h2 i)
  exact (asIso (TopPair.singularHomologyMap f coeff n)).toLinearEquiv.bijective
theorem restrictQ_all_points (n : ℕ) {c : E} (hc : c ∈ K) (hs : StarConvex ℝ c K)
    (hb : Bornology.IsBounded K) (p : K) :
    Bijective (restrictQ n (singleton_subset_iff.mpr p.property)) := by
  obtain ⟨r,hr⟩ := hb.subset_closedBall c
  let B := closedBall c r
  have star (z : B) : StarConvex ℝ z.val B := (convex_closedBall c r).starConvex z.property
  have CB : c ∈ B := hr hc
  have PB : p.val ∈ B := hr p.property
  have eC := restrictQ_star_center n CB (star ⟨c,CB⟩) (isBounded_closedBall (x:=c) (r:=r))
  have eP := restrictQ_star_center n PB (star ⟨p.val,PB⟩) (isBounded_closedBall (x:=c) (r:=r))
  have eK := restrictQ_star_center n hc hs hb
  let bk := restrictQ n hr
  let kc := restrictQ n (singleton_subset_iff.mpr hc)
  let kp := restrictQ n (singleton_subset_iff.mpr p.property)
  have ccomp : Bijective (kc ∘ bk) := by
    change Bijective ((kc.comp bk) : _ → _)
    rw [show kc.comp bk = _ from restrictQ_comp n hr (singleton_subset_iff.mpr hc)]
    exact eC
  have pcomp : Bijective (kp ∘ bk) := by
    change Bijective ((kp.comp bk) : _ → _)
    rw [show kp.comp bk = _ from restrictQ_comp n hr (singleton_subset_iff.mpr p.property)]
    exact eP
  have bs : Surjective bk := by
    intro y; obtain ⟨x,hx⟩ := ccomp.surjective (kc y)
    exact ⟨x,eK.injective hx⟩
  refine ⟨?_,pcomp.surjective.of_comp⟩
  intro a b h
  obtain ⟨x,rfl⟩ := bs a
  obtain ⟨y,rfl⟩ := bs b
  exact congrArg bk (pcomp.injective h)
#print axioms restrictQ_all_points
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
