import KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs

/-!
# Genuine open spacetime cores for actual plane chart families

The slice derivative is a genuine continuous linear equivalence, obtained by
 differentiating both actual local inverse identities. A globally smooth
representative on an actual open source neighborhood and the proved
parameter-preserving inverse function theorem give an actual spacetime chart.
No openness of all raw admissible fibers or joint raw inverse smoothness is
assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.PlaneChartCore
open TripleNormalForms TripleBranchNormalForm

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating the genuine forward and inverse chart identities gives
an actual spatial derivative equivalence, without an invertibility axiom. -/
theorem exists_slice_derivative_equiv (P : OpenPartialHomeomorph E F)
    (h0 : (0 : E) ∈ P.source) (hz : P 0 = 0)
    (hP : ContDiffAt ℝ ∞ P 0) (hPi : ContDiffAt ℝ ∞ P.symm 0) :
    ∃ L : E ≃L[ℝ] F, (L : E →L[ℝ] F) = fderiv ℝ P 0 := by
  let D := fderiv ℝ P 0
  let I := fderiv ℝ P.symm 0
  have htarget : (0 : F) ∈ P.target := hz ▸ P.map_source h0
  have hinv0 : P.symm 0 = 0 := by
    calc P.symm 0 = P.symm (P 0) := congrArg P.symm hz.symm
         _ = 0 := P.left_inv h0
  have hd : HasFDerivAt P D 0 := (hP.differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt P.symm I 0 := (hPi.differentiableAt (by simp)).hasFDerivAt
  have hi' : HasFDerivAt P.symm I (P 0) := by rw [hz]; exact hi
  have hd' : HasFDerivAt P D (P.symm 0) := by rw [hinv0]; exact hd
  have hleft : I.comp D = ContinuousLinearMap.id ℝ E := by
    have heq : (fun x : E => x) =ᶠ[𝓝 0] P.symm ∘ P := by
      filter_upwards [P.eventually_left_inverse h0] with x hx
      exact hx.symm
    exact ((hi'.comp 0 hd).congr_of_eventuallyEq heq).unique (hasFDerivAt_id 0)
  have hright : D.comp I = ContinuousLinearMap.id ℝ F := by
    have heq : (fun y : F => y) =ᶠ[𝓝 0] P ∘ P.symm := by
      filter_upwards [P.eventually_right_inverse htarget] with y hy
      exact hy.symm
    exact ((hd'.comp 0 hi).congr_of_eventuallyEq heq).unique (hasFDerivAt_id 0)
  exact ⟨ContinuousLinearEquiv.equivOfInverse' D I hright hleft, rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Construct the actual open spacetime chart on a proved open jointly smooth
source neighborhood. The zero-time slice inverse is the only inverse
smoothness input; joint raw inverse smoothness is not needed. -/
theorem exists_spacetime_core_on_open (P : ℝ → OpenPartialHomeomorph E F)
    (U : Set (ℝ × E)) (hU : IsOpen U) (hU0 : ((0, 0) : ℝ × E) ∈ U)
    (hforward : ContDiffOn ℝ ∞ (fun p : ℝ × E => P p.1 p.2) U)
    (hguard : ∀ p ∈ U, p.2 ∈ (P p.1).source)
    (hPi0 : ContDiffAt ℝ ∞ (P 0).symm 0) (hz : P 0 0 = 0) :
    ∃ (g : ℝ × E → F) (A : OpenPartialHomeomorph (ℝ × E) (ℝ × F)),
      ContDiff ℝ ∞ g ∧ g (0, 0) = 0 ∧
      (∀ p, A p = (p.1, g p)) ∧ (0, 0) ∈ A.source ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      (∀ p ∈ A.source, p.2 ∈ (P p.1).source ∧ g p = P p.1 p.2) ∧
      ∀ q ∈ A.target,
        q.2 ∈ (P q.1).target ∧ A.symm q = (q.1, (P q.1).symm q.2) := by
  obtain ⟨g, hg, hgeq⟩ := exists_global_representative hU hU0 hforward
  have hg0 : g (0, 0) = 0 := hgeq.self_of_nhds.trans hz
  have h0 : (0 : E) ∈ (P 0).source := hguard (0, 0) hU0
  have hP0 : ContDiffAt ℝ ∞ (P 0) 0 :=
    ((hforward (0, 0) hU0).contDiffAt (hU.mem_nhds hU0)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨L, hL⟩ := exists_slice_derivative_equiv (P 0) h0 hz hP0 hPi0
  have hslice : (fun x : E => g (0, x)) =ᶠ[𝓝 0] (P 0) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hgeq
  have hzeroSlice : HasFDerivAt (fun x : E => ((0 : ℝ), x))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) (0 : E) :=
    (hasFDerivAt_const (0 : ℝ) (0 : E)).prodMk (hasFDerivAt_id (0 : E))
  have hdg := ((hg.differentiable (by simp) (0, 0)).hasFDerivAt).comp (0 : E) hzeroSlice
  have hederiv := hdg.unique ((hP0.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq hslice)
  have hspatial : ∀ v : E, fderiv ℝ g (0, 0) (0, v) = L v := by
    intro v
    change fderiv ℝ g (0, 0) (0, v) = (L : E →L[ℝ] F) v
    rw [hL]
    simpa using congrArg (fun D : E →L[ℝ] F => D v) hederiv
  obtain ⟨A₀, hA₀, hA₀0, hA₀s, hA₀i⟩ := exists_parameter_preserving_chart hg L hspatial
  let V : Set (ℝ × E) := interior {p | p ∈ U ∧ g p = P p.1 p.2}
  have hVnear : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × E), p ∈ U ∧ g p = P p.1 p.2 := by
    filter_upwards [hU.mem_nhds hU0, hgeq] with p hp heq
    exact ⟨hp, heq⟩
  have hV0 : ((0, 0) : ℝ × E) ∈ V := mem_interior_iff_mem_nhds.mpr hVnear
  let A := A₀.restrOpen V isOpen_interior
  have hA : ∀ p, A p = (p.1, g p) := hA₀
  have hsrc : ∀ p ∈ A.source, p.2 ∈ (P p.1).source ∧ g p = P p.1 p.2 := by
    intro p hp
    have hv := interior_subset hp.2
    exact ⟨hguard p hv.1, hv.2⟩
  refine ⟨g, A, hg, hg0, hA, ⟨hA₀0, hV0⟩,
    hA₀s.mono inter_subset_left, hA₀i.mono inter_subset_left, hsrc, ?_⟩
  intro q hq
  have hp := A.map_target hq
  have ht : (A.symm q).1 = q.1 := inverse_preserves_time A (fun p => by rw [hA]) hq
  obtain ⟨hrawSource, hrawEq⟩ := hsrc (A.symm q) hp
  have hsnd : g (A.symm q) = q.2 := by
    simpa only [hA] using congrArg Prod.snd (A.right_inv hq)
  have hval : P q.1 (A.symm q).2 = q.2 := by
    rw [ht] at hrawEq
    exact hrawEq.symm.trans hsnd
  have hrawSource' : (A.symm q).2 ∈ (P q.1).source := ht ▸ hrawSource
  refine ⟨hval ▸ (P q.1).map_source hrawSource', Prod.ext ht ?_⟩
  exact ((P q.1).left_inv hrawSource').symm.trans (congrArg (P q.1).symm hval)

/-- A proved product-neighborhood source guard and actual joint forward
smoothness on admissible source points supply the required open neighborhood.
Raw total source/target openness and joint inverse smoothness are not inputs. -/
theorem exists_spacetime_core (P : ℝ → OpenPartialHomeomorph E F)
    (hforward : ∀ p : ℝ × E, p.2 ∈ (P p.1).source →
      ContDiffAt ℝ ∞ (fun q : ℝ × E => P q.1 q.2) p)
    (hsource : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × E), p.2 ∈ (P p.1).source)
    (hPi0 : ContDiffAt ℝ ∞ (P 0).symm 0) (hz : P 0 0 = 0) :
    ∃ (g : ℝ × E → F) (A : OpenPartialHomeomorph (ℝ × E) (ℝ × F)),
      ContDiff ℝ ∞ g ∧ g (0, 0) = 0 ∧
      (∀ p, A p = (p.1, g p)) ∧ (0, 0) ∈ A.source ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      (∀ p ∈ A.source, p.2 ∈ (P p.1).source ∧ g p = P p.1 p.2) ∧
      ∀ q ∈ A.target,
        q.2 ∈ (P q.1).target ∧ A.symm q = (q.1, (P q.1).symm q.2) := by
  let U : Set (ℝ × E) := interior {p | p.2 ∈ (P p.1).source}
  have hU0 : ((0, 0) : ℝ × E) ∈ U := mem_interior_iff_mem_nhds.mpr hsource
  have hGU : ContDiffOn ℝ ∞ (fun p : ℝ × E => P p.1 p.2) U := by
    intro p hp
    exact (hforward p (interior_subset (s := {q : ℝ × E | q.2 ∈ (P q.1).source}) hp)).contDiffWithinAt
  exact exists_spacetime_core_on_open P U isOpen_interior hU0 hGU
    (fun p hp => interior_subset (s := {q : ℝ × E | q.2 ∈ (P q.1).source}) hp) hPi0 hz

end General


open PlanarMovieJets GenericPlanarMovie TripleMoveLocalization

/-- Actual GoodTests RIII events supply a genuine open spacetime plane chart.
The whole-plane source neighborhood is proved by the actual reduced chart
construction, and the actual branch identities survive restriction to the
new open core. No plane-source guard is an input certificate. -/
theorem generic_triple_plane_core {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0) :
    ∃ (P : ℝ → OpenPartialHomeomorph PlanarMovieJets.Plane (ℝ × ℝ))
      (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ)
      (g : ℝ × PlanarMovieJets.Plane → ℝ × ℝ)
      (A : OpenPartialHomeomorph (ℝ × PlanarMovieJets.Plane) (ℝ × (ℝ × ℝ))),
      SmoothChartFamily P ∧ (∀ i, SmoothChartFamily (S i)) ∧
      ContDiff ℝ ∞ g ∧ g (0, 0) = 0 ∧
      (∀ p, A p = (p.1, g p)) ∧ (0, 0) ∈ A.source ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      (∀ p ∈ A.source, p.2 ∈ (P p.1).source ∧ g p = P p.1 p.2) ∧
      (∀ q ∈ A.target, q.2 ∈ (P q.1).target ∧
        A.symm q = (q.1, (P q.1).symm q.2)) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i : Fin 3,
        p.2 ∈ (S i p.1).source ∧ (p.1, eventBranch H a x i p) ∈ A.source ∧
          A (p.1, eventBranch H a x i p) = (p.1, tripleModel p.1 i (S i p.1 p.2)) := by
  obtain ⟨P,S,hP,hS,_,hP0,_,hPz,hPguard,hevent⟩ :=
    generic_triple_normal_form_with_plane_guard hH hg x hx hz
  have ht0 : (0 : ℝ × ℝ) ∈ (P 0).target := by
    have hm := (P 0).map_source hP0
    rw [hPz] at hm
    exact hm
  have hPi0 : ContDiffAt ℝ ∞ (P 0).symm 0 :=
    ((hP.1 0).2 0 ht0).contDiffAt ((P 0).open_target.mem_nhds ht0)
  obtain ⟨g,A,hg,hg0,hA,hA0,hAs,hAi,hraw,hrawi⟩ :=
    exists_spacetime_core P hP.2.1 hPguard hPi0 hPz
  have hbranches : ∀ i : Fin 3, ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
      (p.1, eventBranch H a x i p) ∈ A.source := by
    intro i
    have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1, eventBranch H a x i p)) (0, 0) :=
      (contDiff_fst.prodMk (eventBranch_smooth hH a x i)).continuous.continuousAt
    have ht : Tendsto (fun p : ℝ × ℝ => (p.1, eventBranch H a x i p))
        (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      simpa only [eventBranch_zero hz i] using hc.tendsto
    exact ht.eventually (A.open_source.mem_nhds hA0)
  have hbranchesAll : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i : Fin 3,
      (p.1, eventBranch H a x i p) ∈ A.source := Filter.eventually_all.mpr hbranches
  refine ⟨P,S,g,A,hP,hS,hg,hg0,hA,hA0,hAs,hAi,hraw,hrawi,?_⟩
  filter_upwards [hevent,hbranchesAll] with p hp hb
  intro i
  refine ⟨(hp i).1,hb i,?_⟩
  rw [hA]
  refine Prod.ext ?_ ?_
  · rfl
  · exact (hraw (p.1,eventBranch H a x i p) (hb i)).2.trans (hp i).2.2
end KnotHolonomy.Unknotting.DiagramEquivalence.PlaneChartCore




