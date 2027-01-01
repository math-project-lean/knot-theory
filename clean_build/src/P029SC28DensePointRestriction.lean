import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PinnedSingleStarCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CofinalSignedCompactSystem

/-! A point-normalized top class can be checked on a dense set.  This uses
the original physical one-point restriction injectivity on compact chart
balls.  No differentiability at an auxiliary doubled seam is required. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28
open PD05

variable {X E : Type} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_has_onePointInjective_neighborhood
    (a : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ a.source) (n : ℕ) :
    ∃ (K U : Set X), IsCompact K ∧ IsOpen U ∧ p ∈ U ∧ U ⊆ K ∧
      ∀ q : K, Injective (supportRestriction n (singleton_subset_iff.mpr q.property)) := by
  let e := recenteredLocalChart a p
  have ep : e p = 0 := recenteredLocalChart_point a p
  have hep : p ∈ e.source := recenteredLocalChart_mem a p hp
  have h0 : (0 : E) ∈ e.target := ep ▸ e.map_source hep
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp e.open_target 0 h0
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have htr : t < r := half_lt_self hr
  have hKT : Metric.closedBall (0 : E) t ⊆ e.target :=
    (Metric.closedBall_subset_ball htr).trans hrT
  have hUT : Metric.ball (0 : E) t ⊆ e.target := Metric.ball_subset_closedBall.trans hKT
  let K := e.symm '' Metric.closedBall (0 : E) t
  let U := e.symm '' Metric.ball (0 : E) t
  have hK : IsCompact K := (isCompact_closedBall (0 : E) t).image_of_continuousOn
    (e.continuousOn_symm.mono hKT)
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hUT
  have hpU : p ∈ U := by
    refine ⟨0, by simpa using ht, ?_⟩
    exact (congrArg e.symm ep).symm.trans (e.left_inv hep)
  have hUK : U ⊆ K := image_mono Metric.ball_subset_closedBall
  have hKs : K ⊆ e.source := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_target (hKT hz)
  have heK : e '' K = Metric.closedBall (0 : E) t := by
    apply Subset.antisymm
    · rintro y ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      simpa only [e.right_inv (hKT hw)] using hw
    · intro y hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hKT hy)⟩
  have hstar : StarConvex ℝ (0 : E) (e '' K) := by
    rw [heK]
    exact (convex_closedBall (0 : E) t).starConvex (by simpa using ht.le)
  exact ⟨K, U, hK, hU, hpU, hUK,
    sameStar_onePointInjective e hKs hK hstar ⟨p, hUK hpU⟩ n⟩

theorem pointRestriction_eq_on_dense
    (a : X → OpenPartialHomeomorph X E) (ac : ∀ p, p ∈ (a p).source)
    (n : ℕ) {S : Set X} (hS : Dense S) (u v : supportH n (univ : Set X))
    (h : ∀ p ∈ S,
      supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) u =
        supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) v) :
    ∀ p : X,
      supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) u =
        supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) v := by
  intro p
  obtain ⟨K, U, _, hU, hpU, hUK, hinj⟩ :=
    chart_has_onePointInjective_neighborhood (a p) p (ac p) n
  obtain ⟨q, hqU, hqS⟩ := hS.inter_open_nonempty U hU ⟨p, hpU⟩
  have hqK : q ∈ K := hUK hqU
  have hpK : p ∈ K := hUK hpU
  have hKuv : supportRestriction n (subset_univ K) u =
      supportRestriction n (subset_univ K) v := by
    apply hinj ⟨q, hqK⟩
    exact (supportRestriction_comp n (subset_univ K) (singleton_subset_iff.mpr hqK) u).trans
      ((h q hqS).trans
        (supportRestriction_comp n (subset_univ K) (singleton_subset_iff.mpr hqK) v).symm)
  exact (supportRestriction_comp n (subset_univ K) (singleton_subset_iff.mpr hpK) u).symm.trans
    ((congrArg (supportRestriction n (singleton_subset_iff.mpr hpK)) hKuv).trans
      (supportRestriction_comp n (subset_univ K) (singleton_subset_iff.mpr hpK) v))

theorem allPointRestrictionInjective_univ_of_cofinal
    [CompactSpace X] (n : ℕ) (o : ∀ p : X, supportH n ({p} : Set X))
    (h : PD06.CofinalSignedHulls n (univ : Set X) o) :
    allPointRestrictionInjective n (univ : Set X) := by
  obtain ⟨H, _⟩ := h univ isCompact_univ (Subset.rfl) univ isOpen_univ (Subset.rfl)
  have hC : H.C = univ := eq_univ_of_univ_subset H.covers
  exact hC ▸ H.separates

theorem pointRestriction_equality_isClopen
    (a : X → OpenPartialHomeomorph X E) (ac : ∀ p, p ∈ (a p).source)
    (n : ℕ) (u v : supportH n (univ : Set X)) :
    IsClopen {p : X |
      supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) u =
        supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) v} := by
  let S := {p : X |
    supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) u =
      supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) v}
  have locally_constant (p : X) : ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, (q ∈ S ↔ p ∈ S) := by
    obtain ⟨K, U, _, hU, hpU, hUK, hinj⟩ :=
      chart_has_onePointInjective_neighborhood (a p) p (ac p) n
    refine ⟨U, hU, hpU, ?_⟩
    intro q hqU
    have equal_iff (r : K) :
        r.val ∈ S ↔ supportRestriction n (subset_univ K) u =
          supportRestriction n (subset_univ K) v := by
      constructor
      · intro hr
        apply hinj r
        exact (supportRestriction_comp n (subset_univ K)
          (singleton_subset_iff.mpr r.property) u).trans
          (hr.trans (supportRestriction_comp n (subset_univ K)
            (singleton_subset_iff.mpr r.property) v).symm)
      · intro hK
        exact (supportRestriction_comp n (subset_univ K)
          (singleton_subset_iff.mpr r.property) u).symm.trans
          ((congrArg (supportRestriction n (singleton_subset_iff.mpr r.property)) hK).trans
            (supportRestriction_comp n (subset_univ K)
              (singleton_subset_iff.mpr r.property) v))
    exact (equal_iff ⟨q, hUK hqU⟩).trans (equal_iff ⟨p, hUK hpU⟩).symm
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨U, hU, hpU, hEq⟩ := locally_constant p
    exact Filter.mem_of_superset (hU.mem_nhds hpU) (fun q hq => (hEq q hq).mpr hp)
  have hC : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨U, hU, hpU, hEq⟩ := locally_constant p
    exact Filter.mem_of_superset (hU.mem_nhds hpU) (fun q hq hqs => hp ((hEq q hq).mp hqs))
  exact ⟨by simpa only [compl_compl] using hC.isClosed_compl, hO⟩

/-- On a connected manifold, the original all-point separator is already
an injective restriction at any one actual point. -/
theorem pointRestriction_injective_of_preconnected
    [PreconnectedSpace X]
    (a : X → OpenPartialHomeomorph X E) (ac : ∀ p, p ∈ (a p).source)
    (n : ℕ) (hsep : allPointRestrictionInjective n (univ : Set X)) (p : X) :
    Injective (supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _)) := by
  intro u v huv
  have hcl := pointRestriction_equality_isClopen a ac n u v
  have hall := hcl.eq_univ ⟨p, huv⟩
  apply hsep
  intro q
  have hq : q.val ∈ {p : X |
      supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) u =
        supportRestriction n (show ({p} : Set X) ⊆ univ from subset_univ _) v} := by
    rw [hall]
    trivial
  exact hq

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28
