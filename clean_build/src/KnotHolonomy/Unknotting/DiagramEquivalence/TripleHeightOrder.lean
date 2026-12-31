import KnotHolonomy.Unknotting.DiagramEquivalence.TripleNormalizedMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalHeightOrder

/-!
# Actual height ranks on complete normalized RIII branches

The three ranks are sorted from the actual central spatial fibre. Guarded
inverse-chart continuity and compactness preserve that same rank for two
independent source parameters throughout the complete local branch window.
No over data, Diagram, or free equivalence is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleHeightOrder
open CommonTripleCoordinates GenericPlanarMovie PlanarMovieJets TripleMoveLocalization
open TripleNormalizedMotion

/-- The literal actual height in the physical coordinates of one branch. -/
def branchHeight {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (i : Fin 3) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  perturb H a (x.1+q.1*q.2.1)
    (D.sourceMotion (q.1*q.2.1)
      (Circle.exp (x.2 i+(D.S i 0).symm (q.1*q.2.2)))) 2

/-- The actual coordinate guards, at zero time and zero parameter, supply
membership in the raw source inverse's target. -/
theorem zero_mem_source_target {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (i : Fin 3) : (0 : ℝ) ∈ (D.S i 0).target := by
  have hh := (D.coordinates 0 (by simpa using D.timeRadius_pos) i 0 (by norm_num)).1
  simpa only [mul_zero] using hh

/-- Zero scale recovers the actual central node, with no unproved raw inverse
zero value: the fixed source-arc identity supplies the same point. -/
theorem branchHeight_zero {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (i : Fin 3) (τ s : ℝ) :
    branchHeight D i (0,τ,s) = perturb H a x.1 (Circle.exp (x.2 i)) 2 := by
  have hz := D.fixed_formula i 0 (by norm_num)
  simp only [mul_zero] at hz
  simp only [branchHeight,zero_mul,add_zero,D.sourceMotion_zero]
  rw [← hz,D.fixedArcs_base]

private theorem actualMovie_contMDiff {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun q : ℝ × Circle => perturb H a q.1 q.2) := by
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (JetPerturbation.vectorEval a) :=
    JetPerturbation.vectorEval_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact hH.add ((beta_contDiff.contMDiff.comp contMDiff_fst).smul (hv.comp contMDiff_snd))

/-- Only continuity at the guarded actual inverse origin is needed. The
source inverse is not asserted to be continuous outside its target. -/
theorem branchHeight_continuousAt_zero {H : Homotopy} {a : Param} {x : AngleConfig 3}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (i : Fin 3) (τ s : ℝ) : ContinuousAt (branchHeight D i) (0,τ,s) := by
  have hi : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => (D.S i 0).symm (q.1*q.2.2)) (0,τ,s) :=
    ((D.S i 0).continuousAt_symm (zero_mem_source_target D i)).comp_of_eq
      (by fun_prop : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => q.1*q.2.2) (0,τ,s)) (by simp)
  have he : ContinuousAt (fun q : ℝ × (ℝ × ℝ) =>
      Circle.exp (x.2 i+(D.S i 0).symm (q.1*q.2.2))) (0,τ,s) :=
    (contMDiff_circleExp (m := ∞)).continuous.continuousAt.comp (continuousAt_const.add hi)
  have hm : ContinuousAt (fun q : ℝ × (ℝ × ℝ) =>
      D.sourceMotion (q.1*q.2.1)
        (Circle.exp (x.2 i+(D.S i 0).symm (q.1*q.2.2)))) (0,τ,s) :=
    D.sourceMotion_smooth.continuous.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => q.1*q.2.1) (0,τ,s)).prodMk he)
  exact (continuous_apply 2).continuousAt.comp
    ((actualMovie_contMDiff hH a).continuous.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => x.1+q.1*q.2.1) (0,τ,s)).prodMk hm))

/-- Actual central embedding and actual triple-test equalities construct a
height permutation that remains valid for every pair of distinct branches,
with independent source parameters on the whole closed [-10,10] window. -/
theorem exists_physical_branch_height_rank {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (x : AngleConfig 3) (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a x.1))
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ rank : Equiv.Perm (Fin 3),
      (∀ i j, rank j < rank i ↔
        perturb H a x.1 (Circle.exp (x.2 i)) 2 > perturb H a x.1 (Circle.exp (x.2 j)) 2) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ τ ∈ Icc (-(1/4) : ℝ) (1/4),
        ∀ i j : Fin 3, i ≠ j → ∀ s ∈ Icc (-10 : ℝ) 10, ∀ u ∈ Icc (-10 : ℝ) 10,
          branchHeight D i (δ,τ,s) > branchHeight D j (δ,τ,u) ↔ rank j < rank i := by
  have hp : ∀ i j : Fin 3,
      PlanarLift.projection (perturb H a x.1 (Circle.exp (x.2 i))) =
        PlanarLift.projection (perturb H a x.1 (Circle.exp (x.2 j))) :=
    fun i j => (triple_values_eq_base hz i).trans (triple_values_eq_base hz j).symm
  obtain ⟨rank,hrank⟩ := CriticalHeightOrder.exists_projected_fibre_rank
    hemb.isEmbedding.injective (fun i => Circle.exp (x.2 i)) hx.2 hp
  let K : Set (ℝ × (ℝ × ℝ)) := Icc (-(1/4) : ℝ) (1/4) ×ˢ
    (Icc (-10 : ℝ) 10 ×ˢ Icc (-10 : ℝ) 10)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ K, ∀ i j : Fin 3, i ≠ j →
      (branchHeight D i (δ,p.1,p.2.1) > branchHeight D j (δ,p.1,p.2.2) ↔ rank j < rank i) := by
    apply hK.eventually_forall_of_forall_eventually
    rintro ⟨τ,s,u⟩ _
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (fun _ hne => (hne hij).elim)
    have hi : ContinuousAt (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
        branchHeight D i (q.1,q.2.1,q.2.2.1)) (0,τ,s,u) :=
      (branchHeight_continuousAt_zero hH D i τ s).comp_of_eq
        (by fun_prop : ContinuousAt (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
          (q.1,q.2.1,q.2.2.1)) (0,τ,s,u)) rfl
    have hj : ContinuousAt (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
        branchHeight D j (q.1,q.2.1,q.2.2.2)) (0,τ,s,u) :=
      (branchHeight_continuousAt_zero hH D j τ u).comp_of_eq
        (by fun_prop : ContinuousAt (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
          (q.1,q.2.1,q.2.2.2)) (0,τ,s,u)) rfl
    by_cases hji : rank j < rank i
    · have hh : branchHeight D j (0,τ,u) < branchHeight D i (0,τ,s) := by
        rw [branchHeight_zero,branchHeight_zero]
        exact (hrank i j).mp hji
      filter_upwards [hj.eventually_lt hi hh] with q hq
      exact fun _ => ⟨fun _ => hji,fun _ => hq⟩
    · have hijr : rank i < rank j := lt_of_le_of_ne (le_of_not_gt hji)
        (fun he => hij (rank.injective he))
      have hh : branchHeight D i (0,τ,s) < branchHeight D j (0,τ,u) := by
        rw [branchHeight_zero,branchHeight_zero]
        exact (hrank j i).mp hijr
      filter_upwards [hi.eventually_lt hj hh] with q hq
      exact fun _ => ⟨fun hn => (not_lt_of_gt hq hn).elim,fun hn => (hji hn).elim⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨rank,hrank,r,hr,?_⟩
  intro δ hδ τ hτ i j hij s hs u hu
  exact hball (by simpa using hδ) (τ,s,u) ⟨hτ,hs,hu⟩ i j hij

/-- The normalized package uses precisely the same physical source nodes.
The raw source formula is invoked only on its actual guarded interval. -/
theorem normalized_source_point_eq {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    {δ : ℝ} (N : NormalizedData D δ) (τ : ℝ) (i : Fin 3) (s : ℝ)
    (hs : |(δ/D.radius)*s| < 10) :
    N.sourceMotion τ ((N.arcs i).chart s) =
      D.sourceMotion (δ*τ) (Circle.exp (x.2 i+(D.S i 0).symm (δ*s))) := by
  rw [N.sourceMotion_eq,N.arcs_formula,D.fixed_formula i ((δ/D.radius)*s) hs]
  have hscale : D.radius*((δ/D.radius)*s) = δ*s := by
    field_simp [D.radius_pos.ne']
  rw [hscale]

/-- The actual same-D normalized source motions and fixed arcs retain the
actual height rank over the complete closed source window, at all small
positive scales. Every NormalizedData witness with these actual identities
has the same rank; over labels are not inputs. -/
theorem exists_normalized_branch_height_rank {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (x : AngleConfig 3) (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a x.1))
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ rank : Equiv.Perm (Fin 3),
      (∀ i j, rank j < rank i ↔
        perturb H a x.1 (Circle.exp (x.2 i)) 2 > perturb H a x.1 (Circle.exp (x.2 j)) 2) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → δ < r → ∀ N : NormalizedData D δ,
        ∀ τ ∈ Icc (-(1/4) : ℝ) (1/4), ∀ i j : Fin 3, i ≠ j →
          ∀ s ∈ Icc (-10 : ℝ) 10, ∀ u ∈ Icc (-10 : ℝ) 10,
            perturb H a (x.1+δ*τ) (N.sourceMotion τ ((N.arcs i).chart s)) 2 >
              perturb H a (x.1+δ*τ) (N.sourceMotion τ ((N.arcs j).chart u)) 2 ↔ rank j < rank i := by
  obtain ⟨rank,hrank,r,hr,hheight⟩ := exists_physical_branch_height_rank hH x hx hz hemb D
  refine ⟨rank,hrank,min r (D.radius/2),lt_min hr (div_pos D.radius_pos (by norm_num)),?_⟩
  intro δ hδ hsmall N τ hτ i j hij s hs u hu
  have hδr : |δ| < r := by
    rw [abs_of_pos hδ]
    exact hsmall.trans_le (min_le_left _ _)
  have hq : δ/D.radius < 1 := (div_lt_one D.radius_pos).mpr (by
    have hh := hsmall.trans_le (min_le_right _ _)
    linarith [D.radius_pos])
  have hqp : 0 < δ/D.radius := div_pos hδ D.radius_pos
  have hsource (v : ℝ) (hv : v ∈ Icc (-10 : ℝ) 10) : |(δ/D.radius)*v| < 10 := by
    rw [abs_mul,abs_of_pos hqp]
    have hh := mul_le_mul_of_nonneg_left (abs_le.mpr hv) hqp.le
    nlinarith
  rw [normalized_source_point_eq D N τ i s (hsource s hs),
    normalized_source_point_eq D N τ j u (hsource u hu)]
  exact hheight δ hδr τ hτ i j hij s hs u hu

/-- Actual GoodTests construct one physical package and normalized motions;
the same actual central spatial fibre constructs their over permutation.
The Boolean fixed-model over relation is derived for distinct branches only. -/
theorem generic_triple_normalized_height_order {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a x.1))
    (U : Set PlanarMovieJets.Plane) (hU : IsOpen U) (hUbase : basePoint H a x ∈ U) :
    ∃ D : CoordinateData H a x (basePoint H a x) U, ∃ rank : Equiv.Perm (Fin 3),
      (∀ i j, rank j < rank i ↔
        perturb H a x.1 (Circle.exp (x.2 i)) 2 > perturb H a x.1 (Circle.exp (x.2 j)) 2) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → δ < r → ∃ N : NormalizedData D δ,
        ∀ τ ∈ Icc (-(1/4) : ℝ) (1/4), ∀ i j : Fin 3, i ≠ j →
          ∀ s ∈ Icc (-10 : ℝ) 10, ∀ u ∈ Icc (-10 : ℝ) 10,
            (perturb H a (x.1+δ*τ) (N.sourceMotion τ ((N.arcs i).chart s)) 2 >
              perturb H a (x.1+δ*τ) (N.sourceMotion τ ((N.arcs j).chart u)) 2 ↔ rank j < rank i) ∧
            Reidemeister.riiiOver rank i s j u = decide
              (perturb H a (x.1+δ*τ) (N.sourceMotion τ ((N.arcs i).chart s)) 2 >
                perturb H a (x.1+δ*τ) (N.sourceMotion τ ((N.arcs j).chart u)) 2) := by
  classical
  obtain ⟨D⟩ := generic_triple_common_coordinates_physical hH hg x hx hz U hU hUbase
  obtain ⟨rank,hrank,rh,hrh,hheight⟩ := exists_normalized_branch_height_rank hH x hx hz hemb D
  obtain ⟨rn,hrn,hnormal⟩ := exists_all_small_scales D
  refine ⟨D,rank,hrank,min rh rn,lt_min hrh hrn,?_⟩
  intro δ hδ hsmall
  obtain ⟨N⟩ := hnormal δ hδ (hsmall.trans_le (min_le_right _ _))
  refine ⟨N,?_⟩
  intro τ hτ i j hij s hs u hu
  have hh := hheight δ hδ (hsmall.trans_le (min_le_left _ _)) N τ hτ i j hij s hs u hu
  exact ⟨hh,by simp only [Reidemeister.riiiOver,hh]⟩
end KnotHolonomy.Unknotting.DiagramEquivalence.TripleHeightOrder


