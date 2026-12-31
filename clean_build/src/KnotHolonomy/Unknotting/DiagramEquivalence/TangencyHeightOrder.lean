import KnotHolonomy.Unknotting.DiagramEquivalence.CommonTangencyCoordinates
import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalHeightOrder

/-!
# Actual height order on whole normalized RII branches

The common source coordinates and the actual spatial movie give the literal
height family. Its central embedded projected pair supplies one Boolean over
choice. Compactness preserves that same choice on the whole source window.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencyHeightOrder
open CommonTangencyCoordinates GenericPlanarMovie PlanarMovieJets TangencyMoveLocalization
open TangencyBranchNormalForm

/-- Actual height with the actual signed quadratic time scaling and the
same constructed common source family and fixed source arcs. -/
def branchHeight {H : Homotopy} {a : Param} {x : AngleConfig 2}
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) (i : Fin 2) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  perturb H a (x.1+R.scale*q.1^2*q.2.1)
    (C.ρ (R.scale*q.1^2*q.2.1) ((C.arcs i).chart ((q.1/C.r)*q.2.2))) 2

/-- Zero scale is exactly the actual central spatial node. -/
theorem branchHeight_zero {H : Homotopy} {a : Param} {x : AngleConfig 2}
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) (i : Fin 2) (τ s : ℝ) :
    branchHeight R C i (0,τ,s) = perturb H a x.1 (Circle.exp (x.2 i)) 2 := by
  simp only [branchHeight,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_mul,
    zero_div,add_zero,C.source_zero,C.arcs_center]

private theorem actualMovie_contMDiff {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun q : ℝ × Circle => perturb H a q.1 q.2) := by
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (JetPerturbation.vectorEval a) :=
    JetPerturbation.vectorEval_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact hH.add ((beta_contDiff.contMDiff.comp contMDiff_fst).smul (hv.comp contMDiff_snd))

/-- Continuity uses the actual SourceArc chart only at its guarded origin.
No globally continuous raw inverse is assumed. The time-scale sign is free. -/
theorem branchHeight_continuousAt_zero {H : Homotopy} {a : Param} {x : AngleConfig 2}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) (i : Fin 2) (τ s : ℝ) :
    ContinuousAt (branchHeight R C i) (0,τ,s) := by
  have hzero : (0 : ℝ) ∈ (C.arcs i).chart.source := by
    rw [(C.arcs i).source_eq]
    norm_num
  have hc : ContinuousAt (fun q : ℝ × (ℝ × ℝ) =>
      (C.arcs i).chart ((q.1/C.r)*q.2.2)) (0,τ,s) :=
    ((C.arcs i).chart.continuousAt hzero).comp_of_eq
      (by fun_prop : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => (q.1/C.r)*q.2.2) (0,τ,s)) (by simp)
  have ht : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => R.scale*q.1^2*q.2.1) (0,τ,s) := by fun_prop
  have hm : ContinuousAt (fun q : ℝ × (ℝ × ℝ) =>
      C.ρ (R.scale*q.1^2*q.2.1) ((C.arcs i).chart ((q.1/C.r)*q.2.2))) (0,τ,s) :=
    C.source_smooth.continuous.continuousAt.comp (ht.prodMk hc)
  exact (continuous_apply 2).continuousAt.comp
    ((actualMovie_contMDiff hH a).continuous.continuousAt.comp ((continuousAt_const.add ht).prodMk hm))

/-- The actual embedded tangency pair constructs a rank, retained for two
independently varying source parameters on the complete closed window. -/
theorem exists_physical_branch_height_rank {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (x : AngleConfig 2) (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a x.1))
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) :
    ∃ rank : Equiv.Perm (Fin 2),
      (∀ i j, rank j < rank i ↔
        perturb H a x.1 (Circle.exp (x.2 i)) 2 > perturb H a x.1 (Circle.exp (x.2 j)) 2) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ d, |d| < r → ∀ τ ∈ Icc (-(1/4) : ℝ) (1/4),
        ∀ i j : Fin 2, i ≠ j → ∀ s ∈ Icc (-10 : ℝ) 10, ∀ u ∈ Icc (-10 : ℝ) 10,
          branchHeight R C i (d,τ,s) > branchHeight R C j (d,τ,u) ↔ rank j < rank i := by
  have hp : pairValue (jets H (a,x)) = 0 := congrArg Prod.fst hz
  have hvalues : planeFamily H a x.1 (Circle.exp (x.2 0)) =
      planeFamily H a x.1 (Circle.exp (x.2 1)) := sub_eq_zero.mp hp
  have hproj : ∀ i j : Fin 2,
      PlanarLift.projection (perturb H a x.1 (Circle.exp (x.2 i))) =
        PlanarLift.projection (perturb H a x.1 (Circle.exp (x.2 j))) := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hvalues
    · exact hvalues.symm
    · rfl
  obtain ⟨rank,hrank⟩ := CriticalHeightOrder.exists_projected_fibre_rank
    hemb.isEmbedding.injective (fun i => Circle.exp (x.2 i)) hx.2 hproj
  let K : Set (ℝ × (ℝ × ℝ)) := Icc (-(1/4) : ℝ) (1/4) ×ˢ
    (Icc (-10 : ℝ) 10 ×ˢ Icc (-10 : ℝ) 10)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have he : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ p ∈ K, ∀ i j : Fin 2, i ≠ j →
      (branchHeight R C i (d,p.1,p.2.1) > branchHeight R C j (d,p.1,p.2.2) ↔ rank j < rank i) := by
    apply hK.eventually_forall_of_forall_eventually
    rintro ⟨τ,s,u⟩ _
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (fun _ hne => (hne hij).elim)
    have hi : ContinuousAt (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
        branchHeight R C i (q.1,q.2.1,q.2.2.1)) (0,τ,s,u) :=
      (branchHeight_continuousAt_zero hH R C i τ s).comp_of_eq
        (by fun_prop : ContinuousAt (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
          (q.1,q.2.1,q.2.2.1)) (0,τ,s,u)) rfl
    have hj : ContinuousAt (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
        branchHeight R C j (q.1,q.2.1,q.2.2.2)) (0,τ,s,u) :=
      (branchHeight_continuousAt_zero hH R C j τ u).comp_of_eq
        (by fun_prop : ContinuousAt (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
          (q.1,q.2.1,q.2.2.2)) (0,τ,s,u)) rfl
    by_cases hji : rank j < rank i
    · have hh : branchHeight R C j (0,τ,u) < branchHeight R C i (0,τ,s) := by
        rw [branchHeight_zero,branchHeight_zero]
        exact (hrank i j).mp hji
      filter_upwards [hj.eventually_lt hi hh] with q hq
      exact fun _ => ⟨fun _ => hji,fun _ => hq⟩
    · have hijr : rank i < rank j := lt_of_le_of_ne (le_of_not_gt hji)
        (fun he => hij (rank.injective he))
      have hh : branchHeight R C i (0,τ,s) < branchHeight R C j (0,τ,u) := by
        rw [branchHeight_zero,branchHeight_zero]
        exact (hrank j i).mp hijr
      filter_upwards [hi.eventually_lt hj hh] with q hq
      exact fun _ => ⟨fun hn => (not_lt_of_gt hq hn).elim,fun hn => (hji hn).elim⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨rank,hrank,r,hr,?_⟩
  intro d hd τ hτ i j hij s hs u hu
  exact hball (by simpa using hd) (τ,s,u) ⟨hτ,hs,hu⟩ i j hij

/-- A two-node strict rank gives the single Boolean used by the RII model,
for distinct branch labels only. -/
theorem riiOver_rank (rank : Equiv.Perm (Fin 2)) (i j : Fin 2) (hij : i ≠ j) (s u : ℝ) :
    Reidemeister.riiOver (decide (rank 1 < rank 0)) i s j u = decide (rank j < rank i) := by
  have hne : rank 0 ≠ rank 1 := fun he => (by decide : (0 : Fin 2) ≠ 1) (rank.injective he)
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp [Reidemeister.riiOver]
  · rcases lt_or_gt_of_ne hne with h01 | h10
    · simp [Reidemeister.riiOver,h01,not_lt_of_gt h01]
    · simp [Reidemeister.riiOver,h10,not_lt_of_gt h10]
  · exact (hij rfl).elim

/-- The same actual R/C package determines one actual Boolean over value on
all small physical normalized branch windows. Actual pair order is equivalent
to the actual central pair order; no model over data are assumptions. -/
theorem exists_physical_branch_height_order {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (x : AngleConfig 2) (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a x.1))
    (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
    (C : Coordinates R x.2) :
    ∃ b : Bool, b = decide
      (perturb H a x.1 (Circle.exp (x.2 0)) 2 > perturb H a x.1 (Circle.exp (x.2 1)) 2) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ d, |d| < r → ∀ τ ∈ Icc (-(1/4) : ℝ) (1/4),
        ∀ i j : Fin 2, i ≠ j → ∀ s ∈ Icc (-10 : ℝ) 10, ∀ u ∈ Icc (-10 : ℝ) 10,
          (branchHeight R C i (d,τ,s) > branchHeight R C j (d,τ,u) ↔
            perturb H a x.1 (Circle.exp (x.2 i)) 2 > perturb H a x.1 (Circle.exp (x.2 j)) 2) ∧
          Reidemeister.riiOver b i s j u = decide
            (branchHeight R C i (d,τ,s) > branchHeight R C j (d,τ,u)) := by
  obtain ⟨rank,hrank,r,hr,hheight⟩ := exists_physical_branch_height_rank hH x hx hz hemb R C
  refine ⟨decide (rank 1 < rank 0),by simp only [hrank],r,hr,?_⟩
  intro d hd τ hτ i j hij s hs u hu
  have hh := hheight d hd τ hτ i j hij s hs u hu
  refine ⟨hh.trans (hrank i j),?_⟩
  rw [riiOver_rank rank i j hij s u]
  simp only [hh]

/-- Actual GoodTests construct the same actual branch normal form and common
coordinates used to derive the whole-window actual Boolean height order. -/
theorem generic_tangency_height_order {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hz : test riiTest H (a,x) = 0)
    (hemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a x.1)) :
    ∃ (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
      (C : Coordinates R x.2) (b : Bool), b = decide
        (perturb H a x.1 (Circle.exp (x.2 0)) 2 > perturb H a x.1 (Circle.exp (x.2 1)) 2) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ d, |d| < r → ∀ τ ∈ Icc (-(1/4) : ℝ) (1/4),
        ∀ i j : Fin 2, i ≠ j → ∀ s ∈ Icc (-10 : ℝ) 10, ∀ u ∈ Icc (-10 : ℝ) 10,
          (branchHeight R C i (d,τ,s) > branchHeight R C j (d,τ,u) ↔
            perturb H a x.1 (Circle.exp (x.2 i)) 2 > perturb H a x.1 (Circle.exp (x.2 j)) 2) ∧
          Reidemeister.riiOver b i s j u = decide
            (branchHeight R C i (d,τ,s) > branchHeight R C j (d,τ,u)) := by
  obtain ⟨R,C,_⟩ := generic_rii_common_coordinates hH hg x hx hz
  obtain ⟨b,hb,r,hr,hheight⟩ := exists_physical_branch_height_order hH x hx hz hemb R C
  exact ⟨R,C,b,hb,r,hr,hheight⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TangencyHeightOrder
