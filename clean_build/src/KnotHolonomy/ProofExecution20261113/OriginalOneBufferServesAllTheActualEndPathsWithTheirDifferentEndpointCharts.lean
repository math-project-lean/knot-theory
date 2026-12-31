import KnotHolonomy.ProofExecution20261113.OriginalEachTimeCoverOfAParameterizedPathHasOneBufferedSubdivisionAndSmoothRescalings
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalEachTimeCoverOfAParameterizedPathHasOneBufferedSubdivisionAndSmoothRescalings
set_option maxHeartbeats 159000000
set_option maxRecDepth 63000
set_option synthInstance.maxHeartbeats 1800000
set_option maxHeartbeats 330000000
set_option maxRecDepth 95000
set_option synthInstance.maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBufferServesAllTheActualEndPathsWithTheirDifferentEndpointCharts

universe u

private theorem sharedBall {ι : Type} [Fintype ι]
    (a : Model 4) (D : Set (Model 4)) (hD : IsOpen D) (ha : a ∈ D)
    (r : ι → ℝ) (hr : ∀ k, 0 < r k) :
    ∃ d : ℝ, 0 < d ∧ Metric.closedBall a (2*d) ⊆ D ∧
      (∀ x ∈ Metric.closedBall a d, ∀ h : Model 4, ‖h‖ ≤ d →
        x+h ∈ Metric.closedBall a (2*d)) ∧
      ∀ k, Metric.closedBall a (2*d) ⊆ Metric.closedBall a (2*r k) := by
  let U := fun k => Metric.ball a (2*r k)
  have ho : IsOpen (⋂ k, U k) :=
    isOpen_iInter_of_finite (s := U) (fun _ => Metric.isOpen_ball)
  have hm : a ∈ ⋂ k, U k := mem_iInter.mpr fun k =>
    Metric.mem_ball_self (mul_pos zero_lt_two (hr k))
  have hn : D ∩ (⋂ k, U k) ∈ 𝓝 a := (hD.inter ho).mem_nhds ⟨ha, hm⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let d := ρ / 2
  have hK : Metric.closedBall a (2*d) ⊆ D ∩ (⋂ k, U k) := by
    have he : 2*d = ρ := by dsimp [d]; ring
    rw [he]
    exact hball
  refine ⟨d, half_pos hρ, fun _ hx => (hK hx).1, ?_, ?_⟩
  · intro x hx h hh
    have hxa : dist x a ≤ d := Metric.mem_closedBall.mp hx
    have hstep : dist (x+h) x = ‖h‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    apply Metric.mem_closedBall.mpr
    calc
      dist (x+h) a ≤ dist (x+h) x + dist x a := dist_triangle _ x _
      _ = ‖h‖ + dist x a := by rw [hstep]
      _ ≤ d + d := add_le_add hh hxa
      _ = 2*d := (two_mul d).symm
  · intro k x hx
    exact Metric.ball_subset_closedBall (mem_iInter.mp (hK hx).2 k)

theorem one_buffer_serves_the_full_periods_and_the_signed_prefix_with_arbitrary_endpoint_charts :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let I₀ := Icc (0 : ℝ) 1
    ∀ {J : Type u} {ι : Type} [Fintype ι] (O : J → Set (P S))
      (b e : ι → J) (a : Model 4) (D : Set (Model 4))
      (γ : ι → Model 4 → ℝ → P S),
      IsOpen D → a ∈ D → (∀ j, IsOpen (O j)) →
      (∀ k, ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞
        (fun y => γ k y.1 y.2) (D ×ˢ Set.univ)) →
      (∀ k, ∀ r ∈ I₀, ∃ j, γ k a r ∈ O j) →
      (∀ k, γ k a 0 ∈ O (b k) ∧ γ k a 1 ∈ O (e k)) →
    ∃ d : ℝ,
      let K := Metric.closedBall a (2*d)
      0 < d ∧ K ⊆ D ∧
      (∀ x ∈ Metric.closedBall a d, ∀ h : Model 4, ‖h‖ ≤ d → x+h ∈ K) ∧
      ∀ k, let path := γ k
      ∃ (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J)
        (Z : ℕ → Set (Model 4 × ℝ)) (Ω : ℕ → Set (Model 4)),
        let speed := fun j => t (j+1) - t j
        let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
        let q := fun j (y : Model 4 × ℝ) => path y.1 (s j y.2)
        let left := fun j => Nat.casesOn j (b k) i
        let right := fun j => if j ≤ N then i j else e k
        let joint := fun j x => path x (t j)
        t 0 = 0 ∧ t (N+1) = 1 ∧
        (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
          MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) ∧
        (∀ j ≤ N, IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
          ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧ MapsTo (q j) (Z j) (O (i j))) ∧
        (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
          ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) (Ω j) ∧
          MapsTo (joint j) (Ω j) (O (left j)) ∧ MapsTo (joint j) (Ω j) (O (right j))) := by
  intro Knot disk ν omega S I₀ J ι instF O b e a D γ hD ha hO hγ hc he
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let A : Set (Model 4 × ℝ) := D ×ˢ Set.univ
  let G := fun k (y : Model 4 × ℝ) => γ k y.1 y.2
  let W := fun k j => A ∩ G k ⁻¹' O j
  have hW : ∀ k j, IsOpen (W k j) := fun k j =>
    (hγ k).continuousOn.isOpen_inter_preimage (hD.prod isOpen_univ) (hO j)
  have hcov : ∀ k, ∀ r ∈ I₀, ∃ j, (a,r) ∈ W k j := by
    intro k r hr
    obtain ⟨j, hj⟩ := hc k r hr
    exact ⟨j, ⟨ha, mem_univ r⟩, hj⟩
  let L := fun (r : ℝ) (x : Model 4) => (x,r)
  have hL : ∀ r, ContDiff ℝ ∞ (L r) := fun _ =>
    contDiff_id.prodMk contDiff_const
  let B := fun k => (L 0 ⁻¹' W k (b k)) ∩ (L 1 ⁻¹' W k (e k))
  have hB : ∀ k, IsOpen (B k) := fun k =>
    ((hW k (b k)).preimage (hL 0).continuous).inter
      ((hW k (e k)).preimage (hL 1).continuous)
  have haB : ∀ k, a ∈ B k := fun k =>
    ⟨⟨⟨ha, mem_univ _⟩, (he k).1⟩, ⟨⟨ha, mem_univ _⟩, (he k).2⟩⟩
  have hparts := fun k =>
    one_parameter_ball_serves_all_pieces_of_the_same_time_partition_and_their_common_endpoints
      a (B k) (W k) (hB k) (haB k) (hW k) (hcov k)
  choose n times idx radii hdata using hparts
  obtain ⟨d, hd, hKD, hbuf, hsmall⟩ :=
    sharedBall a D hD ha radii (fun k => (hdata k).1)
  refine ⟨d, hd, hKD, hbuf, ?_⟩
  intro k
  let N := n k
  let t := times k
  let i := idx k
  let K := Metric.closedBall a (2*d)
  let s := fun (j : ℕ) (r : ℝ) => t j + r * (t (j+1) - t j)
  let R := fun (j : ℕ) (y : Model 4 × ℝ) => (y.1, s j y.2)
  let Z := fun j => R j ⁻¹' W k (i j)
  let left : ℕ → J := fun j => Nat.casesOn (motive := fun _ => J) j (b k) i
  let right := fun j => if j ≤ N then i j else e k
  let Ω := fun j => L (t j) ⁻¹' (W k (left j) ∩ W k (right j))
  obtain ⟨_, hKB, ht0, ht1, _, _, hp, hjoint, hend, _⟩ := hdata k
  have hboth : ∀ j ≤ N+1, K ⊆ Ω j := by
    intro j hj x hx
    have hx' := hsmall k hx
    have hxB : x ∈ B k := hKB hx'
    change (x, t j) ∈ W k (left j) ∩ W k (right j)
    cases j with
    | zero =>
      have hr : right 0 = i 0 := ite_eq_left (Nat.zero_le N)
      have hz : t 0 = 0 := ht0
      rw [hr, hz]
      exact ⟨hxB.1, (hend x hx').1⟩
    | succ m =>
      have hl : left (m+1) = i m := rfl
      by_cases hm : m+1 ≤ N
      · have hr : right (m+1) = i (m+1) := ite_eq_left hm
        rw [hl, hr]
        exact hjoint m hm x hx'
      · have hmN : m = N := by omega
        subst m
        have hr : right (N+1) = e k := ite_eq_right hm
        have hz : t (N+1) = 1 := ht1
        rw [hl, hr, hz]
        exact ⟨(hend x hx').2, hxB.2⟩
  refine ⟨N, t, i, Z, Ω, ht0, ht1, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hl, hu, hs0, hs1, hs, hdj, _⟩ := hp j hj
    exact ⟨hl, hu, hs0, hs1, hs, hdj⟩
  · intro j hj
    obtain ⟨_, _, _, _, _, _, hR, hopen, hstrip⟩ := hp j hj
    have hRA : MapsTo (R j) (Z j) A := fun _ hy => hy.1
    have hrescale : ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, Model 4 × ℝ) ∞
        (R j) (Z j) := hR.contDiffOn.contMDiffOn
    refine ⟨hopen, ?_, (hγ k).comp hrescale hRA, fun _ hy => hy.2⟩
    intro y hy
    exact hstrip ⟨hsmall k hy.1, hy.2⟩
  · intro j hj
    have hopen : IsOpen (Ω j) :=
      ((hW k (left j)).inter (hW k (right j))).preimage (hL (t j)).continuous
    have hLA : MapsTo (L (t j)) (Ω j) A := fun _ hx => hx.1.1
    have hfix : ContMDiffOn 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4 × ℝ) ∞
        (L (t j)) (Ω j) := (hL (t j)).contDiffOn.contMDiffOn
    exact ⟨hopen, hboth j hj, (hγ k).comp hfix hLA,
      fun _ hx => hx.1.2, fun _ hx => hx.2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneBufferServesAllTheActualEndPathsWithTheirDifferentEndpointCharts
