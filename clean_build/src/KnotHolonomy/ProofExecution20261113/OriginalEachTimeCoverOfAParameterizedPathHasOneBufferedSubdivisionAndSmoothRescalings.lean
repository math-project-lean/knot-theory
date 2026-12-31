import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open scoped ContDiff
set_option maxRecDepth 32000
set_option maxHeartbeats 77000000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalEachTimeCoverOfAParameterizedPathHasOneBufferedSubdivisionAndSmoothRescalings

universe u

/-- Pull back the cover along the central path. Keep its eventually constant
tail so the index function is defined even beyond the chosen last piece. -/
private theorem centralPartition
    {E : Type} [NormedAddCommGroup E] {J : Type u}
    (a : E) (W : J → Set (E × ℝ))
    (hW : ∀ j, IsOpen (W j))
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, ∃ i, (a, r) ∈ W i) :
    ∃ (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J),
      t 0 = 0 ∧ t (N+1) = 1 ∧ Monotone t ∧
      (∀ j, t j ∈ Icc (0 : ℝ) 1) ∧
      ∀ j, ∀ r ∈ Icc (t j) (t (j+1)), (a, r) ∈ W (i j) := by
  let I₀ := Icc (0 : ℝ) 1
  let path : I₀ → E × ℝ := fun r => (a, r.val)
  let c : J → Set I₀ := fun k => path ⁻¹' W k
  have hpath : Continuous path :=
    continuous_const.prodMk continuous_subtype_val
  have hopen : ∀ k, IsOpen (c k) := fun k =>
    (hW k).preimage hpath
  have hfull : (univ : Set I₀) ⊆ ⋃ k, c k := by
    intro r _
    obtain ⟨k, hk⟩ := hc r.val r.property
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨p, hp0, hmono, ⟨N, htail⟩, hpieces⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc
      (a := (0 : ℝ)) (b := 1) zero_le_one (c := c) hopen hfull
  let t : ℕ → ℝ := fun j => (p j).val
  let i : ℕ → J := fun j => Classical.choose (hpieces j)
  have ht : ∀ j, t j ∈ I₀ := fun j => (p j).property
  have htmono : Monotone t := by
    intro j k hjk
    exact hmono hjk
  refine ⟨N, t, i, hp0, htail (N+1) (Nat.le_succ N), htmono, ht, ?_⟩
  intro j r hr
  have hr₀ : r ∈ I₀ :=
    ⟨(ht j).1.trans hr.1, hr.2.trans (ht (j+1)).2⟩
  let y : I₀ := ⟨r, hr₀⟩
  have hy : y ∈ Icc (p j) (p (j+1)) := ⟨hr.1, hr.2⟩
  have hsub : Icc (p j) (p (j+1)) ⊆ c (i j) :=
    Classical.choose_spec (hpieces j)
  exact hsub hy

/-- The compact factor is the closed time segment. No compactness of
a parameter ball is required. -/
private theorem centralTube
    {E : Type} [NormedAddCommGroup E]
    (a : E) (l b : ℝ) (U : Set (E × ℝ))
    (hU : IsOpen U) (hc : ∀ r ∈ Icc l b, (a, r) ∈ U) :
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ×ˢ Icc l b ⊆ U := by
  have hline : ({a} : Set E) ×ˢ Icc l b ⊆ U := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    have heq : x = a := hx
    subst x
    exact hc r hr
  obtain ⟨V, T, hV, _, ha, hT, hrect⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hline
  refine ⟨V, hV, ha (mem_singleton a), ?_⟩
  intro z hz
  exact hrect ⟨hz.1, hT hz.2⟩

/-- Intersect just the first N+1 parameter neighborhoods with the
parameter domain, and reserve half the resulting radius for perturbations. -/
private theorem bufferedRectangles
    {E : Type} [NormedAddCommGroup E] {J : Type u}
    (a : E) (D : Set E) (W : J → Set (E × ℝ))
    (hD : IsOpen D) (ha : a ∈ D) (hW : ∀ j, IsOpen (W j))
    (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J)
    (hc : ∀ j, ∀ r ∈ Icc (t j) (t (j+1)), (a, r) ∈ W (i j)) :
    ∃ d : ℝ, 0 < d ∧ Metric.closedBall a (2*d) ⊆ D ∧
      (∀ j ≤ N, Metric.closedBall a (2*d) ×ˢ Icc (t j) (t (j+1)) ⊆ W (i j)) ∧
      ∀ x ∈ Metric.closedBall a d, ∀ h : E, ‖h‖ ≤ d →
        x+h ∈ Metric.closedBall a (2*d) := by
  have tubes := fun j : ℕ =>
    centralTube a (t j) (t (j+1)) (W (i j)) (hW (i j)) (hc j)
  let V : ℕ → Set E := fun j => Classical.choose (tubes j)
  have hV (j : ℕ) :
      IsOpen (V j) ∧ a ∈ V j ∧ V j ×ˢ Icc (t j) (t (j+1)) ⊆ W (i j) :=
    Classical.choose_spec (tubes j)
  let A : Set E := ⋂ j : Fin (N+1), V j.val
  have hA : IsOpen A := by
    exact isOpen_iInter_of_finite (s := fun j : Fin (N+1) => V j.val)
      (fun j => (hV j.val).1)
  have haA : a ∈ A := mem_iInter.mpr fun j => (hV j.val).2.1
  have hneigh : D ∩ A ∈ 𝓝 a :=
    (hD.inter hA).mem_nhds ⟨ha, haA⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hneigh
  let d := ρ / 2
  have hd : 0 < d := half_pos hρ
  have hK : Metric.closedBall a (2*d) ⊆ D ∩ A := by
    have he : 2*d = ρ := by
      dsimp [d]
      ring
    rw [he]
    exact hball
  refine ⟨d, hd, fun _ hx => (hK hx).1, ?_, ?_⟩
  · intro j hj z hz
    let k : Fin (N+1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hxA : z.1 ∈ ⋂ n : Fin (N+1), V n.val := (hK hz.1).2
    have hxV : z.1 ∈ V j := mem_iInter.mp hxA k
    exact (hV j).2.2 ⟨hxV, hz.2⟩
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

/-- The affine formula also applies to a singleton piece. The rescaled
map is smooth on the entire product, including both ends of the strip. -/
private theorem affinePiece
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (U : Set (E × ℝ)) (l b : ℝ)
    (hl : 0 ≤ l) (hlb : l ≤ b) (hb : b ≤ 1)
    (hU : IsOpen U) (hrect : K ×ˢ Icc l b ⊆ U) :
    let I₀ := Icc (0 : ℝ) 1
    let s := fun r : ℝ => l + r * (b - l)
    let q := fun z : E × ℝ => (z.1, s z.2)
    0 ≤ b - l ∧ b - l ≤ 1 ∧
    s 0 = l ∧ s 1 = b ∧ MapsTo s I₀ I₀ ∧
    (∀ r, HasDerivAt s (b - l) r) ∧
    ContDiff ℝ ∞ q ∧ IsOpen (q ⁻¹' U) ∧ K ×ˢ I₀ ⊆ q ⁻¹' U := by
  let I₀ := Icc (0 : ℝ) 1
  let s := fun r : ℝ => l + r * (b - l)
  let q := fun z : E × ℝ => (z.1, s z.2)
  have hspeed : 0 ≤ b - l := sub_nonneg.mpr hlb
  have hbound : b - l ≤ 1 := (sub_le_self b hl).trans hb
  have hs0 : s 0 = l := by simp [s]
  have hs1 : s 1 = b := by
    dsimp [s]
    ring
  have hpiece : MapsTo s I₀ (Icc l b) := by
    intro r hr
    have hlow : 0 ≤ r * (b - l) := mul_nonneg hr.1 hspeed
    have hupp : r * (b - l) ≤ b - l := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 hspeed
    constructor
    · exact le_add_of_nonneg_right hlow
    · calc
        s r = l + r * (b - l) := rfl
        _ ≤ l + (b - l) := add_le_add (le_refl l) hupp
        _ = b := by ring
  have hunit : MapsTo s I₀ I₀ := by
    intro r hr
    have hsr := hpiece hr
    exact ⟨hl.trans hsr.1, hsr.2.trans hb⟩
  have hder : ∀ r, HasDerivAt s (b - l) r := by
    intro r
    simpa only [s, one_mul] using
      ((hasDerivAt_id' r).mul_const (b - l)).const_add l
  have hsmooth : ContDiff ℝ ∞ q := by
    have hf : ContDiff ℝ ∞ (fun z : E × ℝ => z.1) := contDiff_fst
    have hg : ContDiff ℝ ∞ (fun z : E × ℝ => z.2) := contDiff_snd
    have hbase : ContDiff ℝ ∞ (fun _ : E × ℝ => l) := contDiff_const
    have hscale : ContDiff ℝ ∞ (fun _ : E × ℝ => b - l) := contDiff_const
    exact hf.prodMk (hbase.add (hg.mul hscale))
  have hopen : IsOpen (q ⁻¹' U) := hU.preimage hsmooth.continuous
  refine ⟨hspeed, hbound, hs0, hs1, hunit, hder, hsmooth, hopen, ?_⟩
  intro z hz
  show (z.1, s z.2) ∈ U
  exact hrect ⟨hz.1, hpiece hz.2⟩

/-- Closed time segments give membership on both sides of each joint,
with exactly the same spatial point and the same chosen indices. -/
private theorem closedJoints
    {E : Type} {J : Type u}
    (K : Set E) (W : J → Set (E × ℝ))
    (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J)
    (hzero : t 0 = 0) (hone : t (N+1) = 1) (hm : Monotone t)
    (hrect : ∀ j ≤ N, K ×ˢ Icc (t j) (t (j+1)) ⊆ W (i j)) :
    (∀ j < N, ∀ x ∈ K, (x,t (j+1)) ∈ W (i j) ∩ W (i (j+1))) ∧
    ∀ x ∈ K, (x,0) ∈ W (i 0) ∧ (x,1) ∈ W (i N) := by
  have left (j : ℕ) (hj : j ≤ N) (x : E) (hx : x ∈ K) :
      (x, t j) ∈ W (i j) :=
    hrect j hj ⟨hx, le_rfl, hm (Nat.le_succ j)⟩
  have right (j : ℕ) (hj : j ≤ N) (x : E) (hx : x ∈ K) :
      (x, t (j+1)) ∈ W (i j) :=
    hrect j hj ⟨hx, hm (Nat.le_succ j), le_rfl⟩
  constructor
  · intro j hj x hx
    exact ⟨right j hj.le x hx, left (j+1) hj x hx⟩
  · intro x hx
    have hfirst := left 0 (Nat.zero_le N) x hx
    have hlast := right N le_rfl x hx
    rw [hzero] at hfirst
    rw [hone] at hlast
    exact ⟨hfirst, hlast⟩

theorem one_parameter_ball_serves_all_pieces_of_the_same_time_partition_and_their_common_endpoints :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type u},
    ∀ (a : E) (D : Set E) (W : J → Set (E × ℝ)),
    let I₀ := Icc (0 : ℝ) 1
    IsOpen D → a ∈ D → (∀ j, IsOpen (W j)) →
    (∀ r ∈ I₀, ∃ i, (a,r) ∈ W i) →
    ∃ (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J) (d : ℝ),
      let s := fun (j : ℕ) (r : ℝ) => t j + r * (t (j+1) - t j)
      let q := fun (j : ℕ) (z : E × ℝ) => (z.1, s j z.2)
      let K := Metric.closedBall a (2*d)
      0 < d ∧ K ⊆ D ∧ t 0 = 0 ∧ t (N+1) = 1 ∧ Monotone t ∧
      (∀ j, t j ∈ I₀) ∧
      (∀ j ≤ N,
        0 ≤ t (j+1) - t j ∧ t (j+1) - t j ≤ 1 ∧
        s j 0 = t j ∧ s j 1 = t (j+1) ∧
        MapsTo (s j) I₀ I₀ ∧
        (∀ r, HasDerivAt (s j) (t (j+1) - t j) r) ∧
        ContDiff ℝ ∞ (q j) ∧
        IsOpen ((q j) ⁻¹' W (i j)) ∧ K ×ˢ I₀ ⊆ (q j) ⁻¹' W (i j)) ∧
      (∀ j < N, ∀ x ∈ K, (x,t (j+1)) ∈ W (i j) ∩ W (i (j+1))) ∧
      (∀ x ∈ K, (x,0) ∈ W (i 0) ∧ (x,1) ∈ W (i N)) ∧
      ∀ x ∈ Metric.closedBall a d, ∀ h : E, ‖h‖ ≤ d → x+h ∈ K := by
  intro E _ _ J a D W
  dsimp only
  intro hD ha hW hc
  obtain ⟨N, t, i, ht0, ht1, hm, ht, hline⟩ :=
    centralPartition a W hW hc
  obtain ⟨d, hd, hDsub, hrect, hbuffer⟩ :=
    bufferedRectangles a D W hD ha hW N t i hline
  let K := Metric.closedBall a (2*d)
  obtain ⟨hjoints, hends⟩ :=
    closedJoints K W N t i ht0 ht1 hm hrect
  refine ⟨N, t, i, d, hd, hDsub, ht0, ht1, hm, ht, ?_, hjoints, hends, hbuffer⟩
  intro j hj
  have hstep : t j ≤ t (j+1) := hm (Nat.le_succ j)
  exact affinePiece K (W (i j)) (t j) (t (j+1))
    (ht j).1 hstep (ht (j+1)).2 (hW (i j)) (hrect j hj)

end KnotHolonomy.ProofExecution20261113.OriginalEachTimeCoverOfAParameterizedPathHasOneBufferedSubdivisionAndSmoothRescalings
