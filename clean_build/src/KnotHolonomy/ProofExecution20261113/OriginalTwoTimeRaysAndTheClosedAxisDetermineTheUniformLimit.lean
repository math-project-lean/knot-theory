import KnotHolonomy.ProofExecution20261113.OriginalAPointwiseLimitAndOneSliceImprovementGiveTheCommonExponentialTail
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 1500000
set_option maxHeartbeats 32000000

open Set Filter
open scoped Topology
open KnotHolonomy.ProofExecution20261113.OriginalAPointwiseLimitAndOneSliceImprovementGiveTheCommonExponentialTail
open private bound_from_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalAPointwiseLimitAndOneSliceImprovementGiveTheCommonExponentialTail

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoTimeRaysAndTheClosedAxisDetermineTheUniformLimit

section Comparison

variable {Z : Type} (c : ℝ → Z → ℝ)

/- A comparison is made on the two entire rays. Neither ray needs an
individual limit for these identities. -/
private def agrees (x y : Z) : Prop :=
  Tendsto (fun t => c t x - c t y) atTop (𝓝 0)

private theorem agrees_self (x : Z) : agrees c x x := by
  unfold agrees
  simp only [sub_self]
  exact tendsto_const_nhds

private theorem agrees_reverse {x y : Z} (h : agrees c x y) :
    agrees c y x := by
  unfold agrees at *
  have hneg : Tendsto (fun t => -(c t x - c t y)) atTop (𝓝 (-(0 : ℝ))) :=
    h.neg
  simpa only [neg_sub, neg_zero] using hneg

private theorem agrees_chain {x y z : Z}
    (hxy : agrees c x y) (hyz : agrees c y z) :
    agrees c x z := by
  unfold agrees at *
  have hsum : Tendsto (fun t => (c t x - c t y) + (c t y - c t z))
      atTop (𝓝 ((0 : ℝ) + 0)) :=
    hxy.add hyz
  simpa only [sub_add_sub_cancel, add_zero] using hsum

variable [TopologicalSpace Z] (O : Set Z)

private def region (x : Z) : Set Z :=
  {y | y ∈ O ∧ agrees c x y}

private theorem region_open (hO : IsOpen O)
    (hlocal : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, y ∈ O → agrees c x y)
    (x : Z) :
    IsOpen (region c O x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hyO : y ∈ O := hy.1
  have hxy : agrees c x y := hy.2
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ O := hO.mem_nhds hyO
  change ∀ᶠ z in 𝓝 y, z ∈ region c O x
  filter_upwards [hnear, hlocal y hyO] with z hz hyz
  exact ⟨hz, agrees_chain c hxy (hyz hz)⟩

-- At a regular closure point, choose just one nearby member of the
-- region. The local hypothesis is centered at the closure point.
private theorem region_closed_inside
    (hlocal : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, y ∈ O → agrees c x y)
    (x z : Z) (hz : z ∈ closure (region c O x)) (hzO : z ∈ O) :
    z ∈ region c O x := by
  let V : Set Z := {y | y ∈ O → agrees c z y}
  have hV : V ∈ 𝓝 z := hlocal z hzO
  have hmeet : (V ∩ region c O x).Nonempty :=
    mem_closure_iff_nhds.mp hz V hV
  obtain ⟨y, hyV, hyU⟩ := hmeet
  have hyO : y ∈ O := hyU.1
  have hxy : agrees c x y := hyU.2
  have hzy : agrees c z y := hyV hyO
  have hyz : agrees c y z := agrees_reverse c hzy
  exact ⟨hzO, agrees_chain c hxy hyz⟩

private theorem reaches_axis [PreconnectedSpace Z]
    (hproper : O ≠ univ) (U : Set Z) (hU : IsOpen U)
    (hne : U.Nonempty) (hsub : U ⊆ O)
    (hrel : ∀ z ∈ closure U, z ∈ O → z ∈ U) :
    ∃ z ∈ closure U, z ∉ O := by
  by_contra hmiss
  have hin : closure U ⊆ O := by
    intro z hz
    by_contra hzO
    exact hmiss ⟨z, hz, hzO⟩
  have hclosed : IsClosed U := by
    apply isClosed_of_closure_subset
    intro z hz
    exact hrel z hz (hin hz)
  have hclopen : IsClopen U := ⟨hclosed, hU⟩
  have hfull : U = univ := hclopen.eq_univ hne
  apply hproper
  apply Set.eq_univ_of_forall
  intro z
  apply hsub
  rw [hfull]
  exact mem_univ z

private theorem comparison_neighborhood [PreconnectedSpace Z]
    (hO : IsOpen O) (hproper : O ≠ univ)
    (hlocal : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, y ∈ O → agrees c x y)
    (x : Z) (hx : x ∈ O) :
    ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      (∀ y ∈ U, Tendsto (fun t => c t x - c t y) atTop (𝓝 0)) ∧
      ∃ z ∈ closure U, z ∉ O := by
  have hopen := region_open c O hO hlocal x
  have hmem : x ∈ region c O x := ⟨hx, agrees_self c x⟩
  have hsub : region c O x ⊆ O := fun _ hy => hy.1
  have hrel : ∀ z ∈ closure (region c O x), z ∈ O → z ∈ region c O x :=
    region_closed_inside c O hlocal x
  have haxis : ∃ z ∈ closure (region c O x), z ∉ O :=
    reaches_axis O hproper (region c O x) hopen ⟨x, hmem⟩ hsub hrel
  refine ⟨region c O x, hopen, hmem, hsub, ?_, haxis⟩
  intro y hy
  exact hy.2

end Comparison

section Time

variable {Z : Type} (c d : ℝ → Z → ℝ) (R δ C : ℝ)

/- The estimate is used with a moving lower endpoint t. In particular
the two derivative hypotheses have to hold on the full closed ray. -/
private theorem difference_derivative
    (x y : Z)
    (hx : ∀ s, R ≤ s →
      HasDerivAt (fun u => c u x) (d s x) s ∧
      ‖d s x‖ ≤ C * Real.exp (-δ * s))
    (hy : ∀ s, R ≤ s →
      HasDerivAt (fun u => c u y) (d s y) s ∧
      ‖d s y‖ ≤ C * Real.exp (-δ * s))
    (s : ℝ) (hs : R ≤ s) :
    HasDerivAt (fun u => c u x - c u y) (d s x - d s y) s ∧
      ‖d s x - d s y‖ ≤ 2 * C * Real.exp (-δ * s) := by
  obtain ⟨hdx, hbx⟩ := hx s hs
  obtain ⟨hdy, hby⟩ := hy s hs
  refine ⟨hdx.sub hdy, ?_⟩
  calc
    ‖d s x - d s y‖ ≤ ‖d s x‖ + ‖d s y‖ := norm_sub_le _ _
    _ ≤ C * Real.exp (-δ * s) + C * Real.exp (-δ * s) :=
      add_le_add hbx hby
    _ = 2 * C * Real.exp (-δ * s) := by rw [two_mul, add_mul]

private theorem comparison_on_ray
    (hδ : 0 < δ) (hC : 0 ≤ C) (O : Set Z)
    (hd : ∀ x ∈ O, ∀ s, R ≤ s →
      HasDerivAt (fun u => c u x) (d s x) s ∧
      ‖d s x‖ ≤ C * Real.exp (-δ * s))
    (x y : Z) (hx : x ∈ O) (hy : y ∈ O)
    (hxy : Tendsto (fun s => c s x - c s y) atTop (𝓝 0))
    (t : ℝ) (ht : R ≤ t) :
    ‖c t x - c t y‖ ≤ 2 * C / δ * Real.exp (-δ * t) := by
  let Y := fun s => c s x - c s y
  let D := fun s => d s x - d s y
  have hpair : ∀ s, R ≤ s →
      HasDerivAt Y (D s) s ∧ ‖D s‖ ≤ 2 * C * Real.exp (-δ * s) :=
    difference_derivative c d R δ C x y (hd x hx) (hd y hy)
  have hder : ∀ s, t ≤ s → HasDerivAt Y (D s) s := by
    intro s hs
    exact (hpair s (ht.trans hs)).1
  have hnorm : ∀ s, t ≤ s →
      ‖D s‖ ≤ 2 * C * Real.exp (-δ * (s - 0)) := by
    intro s hs
    rw [sub_zero]
    exact (hpair s (ht.trans hs)).2
  have hnonneg : 0 ≤ 2 * C := mul_nonneg (by norm_num) hC
  have hlim : Tendsto Y atTop (𝓝 0) := hxy
  have h : ‖Y t‖ ≤ (2 * C) / δ * Real.exp (-δ * (t - 0)) :=
    bound_from_derivative Y D t δ 0 (2 * C) hδ hnonneg hlim hder hnorm
  rw [sub_zero] at h
  exact h

end Time

section Extension

variable {Z : Type} [TopologicalSpace Z]

-- The comparison is closed in the spatial variable after t is fixed.
-- No uniformity of the local spatial hypotheses is used here.
private theorem fixed_time_extension
    (f : Z → ℝ) (hf : Continuous f)
    (x : Z) (U : Set Z) (B : ℝ)
    (hbound : ∀ y ∈ U, ‖f x - f y‖ ≤ B)
    (z : Z) (hz : z ∈ closure U) :
    ‖f x - f z‖ ≤ B := by
  let A := {y | ‖f x - f y‖ ≤ B}
  have hconst : Continuous (fun _ : Z => f x) := continuous_const
  have hdiff : Continuous (fun y => f x - f y) := hconst.sub hf
  have hc : Continuous (fun y => ‖f x - f y‖) := hdiff.norm
  have hclosed : IsClosed A := isClosed_le hc continuous_const
  have hsub : U ⊆ A := fun y hy => hbound y hy
  exact closure_minimal hsub hclosed hz

private theorem fixed_time_axis
    (f : Z → ℝ) (hf : Continuous f)
    (O : Set Z) (haxis : ∀ z ∉ O, f z = 1)
    (x : Z) (U : Set Z) (B : ℝ)
    (hbound : ∀ y ∈ U, ‖f x - f y‖ ≤ B)
    (htouch : ∃ z ∈ closure U, z ∉ O) :
    ‖f x - 1‖ ≤ B := by
  obtain ⟨z, hz, hout⟩ := htouch
  have heq : f z = 1 := haxis z hout
  calc
    ‖f x - 1‖ = ‖f x - f z‖ := by rw [heq]
    _ ≤ B := fixed_time_extension f hf x U B hbound z hz

private theorem bound_on_slices
    (O : Set Z) (c d : ℝ → Z → ℝ) (R δ C : ℝ)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hc : ∀ t, R ≤ t → Continuous (c t))
    (ha : ∀ t, R ≤ t → ∀ z ∉ O, c t z = 1)
    (hd : ∀ x ∈ O, ∀ t, R ≤ t →
      HasDerivAt (fun s => c s x) (d t x) t ∧
      ‖d t x‖ ≤ C * Real.exp (-δ * t))
    (hregions : ∀ x ∈ O, ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      (∀ y ∈ U, Tendsto (fun t => c t x - c t y) atTop (𝓝 0)) ∧
      ∃ z ∈ closure U, z ∉ O) :
    ∀ t, R ≤ t → ∀ x : Z,
      ‖c t x - 1‖ ≤ 2 * C / δ * Real.exp (-δ * t) := by
  intro t ht x
  by_cases hx : x ∈ O
  · obtain ⟨U, _, _, hsub, hlim, htouch⟩ := hregions x hx
    have hall : ∀ y ∈ U,
        ‖c t x - c t y‖ ≤ 2 * C / δ * Real.exp (-δ * t) := by
      intro y hy
      have hyO : y ∈ O := hsub hy
      have hxy : Tendsto (fun s => c s x - c s y) atTop (𝓝 0) :=
        hlim y hy
      exact comparison_on_ray c d R δ C hδ hC O hd x y hx hyO hxy t ht
    exact fixed_time_axis (c t) (hc t ht) O (ha t ht) x U
      (2 * C / δ * Real.exp (-δ * t)) hall htouch
  · rw [ha t ht x hx, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC) hδ.le)
      (Real.exp_pos _).le

end Extension

private theorem decay_limit (δ B : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => B * Real.exp (-δ * t)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ => δ * t) atTop atTop :=
    (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop hδ
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(δ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  simpa only [neg_mul, mul_zero] using hexp.const_mul B

private theorem uniform_of_slices
    {Z : Type} (c : ℝ → Z → ℝ) (R δ B : ℝ) (hδ : 0 < δ)
    (hslice : ∀ t, R ≤ t → ∀ x : Z,
      ‖c t x - 1‖ ≤ B * Real.exp (-δ * t)) :
    TendstoUniformly c (fun _ => 1) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hsmall : ∀ᶠ t : ℝ in atTop, B * Real.exp (-δ * t) < ε :=
    (decay_limit δ B hδ).eventually (gt_mem_nhds hε)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  apply eventually_atTop.mpr
  refine ⟨max R T, ?_⟩
  intro t ht x
  have htR : R ≤ t := (le_max_left R T).trans ht
  have htT : T ≤ t := (le_max_right R T).trans ht
  calc
    dist (1 : ℝ) (c t x) = dist (c t x) 1 := dist_comm _ _
    _ = ‖c t x - 1‖ := dist_eq_norm _ _
    _ ≤ B * Real.exp (-δ * t) := hslice t htR x
    _ < ε := hT t htT

/-- Local agreement at infinity propagates to the closed axis via
fixed-time comparisons on the ambient space. -/
theorem two_time_rays_and_the_closed_axis_determine_the_uniform_limit :
    ∀ (Z : Type) [TopologicalSpace Z] [PreconnectedSpace Z] (O : Set Z),
    IsOpen O → O ≠ univ →
    ∀ (c d : ℝ → Z → ℝ) (R δ C : ℝ), 0 < δ → 0 ≤ C →
    (∀ t, R ≤ t → Continuous (c t)) →
    (∀ t, R ≤ t → ∀ z ∉ O, c t z = 1) →
    (∀ x ∈ O, ∀ t, R ≤ t →
      HasDerivAt (fun s => c s x) (d t x) t ∧
      ‖d t x‖ ≤ C * Real.exp (-δ * t)) →
    (∀ x ∈ O, ∀ᶠ y in 𝓝 x, y ∈ O →
      Tendsto (fun t => c t x - c t y) atTop (𝓝 0)) →
    (∀ x ∈ O, ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      (∀ y ∈ U, Tendsto (fun t => c t x - c t y) atTop (𝓝 0)) ∧
      ∃ z ∈ closure U, z ∉ O) ∧
    (∀ t, R ≤ t → ∀ x : Z,
      ‖c t x - 1‖ ≤ 2 * C / δ * Real.exp (-δ * t)) ∧
    TendstoUniformly c (fun _ => 1) atTop := by
  intro Z _ _ O hO hproper c d R δ C hδ hC hc ha hd hlocal
  have hregions : ∀ x ∈ O, ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      (∀ y ∈ U, Tendsto (fun t => c t x - c t y) atTop (𝓝 0)) ∧
      ∃ z ∈ closure U, z ∉ O :=
    comparison_neighborhood c O hO hproper hlocal
  have hslices : ∀ t, R ≤ t → ∀ x : Z,
      ‖c t x - 1‖ ≤ 2 * C / δ * Real.exp (-δ * t) :=
    bound_on_slices O c d R δ C hδ hC hc ha hd hregions
  have huniform : TendstoUniformly c (fun _ => 1) atTop :=
    uniform_of_slices c R δ (2 * C / δ) hδ hslices
  exact ⟨hregions, hslices, huniform⟩

private theorem checkedExpected :
  ∀ (Z : Type) [TopologicalSpace Z] [PreconnectedSpace Z] (O : Set Z),
    IsOpen O → O ≠ univ →
    ∀ (c d : ℝ → Z → ℝ) (R δ C : ℝ), 0 < δ → 0 ≤ C →
    (∀ t, R ≤ t → Continuous (c t)) →
    (∀ t, R ≤ t → ∀ z ∉ O, c t z = 1) →
    (∀ x ∈ O, ∀ t, R ≤ t →
      HasDerivAt (fun s => c s x) (d t x) t ∧
      ‖d t x‖ ≤ C * Real.exp (-δ * t)) →
    (∀ x ∈ O, ∀ᶠ y in 𝓝 x, y ∈ O →
      Tendsto (fun t => c t x - c t y) atTop (𝓝 0)) →
    (∀ x ∈ O, ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      (∀ y ∈ U, Tendsto (fun t => c t x - c t y) atTop (𝓝 0)) ∧
      ∃ z ∈ closure U, z ∉ O) ∧
    (∀ t, R ≤ t → ∀ x : Z,
      ‖c t x - 1‖ ≤ 2 * C / δ * Real.exp (-δ * t)) ∧
    TendstoUniformly c (fun _ => 1) atTop := two_time_rays_and_the_closed_axis_determine_the_uniform_limit

end KnotHolonomy.ProofExecution20261113.OriginalTwoTimeRaysAndTheClosedAxisDetermineTheUniformLimit
