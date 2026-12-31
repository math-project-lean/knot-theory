import KnotHolonomy.Unknotting.DiagramEquivalence.RealArcGraphIsotopy
import KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspPairTracking
import KnotHolonomy.Unknotting.DiagramEquivalence.RealPointMotion

/-!
# Actual fixed-fibre deformations of the two collared RI endpoints

The normalized cusp is the sole geometric starting point. The negative
endpoint is injective; the positive endpoint has the constructed pair of
smooth crossing preimages. An actual real-source flow fixes those preimages
while preserving the collars. The resulting actual smooth arc families have
fixed fibres, regular transverse geometry, fixed polynomial ends, and active
images inside the literal model disk.

The records below package conclusions which are constructed by existence
theorems; they are not hypotheses asserting a Reidemeister classification.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspArcDeformation

open Reidemeister LocalMoveCollars CuspBlowup
open CollaredCuspArcStability CollaredCuspPairTracking RealPointMotion

def scalePath (δ t : ℝ) : ℝ := δ * Real.smoothTransition t

theorem scalePath_contDiff (δ : ℝ) : ContDiff ℝ ∞ (scalePath δ) :=
  contDiff_const.mul Real.smoothTransition.contDiff

@[simp] theorem scalePath_zero (δ : ℝ) : scalePath δ 0 = 0 := by simp [scalePath]
@[simp] theorem scalePath_one (δ : ℝ) : scalePath δ 1 = δ := by simp [scalePath]

theorem scalePath_bound (δ t : ℝ) : |scalePath δ t| ≤ |δ| := by
  rw [scalePath, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
  simpa using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) (abs_nonneg δ)

theorem scalePath_left (δ t : ℝ) (ht : t ≤ 0) : scalePath δ t = scalePath δ 0 := by
  simp [scalePath, Real.smoothTransition.zero_of_nonpos ht]

theorem scalePath_right (δ t : ℝ) (ht : 1 ≤ t) : scalePath δ t = scalePath δ 1 := by
  simp [scalePath, Real.smoothTransition.one_of_one_le ht]

theorem template_noTriple (τ x y z : ℝ)
    (hxy : riTemplate τ 0 x = riTemplate τ 0 y)
    (hxz : riTemplate τ 0 x = riTemplate τ 0 z) :
    x = y ∨ x = z ∨ y = z := by
  have hy : x^2 = y^2 := congrFun hxy 0
  have hz : x^2 = z^2 := congrFun hxz 0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
  · exact Or.inl h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with hz | hz
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr (neg_injective (h.symm.trans hz)))

/-- The active part of either fixed RI endpoint lies strictly inside the
actual Euclidean disk of radius five. -/
theorem template_mem_modelDisk (τ s : ℝ) (hτ : |τ| ≤ 1/4) (hs : |s| ≤ 3/2) :
    riTemplate τ 0 s ∈ modelDisk := by
  have hx : s^2 ≤ (3/2 : ℝ)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 3/2)).mpr hs
  have hy : |s^3 - τ * cutoff s * s| ≤ 15/4 := by
    calc
      |s^3 - τ * cutoff s * s| ≤ |s^3| + |τ * cutoff s * s| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (s^3) 0 (τ * cutoff s * s)
      _ = |s|^3 + |τ| * cutoff s * |s| := by
        simp only [abs_pow, abs_mul, abs_of_nonneg (cutoff_nonneg s)]
      _ ≤ (3/2 : ℝ)^3 + (1/4) * 1 * (3/2) := by
        gcongr
        · exact cutoff_nonneg s
        · exact cutoff_le_one s
      _ = 15/4 := by norm_num
  have hxx : (s^2)^2 ≤ ((3/2 : ℝ)^2)^2 :=
    (sq_le_sq₀ (sq_nonneg s) (sq_nonneg (3/2 : ℝ))).mpr hx
  have hyy : (s^3 - τ * cutoff s * s)^2 ≤ (15/4 : ℝ)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 15/4)).mpr hy
  change (s^2)^2 + (s^3 - τ * cutoff s * s)^2 < 25
  nlinarith

theorem modelDisk_isOpen : IsOpen modelDisk :=
  isOpen_lt (((continuous_apply (0 : Fin 2)).pow 2).add ((continuous_apply (1 : Fin 2)).pow 2))
    continuous_const

/-- Strict containment of the compact active arc persists uniformly for
small scales, using the actual smooth cusp extension. -/
theorem exists_active_disk_radius {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ : ℝ) (hτ : |τ| ≤ 1/4) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ s, |s| ≤ 3/2 →
      arc γ τ (δ, s) ∈ modelDisk := by
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-(3/2) : ℝ) (3/2),
      arc γ τ (δ, s) ∈ modelDisk := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    apply (arc_contDiff hγ τ).continuous.continuousAt.preimage_mem_nhds
      (modelDisk_isOpen.mem_nhds ?_)
    rw [arc_zero hγ]
    exact template_mem_modelDisk τ s hτ (abs_le.mpr hs)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r, hr, fun δ hδ s hs => hball (by simpa using hδ) s (abs_le.mp hs)⟩

abbrev RealDiffeomorphism := ℝ ≃ₘ[ℝ] ℝ

theorem realDiffeomorphism_deriv_ne_zero (e : RealDiffeomorphism) (s : ℝ) :
    deriv e s ≠ 0 := by
  have hd := (e.contMDiff.contDiff.differentiable (by simp) s).hasDerivAt
  have hi := (e.symm.contMDiff.contDiff.differentiable (by simp) (e s)).hasDerivAt
  have hc := (hi.comp s hd).deriv
  have he : e.symm ∘ e = id := funext (fun x => e.symm_apply_apply x)
  rw [he] at hc
  intro hz
  simp only [hz, mul_zero] at hc
  norm_num at hc

theorem deriv_comp_realDiffeomorphism {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (e : RealDiffeomorphism) (s : ℝ) :
    deriv (f ∘ e) s = deriv e s • deriv f (e s) :=
  (((hf.differentiable (by simp) (e s)).hasDerivAt).scomp s
    ((e.contMDiff.contDiff.differentiable (by simp) s).hasDerivAt)).deriv

theorem realDiffeomorphism_preserves_active (e : RealDiffeomorphism)
    (hfix : ∀ s, 1 ≤ |s| → e s = s) (s : ℝ) (hs : |s| ≤ 3/2) : |e s| ≤ 3/2 := by
  by_contra hbad
  have he : e s = s := e.injective (hfix (e s) (by linarith [lt_of_not_ge hbad]))
  rw [he] at hbad
  exact hbad hs

/-- A constructed endpoint deformation with all the actual geometric
properties needed by relative real-arc plane extension. -/
structure ArcDeformation (γ : ℝ × ℝ → Plane) (τ δ : ℝ) where
  endpointSource : RealDiffeomorphism
  endpointSource_fixed : ∀ s, 1 ≤ |s| → endpointSource s = s
  family : ℝ × ℝ → Plane
  smooth : ContDiff ℝ ∞ family
  initial : ∀ s, family (0, s) = riTemplate τ 0 s
  final : ∀ s, family (1, s) = arc γ τ (δ, endpointSource s)
  regular : ∀ t s, deriv (fun u => family (t, u)) s ≠ 0
  noTriple : ∀ t x y z, family (t, x) = family (t, y) → family (t, x) = family (t, z) →
    x = y ∨ x = z ∨ y = z
  transverse : ∀ t x y, x ≠ y → family (t, x) = family (t, y) →
    LinearIndependent ℝ ![deriv (fun s => family (t, s)) x, deriv (fun s => family (t, s)) y]
  fixed_fibres : ∀ t u x y, family (t, x) = family (t, y) ↔ family (u, x) = family (u, y)
  stationary_left : ∀ t, t ≤ 0 → ∀ s, family (t, s) = family (0, s)
  stationary_right : ∀ t, 1 ≤ t → ∀ s, family (t, s) = family (1, s)
  collar : ∀ t s, 3/2 ≤ |s| → family (t, s) = ![s^2, s^3]
  active_in_disk : ∀ t s, |s| ≤ 3/2 → family (t, s) ∈ modelDisk

theorem exists_before_deformation {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → Nonempty (ArcDeformation γ beforeTime δ) := by
  obtain ⟨ri, hri, hi⟩ := exists_before_injective hγ
  obtain ⟨rr, hrr, hr⟩ := exists_global_regular hγ beforeTime (by norm_num [beforeTime])
  obtain ⟨rd, hrd, hd⟩ := exists_active_disk_radius hγ beforeTime (by norm_num [beforeTime])
  refine ⟨min ri (min rr rd), lt_min hri (lt_min hrr hrd), ?_⟩
  intro δ hδ
  have hsmall (t : ℝ) : |scalePath δ t| < min ri (min rr rd) :=
    (scalePath_bound δ t).trans_lt hδ
  let G : ℝ × ℝ → Plane := fun q => arc γ beforeTime (scalePath δ q.1, q.2)
  have hGi (t : ℝ) : Injective (fun s => G (t, s)) :=
    hi _ ((hsmall t).trans_le (min_le_left _ _))
  refine ⟨{
    endpointSource := Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞
    endpointSource_fixed := fun _ _ => rfl
    family := G
    smooth := (arc_contDiff hγ beforeTime).comp ((scalePath_contDiff δ).comp contDiff_fst |>.prodMk contDiff_snd)
    initial := ?_
    final := ?_
    regular := ?_
    noTriple := ?_
    transverse := ?_
    fixed_fibres := ?_
    stationary_left := ?_
    stationary_right := ?_
    collar := ?_
    active_in_disk := ?_ }⟩
  · intro s
    simp only [G, scalePath_zero, arc_zero hγ]
  · intro s
    simp only [G, scalePath_one]
    rfl
  · intro t s
    exact hr _ ((hsmall t).trans_le ((min_le_right _ _).trans (min_le_left _ _))) s
  · intro t x y z hxy _
    exact Or.inl (hGi t hxy)
  · intro t x y hne heq
    exact False.elim (hne (hGi t heq))
  · intro t u x y
    exact ⟨fun h => congrArg (fun s => G (u, s)) (hGi t h),
      fun h => congrArg (fun s => G (t, s)) (hGi u h)⟩
  · intro t ht s
    simp only [G, scalePath_left δ t ht]
  · intro t ht s
    simp only [G, scalePath_right δ t ht]
  · intro t s hs
    exact arc_collar γ _ beforeTime s hs
  · intro t s hs
    exact hd _ ((hsmall t).trans_le ((min_le_right _ _).trans (min_le_right _ _))) s hs


/-- The actual positive-endpoint source flow freezes the two constructed
crossing preimages at ±1/2 and fixes every source point outside (-1,1). -/
theorem exists_after_source_motion {γ : ℝ × ℝ → Plane}
    (T : AfterTracking γ) (δ : ℝ)
    (hinto : ∀ t, scalePath δ t ∈ T.domain) :
    ∃ ρ : ℝ → RealDiffeomorphism,
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => ρ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => (ρ q.1).symm q.2) ∧
      (∀ s, ρ 0 s = s) ∧
      (∀ t, t ≤ 0 → ρ t = ρ 0) ∧ (∀ t, 1 ≤ t → ρ t = ρ 1) ∧
      (∀ t, ρ t (1/2) = T.first (scalePath δ t)) ∧
      (∀ t, ρ t (-(1/2)) = T.second (scalePath δ t)) ∧
      (∀ t s, 1 ≤ |s| → ρ t s = s) := by
  let p : ℝ → Fin 2 → ℝ := fun t => ![T.first (scalePath δ t), T.second (scalePath δ t)]
  have hs : ∀ i, ContDiff ℝ ∞ (fun t => p t i) := by
    intro i
    fin_cases i
    · apply contDiff_iff_contDiffAt.mpr
      intro t
      exact (T.first_smooth.contDiffAt (T.open_domain.mem_nhds (hinto t))).comp t
        (scalePath_contDiff δ).contDiffAt
    · apply contDiff_iff_contDiffAt.mpr
      intro t
      exact (T.second_smooth.contDiffAt (T.open_domain.mem_nhds (hinto t))).comp t
        (scalePath_contDiff δ).contDiffAt
  have hi : ∀ t, Injective (p t) := by
    intro t i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (T.distinct _ (hinto t) he)
    · exact False.elim (T.distinct _ (hinto t) he.symm)
    · rfl
  let B : Set ℝ := {s | 1 ≤ |s|}
  have hB : IsClosed B := isClosed_le continuous_const continuous_abs
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, p t i ∉ B := by
    intro t ht i
    fin_cases i
    · exact not_le_of_gt (T.first_core _ (hinto t))
    · exact not_le_of_gt (T.second_core _ (hinto t))
  have hl : ∀ t, t ≤ 0 → p t = p 0 := by
    intro t ht
    simp only [p, scalePath_left δ t ht]
  have hr : ∀ t, 1 ≤ t → p t = p 1 := by
    intro t ht
    simp only [p, scalePath_right δ t ht]
  obtain ⟨ρ, hρ, hρi, hρ0, hρl, hρr, htrack, hfix⟩ :=
    exists_relative_realFamily hs hi B hB ha hl hr
  refine ⟨ρ, hρ, hρi, hρ0, hρl, hρr, ?_, ?_, hfix⟩
  · intro t
    simpa only [p, Matrix.cons_val_zero, scalePath_zero, T.first_zero] using htrack t 0
  · intro t
    simpa [p, T.second_zero] using htrack t 1

theorem exists_after_deformation {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → Nonempty (ArcDeformation γ afterTime δ) := by
  obtain ⟨T⟩ := exists_afterTracking hγ
  obtain ⟨rt, hrt, ht⟩ := T.exists_radius
  obtain ⟨rd, hrd, hd⟩ := exists_active_disk_radius hγ afterTime (by norm_num [afterTime])
  refine ⟨min rt rd, lt_min hrt hrd, ?_⟩
  intro δ hδ
  have hsmall (t : ℝ) : |scalePath δ t| < min rt rd := (scalePath_bound δ t).trans_lt hδ
  have hinto (t : ℝ) : scalePath δ t ∈ T.domain :=
    ht _ ((hsmall t).trans_le (min_le_left _ _))
  obtain ⟨ρ, hρ, hρi, hρ0, hρl, hρr, hfirst, hsecond, hfix⟩ :=
    exists_after_source_motion T δ hinto
  let G : ℝ × ℝ → Plane := fun q => arc γ afterTime (scalePath δ q.1, ρ q.1 q.2)
  have hstart (s : ℝ) : G (0, s) = riTemplate afterTime 0 s := by
    simp only [G, scalePath_zero, hρ0, arc_zero hγ]
  have hpairs (t x y : ℝ) :
      (x ≠ y ∧ G (t, x) = G (t, y)) ↔
        (x = 1/2 ∧ y = -(1/2)) ∨ (x = -(1/2) ∧ y = 1/2) := by
    constructor
    · rintro ⟨hne, he⟩
      have hne' : ρ t x ≠ ρ t y := fun h => hne ((ρ t).injective h)
      rcases (T.exact_pairs _ (hinto t) (ρ t x) (ρ t y)).mp ⟨hne', he⟩ with h | h
      · exact Or.inl ⟨(ρ t).injective (h.1.trans (hfirst t).symm),
          (ρ t).injective (h.2.trans (hsecond t).symm)⟩
      · exact Or.inr ⟨(ρ t).injective (h.1.trans (hsecond t).symm),
          (ρ t).injective (h.2.trans (hfirst t).symm)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨by norm_num, ?_⟩
        simp only [G, hfirst, hsecond]
        exact T.pair_eq _ (hinto t)
      · refine ⟨by norm_num, ?_⟩
        simp only [G, hfirst, hsecond]
        exact (T.pair_eq _ (hinto t)).symm
  have hfib (t u x y : ℝ) : G (t, x) = G (t, y) ↔ G (u, x) = G (u, y) := by
    by_cases hxy : x = y
    · simp only [hxy]
    · exact ⟨fun h => ((hpairs u x y).mpr ((hpairs t x y).mp ⟨hxy, h⟩)).2,
        fun h => ((hpairs t x y).mpr ((hpairs u x y).mp ⟨hxy, h⟩)).2⟩
  refine ⟨{
    endpointSource := ρ 1
    endpointSource_fixed := hfix 1
    family := G
    smooth := (arc_contDiff hγ afterTime).comp
      (((scalePath_contDiff δ).comp contDiff_fst).prodMk hρ)
    initial := hstart
    final := ?_
    regular := ?_
    noTriple := ?_
    transverse := ?_
    fixed_fibres := hfib
    stationary_left := ?_
    stationary_right := ?_
    collar := ?_
    active_in_disk := ?_ }⟩
  · intro s
    simp only [G, scalePath_one]
  · intro t s
    change deriv ((fun u => arc γ afterTime (scalePath δ t, u)) ∘ ρ t) s ≠ 0
    rw [deriv_comp_realDiffeomorphism (arc_slice_contDiff hγ _ _)]
    exact smul_ne_zero (realDiffeomorphism_deriv_ne_zero (ρ t) s) (T.regular _ (hinto t) _)
  · intro t x y z hxy hxz
    have hxy0 := (hfib t 0 x y).mp hxy
    have hxz0 := (hfib t 0 x z).mp hxz
    rw [hstart, hstart] at hxy0
    rw [hstart, hstart] at hxz0
    exact template_noTriple afterTime x y z hxy0 hxz0
  · intro t x y hne heq
    change LinearIndependent ℝ
      ![deriv ((fun u => arc γ afterTime (scalePath δ t, u)) ∘ ρ t) x,
        deriv ((fun u => arc γ afterTime (scalePath δ t, u)) ∘ ρ t) y]
    rw [deriv_comp_realDiffeomorphism (arc_slice_contDiff hγ _ _),
      deriv_comp_realDiffeomorphism (arc_slice_contDiff hγ _ _)]
    apply (LinearIndependent.pair_smul_smul_iff
      (isUnit_iff_ne_zero.mpr (realDiffeomorphism_deriv_ne_zero (ρ t) x))
      (isUnit_iff_ne_zero.mpr (realDiffeomorphism_deriv_ne_zero (ρ t) y))).mpr
    have hne' : ρ t x ≠ ρ t y := fun h => hne ((ρ t).injective h)
    rcases (T.exact_pairs _ (hinto t) (ρ t x) (ρ t y)).mp ⟨hne', heq⟩ with h | h
    · rw [h.1, h.2]
      exact T.transverse _ (hinto t)
    · rw [h.1, h.2]
      exact (LinearIndependent.pair_symm_iff).mp (T.transverse _ (hinto t))
  · intro t ht s
    dsimp only [G]
    rw [scalePath_left δ t ht, hρl t ht]
  · intro t ht s
    dsimp only [G]
    rw [scalePath_right δ t ht, hρr t ht]
  · intro t s hs
    dsimp only [G]
    rw [hfix t s (by linarith)]
    exact arc_collar γ _ afterTime s hs
  · intro t s hs
    exact hd _ ((hsmall t).trans_le (min_le_right _ _)) _
      (realDiffeomorphism_preserves_active (ρ t) (hfix t) s hs)

/-- Both actual cusp endpoints admit the required fixed-fibre relative
deformations on one common nontrivial scale interval. -/
theorem exists_ri_deformations {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r →
      Nonempty (ArcDeformation γ beforeTime δ) ∧
      Nonempty (ArcDeformation γ afterTime δ) := by
  obtain ⟨rb, hrb, hb⟩ := exists_before_deformation hγ
  obtain ⟨ra, hra, ha⟩ := exists_after_deformation hγ
  exact ⟨min rb ra, lt_min hrb hra, fun δ hδ =>
    ⟨hb δ (hδ.trans_le (min_le_left _ _)), ha δ (hδ.trans_le (min_le_right _ _))⟩⟩


/-- Concrete source and supported plane maps normalizing one collared endpoint.
Every field is an output of the actual flow construction below. -/
structure EndpointNormalization (γ : ℝ × ℝ → Plane) (τ δ : ℝ) where
  source : RealDiffeomorphism
  source_fixed : ∀ s, 1 ≤ |s| → source s = s
  motion : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane
  support : Set Plane
  support_compact : IsCompact support
  support_in_disk : support ⊆ modelDisk
  motion_fixed : ∀ t : unitInterval, ∀ y ∉ support, motion (t, y) = y
  curve_eq : ∀ s, motion.final (riTemplate τ 0 s) = arc γ τ (δ, source s)

/-- A constructed regular fixed-fibre arc deformation gives an actual
normalization supported in the original fixed model disk. -/
theorem ArcDeformation.exists_supported_normalization
    {γ : ℝ × ℝ → Plane} {τ δ : ℝ} (A : ArcDeformation γ τ δ) :
    Nonempty (EndpointNormalization γ τ δ) := by
  have hreg : RealArcGraphIsotopy.RegularFamily A.family :=
    ⟨A.regular, A.noTriple, A.transverse⟩
  have htail : ∀ t s, 2 ≤ |s| →
      A.family (t, s) = RealArcGraphIsotopy.polynomialTail s := by
    intro t s hs
    exact A.collar t s (by linarith)
  have hfixed : ∀ t s, 3/2 ≤ |s| → A.family (t, s) = A.family (0, s) := by
    intro t s hs
    exact (A.collar t s hs).trans (A.collar 0 s hs).symm
  have hactive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-(3/2) : ℝ) (3/2),
      A.family (t, s) ∈ modelDisk :=
    fun t _ s hs => A.active_in_disk t s (abs_le.mpr hs)
  obtain ⟨Φ, K, hK, hKU, hfix, _, hmove⟩ :=
    RealArcGraphIsotopy.exists_planeDiffeotopy_of_fixed_fibres A.smooth htail hreg
      A.fixed_fibres A.stationary_left A.stationary_right
      (3/2) modelDisk modelDisk_isOpen hfixed hactive
  refine ⟨{
    source := A.endpointSource
    source_fixed := A.endpointSource_fixed
    motion := Φ
    support := K
    support_compact := hK
    support_in_disk := hKU
    motion_fixed := hfix
    curve_eq := ?_ }⟩
  intro s
  have h := hmove 1 s
  change Φ (1, A.family (0, s)) = A.family (1, s) at h
  rw [A.initial, A.final] at h
  exact h

/-- Starting only with the actual normalized cusp, both collared endpoints
have actual source normalizations and compactly supported plane motions
inside the fixed RI disk on one common scale interval. -/
theorem exists_supported_ri_endpoint_normalizations
    {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r →
      Nonempty (EndpointNormalization γ beforeTime δ) ∧
      Nonempty (EndpointNormalization γ afterTime δ) := by
  obtain ⟨r, hr, hdeform⟩ := exists_ri_deformations hγ
  refine ⟨r, hr, ?_⟩
  intro δ hδ
  obtain ⟨hb, ha⟩ := hdeform δ hδ
  exact ⟨hb.elim ArcDeformation.exists_supported_normalization,
    ha.elim ArcDeformation.exists_supported_normalization⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspArcDeformation




