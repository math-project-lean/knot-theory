import KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspArcStability
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramStability

/-!
# Actual positive-endpoint pair tracking for a collared normalized cusp

This constructs the two real source preimages of the positive RI endpoint.
The inputs are the actual normalized smooth cusp and its explicit collared
formula, not a global Diagram or a Reidemeister equivalence witness. The
result is local geometric tracking, not fixed-template free equivalence.
-/

noncomputable section
open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspPairTracking
open Reidemeister CuspBlowup CollaredCuspArcStability DiagramStability

/-- The actual planar pair equation with two real source coordinates. -/
def realPairEquation (F : ℝ × ℝ → Plane) (q : ℝ × Plane) : Plane :=
  F (q.1, q.2 0) - F (q.1, q.2 1)

theorem realPairEquation_contDiff {F : ℝ × ℝ → Plane} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (realPairEquation F) := by
  have hcoord (i : Fin 2) : ContDiff ℝ ∞ (fun q : ℝ × Plane => q.2 i) :=
    (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact (hF.comp (contDiff_fst.prodMk (hcoord 0))).sub
    (hF.comp (contDiff_fst.prodMk (hcoord 1)))

/-- The pair differential uses the actual derivatives of both source branches. -/
theorem realPairEquation_fderiv {F : ℝ × ℝ → Plane} (hF : ContDiff ℝ ∞ F)
    (δ : ℝ) (u : Plane) :
    fderiv ℝ (fun v => realPairEquation F (δ, v)) u =
      pairLinear (deriv (fun s => F (δ, s)) (u 0))
        (deriv (fun s => F (δ, s)) (u 1)) := by
  have hs : ContDiff ℝ ∞ (fun s => F (δ, s)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have ha := ((hs.differentiable (by simp) (u 0)).hasDerivAt).hasFDerivAt.comp u
    (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  have hb := ((hs.differentiable (by simp) (u 1)).hasDerivAt).hasFDerivAt.comp u
    (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (fun v => realPairEquation F (δ, v))
      (pairLinear (deriv (fun s => F (δ, s)) (u 0))
        (deriv (fun s => F (δ, s)) (u 1))) u := by
    convert! ha.sub hb using 1
  exact hd.fderiv

/-- Actual local real-source pair data produced by the implicit function theorem. -/
structure LocalTracking (F : ℝ × ℝ → Plane) (a b : ℝ) where
  domain : Set ℝ
  open_domain : IsOpen domain
  zero_mem : 0 ∈ domain
  first : ℝ → ℝ
  second : ℝ → ℝ
  first_smooth : ContDiffOn ℝ ∞ first domain
  second_smooth : ContDiffOn ℝ ∞ second domain
  first_zero : first 0 = a
  second_zero : second 0 = b
  is_double : ∀ δ ∈ domain, first δ ≠ second δ ∧ F (δ, first δ) = F (δ, second δ)
  transverse : ∀ δ ∈ domain, LinearIndependent ℝ
    ![deriv (fun s => F (δ, s)) (first δ), deriv (fun s => F (δ, s)) (second δ)]
  local_complete : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (a, b)),
    F (q.1, q.2.1) = F (q.1, q.2.2) → q.2 = (first q.1, second q.1)

/-- Local real-source tracking requires only actual smoothness, the actual
base double, and its actual transverse pair differential. -/
theorem exists_localTracking {F : ℝ × ℝ → Plane} (hF : ContDiff ℝ ∞ F)
    (a b : ℝ) (hab : a ≠ b) (heq : F (0, a) = F (0, b))
    (hreg : Injective (fderiv ℝ (fun u => realPairEquation F (0, u)) ![a, b])) :
    Nonempty (LocalTracking F a b) := by
  have hz : realPairEquation F (0, ![a, b]) = 0 := sub_eq_zero.mpr heq
  obtain ⟨U, V, ψ, hU, h0U, hV, h0V, hψ, hψ0, hsol, huniq⟩ :=
    exists_smooth_zero_graph (realPairEquation_contDiff hF) hz hreg
  let first : ℝ → ℝ := fun δ => ψ δ 0
  let second : ℝ → ℝ := fun δ => ψ δ 1
  have hfirst : ContDiffOn ℝ ∞ first U :=
    (ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn hψ
  have hsecond : ContDiffOn ℝ ∞ second U :=
    (ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn hψ
  have hf0 : first 0 = a := by simp [first, hψ0]
  have hs0 : second 0 = b := by simp [second, hψ0]
  have hfc := hfirst.continuousOn.continuousAt (hU.mem_nhds h0U)
  have hsc := hsecond.continuousOn.continuousAt (hU.mem_nhds h0U)
  have hne : first 0 ≠ second 0 := by simpa only [hf0, hs0] using hab
  have hnear : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ U ∧ first δ ≠ second δ := by
    filter_upwards [hU.mem_nhds h0U,
      (hfc.prodMk hsc).preimage_mem_nhds
        ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hne)] with δ hδ hn
    exact ⟨hδ, hn⟩
  obtain ⟨W, hWU, hW, h0W⟩ := mem_nhds_iff.mp hnear
  have hcomplete : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, (a, b)),
      F (q.1, q.2.1) = F (q.1, q.2.2) → q.2 = (first q.1, second q.1) := by
    have hc : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.1, (![q.2.1, q.2.2] : Plane))) := by
      fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hV.mem_nhds h0V)] with q hq
    intro hqeq
    have hzero : realPairEquation F (q.1, ![q.2.1, q.2.2]) = 0 := sub_eq_zero.mpr hqeq
    have hu := huniq q.1 ![q.2.1, q.2.2] hq hzero
    exact Prod.ext (congrFun hu 0) (congrFun hu 1)
  refine ⟨{ domain := W
            open_domain := hW
            zero_mem := h0W
            first := first
            second := second
            first_smooth := hfirst.mono (fun _ h => (hWU h).1)
            second_smooth := hsecond.mono (fun _ h => (hWU h).1)
            first_zero := hf0
            second_zero := hs0
            is_double := ?_
            transverse := ?_
            local_complete := hcomplete }⟩
  · intro δ hδ
    exact ⟨(hWU hδ).2, sub_eq_zero.mp (hsol δ (hWU hδ).1).1⟩
  · intro δ hδ
    have hi := (hsol δ (hWU hδ).1).2.2
    rw [realPairEquation_fderiv hF] at hi
    exact (pairLinear_injective_iff _ _).mp hi

/-- In the actual cutoff-one neighborhood the template has its polynomial derivative. -/
theorem template_hasDerivAt_core (τ s : ℝ) (hs : |s| < 1) :
    HasDerivAt (riTemplate τ 0) ![2*s, 3*s^2 - τ] s := by
  have hp : HasDerivAt (fun u : ℝ => (![u^2, u^3 - τ*u] : Plane))
      ![2*s, 3*s^2 - τ] s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert (hasDerivAt_id s).pow 2 using 1 <;> first | rfl | simp
    · convert ((hasDerivAt_id s).pow 3).sub ((hasDerivAt_const s τ).mul (hasDerivAt_id s))
        using 1 <;> first | rfl | simp
  apply hp.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hs)] with u hu
  simp [riTemplate, cutoff_one (le_of_lt hu)]

/-- The two actual endpoint derivatives are independent; the pair matrix
has determinant one up to the second-branch sign. -/
theorem after_pair_differential_injective {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    Injective (fderiv ℝ (fun u => realPairEquation (arc γ afterTime) (0, u))
      ![(1/2 : ℝ), -(1/2)]) := by
  rw [realPairEquation_fderiv (arc_contDiff hγ afterTime)]
  have hbase : (fun s => arc γ afterTime (0, s)) = riTemplate afterTime 0 :=
    funext (arc_zero hγ afterTime)
  rw [hbase]
  have ha := (template_hasDerivAt_core afterTime (1/2) (by norm_num)).deriv
  have hb := (template_hasDerivAt_core afterTime (-(1/2)) (by norm_num)).deriv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
  rw [ha, hb]
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  norm_num [pairLinear, afterTime] at h0 h1
  ext i
  fin_cases i <;> dsimp <;> linarith

/-- The actual collared positive RI endpoint has a smooth local double pair. -/
theorem exists_after_localTracking {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    Nonempty (LocalTracking (arc γ afterTime) (1/2) (-(1/2))) := by
  apply exists_localTracking (arc_contDiff hγ afterTime) (1/2) (-(1/2))
    (by norm_num) _ (after_pair_differential_injective hγ)
  rw [arc_zero hγ, arc_zero hγ]
  exact (ri_after_double_iff (1/2) (-(1/2)) (by norm_num)).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Compact real-source classification uses regularity at the diagonal,
actual IFT uniqueness at the two ordered base roots, and separation elsewhere. -/
theorem eventually_capture_compact {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (T : LocalTracking (arc γ afterTime) (1/2) (-(1/2))) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
      s ≠ t → arc γ afterTime (δ, s) = arc γ afterTime (δ, t) →
        (s = T.first δ ∧ t = T.second δ) ∨ (s = T.second δ ∧ t = T.first δ) := by
  let F := arc γ afterTime
  have hF : ContDiff ℝ ∞ F := arc_contDiff hγ afterTime
  have hbase : (fun s => F (0, s)) = riTemplate afterTime 0 :=
    funext (arc_zero hγ afterTime)
  have hlocal (s : ℝ) := parameterized_local_injective_of_injective_fderiv hF
    (show Injective (fderiv ℝ (fun u => F (0, u)) s) by
      rw [hbase]
      exact fderiv_injective_of_deriv_ne_zero
        (template_deriv_ne_zero afterTime (by norm_num [afterTime]) s))
  have hpoint : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
      ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, z),
        (q.2.1 ≠ q.2.2 ∧ F (q.1, q.2.1) = F (q.1, q.2.2)) →
          (q.2.1 = T.first q.1 ∧ q.2.2 = T.second q.1) ∨
            (q.2.1 = T.second q.1 ∧ q.2.2 = T.first q.1) := by
    rintro ⟨s, t⟩ _
    by_cases hst : s = t
    · subst t
      obtain ⟨U, hU, hi, -⟩ := hlocal s
      have h₁ : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1)) := by fun_prop
      have h₂ : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.2)) := by fun_prop
      filter_upwards [h₁.continuousAt.preimage_mem_nhds hU,
        h₂.continuousAt.preimage_mem_nhds hU] with q hq₁ hq₂
      intro hq
      exact False.elim (hq.1 (hi q.1 q.2.1 q.2.2 hq₁ hq₂ hq.2))
    · by_cases heq : F (0, s) = F (0, t)
      · have ht : riTemplate afterTime 0 s = riTemplate afterTime 0 t := by
          simpa only [F, arc_zero hγ] using heq
        rcases (ri_after_double_iff s t hst).mp ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · filter_upwards [T.local_complete] with q hq
          intro h
          have hh := hq h.2
          exact Or.inl ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
        · have hc : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.1, (q.2.2, q.2.1))) := by
            fun_prop
          filter_upwards [hc.continuousAt.tendsto.eventually T.local_complete] with q hq
          intro h
          have hh := hq h.2.symm
          exact Or.inr ⟨congrArg Prod.snd hh, congrArg Prod.fst hh⟩
      · have h₁ : Continuous (fun q : ℝ × (ℝ × ℝ) => F (q.1, q.2.1)) := by fun_prop
        have h₂ : Continuous (fun q : ℝ × (ℝ × ℝ) => F (q.1, q.2.2)) := by fun_prop
        filter_upwards [(isClosed_eq h₁ h₂).isOpen_compl.mem_nhds heq] with q hq
        exact fun h => False.elim (hq h.2)
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2,
      (z.1 ≠ z.2 ∧ F (δ, z.1) = F (δ, z.2)) →
        (z.1 = T.first δ ∧ z.2 = T.second δ) ∨
          (z.1 = T.second δ ∧ z.2 = T.first δ) :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually hpoint
  filter_upwards [he] with δ hδ
  exact fun s hs t ht hne heq => hδ (s, t) ⟨hs, ht⟩ ⟨hne, heq⟩

/-- Actual global real-source geometry at the positive collared cusp endpoint.
All fields are constructed from the normalized cusp in exists_afterTracking. -/
structure AfterTracking (γ : ℝ × ℝ → Plane) where
  domain : Set ℝ
  open_domain : IsOpen domain
  zero_mem : 0 ∈ domain
  first : ℝ → ℝ
  second : ℝ → ℝ
  first_smooth : ContDiffOn ℝ ∞ first domain
  second_smooth : ContDiffOn ℝ ∞ second domain
  first_zero : first 0 = 1/2
  second_zero : second 0 = -(1/2)
  first_core : ∀ δ ∈ domain, |first δ| < 1
  second_core : ∀ δ ∈ domain, |second δ| < 1
  distinct : ∀ δ ∈ domain, first δ ≠ second δ
  pair_eq : ∀ δ ∈ domain, arc γ afterTime (δ, first δ) = arc γ afterTime (δ, second δ)
  transverse : ∀ δ ∈ domain, LinearIndependent ℝ
    ![deriv (fun s => arc γ afterTime (δ, s)) (first δ),
      deriv (fun s => arc γ afterTime (δ, s)) (second δ)]
  exact_pairs : ∀ δ ∈ domain, ∀ s t,
    (s ≠ t ∧ arc γ afterTime (δ, s) = arc γ afterTime (δ, t)) ↔
      (s = first δ ∧ t = second δ) ∨ (s = second δ ∧ t = first δ)
  regular : ∀ δ ∈ domain, ∀ s, deriv (fun u => arc γ afterTime (δ, u)) s ≠ 0

/-- The explicit collared normalized cusp has exactly one unordered actual
positive-endpoint double pair for every sufficiently small blow-up scale.
Its two actual source preimages are smooth and remain transverse. -/
theorem exists_afterTracking {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    Nonempty (AfterTracking γ) := by
  obtain ⟨T⟩ := exists_after_localTracking hγ
  obtain ⟨rb, hrb, hbound⟩ := exists_uniform_double_pair_bound hγ afterTime
  obtain ⟨rr, hrr, hregular⟩ := exists_global_regular hγ afterTime (by norm_num [afterTime])
  have hfc := T.first_smooth.continuousOn.continuousAt (T.open_domain.mem_nhds T.zero_mem)
  have hsc := T.second_smooth.continuousOn.continuousAt (T.open_domain.mem_nhds T.zero_mem)
  have hfcore : ∀ᶠ δ in 𝓝 (0 : ℝ), |T.first δ| < 1 :=
    hfc.abs.preimage_mem_nhds (Iio_mem_nhds (by rw [T.first_zero]; norm_num))
  have hscore : ∀ᶠ δ in 𝓝 (0 : ℝ), |T.second δ| < 1 :=
    hsc.abs.preimage_mem_nhds (Iio_mem_nhds (by rw [T.second_zero]; norm_num))
  have hbnear : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ| < rb := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrb] with δ hδ
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hδ
  have hrnear : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ| < rr := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrr] with δ hδ
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hδ
  have hall : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ T.domain ∧ |T.first δ| < 1 ∧ |T.second δ| < 1 ∧
      (∀ s, deriv (fun u => arc γ afterTime (δ, u)) s ≠ 0) ∧
      (∀ s t, s ≠ t → arc γ afterTime (δ, s) = arc γ afterTime (δ, t) →
        (s = T.first δ ∧ t = T.second δ) ∨ (s = T.second δ ∧ t = T.first δ)) := by
    filter_upwards [T.open_domain.mem_nhds T.zero_mem, hfcore, hscore, hbnear, hrnear,
      eventually_capture_compact hγ T] with δ hδ hf hs hb hr hc
    refine ⟨hδ, hf, hs, hregular δ hr, ?_⟩
    intro s t hne heq
    obtain ⟨hsK, htK⟩ := hbound δ hb s t hne heq
    exact hc s (abs_le.mp hsK.le) t (abs_le.mp htK.le) hne heq
  obtain ⟨U, hUsub, hU, h0U⟩ := mem_nhds_iff.mp hall
  refine ⟨{ domain := U
            open_domain := hU
            zero_mem := h0U
            first := T.first
            second := T.second
            first_smooth := T.first_smooth.mono (fun _ h => (hUsub h).1)
            second_smooth := T.second_smooth.mono (fun _ h => (hUsub h).1)
            first_zero := T.first_zero
            second_zero := T.second_zero
            first_core := fun _ h => (hUsub h).2.1
            second_core := fun _ h => (hUsub h).2.2.1
            distinct := fun δ h => (T.is_double δ (hUsub h).1).1
            pair_eq := fun δ h => (T.is_double δ (hUsub h).1).2
            transverse := fun δ h => T.transverse δ (hUsub h).1
            exact_pairs := ?_
            regular := fun _ h => (hUsub h).2.2.2.1 }⟩
  intro δ hδ s t
  constructor
  · exact fun h => (hUsub hδ).2.2.2.2 s t h.1 h.2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact T.is_double δ (hUsub hδ).1
    · exact ⟨(T.is_double δ (hUsub hδ).1).1.symm, (T.is_double δ (hUsub hδ).1).2.symm⟩

/-- A positive radius can be extracted from the constructed open scale domain. -/
theorem AfterTracking.exists_radius {γ : ℝ × ℝ → Plane} (T : AfterTracking γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → δ ∈ T.domain := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (T.open_domain.mem_nhds T.zero_mem)
  exact ⟨r, hr, fun δ hδ => hball (by simpa using hδ)⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspPairTracking


