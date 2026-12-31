import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramStability

/-!
# Actual crossing tracking on a compact regular exterior

The central curve need not be a Diagram. All regularity and transversality
hypotheses below are restricted to the compact source region being tracked.
Local tracking comes from the actual implicit-function theorem for the planar
pair equation. This file does not assume diagram equivalence or finite labels.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorCrossingTracking
open DiagramStability

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

structure LocalPairTracking (F : P × Circle → Plane) (p₀ : P)
    (c : OrderedDouble (fun x => F (p₀, x))) where
  domain : Set P
  open_domain : IsOpen domain
  base_mem : p₀ ∈ domain
  first : P → Circle
  second : P → Circle
  first_smooth : ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ first domain
  second_smooth : ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ second domain
  first_base : first p₀ = c.val.1
  second_base : second p₀ = c.val.2
  is_double : ∀ p ∈ domain, first p ≠ second p ∧ F (p, first p) = F (p, second p)
  transverse : ∀ p ∈ domain, LinearIndependent ℝ
    ![angularTangent (fun x => F (p, x)) (first p), angularTangent (fun x => F (p, x)) (second p)]
  local_complete : ∀ᶠ q : P × (Circle × Circle) in 𝓝 (p₀, c.val),
    F (q.1, q.2.1) = F (q.1, q.2.2) → q.2 = (first q.1, second q.1)

/-- Every actual transverse base double pair has smoothly moving actual
preimages and an exact local classification of all nearby collisions. -/
theorem exists_localPairTracking {F : P × Circle → Plane} {p₀ : P}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (c : OrderedDouble (fun x => F (p₀, x)))
    (htrans : LinearIndependent ℝ ![angularTangent (fun x => F (p₀, x)) c.val.1,
      angularTangent (fun x => F (p₀, x)) c.val.2]) :
    Nonempty (LocalPairTracking F p₀ c) := by
  let a := c.val.1
  let b := c.val.2
  have hz : pairEquation F a b (p₀, (0 : Plane)) = 0 := by
    simpa [pairEquation, a, b] using sub_eq_zero.mpr c.property.2
  have hr : Injective (fderiv ℝ (fun u => pairEquation F a b (p₀, u)) 0) := by
    rw [pairEquation_fderiv hF]
    simp only [Pi.zero_apply, Circle.exp_zero, mul_one]
    exact (pairLinear_injective_iff _ _).mpr htrans
  obtain ⟨U, V, ψ, hU, hp₀, hV, hv₀, hψ, hψ₀, hsol, huniq⟩ :=
    exists_smooth_zero_graph (pairEquation_contDiff hF a b) hz hr
  let first : P → Circle := fun p => a * Circle.exp (ψ p 0)
  let second : P → Circle := fun p => b * Circle.exp (ψ p 1)
  have hcoord (i : Fin 2) : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞ (fun p => ψ p i) U :=
    ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn hψ).contMDiffOn
  have hfirst : ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ first U :=
    contMDiff_const.contMDiffOn.mul (contMDiff_circleExp.comp_contMDiffOn (hcoord 0))
  have hsecond : ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ second U :=
    contMDiff_const.contMDiffOn.mul (contMDiff_circleExp.comp_contMDiffOn (hcoord 1))
  have hf₀ : first p₀ = a := by simp [first, hψ₀]
  have hs₀ : second p₀ = b := by simp [second, hψ₀]
  have hfc := hfirst.continuousOn.continuousAt (hU.mem_nhds hp₀)
  have hsc := hsecond.continuousOn.continuousAt (hU.mem_nhds hp₀)
  have hne : first p₀ ≠ second p₀ := by simpa only [hf₀, hs₀] using c.property.1
  have hnear : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ first p ≠ second p := by
    filter_upwards [hU.mem_nhds hp₀,
      (hfc.prodMk hsc).preimage_mem_nhds
        ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hne)] with p hp hn
    exact ⟨hp, hn⟩
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hnear
  have hcomplete : ∀ᶠ q : P × (Circle × Circle) in 𝓝 (p₀, c.val),
      F (q.1, q.2.1) = F (q.1, q.2.2) → q.2 = (first q.1, second q.1) := by
    obtain ⟨e, he₀, he⟩ := exists_pair_angle_chart a b
    have heval : e 0 = c.val := by simpa [a, b] using he 0
    have hct : c.val ∈ e.target := heval ▸ e.map_source he₀
    have hinv : e.symm c.val = 0 := by simpa only [heval] using e.left_inv he₀
    have hc : ContinuousAt (fun q : P × (Circle × Circle) => (q.1, e.symm q.2)) (p₀, c.val) :=
      continuous_fst.continuousAt.prodMk ((e.symm.continuousAt hct).comp (x := (p₀, c.val)) continuous_snd.continuousAt)
    have hvnear : ∀ᶠ q : P × (Circle × Circle) in 𝓝 (p₀, c.val), (q.1, e.symm q.2) ∈ V :=
      hc.preimage_mem_nhds (by simpa only [hinv] using hV.mem_nhds hv₀)
    filter_upwards [hvnear,
      continuous_snd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hct)] with q hqV hqt
    intro hqeq
    have hea : a * Circle.exp (e.symm q.2 0) = q.2.1 := by
      simpa only [he] using congrArg Prod.fst (e.right_inv hqt)
    have heb : b * Circle.exp (e.symm q.2 1) = q.2.2 := by
      simpa only [he] using congrArg Prod.snd (e.right_inv hqt)
    have hgzero : pairEquation F a b (q.1, e.symm q.2) = 0 := by
      simpa only [pairEquation, hea, heb] using sub_eq_zero.mpr hqeq
    have hqψ := huniq q.1 (e.symm q.2) hqV hgzero
    calc
      q.2 = e (e.symm q.2) := (e.right_inv hqt).symm
      _ = e (ψ q.1) := congrArg e hqψ
      _ = (first q.1, second q.1) := he (ψ q.1)
  refine ⟨{ domain := W
            open_domain := hW
            base_mem := hpW
            first := first
            second := second
            first_smooth := hfirst.mono (fun p hp => (hWsub hp).1)
            second_smooth := hsecond.mono (fun p hp => (hWsub hp).1)
            first_base := hf₀
            second_base := hs₀
            is_double := ?_
            transverse := ?_
            local_complete := hcomplete }⟩
  · intro p hp
    exact ⟨(hWsub hp).2, sub_eq_zero.mp (hsol p (hWsub hp).1).1⟩
  · intro p hp
    have hi := (hsol p (hWsub hp).1).2.2
    rw [pairEquation_fderiv hF] at hi
    exact (pairLinear_injective_iff _ _).mp hi

/-- Actual ordered double pairs with both source points in the compact region. -/
def doublePairs (γ : Circle → Plane) (K : Set Circle) : Set (Circle × Circle) :=
  (K ×ˢ K) ∩ orderedDouble γ

/-- A transverse double in a compact regular source region is isolated among
all actual base double pairs, even though the curve may be singular elsewhere. -/
theorem base_double_locally_isolated {F : P × Circle → Plane} {p₀ : P} {K : Set Circle}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hreg : ∀ x ∈ K, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p₀, y)) x)
    (htrans : ∀ c : OrderedDouble (fun x => F (p₀, x)),
      c.val.1 ∈ K → c.val.2 ∈ K → LinearIndependent ℝ
        ![angularTangent (fun x => F (p₀, x)) c.val.1,
          angularTangent (fun x => F (p₀, x)) c.val.2])
    (z : Circle × Circle) (hz : z ∈ K ×ˢ K) :
    ∀ᶠ w : Circle × Circle in 𝓝 z,
      w ∈ orderedDouble (fun x => F (p₀, x)) → w = z := by
  rcases z with ⟨x, y⟩
  by_cases hxy : x = y
  · subst y
    obtain ⟨U, hU, hi, _⟩ := circle_parameterized_local_embedding hF (hreg x hz.1)
    have h₁ : Continuous (fun w : Circle × Circle => (p₀, w.1)) :=
      continuous_const.prodMk continuous_fst
    have h₂ : Continuous (fun w : Circle × Circle => (p₀, w.2)) :=
      continuous_const.prodMk continuous_snd
    filter_upwards [h₁.continuousAt.preimage_mem_nhds hU,
      h₂.continuousAt.preimage_mem_nhds hU] with w hw₁ hw₂
    intro hw
    exact False.elim (hw.1 (hi p₀ w.1 w.2 hw₁ hw₂ hw.2))
  · by_cases heq : F (p₀, x) = F (p₀, y)
    · let c : OrderedDouble (fun x => F (p₀, x)) := ⟨(x, y), hxy, heq⟩
      obtain ⟨T⟩ := exists_localPairTracking hF c (htrans c hz.1 hz.2)
      have hc : Continuous (fun w : Circle × Circle => (p₀, w)) :=
        continuous_const.prodMk continuous_id
      filter_upwards [hc.continuousAt.tendsto.eventually T.local_complete] with w hw
      intro hwd
      simpa only [T.first_base, T.second_base] using hw hwd.2
    · have h₁ : Continuous (fun w : Circle × Circle => F (p₀, w.1)) :=
        hF.continuous.comp (continuous_const.prodMk continuous_fst)
      have h₂ : Continuous (fun w : Circle × Circle => F (p₀, w.2)) :=
        hF.continuous.comp (continuous_const.prodMk continuous_snd)
      filter_upwards [(isClosed_eq h₁ h₂).isOpen_compl.mem_nhds heq] with w hw
      exact fun hwd => False.elim (hw hwd.2)

/-- Compactness and actual local regularity/transversality produce finite
exterior double pairs; no finite-label or global-Diagram hypothesis is used. -/
theorem finite_doublePairs {F : P × Circle → Plane} {p₀ : P} {K : Set Circle}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hK : IsCompact K)
    (hreg : ∀ x ∈ K, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p₀, y)) x)
    (htrans : ∀ c : OrderedDouble (fun x => F (p₀, x)),
      c.val.1 ∈ K → c.val.2 ∈ K → LinearIndependent ℝ
        ![angularTangent (fun x => F (p₀, x)) c.val.1,
          angularTangent (fun x => F (p₀, x)) c.val.2]) :
    (doublePairs (fun x => F (p₀, x)) K).Finite := by
  by_contra hfin
  obtain ⟨z, hz, hacc⟩ :=
    (show (doublePairs (fun x => F (p₀, x)) K).Infinite from hfin).exists_accPt_of_subset_isCompact
      (hK.prod hK) (fun _ h => h.1)
  have hnear := base_double_locally_isolated hF hreg htrans z hz
  obtain ⟨w, hw, hwz⟩ := (accPt_iff_nhds.mp hacc) _ hnear
  exact hwz (hw.1 hw.2.2)

/-- Actual labels are concrete source pairs, with a canonical swap. -/
abbrev DoubleLabel (γ : Circle → Plane) (K : Set Circle) := ↥(doublePairs γ K)

def DoubleLabel.toDouble {γ : Circle → Plane} {K : Set Circle} (c : DoubleLabel γ K) :
    OrderedDouble γ := ⟨c.val, c.property.2⟩

def DoubleLabel.swap {γ : Circle → Plane} {K : Set Circle} (c : DoubleLabel γ K) :
    DoubleLabel γ K :=
  ⟨(c.val.2, c.val.1), ⟨c.property.1.2, c.property.1.1⟩,
    c.property.2.1.symm, c.property.2.2.symm⟩

@[simp] theorem DoubleLabel.swap_swap {γ : Circle → Plane} {K : Set Circle}
    (c : DoubleLabel γ K) : c.swap.swap = c := by
  rfl

/-- Swapping actual pair labels is an actual fixed-point-free permutation. -/
def DoubleLabel.swapEquiv (γ : Circle → Plane) (K : Set Circle) :
    Equiv.Perm (DoubleLabel γ K) where
  toFun := DoubleLabel.swap
  invFun := DoubleLabel.swap
  left_inv := DoubleLabel.swap_swap
  right_inv := DoubleLabel.swap_swap

@[simp] theorem DoubleLabel.swap_ne_self {γ : Circle → Plane} {K : Set Circle}
    (c : DoubleLabel γ K) : c.swap ≠ c := by
  intro he
  have hh : c.val.2 = c.val.1 := congrArg (fun d : DoubleLabel γ K => d.val.1) he
  exact c.property.2.1 hh.symm

/-- Absence of actual triple fibres gives distinct first-source labels. -/
theorem DoubleLabel.fst_injective {γ : Circle → Plane} {K : Set Circle}
    (htriple : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K,
      γ x = γ y → γ x = γ z → x = y ∨ x = z ∨ y = z) :
    Injective (fun c : DoubleLabel γ K => c.val.1) := by
  intro c d hcd
  change c.val.1 = d.val.1 at hcd
  apply Subtype.ext
  apply Prod.ext hcd
  have he : γ c.val.1 = γ d.val.2 := by rw [hcd]; exact d.property.2.2
  rcases htriple c.val.1 c.property.1.1 c.val.2 c.property.1.2
    d.val.2 d.property.1.2 c.property.2.2 he with h | h | h
  · exact False.elim (c.property.2.1 h)
  · exact False.elim (d.property.2.1 (hcd.symm.trans h))
  · exact h

/-- All labels and node paths are outputs. No global base Diagram is required. -/
structure Tracking (F : P × Circle → Plane) (p₀ : P) (K : Set Circle) where
  domain : Set P
  open_domain : IsOpen domain
  base_mem : p₀ ∈ domain
  labels_finite : (doublePairs (fun x => F (p₀, x)) K).Finite
  node : DoubleLabel (fun x => F (p₀, x)) K → P → Circle
  node_smooth : ∀ c, ContMDiffOn 𝓘(ℝ, P) (𝓡 1) ∞ (node c) domain
  node_base : ∀ c, node c p₀ = c.val.1
  node_injective : ∀ p ∈ domain, Injective (fun c => node c p)
  node_double : ∀ p ∈ domain, ∀ c,
    node c p ≠ node c.swap p ∧ F (p, node c p) = F (p, node c.swap p)
  node_transverse : ∀ p ∈ domain, ∀ c, LinearIndependent ℝ
    ![angularTangent (fun x => F (p, x)) (node c p),
      angularTangent (fun x => F (p, x)) (node c.swap p)]
  capture : ∀ p ∈ domain, ∀ x ∈ K, ∀ y ∈ K,
    x ≠ y → F (p, x) = F (p, y) →
      ∃ c, x = node c p ∧ y = node c.swap p
  regular : ∀ p ∈ domain, ∀ x ∈ K,
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p, y)) x

/-- Finite actual exterior crossings acquire smooth node paths and a fixed
swap involution, uniformly capturing every nearby collision in the region. -/
theorem exists_tracking {F : P × Circle → Plane} {p₀ : P} {K : Set Circle}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hK : IsCompact K)
    (hreg : ∀ x ∈ K, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p₀, y)) x)
    (htrans : ∀ c : OrderedDouble (fun x => F (p₀, x)),
      c.val.1 ∈ K → c.val.2 ∈ K → LinearIndependent ℝ
        ![angularTangent (fun x => F (p₀, x)) c.val.1,
          angularTangent (fun x => F (p₀, x)) c.val.2])
    (htriple : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K,
      F (p₀, x) = F (p₀, y) → F (p₀, x) = F (p₀, z) → x = y ∨ x = z ∨ y = z) :
    Nonempty (Tracking F p₀ K) := by
  classical
  have hfinite := finite_doublePairs hF hK hreg htrans
  let : Fintype (DoubleLabel (fun x => F (p₀, x)) K) := hfinite.fintype
  let T : (c : DoubleLabel (fun x => F (p₀, x)) K) → LocalPairTracking F p₀ c.toDouble :=
    fun c => Classical.choice (exists_localPairTracking hF c.toDouble
      (htrans c.toDouble c.property.1.1 c.property.1.2))
  have hfirst (c : DoubleLabel (fun x => F (p₀, x)) K) : ContinuousAt (T c).first p₀ :=
    (T c).first_smooth.continuousOn.continuousAt ((T c).open_domain.mem_nhds (T c).base_mem)
  have hsecond (c : DoubleLabel (fun x => F (p₀, x)) K) : ContinuousAt (T c).second p₀ :=
    (T c).second_smooth.continuousOn.continuousAt ((T c).open_domain.mem_nhds (T c).base_mem)
  have hdomains : ∀ᶠ p in 𝓝 p₀, ∀ c, p ∈ (T c).domain :=
    Filter.eventually_all.mpr fun c => (T c).open_domain.mem_nhds (T c).base_mem
  have hswapOne (c : DoubleLabel (fun x => F (p₀, x)) K) :
      ∀ᶠ p in 𝓝 p₀, (T c).second p = (T c.swap).first p := by
    let q : P → P × (Circle × Circle) := fun p => (p, (T c).second p, (T c).first p)
    have hq : ContinuousAt q p₀ := continuous_id.continuousAt.prodMk ((hsecond c).prodMk (hfirst c))
    have hb : q p₀ = (p₀, c.swap.val) := by
      change (p₀, (T c).second p₀, (T c).first p₀) = _
      rw [(T c).first_base, (T c).second_base]
      rfl
    have ht : Tendsto q (𝓝 p₀) (𝓝 (p₀, c.swap.val)) := by
      simpa only [hb] using hq.tendsto
    filter_upwards [ht.eventually (T c.swap).local_complete, hdomains] with p hp hdom
    exact congrArg Prod.fst (hp ((T c).is_double p (hdom c)).2.symm)
  have hswaps : ∀ᶠ p in 𝓝 p₀, ∀ c, (T c).second p = (T c.swap).first p :=
    Filter.eventually_all.mpr hswapOne
  have hne (c d : DoubleLabel (fun x => F (p₀, x)) K) (hcd : c ≠ d) :
      ∀ᶠ p in 𝓝 p₀, (T c).first p ≠ (T d).first p := by
    have hb : (T c).first p₀ ≠ (T d).first p₀ := by
      rw [(T c).first_base, (T d).first_base]
      exact fun h => hcd (DoubleLabel.fst_injective htriple h)
    exact ((hfirst c).prodMk (hfirst d)).preimage_mem_nhds
      ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hb)
  have hnodes : ∀ᶠ p in 𝓝 p₀, Injective (fun c => (T c).first p) := by
    have hall : ∀ᶠ p in 𝓝 p₀, ∀ c d : DoubleLabel (fun x => F (p₀, x)) K,
        c ≠ d → (T c).first p ≠ (T d).first p := by
      apply Filter.eventually_all.mpr
      intro c
      apply Filter.eventually_all.mpr
      intro d
      by_cases hcd : c = d
      · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hcd)
      · exact (hne c d hcd).mono fun _ h _ => h
    filter_upwards [hall] with p hp
    intro c d hcd
    by_contra hne'
    exact hp c d hne' hcd
  have hlocal (x : Circle) (hx : x ∈ K) := circle_parameterized_local_embedding hF (hreg x hx)
  have hregnear : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K,
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p, y)) x :=
    hK.eventually_forall_of_forall_eventually
      (P := fun p x => IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p, y)) x)
      (fun x hx => by
        obtain ⟨U, hU, _, hr⟩ := hlocal x hx
        exact Filter.eventually_of_mem hU hr)
  have hpoint : ∀ z ∈ K ×ˢ K,
      ∀ᶠ q : P × (Circle × Circle) in 𝓝 (p₀, z),
        (q.2.1 ≠ q.2.2 ∧ F (q.1, q.2.1) = F (q.1, q.2.2)) →
          ∃ c : DoubleLabel (fun x => F (p₀, x)) K,
            q.2 = ((T c).first q.1, (T c).second q.1) := by
    rintro ⟨x, y⟩ hxyK
    by_cases hxy : x = y
    · subst y
      obtain ⟨U, hU, hi, _⟩ := hlocal x hxyK.1
      have h₁ : Continuous (fun q : P × (Circle × Circle) => (q.1, q.2.1)) := by fun_prop
      have h₂ : Continuous (fun q : P × (Circle × Circle) => (q.1, q.2.2)) := by fun_prop
      filter_upwards [h₁.continuousAt.preimage_mem_nhds hU,
        h₂.continuousAt.preimage_mem_nhds hU] with q hq₁ hq₂
      intro hq
      exact False.elim (hq.1 (hi q.1 q.2.1 q.2.2 hq₁ hq₂ hq.2))
    · by_cases heq : F (p₀, x) = F (p₀, y)
      · let c : DoubleLabel (fun x => F (p₀, x)) K := ⟨(x, y), hxyK, hxy, heq⟩
        filter_upwards [(T c).local_complete] with q hq
        exact fun h => ⟨c, hq h.2⟩
      · have h₁ : Continuous (fun q : P × (Circle × Circle) => F (q.1, q.2.1)) :=
          hF.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        have h₂ : Continuous (fun q : P × (Circle × Circle) => F (q.1, q.2.2)) :=
          hF.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        filter_upwards [(isClosed_eq h₁ h₂).isOpen_compl.mem_nhds heq] with q hq
        exact fun h => False.elim (hq h.2)
  have hcover : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K ×ˢ K,
      (z.1 ≠ z.2 ∧ F (p, z.1) = F (p, z.2)) →
        ∃ c : DoubleLabel (fun x => F (p₀, x)) K, z = ((T c).first p, (T c).second p) :=
    (hK.prod hK).eventually_forall_of_forall_eventually hpoint
  have hall : ∀ᶠ p in 𝓝 p₀,
      (∀ c, p ∈ (T c).domain) ∧
      (∀ c, (T c).second p = (T c.swap).first p) ∧
      Injective (fun c => (T c).first p) ∧
      (∀ x ∈ K, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (p, y)) x) ∧
      (∀ z ∈ K ×ˢ K, (z.1 ≠ z.2 ∧ F (p, z.1) = F (p, z.2)) →
        ∃ c : DoubleLabel (fun x => F (p₀, x)) K, z = ((T c).first p, (T c).second p)) := by
    filter_upwards [hdomains, hswaps, hnodes, hregnear, hcover] with p h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨U, hUsub, hU, hp₀⟩ := mem_nhds_iff.mp hall
  refine ⟨{ domain := U
            open_domain := hU
            base_mem := hp₀
            labels_finite := hfinite
            node := fun c => (T c).first
            node_smooth := fun c => (T c).first_smooth.mono (fun p hp => (hUsub hp).1 c)
            node_base := fun c => (T c).first_base
            node_injective := fun p hp => (hUsub hp).2.2.1
            node_double := ?_
            node_transverse := ?_
            capture := ?_
            regular := fun p hp => (hUsub hp).2.2.2.1 }⟩
  · intro p hp c
    simpa only [← (hUsub hp).2.1 c] using (T c).is_double p ((hUsub hp).1 c)
  · intro p hp c
    simpa only [← (hUsub hp).2.1 c] using (T c).transverse p ((hUsub hp).1 c)
  · intro p hp x hx y hy hne heq
    obtain ⟨c, hc⟩ := (hUsub hp).2.2.2.2 (x, y) ⟨hx, hy⟩ ⟨hne, heq⟩
    exact ⟨c, congrArg Prod.fst hc, (congrArg Prod.snd hc).trans ((hUsub hp).2.1 c)⟩

omit [FiniteDimensional ℝ P]
namespace Tracking
variable {F : P × Circle → Plane} {p₀ : P} {K : Set Circle}

/-- Exact pair classification in the selected region, allowing the tracked
nodes themselves to move across its boundary. -/
theorem exact_pairs (T : Tracking F p₀ K) (p : P) (hp : p ∈ T.domain)
    (x : Circle) (hx : x ∈ K) (y : Circle) (hy : y ∈ K) :
    (x ≠ y ∧ F (p, x) = F (p, y)) ↔
      ∃ c, x = T.node c p ∧ y = T.node c.swap p := by
  constructor
  · exact fun h => T.capture p hp x hx y hy h.1 h.2
  · rintro ⟨c, rfl, rfl⟩
    exact T.node_double p hp c

/-- Nearby actual exterior double pairs are finite as a consequence of their
classification by the finite base labels. -/
theorem finite_doublePairs (T : Tracking F p₀ K) (p : P) (hp : p ∈ T.domain) :
    (doublePairs (fun x => F (p, x)) K).Finite := by
  classical
  let : Fintype (DoubleLabel (fun x => F (p₀, x)) K) := T.labels_finite.fintype
  apply (Set.finite_range (fun c : DoubleLabel (fun x => F (p₀, x)) K =>
    (T.node c p, T.node c.swap p))).subset
  intro z hz
  obtain ⟨c, hx, hy⟩ := T.capture p hp z.1 hz.1.1 z.2 hz.1.2 hz.2.1 hz.2.2
  exact ⟨c, (Prod.ext hx hy).symm⟩

/-- The common injective node indexing rules out new triples in the exterior. -/
theorem noTriple (T : Tracking F p₀ K) (p : P) (hp : p ∈ T.domain)
    (x : Circle) (hx : x ∈ K) (y : Circle) (hy : y ∈ K) (z : Circle) (hz : z ∈ K)
    (hxy : F (p, x) = F (p, y)) (hxz : F (p, x) = F (p, z)) :
    x = y ∨ x = z ∨ y = z := by
  by_cases h₁ : x = y
  · exact Or.inl h₁
  by_cases h₂ : x = z
  · exact Or.inr (Or.inl h₂)
  obtain ⟨c, hc, hy'⟩ := T.capture p hp x hx y hy h₁ hxy
  obtain ⟨d, hd, hz'⟩ := T.capture p hp x hx z hz h₂ hxz
  have hcd : c = d := T.node_injective p hp (hc.symm.trans hd)
  subst d
  exact Or.inr (Or.inr (hy'.trans hz'.symm))
end Tracking

omit [NormedSpace ℝ P] in
/-- Disjoint actual images of two compact source sets stay disjoint uniformly
for nearby parameters. This excludes distant new collisions without a global
regularity hypothesis or a preassigned crossing list. -/
theorem eventually_image_avoidance {F : P × Circle → Plane} {p₀ : P}
    {C B : Set Circle} (hF : Continuous F) (hC : IsCompact C) (hB : IsCompact B)
    (havoid : Disjoint ((fun x => F (p₀, x)) '' C) ((fun x => F (p₀, x)) '' B)) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ C, ∀ y ∈ B, F (p, x) ≠ F (p, y) := by
  have hpoint : ∀ z ∈ C ×ˢ B,
      ∀ᶠ q : P × (Circle × Circle) in 𝓝 (p₀, z),
        F (q.1, q.2.1) ≠ F (q.1, q.2.2) := by
    rintro ⟨x, y⟩ hxy
    have hne : F (p₀, x) ≠ F (p₀, y) := by
      intro he
      exact Set.disjoint_left.mp havoid ⟨x, hxy.1, rfl⟩ ⟨y, hxy.2, he.symm⟩
    have h₁ : Continuous (fun q : P × (Circle × Circle) => F (q.1, q.2.1)) :=
      hF.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h₂ : Continuous (fun q : P × (Circle × Circle) => F (q.1, q.2.2)) :=
      hF.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (isClosed_eq h₁ h₂).isOpen_compl.mem_nhds hne
  have he : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ C ×ˢ B, F (p, z.1) ≠ F (p, z.2) :=
    (hC.prod hB).eventually_forall_of_forall_eventually hpoint
  filter_upwards [he] with p hp
  exact fun x hx y hy => hp (x, y) ⟨hx, hy⟩

omit [NormedSpace ℝ P] in
/-- A genuine image gap from the complement of an open source buffer keeps
all nearby partners of points in C in that buffer, including arbitrary source
points from a potentially critical core. -/
theorem eventually_full_fibre_mem {F : P × Circle → Plane} {p₀ : P}
    {C U : Set Circle} (hF : Continuous F) (hC : IsCompact C) (hU : IsOpen U)
    (havoid : Disjoint ((fun x => F (p₀, x)) '' C) ((fun x => F (p₀, x)) '' Uᶜ)) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ C, ∀ y, F (p, x) = F (p, y) → y ∈ U := by
  filter_upwards [eventually_image_avoidance hF hC hU.isClosed_compl.isCompact havoid]
    with p hp
  intro x hx y he
  by_contra hy
  exact hp x hx y hy he

omit [FiniteDimensional ℝ P]
namespace Tracking
variable {F : P × Circle → Plane} {p₀ : P} {K : Set Circle}

/-- Once an actual compact image gap excludes the critical source core,
the constructed labels classify complete fibres of the selected exterior C. -/
theorem eventually_exact_full_fibres (T : Tracking F p₀ K)
    (hF : Continuous F) {C U : Set Circle} (hC : IsCompact C) (hU : IsOpen U)
    (hUK : U ⊆ K)
    (havoid : Disjoint ((fun x => F (p₀, x)) '' C) ((fun x => F (p₀, x)) '' Uᶜ)) :
    ∀ᶠ p in 𝓝 p₀, p ∈ T.domain ∧ ∀ x ∈ C, ∀ y,
      (x ≠ y ∧ F (p, x) = F (p, y)) ↔
        ∃ c, x = T.node c p ∧ y = T.node c.swap p := by
  filter_upwards [T.open_domain.mem_nhds T.base_mem,
    eventually_full_fibre_mem hF hC hU havoid] with p hp hfibre
  refine ⟨hp, ?_⟩
  intro x hx y
  constructor
  · intro hxy
    exact T.capture p hp x (hUK (hfibre x hx x rfl))
      y (hUK (hfibre x hx y hxy.2)) hxy.1 hxy.2
  · rintro ⟨c, rfl, rfl⟩
    exact T.node_double p hp c

/-- A common open parameter domain for smooth exterior node tracking and
classification against the entire source Circle. -/
theorem exists_full_fibre_domain (T : Tracking F p₀ K)
    (hF : Continuous F) {C U : Set Circle} (hC : IsCompact C) (hU : IsOpen U)
    (hUK : U ⊆ K)
    (havoid : Disjoint ((fun x => F (p₀, x)) '' C) ((fun x => F (p₀, x)) '' Uᶜ)) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ T.domain ∧
      ∀ p ∈ V, ∀ x ∈ C, ∀ y,
        (x ≠ y ∧ F (p, x) = F (p, y)) ↔
          ∃ c, x = T.node c p ∧ y = T.node c.swap p := by
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp
    (T.eventually_exact_full_fibres hF hC hU hUK havoid)
  exact ⟨V, hV, hpV, fun p hp => (hVsub hp).1, fun p hp => (hVsub hp).2⟩
end Tracking

omit [FiniteDimensional ℝ P]
namespace Tracking
variable {F : P × Circle → Plane} {p₀ : P} {K : Set Circle}

/-- Actual tracked nodes remain outside a protected closed source core on a
common neighborhood, by finitely many labels and their proved continuity. -/
theorem eventually_nodes_avoid (T : Tracking F p₀ K) {B : Set Circle}
    (hB : IsClosed B) (hKB : Disjoint K B) :
    ∀ᶠ p in 𝓝 p₀, ∀ c, T.node c p ∉ B := by
  classical
  let : Fintype (DoubleLabel (fun x => F (p₀, x)) K) := T.labels_finite.fintype
  apply Filter.eventually_all.mpr
  intro c
  have hx : T.node c p₀ ∉ B := by
    rw [T.node_base]
    exact fun hb => Set.disjoint_left.mp hKB c.property.1.1 hb
  exact ((T.node_smooth c).continuousOn.continuousAt
    (T.open_domain.mem_nhds T.base_mem)).preimage_mem_nhds (hB.isOpen_compl.mem_nhds hx)
end Tracking
end KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorCrossingTracking







