import KnotHolonomy.ContractRevision20261029.ContinuousWeakSlice
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
A tangential weak exterior derivative commutes with restriction to a
normal slice when its coefficients and its weak curl are continuous.
The individual first derivatives need not be continuous, or even chosen
pointwise. This is the local C⁰ route needed by the original weak-curvature
equation at the codimension-two axis.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261029.ContinuousWeakCurlSlice

open KnotHolonomy.ContractRevision20261029.ContinuousWeakSlice

private theorem product_test_tangential_fderiv
    {n m : ℕ} (ψ : Coordinates n → ℝ) (φ : Coordinates m → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (p : Coordinates n × Coordinates m) (v : Coordinates m) :
    fderiv ℝ (fun q : Coordinates n × Coordinates m => ψ q.1 * φ q.2) p (0, v) =
      ψ p.1 * fderiv ℝ φ p.2 v := by
  have hp := ((hψ.differentiable (by simp)).differentiableAt.comp p differentiableAt_fst)
  have hq := ((hφ.differentiable (by simp)).differentiableAt.comp p differentiableAt_snd)
  change DifferentiableAt ℝ (fun q : Coordinates n × Coordinates m => ψ q.1) p at hp
  change DifferentiableAt ℝ (fun q : Coordinates n × Coordinates m => φ q.2) p at hq
  rw [fderiv_fun_mul hp hq]
  have hdf : fderiv ℝ (fun q : Coordinates n × Coordinates m => ψ q.1) p =
      (fderiv ℝ ψ p.1).comp (ContinuousLinearMap.fst ℝ (Coordinates n) (Coordinates m)) := by
    exact ((hψ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp p
      hasFDerivAt_fst).fderiv
  have hdg : fderiv ℝ (fun q : Coordinates n × Coordinates m => φ q.2) p =
      (fderiv ℝ φ p.2).comp (ContinuousLinearMap.snd ℝ (Coordinates n) (Coordinates m)) := by
    exact ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp p
      hasFDerivAt_snd).fderiv
  rw [hdf, hdg]
  simp

/-- Restrict a scalar weak curl to EVERY normal slice. In the physical
application `a` and `b` are the same continuous connection coefficients
and `c` is the continuous curvature polynomial after its known lower
order terms are removed. The hypothesis is the ambient weak equation,
not the desired axis equation or any new regularity hypothesis.
-/
theorem tangential_weak_curl_restrict
    {n m : ℕ} (V : Set (Coordinates n)) (hV : IsOpen V)
    (a b c : Coordinates n × Coordinates m → ℝ)
    (ha : ContinuousOn a (V ×ˢ univ))
    (hb : ContinuousOn b (V ×ˢ univ))
    (hc : ContinuousOn c (V ×ˢ univ))
    (v w : Coordinates m)
    (hweak : ∀ η : Coordinates n × Coordinates m → ℝ,
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V ×ˢ univ →
      (∫ p : Coordinates n × Coordinates m,
        c p * η p + b p * fderiv ℝ η p (0, v) - a p * fderiv ℝ η p (0, w)) = 0)
    (φ : Coordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφsupport : HasCompactSupport φ)
    (z : Coordinates n) (hz : z ∈ V) :
    (∫ t : Coordinates m, c (z, t) * φ t +
      b (z, t) * fderiv ℝ φ t v - a (z, t) * fderiv ℝ φ t w) = 0 := by
  let R : Coordinates n → Coordinates m → ℝ := fun z t =>
    c (z, t) * φ t + b (z, t) * fderiv ℝ φ t v - a (z, t) * fderiv ℝ φ t w
  have hv : Continuous (fun p : Coordinates n × Coordinates m => fderiv ℝ φ p.2 v) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const
  have hw : Continuous (fun p : Coordinates n × Coordinates m => fderiv ℝ φ p.2 w) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const
  have hR : ContinuousOn (Function.uncurry R) (V ×ˢ univ) :=
    ((hc.mul (hφ.continuous.comp continuous_snd).continuousOn).add
      (hb.mul hv.continuousOn)).sub (ha.mul hw.continuousOn)
  apply integral_slice_eq_zero_of_local_product_tests V hV R hR
    (tsupport φ) hφsupport.isCompact ?_ ?_ z hz
  · intro z hz t ht
    have hzero := image_eq_zero_of_notMem_tsupport ht
    have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) ht
    simp [R, hzero, hd]
  · intro ψ hψ hψsupport hψV
    let η : Coordinates n × Coordinates m → ℝ := fun p => ψ p.1 * φ p.2
    have hη : ContDiff ℝ ∞ η := (hψ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
    have hηsupport : tsupport η ⊆ tsupport ψ ×ˢ tsupport φ := by
      apply closure_minimal ?_ ((isClosed_tsupport ψ).prod (isClosed_tsupport φ))
      intro p hp
      exact ⟨subset_tsupport ψ (fun h => hp (by simp [η, h])),
        subset_tsupport φ (fun h => hp (by simp [η, h]))⟩
    have hηcompact : HasCompactSupport η :=
      (hψsupport.isCompact.prod hφsupport.isCompact).of_isClosed_subset
        (isClosed_tsupport η) hηsupport
    have hηV : tsupport η ⊆ V ×ˢ univ :=
      fun p hp => ⟨hψV (hηsupport hp).1, mem_univ _⟩
    calc
      (∫ p : Coordinates n × Coordinates m, ψ p.1 * R p.1 p.2) =
          ∫ p : Coordinates n × Coordinates m,
            c p * η p + b p * fderiv ℝ η p (0, v) - a p * fderiv ℝ η p (0, w) := by
        apply integral_congr_ae
        filter_upwards with p
        rw [product_test_tangential_fderiv ψ φ hψ hφ p v,
          product_test_tangential_fderiv ψ φ hψ hφ p w]
        dsimp [R, η]
        ring
      _ = 0 := hweak η hη hηcompact hηV

#print axioms tangential_weak_curl_restrict

/-- The local form for an arbitrary open ambient chart. A compact
tangential test contained in one slice has a normal neighbourhood on
which its support remains in the chart. No product-chart hypothesis is
required of the original geometry. -/
theorem tangential_weak_curl_restrict_open
    {n m : ℕ} (U : Set (Coordinates n × Coordinates m)) (hU : IsOpen U)
    (a b c : Coordinates n × Coordinates m → ℝ)
    (ha : ContinuousOn a U) (hb : ContinuousOn b U) (hc : ContinuousOn c U)
    (v w : Coordinates m)
    (hweak : ∀ η : Coordinates n × Coordinates m → ℝ,
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
      (∫ p : Coordinates n × Coordinates m,
        c p * η p + b p * fderiv ℝ η p (0, v) - a p * fderiv ℝ η p (0, w)) = 0)
    (φ : Coordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφsupport : HasCompactSupport φ)
    (z : Coordinates n) (hsub : ∀ t ∈ tsupport φ, (z,t) ∈ U) :
    (∫ t : Coordinates m, c (z, t) * φ t +
      b (z, t) * fderiv ℝ φ t v - a (z, t) * fderiv ℝ φ t w) = 0 := by
  have htube : ∀ᶠ z' in 𝓝 z, ∀ t ∈ tsupport φ, (z',t) ∈ U :=
    hφsupport.isCompact.eventually_forall_of_forall_eventually
      (fun t ht => hU.mem_nhds (hsub t ht))
  obtain ⟨V,hVsub,hV,hz⟩ := mem_nhds_iff.mp htube
  let R : Coordinates n → Coordinates m → ℝ := fun z t =>
    c (z, t) * φ t + b (z, t) * fderiv ℝ φ t v - a (z, t) * fderiv ℝ φ t w
  have hzero (z' : Coordinates n) (t : Coordinates m) (ht : t ∉ tsupport φ) :
      R z' t = 0 := by
    simp [R, image_eq_zero_of_notMem_tsupport ht,
      fderiv_of_notMem_tsupport (𝕜 := ℝ) ht]
  have hv : Continuous (fun p : Coordinates n × Coordinates m => fderiv ℝ φ p.2 v) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const
  have hw : Continuous (fun p : Coordinates n × Coordinates m => fderiv ℝ φ p.2 w) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const
  have hR : ContinuousOn (Function.uncurry R) (V ×ˢ univ) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    by_cases ht : p.2 ∈ tsupport φ
    · have hpU : p ∈ U := hVsub hp.1 p.2 ht
      have hau := (ha p hpU).continuousAt (hU.mem_nhds hpU)
      have hbu := (hb p hpU).continuousAt (hU.mem_nhds hpU)
      have hcu := (hc p hpU).continuousAt (hU.mem_nhds hpU)
      exact ((hcu.mul (hφ.continuous.comp continuous_snd).continuousAt).add
        (hbu.mul hv.continuousAt)).sub (hau.mul hw.continuousAt)
    · have hn : ∀ᶠ q : Coordinates n × Coordinates m in 𝓝 p,
          q.2 ∉ tsupport φ :=
        continuous_snd.continuousAt.eventually
          ((isClosed_tsupport φ).isOpen_compl.mem_nhds ht)
      have hloc : Function.uncurry R =ᶠ[𝓝 p] (fun _ => 0) := by
        filter_upwards [hn] with q hq
        exact hzero q.1 q.2 hq
      exact hloc.continuousAt
  apply integral_slice_eq_zero_of_local_product_tests V hV R hR
    (tsupport φ) hφsupport.isCompact (fun z' _ t ht => hzero z' t ht) ?_ z hz
  intro ψ hψ hψsupport hψV
  let η : Coordinates n × Coordinates m → ℝ := fun p => ψ p.1 * φ p.2
  have hη : ContDiff ℝ ∞ η := (hψ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
  have hηsupport : tsupport η ⊆ tsupport ψ ×ˢ tsupport φ := by
    apply closure_minimal ?_ ((isClosed_tsupport ψ).prod (isClosed_tsupport φ))
    intro p hp
    exact ⟨subset_tsupport ψ (fun h => hp (by simp [η, h])),
      subset_tsupport φ (fun h => hp (by simp [η, h]))⟩
  have hηcompact : HasCompactSupport η :=
    (hψsupport.isCompact.prod hφsupport.isCompact).of_isClosed_subset
      (isClosed_tsupport η) hηsupport
  have hηU : tsupport η ⊆ U :=
    fun p hp => hVsub (hψV (hηsupport hp).1) p.2 (hηsupport hp).2
  calc
    (∫ p : Coordinates n × Coordinates m, ψ p.1 * R p.1 p.2) =
        ∫ p : Coordinates n × Coordinates m,
          c p * η p + b p * fderiv ℝ η p (0, v) - a p * fderiv ℝ η p (0, w) := by
      apply integral_congr_ae
      filter_upwards with p
      rw [product_test_tangential_fderiv ψ φ hψ hφ p v,
        product_test_tangential_fderiv ψ φ hψ hφ p w]
      dsimp [R, η]
      ring
    _ = 0 := hweak η hη hηcompact hηU

#print axioms tangential_weak_curl_restrict_open

end KnotHolonomy.ContractRevision20261029.ContinuousWeakCurlSlice
end
