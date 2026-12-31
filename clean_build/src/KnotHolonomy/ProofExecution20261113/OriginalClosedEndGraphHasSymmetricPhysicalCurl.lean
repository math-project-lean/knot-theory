import KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreHasBoundedPhysicalValues
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothAxialCutPreservesTheFullCrossIntegral
import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen
import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import Mathlib.Tactic.FinCases

noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreHasBoundedPhysicalValues
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
  (Axial)
open KnotHolonomy.ProofExecution20261113.OriginalOneSmoothAxialCutPreservesTheFullCrossIntegral
  (one_smooth_axial_cut_preserves_the_full_cross_integral)
open KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarGraphHasItsActualCompactCurlGreen
  (the_same_original_end_closed_scalar_graph_has_its_actual_compact_curl_green)
open KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing
  (the_original_end_bounded_scalar_curl_has_its_actual_axis_green_pairing)
open KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
  (the_original_end_scalar_one_form_graph_has_its_actual_linear_core)

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedEndGraphHasSymmetricPhysicalCurl

private def curlVector (J : JetRow) : ValueRow :=
  WithLp.toLp 2 (![J (1,2) - J (2,1), J (2,0) - J (0,2),
    J (0,1) - J (1,0)] : Fin 3 → ℝ)

private theorem physical_pairing {P : Type} [MeasurableSpace P] {μ : Measure P}
    (u v : Lp ValueRow 2 μ) (f g : P → ValueRow)
    (hu : (u : P → ValueRow) =ᵐ[μ] f) (hv : (v : P → ValueRow) =ᵐ[μ] g) :
    inner ℝ u v = ∫ q, inner ℝ (f q) (g q) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with q hq hq'
  rw [hq, hq']

private theorem symmetric_of_dense_core {D X H : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : D → X) (hd : DenseRange j) (R C : X →L[ℝ] H)
    (h : ∀ a b : D, inner ℝ (R (j a)) (C (j b)) = inner ℝ (R (j b)) (C (j a))) :
    ∀ x y : X, inner ℝ (R x) (C y) = inner ℝ (R y) (C x) := by
  have hleft : Continuous (fun z : X × X => inner ℝ (R z.1) (C z.2)) :=
    (R.continuous.comp continuous_fst).inner (C.continuous.comp continuous_snd)
  have hright : Continuous (fun z : X × X => inner ℝ (R z.2) (C z.1)) :=
    (R.continuous.comp continuous_snd).inner (C.continuous.comp continuous_fst)
  exact isClosed_property2 (p := fun x y => inner ℝ (R x) (C y) = inner ℝ (R y) (C x))
    hd (isClosed_eq hleft hright) h

private theorem graph_operators :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let X := ↥(closedGraph K n hn)
    let H := Lp (EuclideanSpace ℝ (Fin 3)) 2 (patchedConeMeasure K (n : ℝ))
    ∃ R C : X →L[ℝ] H,
      (∀ x : X, R x = (WithLp.ofLp x.val).1) ∧
      (∀ x : X, ∀ᵐ q ∂(patchedConeMeasure K (n : ℝ)), ∀ i : Fin 3,
        let J := (WithLp.ofLp x.val).2 q
        C x q i = (![J (1,2) - J (2,1), J (2,0) - J (0,2),
          J (0,1) - J (1,0)] : Fin 3 → ℝ) i) ∧
      ∀ x y : X, inner ℝ (R x) (C y) = inner ℝ (R y) (C x) := by
  intro K n hnpos hn X H
  let μ := patchedConeMeasure K (n : ℝ)
  let V := Lp JetRow 2 μ
  let j := fun a : Core K n hn => (⟨graphRead K n hn a,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)⟩ : X)
  have hd : DenseRange j :=
    (the_original_end_scalar_one_form_graph_has_its_actual_linear_core K n hnpos hn).2.2.2.2.1
  obtain ⟨Q, hrows, _⟩ :=
    the_same_original_end_closed_scalar_graph_has_its_actual_compact_curl_green K n hnpos hn
  let R : X →L[ℝ] H := (WithLp.fstL 2 ℝ H V).comp (closedGraph K n hn).subtypeL
  let C : X →L[ℝ] H := (WithLp.fstL 2 ℝ H (Lp ℝ 2 μ)).comp Q
  have hcurl (x : X) : ∀ᵐ q ∂μ, C x q = curlVector ((WithLp.ofLp x.val).2 q) := by
    filter_upwards [hrows x] with q hq
    apply PiLp.ext
    intro i
    exact hq.1 i
  refine ⟨R, C, fun _ => rfl, ?_, ?_⟩
  · intro x
    filter_upwards [hcurl x] with q hq
    intro i
    exact congrArg (fun v : ValueRow => v i) hq
  let rot (a : Core K n hn) (q : Complement K) := curlVector (jetRead K n hn a.val q)
  have hvalue (a : Core K n hn) :
      (R (j a) : Complement K → ValueRow) =ᵐ[μ] valueRead K n a.val :=
    a.property.2.2.1.coeFn_toLp
  have hrot (a : Core K n hn) :
      (C (j a) : Complement K → ValueRow) =ᵐ[μ] rot a := by
    have hjet : ∀ᵐ q ∂μ, (WithLp.ofLp (j a).val).2 q = jetRead K n hn a.val q :=
      a.property.2.2.2.coeFn_toLp
    filter_upwards [hcurl (j a), hjet] with q hc hj
    exact hc.trans (congrArg curlVector hj)
  have hmem (a : Core K n hn) : MemLp (rot a) 2 μ := (Lp.memLp (C (j a))).ae_eq (hrot a)
  have hpair (a b : Core K n hn) :
      inner ℝ (R (j a)) (C (j b)) =
        ∫ q, inner ℝ (valueRead K n a.val q) (rot b q) ∂μ :=
    physical_pairing _ _ _ _ (hvalue a) (hrot b)
  apply symmetric_of_dense_core j hd R C
  intro a b
  obtain ⟨A, hA, hbound⟩ := end_graph_core_has_bounded_physical_values K n hnpos hn a
  rw [hpair a b, hpair b a]
  exact (the_original_end_bounded_scalar_curl_has_its_actual_axis_green_pairing K n hnpos hn
    a.val b.val a.property.1 b.property.1 a.property.2.2.1 b.property.2.2.1
    (hmem a) (hmem b) A hA hbound).2.2

theorem closed_end_graph_has_symmetric_physical_curl :
  ∀ lo hi : ℝ, 1 < lo → lo < hi → ∃ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≤ lo, χ t = 0 ∧ χ' t = 0) ∧
    (∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) ∧
    ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let X := ↥(closedGraph K n hn)
    let H := Lp (EuclideanSpace ℝ (Fin 3)) 2 (patchedConeMeasure K (n : ℝ))
    ∃ R C : X →L[ℝ] H,
      (∀ x : X, R x = (WithLp.ofLp x.val).1) ∧
      (∀ x : X, ∀ᵐ q ∂(patchedConeMeasure K (n : ℝ)), ∀ i : Fin 3,
        let J := (WithLp.ofLp x.val).2 q
        C x q i = (![J (1,2) - J (2,1), J (2,0) - J (0,2),
          J (0,1) - J (1,0)] : Fin 3 → ℝ) i) ∧
      (∀ x y : X, inner ℝ (R x) (C y) = inner ℝ (R y) (C x)) ∧
    ∀ σ : ℝ, σ ^ 2 = 1 → ∀ a β : ℝ → X,
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂(patchedConeMeasure K (n : ℝ)),
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = R (a t) q 0 ∧
      J (2,0) - J (0,2) = R (a t) q 1 ∧
      J (0,1) - J (1,0) = R (a t) q 2) →
    let c := fun t => 1 - χ t
    let old := fun t => 2 * ‖R (a t)‖ ^ 2
    let fresh := fun t => 2 * inner ℝ
      (c t • R (a t) - (σ * χ' t) • R (β t)) (c t • R (a t))
    let E := fun t => σ * inner ℝ (R (β t)) (C (β t))
    let boundary := fun t => χ t * (2 - χ t) * E t
    Integrable old Axial ∧ Integrable fresh Axial ∧
    (∀ T ≥ (1 : ℝ), (∫ t in Ioc 1 T, old t - fresh t ∂Axial) = boundary T) ∧
    (∀ T ≥ hi, (∫ t in Ioc 1 T, fresh t ∂Axial) = ∫ t, old t ∂Axial) ∧
    (∫ t, fresh t ∂Axial) = ∫ t, old t ∂Axial := by
  intro lo hi hlo hlt
  obtain ⟨χ, χ', hs, hd, hc, hrange, hleft, hright, hcut⟩ :=
    one_smooth_axial_cut_preserves_the_full_cross_integral.{0} lo hi hlo hlt
  refine ⟨χ, χ', hs, hd, hc, hrange, hleft, hright, ?_⟩
  intro K n hnpos hn X H
  have hclosed : IsClosed (closedGraph K n hn : Set (GraphSpace K n)) := by
    unfold closedGraph
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  let : CompleteSpace X := hclosed.completeSpace_coe
  obtain ⟨R, C, hR, hC, hsym⟩ := graph_operators K n hnpos hn
  refine ⟨R, C, hR, hC, hsym, ?_⟩
  intro σ hσ a β ha hβ hstep hrows
  have hgraph : ∀ᵐ t ∂Axial, C (β t) = R (a t) := by
    filter_upwards [hrows] with t ht
    apply Lp.ext
    filter_upwards [hC (β t), ht] with q hq hj
    apply PiLp.ext
    intro i
    fin_cases i
    · exact (hq 0).trans hj.1
    · exact (hq 1).trans hj.2.1
    · exact (hq 2).trans hj.2.2
  exact hcut R C hsym σ hσ a β ha hβ hstep hgraph

private theorem checkedExpected :
  ∀ lo hi : ℝ, 1 < lo → lo < hi → ∃ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≤ lo, χ t = 0 ∧ χ' t = 0) ∧
    (∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) ∧
    ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let X := ↥(closedGraph K n hn)
    let H := Lp (EuclideanSpace ℝ (Fin 3)) 2 (patchedConeMeasure K (n : ℝ))
    ∃ R C : X →L[ℝ] H,
      (∀ x : X, R x = (WithLp.ofLp x.val).1) ∧
      (∀ x : X, ∀ᵐ q ∂(patchedConeMeasure K (n : ℝ)), ∀ i : Fin 3,
        let J := (WithLp.ofLp x.val).2 q
        C x q i = (![J (1,2) - J (2,1), J (2,0) - J (0,2),
          J (0,1) - J (1,0)] : Fin 3 → ℝ) i) ∧
      (∀ x y : X, inner ℝ (R x) (C y) = inner ℝ (R y) (C x)) ∧
    ∀ σ : ℝ, σ ^ 2 = 1 → ∀ a β : ℝ → X,
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂(patchedConeMeasure K (n : ℝ)),
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = R (a t) q 0 ∧
      J (2,0) - J (0,2) = R (a t) q 1 ∧
      J (0,1) - J (1,0) = R (a t) q 2) →
    let c := fun t => 1 - χ t
    let old := fun t => 2 * ‖R (a t)‖ ^ 2
    let fresh := fun t => 2 * inner ℝ
      (c t • R (a t) - (σ * χ' t) • R (β t)) (c t • R (a t))
    let E := fun t => σ * inner ℝ (R (β t)) (C (β t))
    let boundary := fun t => χ t * (2 - χ t) * E t
    Integrable old Axial ∧ Integrable fresh Axial ∧
    (∀ T ≥ (1 : ℝ), (∫ t in Ioc 1 T, old t - fresh t ∂Axial) = boundary T) ∧
    (∀ T ≥ hi, (∫ t in Ioc 1 T, fresh t ∂Axial) = ∫ t, old t ∂Axial) ∧
    (∫ t, fresh t ∂Axial) = ∫ t, old t ∂Axial := closed_end_graph_has_symmetric_physical_curl

end KnotHolonomy.ProofExecution20261113.OriginalClosedEndGraphHasSymmetricPhysicalCurl
