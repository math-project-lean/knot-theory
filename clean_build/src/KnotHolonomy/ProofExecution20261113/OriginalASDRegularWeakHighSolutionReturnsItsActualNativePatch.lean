import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSmoothCompactFunctionHasItsAllOrderNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch

universe u



set_option maxHeartbeats 650000

private theorem smooth_cutoff_product
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W Q : Set V} {χ weight : V → ℝ}
    (hW : IsOpen W) (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hχ : ContDiff ℝ ∞ χ) (hχQ : tsupport χ ⊆ Q)
    (hweight : ContDiffOn ℝ ∞ weight W) :
    ContDiff ℝ ∞ (fun z => χ z * weight z) ∧
      tsupport (fun z => χ z * weight z) ⊆ Q := by
  have hzero (z : V) (hz : z ∉ Q) : χ z = 0 := by
    by_contra h
    exact hz (hχQ (subset_closure h))
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ W
    · exact hχ.contDiffAt.mul (hweight.contDiffAt (hW.mem_nhds hz))
    · have hzQ : z ∉ Q := fun h => hz (hQW h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds hzQ] with x hx
      simp [hzero x hx]
  · apply closure_minimal _ hQ.isClosed
    intro z hz
    by_contra hzQ
    exact hz (by simp [hzero z hzQ])

private theorem bounded_limit_of_jet_approximation
    {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E] [NormedAddCommGroup F]
    {k : ℕ} (x : ℕ → E) (y : ℕ → (j : Fin (k + 1)) → (Fin j.val → Fin 4) → F)
    (b : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → F) {C : ℝ} (hC : 0 ≤ C)
    (hy : ∀ j i, Tendsto (fun n => y n j i) atTop (𝓝 (b j i)))
    (hbound : ∀ n, ‖x n‖ ≤ C * ∑ j, ∑ i, ‖y n j i‖)
    (hdiff : ∀ m n, ‖x m - x n‖ ≤ C * ∑ j, ∑ i, ‖y m j i - y n j i‖) :
    ∃ out, Tendsto x atTop (𝓝 out) ∧ ‖out‖ ≤ C * ∑ j, ∑ i, ‖b j i‖ := by
  classical
  let error (n : ℕ) := ∑ j, ∑ i, ‖y n j i - b j i‖
  have hterm (j : Fin (k + 1)) (i : Fin j.val → Fin 4) :
      Tendsto (fun n => ‖y n j i - b j i‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using ((hy j i).sub (tendsto_const_nhds (x := b j i))).norm
  have herror : Tendsto (fun n => C * error n) atTop (𝓝 0) := by
    simpa only [error, Finset.sum_const_zero, mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_finsetSum Finset.univ fun j _ =>
        tendsto_finsetSum Finset.univ fun i _ => hterm j i)
  have hcauchy : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (herror.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hm' : C * error m < ε / 2 := hN m hm
    have hn' : C * error n < ε / 2 := hN n hn
    have hsum : (∑ j, ∑ i, ‖y m j i - y n j i‖) ≤ error m + error n := by
      simp only [error, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
        simpa only [dist_eq_norm] using dist_triangle_right (y m j i) (y n j i) (b j i)
    calc
      dist (x m) (x n) = ‖x m - x n‖ := dist_eq_norm _ _
      _ ≤ C * ∑ j, ∑ i, ‖y m j i - y n j i‖ := hdiff m n
      _ ≤ C * (error m + error n) := mul_le_mul_of_nonneg_left hsum hC
      _ < ε := by rw [mul_add]; linarith
  obtain ⟨out, hout⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨out, hout, le_of_tendsto_of_tendsto hout.norm ?_ (Eventually.of_forall hbound)⟩
  exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_finsetSum Finset.univ fun i _ => (hy j i).norm)



private abbrev Coordinate := EuclideanSpace ℝ (Fin 4)

private abbrev Colour (r : ℕ) := EuclideanSpace ℝ (Fin r)

private def direction (i : Fin 4) : Coordinate := EuclideanSpace.single i 1

private def directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : Coordinate → F) (z : Coordinate) : F :=
  fderiv ℝ f z (direction i)

private def ordered {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List (Fin 4)) (f : Coordinate → F) : Coordinate → F :=
  word.foldr directional f

private def weakJets {r : ℕ} (O : Set Coordinate) (k : ℕ)
    (jets : List (Fin 4) → Lp (Colour r) 2 (volume.restrict O)) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
    ∀ v : Coordinate → Colour r, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
      (∫ z : Coordinate, inner ℝ (jets (i :: word) z) (v z) ∂(volume.restrict O)) =
        -(∫ z : Coordinate, inner ℝ (jets word z) (directional i v z) ∂(volume.restrict O))

private def slotCount (k : ℕ) : ℝ :=
  ∑ j : Fin (k + 1), ∑ _ : Fin j.val → Fin 4, (1 : ℝ)

private theorem slotCount_nonneg (k : ℕ) : 0 ≤ slotCount k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one

private theorem sum_slot_bounds {k : ℕ}
    {a : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → ℝ} {b : ℝ}
    (h : ∀ j i, a j i ≤ b) : (∑ j, ∑ i, a j i) ≤ slotCount k * b := by
  simp only [slotCount, Finset.sum_mul, one_mul]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h j i

private theorem approximate_weighted_jets (r k : ℕ) {radius : ℝ} (hr : 0 < radius)
    (hbox : Metric.closedBall (0 : Coordinate) radius ⊆
      {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    {Q : Set Coordinate} (hQ : IsCompact Q) (hQW : Q ⊆ Metric.ball 0 radius)
    {weight : Coordinate → ℝ} (hsmooth : ContDiff ℝ ∞ weight)
    (hsupport : tsupport weight ⊆ Q) :
    let W := Metric.ball (0 : Coordinate) radius
    let flat := (volume : Measure Coordinate).restrict W
    ∃ Q' : Set Coordinate, IsCompact Q' ∧ Q ⊆ Q' ∧ Q' ⊆ W ∧
      ∃ C > (0 : ℝ), ∀ jets : List (Fin 4) → Lp (Colour r) 2 flat, weakJets W k jets →
        ∃ (smooth : ℕ → Coordinate → Colour r)
          (approx : List (Fin 4) → ℕ → Lp (Colour r) 2 flat)
          (lim : List (Fin 4) → Lp (Colour r) 2 flat),
          (∀ n, ContDiff ℝ ∞ (smooth n) ∧ HasCompactSupport (smooth n) ∧ tsupport (smooth n) ⊆ Q') ∧
          (∀ word : List (Fin 4), word.length ≤ k →
            (∀ n, (fun z : Coordinate => approx word n z) =ᵐ[flat] ordered word (smooth n)) ∧
            Tendsto (approx word) atTop (𝓝 (lim word))) ∧
          ((fun z : Coordinate => lim [] z) =ᵐ[flat] fun z => weight z • jets [] z) ∧
          (∀ j : Fin (k + 1), ∀ i : Fin j.val → Fin 4,
            ‖lim (List.ofFn i)‖ ≤ C * ∑ s : Fin (k + 1), ∑ a : Fin s.val → Fin 4,
              ‖jets (List.ofFn a)‖) := by
  classical
  intro W flat
  obtain ⟨Cmul, hCmul, hmul⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar.the_actual_local_scalar_multiplier_has_all_ordered_weak_jets_and_a_fixed_bound
        r Set.univ 0 radius isOpen_univ hr (subset_univ _) weight hsmooth.contDiffOn k
  obtain ⟨ξ, ψ, _, _, _, _, hψcompact, hψW, hξone, _, happrox⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore.the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
        r 0 radius hr hbox Q hQ hQW
  obtain ⟨Ccore, hCcore, hcore⟩ := happrox k
  let Q' := Q ∪ tsupport ψ
  let C := Ccore * (slotCount k * Cmul) + 1
  refine ⟨Q', hQ.union hψcompact, subset_union_left, union_subset hQW hψW, C, ?_, ?_⟩
  · have hc : 0 ≤ Ccore * (slotCount k * Cmul) :=
      mul_nonneg hCcore.le (mul_nonneg (slotCount_nonneg k) hCmul.le)
    dsimp [C]
    linarith
  intro jets hjets
  obtain ⟨weighted, hweighted, hweightedWeak, hweightedNorm⟩ := hmul jets hjets
  obtain ⟨lim, smooth, approx, hsmoothSeq, hslots, hlimNorm⟩ := hcore weighted hweightedWeak
  refine ⟨smooth, approx, lim, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hsmoothSeq n).1, (hsmoothSeq n).2.1,
      (hsmoothSeq n).2.2.trans subset_union_right⟩
  · intro word hw
    exact (hslots word hw).2.2.2
  · have hcut : (fun z : Coordinate => lim [] z) =ᵐ[flat] fun z => ξ z • weighted [] z := by
      simpa using (hslots [] (Nat.zero_le k)).1
    have hprod : (fun z : Coordinate => weighted [] z) =ᵐ[flat] fun z => weight z • jets [] z := by
      simpa using hweighted [] (Nat.zero_le k)
    filter_upwards [hcut, hprod] with z hz hz'
    rw [hz, hz']
    by_cases hzQ : z ∈ Q
    · have hξz : ξ z = 1 := (hξone z hzQ).eq_of_nhds
      rw [hξz, one_smul]
    · have hwz : weight z = 0 := by
        by_contra h
        exact hzQ (hsupport (subset_closure h))
      simp [hwz]
  · intro j i
    let jetNorm := ∑ s : Fin (k + 1), ∑ a : Fin s.val → Fin 4, ‖jets (List.ofFn a)‖
    have hjetNorm : 0 ≤ jetNorm :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hweightedSum : (∑ s : Fin (k + 1), ∑ a : Fin s.val → Fin 4,
        ‖weighted (List.ofFn a)‖) ≤ slotCount k * (Cmul * jetNorm) :=
      sum_slot_bounds fun s a => hweightedNorm s.val a (Nat.le_of_lt_succ s.isLt)
    calc
      ‖lim (List.ofFn i)‖ ≤ Ccore * ∑ s : Fin (k + 1), ∑ a : Fin s.val → Fin 4,
        ‖weighted (List.ofFn a)‖ := hlimNorm j.val i (Nat.le_of_lt_succ j.isLt)
      _ ≤ Ccore * (slotCount k * (Cmul * jetNorm)) :=
        mul_le_mul_of_nonneg_left hweightedSum hCcore.le
      _ = (Ccore * (slotCount k * Cmul)) * jetNorm := by ring
      _ ≤ C * jetNorm := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hjetNorm



private theorem ordered_contDiff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Coordinate → F} (hf : ContDiff ℝ ∞ f) (word : List (Fin 4)) :
    ContDiff ℝ ∞ (ordered word f) := by
  induction word with
  | nil => exact hf
  | cons i word ih =>
      change ContDiff ℝ ∞ (directional i (ordered word f))
      exact (ContinuousLinearMap.apply ℝ F (direction i)).contDiff.comp
        (ih.fderiv_right (by simp))

private theorem directional_support_subset
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : Coordinate → F) :
    tsupport (directional i f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro z hz
  by_contra h
  have hzero : f =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    by_contra hy'
    exact hy (subset_closure hy')
  have hderiv := hzero.fderiv_eq (𝕜 := ℝ)
  exact hz (by simp [directional, hderiv])

private theorem ordered_support_subset
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Coordinate → F) (word : List (Fin 4)) :
    tsupport (ordered word f) ⊆ tsupport f := by
  induction word with
  | nil => exact Subset.rfl
  | cons i w ih => exact (directional_support_subset i (ordered w f)).trans ih

private theorem ordered_sub
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Coordinate → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (word : List (Fin 4)) : ordered word (f - g) = ordered word f - ordered word g := by
  induction word with
  | nil => rfl
  | cons i w ih =>
      change directional i (ordered w (f - g)) = directional i (ordered w f) - directional i (ordered w g)
      rw [ih]
      funext z
      have h₁ := ((ordered_contDiff hf w).differentiable (by simp) z).hasFDerivAt
      have h₂ := ((ordered_contDiff hg w).differentiable (by simp) z).hasFDerivAt
      simp [directional, (h₁.sub h₂).fderiv]

private theorem ordered_comp_output
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Coordinate → F} (hf : ContDiff ℝ ∞ f) (R : F →L[ℝ] H)
    (word : List (Fin 4)) :
    ordered word (fun z => R (f z)) = fun z => R (ordered word f z) := by
  induction word with
  | nil => rfl
  | cons i w ih =>
      change directional i (ordered w (fun z => R (f z))) = fun z => R (directional i (ordered w f) z)
      rw [ih]
      funext z
      have h := ((ordered_contDiff hf w).differentiable (by simp) z).hasFDerivAt
      have hcomp : HasFDerivAt (fun z => R (ordered w f z)) (R.comp (fderiv ℝ (ordered w f) z)) z := R.hasFDerivAt.comp z h
      simp [directional, hcomp.fderiv]

private theorem supported_Lp_limit
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    {μ : Measure P} {Q : Set P} {f : ℕ → Lp F 2 μ} {lim : Lp F 2 μ}
    (h : Tendsto f atTop (𝓝 lim))
    (hQ : ∀ n, ∀ᵐ q ∂μ, q ∉ Q → f n q = 0) :
    ∀ᵐ q ∂μ, q ∉ Q → lim q = 0 := by
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [hs, ae_all_iff.2 hQ] with q hq hzero hqQ
  have ht : Tendsto (fun _ : ℕ => (0 : F)) atTop (𝓝 (lim q)) := by
    convert hq using 1
    funext n
    exact (hzero (s n) hqQ).symm
  exact tendsto_nhds_unique ht tendsto_const_nhds



private theorem continuous_inner_integrable {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : Coordinate → F} (hf : Continuous f) (hg : Continuous g) (hcf : HasCompactSupport f) :
    Integrable (fun z => inner ℝ (f z) (g z)) (volume : Measure Coordinate) :=
  (hf.inner hg).integrable_of_hasCompactSupport <| hcf.mono fun z hz => by
    by_contra h
    exact hz (by simp [Function.notMem_support.mp h])

private theorem ordered_memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Coordinate → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (word : List (Fin 4)) (O : Set Coordinate) :
    MemLp (ordered word f) 2 (volume.restrict O) :=
  ((ordered_contDiff hf word).continuous.memLp_of_hasCompactSupport
    (hc.of_isClosed_subset isClosed_closure (ordered_support_subset f word)) :
    MemLp (ordered word f) 2 volume).mono_measure Measure.restrict_le_self

private theorem smooth_has_weak_jets {r k : ℕ}
    {f : Coordinate → Colour r} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {O : Set Coordinate} (jets : List (Fin 4) → Lp (Colour r) 2 (volume.restrict O))
    (hjets : ∀ word : List (Fin 4), word.length ≤ k →
      (fun z : Coordinate => jets word z) =ᵐ[volume.restrict O] ordered word f) :
    weakJets O k jets := by
  intro word i hw v hv
  have hword := ordered_contDiff hf word
  have hcons := ordered_contDiff hf (i :: word)
  have hcword : HasCompactSupport (ordered word f) :=
    hc.of_isClosed_subset isClosed_closure (ordered_support_subset f word)
  have hccons : HasCompactSupport (ordered (i :: word) f) :=
    hc.of_isClosed_subset isClosed_closure (ordered_support_subset f (i :: word))
  have hδv : ContDiff ℝ ∞ (directional i v) := ordered_contDiff hv.1 [i]
  have hVzero (z : Coordinate) (hz : z ∉ O) : v z = 0 := by
    by_contra h
    exact hz (hv.2.2 (subset_closure h))
  have hδzero (z : Coordinate) (hz : z ∉ O) : directional i v z = 0 := by
    by_contra h
    exact hz (hv.2.2 (directional_support_subset i v (subset_closure h)))
  have hleft := hjets (i :: word) (by simpa using hw)
  have hright := hjets word (Nat.le_of_lt hw)
  have hleftAE := hleft.mono (fun z hz => congrArg (fun x => inner ℝ x (v z)) hz)
  have hrightAE := hright.mono (fun z hz => congrArg (fun x => inner ℝ x (directional i v z)) hz)
  rw [integral_congr_ae hleftAE, integral_congr_ae hrightAE]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hVzero z hz, inner_zero_right]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hδzero z hz, inner_zero_right])]
  have hparts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := direction i)
    (continuous_inner_integrable hcons.continuous hv.1.continuous hccons)
    (continuous_inner_integrable hword.continuous hδv.continuous hcword)
    (continuous_inner_integrable hword.continuous hv.1.continuous hcword)
    (fun z _ => hword.differentiable (by simp) z)
    (fun z _ => hv.1.differentiable (by simp) z)
  change (∫ z : Coordinate, inner ℝ (ordered word f z) (directional i v z)) =
    -(∫ z : Coordinate, inner ℝ (ordered (i :: word) f z) (v z)) at hparts
  rw [hparts, neg_neg]

private noncomputable def restrictLp {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure P} (hν : ν ≤ μ) : Lp F 2 μ →L[ℝ] Lp F 2 ν := by
  let toRestrict (f : Lp F 2 μ) := ((Lp.memLp f).mono_measure hν).toLp (fun q => f q)
  have hread (f : Lp F 2 μ) : (fun q => toRestrict f q) =ᵐ[ν] (fun q => f q) :=
    MemLp.coeFn_toLp _
  let res : Lp F 2 μ →ₗ[ℝ] Lp F 2 ν :=
    { toFun := toRestrict
      map_add' := by
        intro f g
        apply Lp.ext
        have h := (Measure.absolutelyContinuous_of_le hν).ae_le (Lp.coeFn_add f g)
        filter_upwards [hread (f + g), hread f, hread g, Lp.coeFn_add (toRestrict f) (toRestrict g), h]
          with q hfg hf hg hsum hsum'
        refine hfg.trans (hsum'.trans (Eq.trans ?_ hsum.symm))
        change f q + g q = toRestrict f q + toRestrict g q
        rw [hf, hg]
      map_smul' := by
        intro a f
        apply Lp.ext
        have h := (Measure.absolutelyContinuous_of_le hν).ae_le (Lp.coeFn_smul a f)
        filter_upwards [hread (a • f), hread f, Lp.coeFn_smul a (toRestrict f), h]
          with q haf hf hsmul hsmul'
        change toRestrict (a • f) q = (a • toRestrict f) q
        refine haf.trans (hsmul'.trans (Eq.trans ?_ hsmul.symm))
        change a • f q = a • toRestrict f q
        rw [hf] }
  exact res.mkContinuous 1 (fun f => by
    change ‖toRestrict f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure (fun q => f q) hν))

private theorem restrictLp_read {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure P} (hν : ν ≤ μ) (f : Lp F 2 μ) :
    (fun q => restrictLp hν f q) =ᵐ[ν] (fun q => f q) :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure hν)

private theorem restrictLp_norm {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure P} (hν : ν ≤ μ) (f : Lp F 2 μ) :
    ‖restrictLp hν f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure hν).toLp (fun q => f q)‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure (fun q => f q) hν)




private theorem affine_chart_measure
    (x₀ : Coordinate) (L : Coordinate ≃L[ℝ] Coordinate)
    {W Q : Set Coordinate} (hW : IsOpen W) (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hjac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hmap : Measure.map (fun z => x₀ + L z) volume =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • (volume : Measure Coordinate)) :
    let coord := fun z : Coordinate => x₀ + L z
    let back := fun z : Coordinate => L.symm (z - x₀)
    let Qx := coord '' Q
    let μx := (volume : Measure Coordinate).restrict Qx
    let O := coord '' W
    IsOpen O ∧ coord ⁻¹' O = W ∧ IsCompact Qx ∧ μx ≤ volume.restrict O ∧
      ∀ p : Coordinate → Prop, (∀ᵐ z ∂(volume.restrict W), p z) →
        ∀ᵐ z ∂(volume.restrict O), p (back z) := by
  classical
  intro coord back Qx μx
  let vol : Measure Coordinate := volume
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  intro O
  have hc : Continuous coord := continuous_const.add L.continuous
  have hb : Continuous back := L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hbc (z : Coordinate) : back (coord z) = z := by simp [back, coord]
  have hcb (z : Coordinate) : coord (back z) = z := by simp [back, coord]
  have hOeq : back ⁻¹' W = O := by
    ext z
    constructor
    · intro hz
      exact ⟨back z, hz, hcb z⟩
    · rintro ⟨w, hw, rfl⟩
      simpa only [Set.mem_preimage, hbc] using hw
  have hO : IsOpen O := hOeq ▸ hW.preimage hb
  have hPre : coord ⁻¹' O = W := by
    ext z
    change coord z ∈ O ↔ z ∈ W
    rw [← hOeq, Set.mem_preimage, hbc]
  have hQx : IsCompact Qx := hQ.image hc
  have hQxO : Qx ⊆ O := image_mono hQW
  have hμx : μx ≤ vol.restrict O := Measure.restrict_mono hQxO le_rfl
  have hInvScaled : ENNReal.ofReal jac⁻¹ • Measure.map back vol = vol := by
    rw [← Measure.map_smul, ← hmap, Measure.map_map hb.measurable hc.measurable]
    · exact Measure.map_congr (Eventually.of_forall hbc) |>.trans Measure.map_id
    · exact hb.measurable.aemeasurable
  have hInvAC : Measure.map back vol ≪ vol := by
    intro t ht
    have h := congrArg (fun m : Measure Coordinate => m t) hInvScaled
    have h' : ENNReal.ofReal jac⁻¹ * (Measure.map back vol) t = 0 := by
      simpa [Measure.smul_apply, smul_eq_mul, ht] using h
    have hpos : 0 < ENNReal.ofReal jac⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hjac)
    exact (mul_eq_zero.mp h').resolve_left hpos.ne'
  have hmapO : Measure.map back (vol.restrict O) = (Measure.map back vol).restrict W := by
    ext s hs
    rw [Measure.map_apply hb.measurable hs, Measure.restrict_apply (hb.measurable hs),
      Measure.restrict_apply hs, Measure.map_apply hb.measurable (hs.inter hW.measurableSet),
      Set.preimage_inter, hOeq]
  have back_ae {p : Coordinate → Prop} (h : ∀ᵐ z ∂(vol.restrict W), p z) :
      ∀ᵐ z ∂(vol.restrict O), p (back z) := by
    apply ae_of_ae_map hb.measurable.aemeasurable
    rw [hmapO]
    exact (hInvAC.restrict W).ae_le h
  exact ⟨hO, hPre, hQx, hμx, fun _ => back_ae⟩



private structure AffineJetBack (r k : ℕ) (W O : Set Coordinate) (back : Coordinate → Coordinate) where
  push : (List (Fin 4) → Lp (Colour r) 2 (volume.restrict W)) →
    List (Fin 4) → Lp (Colour r) 2 (volume.restrict O)
  zeroRead : ∀ jets, (fun z : Coordinate => push jets [] z) =ᵐ[volume.restrict O]
    fun z => jets [] (back z)
  weak : ∀ jets, weakJets W k jets → weakJets O k (push jets)
  limit : ∀ (f : List (Fin 4) → ℕ → Lp (Colour r) 2 (volume.restrict W)) b,
    (∀ word, word.length ≤ k → Tendsto (f word) atTop (𝓝 (b word))) →
    ∀ word, word.length ≤ k →
      Tendsto (fun n => push (fun w => f w n) word) atTop (𝓝 (push b word))
  C : ℝ
  positive : 0 < C
  bound : ∀ b, ∀ j : Fin (k + 1), ∀ i : Fin j.val → Fin 4,
    ‖push b (List.ofFn i)‖ ≤ C * ∑ a : Fin j.val → Fin 4, ‖b (List.ofFn a)‖

private theorem affine_jet_back (r k : ℕ) (x₀ : Coordinate) (L : Coordinate ≃L[ℝ] Coordinate)
    (hjac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hmap : Measure.map (fun z => x₀ + L z) volume =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • (volume : Measure Coordinate))
    (O : Set Coordinate) (hO : IsOpen O) :
    Nonempty (AffineJetBack r k ((fun z : Coordinate => x₀ + L z) ⁻¹' O) O
      (fun z : Coordinate => L.symm (z - x₀))) := by
  classical
  let W := (fun z : Coordinate => x₀ + L z) ⁻¹' O
  let back := fun z : Coordinate => L.symm (z - x₀)
  have parents :=
    KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
      r x₀ L hjac hmap O hO
  let pull := parents.choose
  have data := parents.choose_spec
  have exits := data.2.2.2.2.2.2 k
  let C := exits.choose
  have hC := exits.choose_spec
  let push (jets : List (Fin 4) → Lp (Colour r) 2 (volume.restrict W)) (word : List (Fin 4)) :=
    ∑ a : Fin word.length → Fin 4,
      (∏ j, (L.symm (direction (word.get j))).ofLp (a j)) • pull.symm (jets (List.ofFn a))
  refine ⟨⟨push, ?_, ?_, ?_, C, hC.1, ?_⟩⟩
  · intro jets
    rw [show push jets [] = pull.symm (jets []) from data.2.2.2.1 jets]
    exact data.2.1 (jets [])
  · intro jets hw
    exact (hC.2.2.1 jets).1 hw
  · intro f b hb word hw
    apply tendsto_finsetSum Finset.univ
    intro a _
    have h := hb (List.ofFn a) (by simpa using hw)
    exact ((pull.symm.continuous.tendsto _).comp h).const_smul _
  · intro b j i
    exact hC.2.2.2.2 b j.val i (Nat.le_of_lt_succ j.isLt)



private theorem transport_smooth_approximation
    {r k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : F ≃ₗᵢ[ℝ] Colour r) (x₀ : Coordinate) (L : Coordinate ≃L[ℝ] Coordinate)
    {W Q : Set Coordinate} (hW : IsOpen W) (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hjac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hmap : Measure.map (fun z => x₀ + L z) volume =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • (volume : Measure Coordinate)) :
    let coord := fun z : Coordinate => x₀ + L z
    let back := fun z : Coordinate => L.symm (z - x₀)
    let Qx := coord '' Q
    let μx := (volume : Measure Coordinate).restrict Qx
    ∃ C > (0 : ℝ), ∀ (v : ℕ → Coordinate → Colour r)
      (b : List (Fin 4) → Lp (Colour r) 2 (volume.restrict W))
      (u : List (Fin 4) → ℕ → Lp (Colour r) 2 (volume.restrict W)),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ Q) →
      (∀ word : List (Fin 4), word.length ≤ k →
        (∀ n, (fun z : Coordinate => u word n z) =ᵐ[volume.restrict W] ordered word (v n)) ∧
        Tendsto (u word) atTop (𝓝 (b word))) →
      ∃ (approx : List (Fin 4) → ℕ → Lp F 2 μx) (lim : List (Fin 4) → Lp F 2 μx),
      (∀ n, ContDiff ℝ ∞ (fun z => R.symm (v n (back z))) ∧
        tsupport (fun z => R.symm (v n (back z))) ⊆ Qx) ∧
      (∀ word : List (Fin 4), word.length ≤ k →
        (∀ n, (fun z : Coordinate => approx word n z) =ᵐ[μx]
          ordered word (fun z => R.symm (v n (back z)))) ∧
        Tendsto (approx word) atTop (𝓝 (lim word))) ∧
      (∀ j : Fin (k + 1), ∀ i : Fin j.val → Fin 4,
        ‖lim (List.ofFn i)‖ ≤ C * ∑ a : Fin j.val → Fin 4, ‖b (List.ofFn a)‖) ∧
      (∀ g : Coordinate → Colour r, (fun z : Coordinate => b [] z) =ᵐ[volume.restrict W] g →
        (fun z : Coordinate => lim [] z) =ᵐ[μx] fun z => R.symm (g (back z))) := by
  classical
  intro coord back Qx μx
  let vol : Measure Coordinate := volume
  let O := coord '' W
  obtain ⟨hO, hPre, hQx, hμx, back_ae⟩ := affine_chart_measure x₀ L hW hQ hQW hjac hmap
  have hAffine := affine_jet_back r k x₀ L hjac hmap O hO
  have hAffine' : Nonempty (AffineJetBack r k W O back) := hPre ▸ hAffine
  let B := Classical.choice hAffine'
  let J := B.push
  let colour := R.symm.toContinuousLinearMap
  let finish := (colour.compLpL (2 : ℝ≥0∞) μx).comp (restrictLp (F := Colour r) hμx)
  let foundC := ‖colour.compLpL (2 : ℝ≥0∞) μx‖ * B.C + 1
  have hfoundC : 0 < foundC := by
    have h : 0 ≤ ‖colour.compLpL (2 : ℝ≥0∞) μx‖ * B.C := mul_nonneg (norm_nonneg _) B.positive.le
    dsimp [foundC]
    linarith
  refine ⟨foundC, hfoundC, ?_⟩
  intro v b u hv hu
  have hcb (z : Coordinate) : coord (back z) = z := by simp [back, coord]
  let w (n : ℕ) := fun z : Coordinate => v n (back z)
  have hwSmooth (n : ℕ) : ContDiff ℝ ∞ (w n) :=
    (hv n).1.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have hwSupp (n : ℕ) : tsupport (w n) ⊆ Qx := by
    apply closure_minimal _ hQx.isClosed
    intro z hz
    exact ⟨back z, (hv n).2.2 (subset_closure hz), hcb z⟩
  have hwComp (n : ℕ) : HasCompactSupport (w n) :=
    hQx.of_isClosed_subset isClosed_closure (hwSupp n)
  have htest (n : ℕ) : weakJets W k (fun word => u word n) :=
    smooth_has_weak_jets (hv n).1 (hv n).2.1 _ (fun word hw => (hu word hw).1 n)
  have htransportWeak (n : ℕ) : weakJets O k (J fun word => u word n) :=
    B.weak _ (htest n)
  have restricted :=
    KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      r Set.univ O isOpen_univ hO (subset_univ _)
  let restrict := restricted.choose
  have restrictData := restricted.choose_spec
  have hread := restrictData.2.1
  have huniq := restrictData.2.2.2
  let smoothJets (n : ℕ) (word : List (Fin 4)) :=
    (ordered_memLp (hwSmooth n) (hwComp n) word Set.univ).toLp (ordered word (w n))
  have hwhole (n : ℕ) : weakJets Set.univ k (smoothJets n) :=
    smooth_has_weak_jets (hwSmooth n) (hwComp n) _ (fun word _ =>
      MemLp.coeFn_toLp (ordered_memLp (hwSmooth n) (hwComp n) word Set.univ))
  have hreadSmooth (n : ℕ) (word : List (Fin 4)) :
      (fun z : Coordinate => restrict (smoothJets n word) z) =ᵐ[vol.restrict O] ordered word (w n) := by
    have h := MemLp.coeFn_toLp (ordered_memLp (hwSmooth n) (hwComp n) word Set.univ)
    have hm := Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono (subset_univ O) (le_refl vol))
    exact (hread _).trans (h.filter_mono hm.ae_le)
  have hzeroMatch (n : ℕ) : restrict (smoothJets n []) = J (fun word => u word n) [] := by
    apply Lp.ext
    have h : (fun z : Coordinate => J (fun word => u word n) [] z) =ᵐ[vol.restrict O] w n :=
      (B.zeroRead (fun word => u word n)).trans
        (back_ae (fun a => u [] n a = v n a) ((hu [] (Nat.zero_le k)).1 n))
    exact (hreadSmooth n []).trans h.symm
  have hmatch (n : ℕ) (word : List (Fin 4)) (hw : word.length ≤ k) :
      (fun z : Coordinate => J (fun j => u j n) word z) =ᵐ[vol.restrict O] ordered word (w n) := by
    rw [← huniq k k (smoothJets n) (J fun j => u j n) (hwhole n) (htransportWeak n)
      (hzeroMatch n) word hw hw]
    exact hreadSmooth n word
  have hFinish (f : Lp (Colour r) 2 (vol.restrict O)) :
      (fun z : Coordinate => finish f z) =ᵐ[μx] fun z => colour (f z) := by
    change (fun z : Coordinate => (colour.compLp (restrictLp hμx f)) z) =ᵐ[μx] _
    have h : (fun z : Coordinate => (colour.compLp (restrictLp hμx f)) z) =ᵐ[μx]
        (fun z => colour (restrictLp hμx f z)) :=
      ContinuousLinearMap.coeFn_compLp colour (restrictLp hμx f)
    exact h.trans ((restrictLp_read hμx f).mono (fun z heq => congrArg colour heq))
  refine ⟨fun word n => finish (J (fun j => u j n) word), fun word => finish (J b word),
    ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨colour.contDiff.comp (hwSmooth n),
      (closure_mono (fun z hz => by
        by_contra h
        exact hz (by change colour (w n z) = 0; rw [Function.notMem_support.mp h, map_zero])))
        |>.trans (hwSupp n)⟩
  · intro word hw
    constructor
    · intro n
      change (fun z : Coordinate => finish (J (fun j => u j n) word) z) =ᵐ[μx]
        ordered word (fun z => colour (w n z))
      rw [ordered_comp_output (hwSmooth n) colour]
      exact (hFinish _).trans
        (((hmatch n word hw).filter_mono (Measure.absolutelyContinuous_of_le hμx).ae_le).mono
          (fun z heq => congrArg colour heq))
    · exact (finish.continuous.tendsto _).comp
        (B.limit u b (fun w hw => (hu w hw).2) word hw)
  · intro j i
    let Ccolor := ‖colour.compLpL (2 : ℝ≥0∞) μx‖
    let sz := ∑ a : Fin j.val → Fin 4, ‖b (List.ofFn a)‖
    have hJ := B.bound b j i
    calc
      ‖finish (J b (List.ofFn i))‖ ≤ Ccolor * ‖restrictLp hμx (J b (List.ofFn i))‖ :=
        (colour.compLpL _ _).le_opNorm _
      _ ≤ Ccolor * ‖J b (List.ofFn i)‖ :=
        mul_le_mul_of_nonneg_left (restrictLp_norm _ _) (norm_nonneg _)
      _ ≤ Ccolor * (B.C * sz) := mul_le_mul_of_nonneg_left hJ (norm_nonneg _)
      _ = Ccolor * B.C * sz := by ring
      _ ≤ foundC * sz := mul_le_mul_of_nonneg_right (by dsimp [foundC, Ccolor]; linarith)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · intro g hg
    exact (hFinish (J b [])).trans
      ((((B.zeroRead b).trans (back_ae _ hg)).filter_mono
        (Measure.absolutelyContinuous_of_le hμx).ae_le).mono (fun z heq => congrArg colour heq))



private theorem norm_le_sum_slots {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ j, NormedAddCommGroup (F j)] (x : PiLp 2 F) :
    ‖x‖ ≤ ∑ j, ‖x.ofLp j‖ := by
  classical
  have hx : (∑ j, PiLp.single 2 j (x.ofLp j)) = x := by
    apply PiLp.ext
    intro j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.ofLp_single]
    rw [Finset.sum_eq_single j]
    · exact Pi.single_eq_same j _
    · intro i _ hi
      exact Pi.single_eq_of_ne hi.symm _
    · simp
  calc
    ‖x‖ = ‖∑ j, PiLp.single 2 j (x.ofLp j)‖ := congrArg norm hx.symm
    _ ≤ ∑ j, ‖PiLp.single 2 j (x.ofLp j)‖ := norm_sum_le _ _
    _ = ∑ j, ‖x.ofLp j‖ := by simp

private theorem Lp_limit_from_chart_distances
    {P E F : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure P} {Q : Set P}
    {x : ℕ → Lp E 2 μ} {y : ℕ → Lp F 2 μ}
    {out : Lp E 2 μ} {target : P → E} {yl : Lp F 2 μ}
    (hx : Tendsto x atTop (𝓝 out)) (hy : Tendsto y atTop (𝓝 yl))
    (hsupp : ∀ᵐ q ∂μ, q ∉ Q → out q = 0)
    (htsupp : ∀ q ∉ Q, target q = 0)
    (hdist : ∀ n, ∀ᵐ q ∂μ, q ∈ Q → ‖x n q - target q‖ = ‖y n q - yl q‖) :
    (fun q => out q) =ᵐ[μ] target := by
  obtain ⟨s, hs, hxs⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨t, ht, hyt⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hy.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hxs, hyt, hsupp, ae_all_iff.2 hdist] with q hxq hyq hsuppq hdistq
  by_cases hq : q ∈ Q
  · have hx' : Tendsto (fun n => ‖x (s (t n)) q - target q‖) atTop
        (𝓝 ‖out q - target q‖) :=
      ((hxq.comp ht.tendsto_atTop).sub tendsto_const_nhds).norm
    have hy' : Tendsto (fun n => ‖y (s (t n)) q - yl q‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_apply, sub_self, norm_zero] using
        (hyq.sub (tendsto_const_nhds (x := yl q))).norm
    have hx0 : Tendsto (fun n => ‖x (s (t n)) q - target q‖) atTop (𝓝 (0 : ℝ)) :=
      hy'.congr (fun n => (hdistq (s (t n)) hq).symm)
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hx' hx0))
  · rw [hsuppq hq, htsupp q hq]



set_option linter.style.haveILetI false in
private theorem first_native_tensor_sub :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let _μ := S.measure;
  let _Adj := ASDAdjoint.Fiber E;
  let D := Dref.val;
  ∀ {p : ℕ} (a b c : ASDAdjoint.CovariantTensor E p)
      (ha : CovariantSobolev.SmoothTensor ad a) (hb : CovariantSobolev.SmoothTensor ad b)
      (hc : CovariantSobolev.SmoothTensor ad c), c = a - b →
      (fun q => AdjointFirstCovariantTensor.firstTensor E J g D c hc q) =
        (fun q => AdjointFirstCovariantTensor.firstTensor E J g D a ha q) -
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g D b hb q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad μ Adj D p a b c ha hb hc h
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  let X := FiberBundle.extend (Model 4) (v 0)
  let Y := fun i : Fin p => FiberBundle.extend (Model 4) (v i.succ)
  let σ (T : ASDAdjoint.CovariantTensor E p) (x : P) := T x (fun i => Y i x)
  let corr (T : ASDAdjoint.CovariantTensor E p) :=
    ∑ j, T q (fun i => Function.update Y j (CovariantSobolev.leviCivitaFormula g (Y j) X) i q)
  have val (T : ASDAdjoint.CovariantTensor E p) (hT : CovariantSobolev.SmoothTensor ad T) :
      AdjointFirstCovariantTensor.firstTensor E J g D T hT q v = D (σ T) q (X q) - corr T := by
    rw [congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D T hT q) v]
    simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet.eq_2,
      CovariantSobolev.iteratedCovariantJet.eq_1, CovariantSobolev.covariantStep]
    rfl
  have hMd (T : ASDAdjoint.CovariantTensor E p) (hT : CovariantSobolev.SmoothTensor ad T) :
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) (fun x => (⟨x, σ T x⟩ : TotalSpace ad Adj)) q :=
    AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT q Y
      (fun i => FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ))
  have hσ : σ c + σ b = σ a := by
    funext x
    simp [σ, h, Pi.sub_apply]
  have hDadd := D.isCovariantDerivativeOnUniv.add (hMd c hc) (hMd b hb)
  rw [hσ] at hDadd
  have hD : D (σ c) q = D (σ a) q - D (σ b) q := eq_sub_of_add_eq hDadd.symm
  have hCorr : corr c = corr a - corr b := by
    simp [corr, h, Finset.sum_sub_distrib, Pi.sub_apply]
  change AdjointFirstCovariantTensor.firstTensor E J g D c hc q v =
    AdjointFirstCovariantTensor.firstTensor E J g D a ha q v -
      AdjointFirstCovariantTensor.firstTensor E J g D b hb q v
  rw [val c hc, val a ha, val b hb, hD, hCorr, sub_apply]
  abel



set_option linter.style.haveILetI false in
private theorem native_jet_sub_of_tensor_sub :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let _ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let _Adj := ASDAdjoint.Fiber E;
  ∀ k : ℕ,
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
    let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
    ∀ (a b diff : Core),
      (diff.val.val : ASDAdjoint.CovariantTensor E 0) =
        (a.val.val : ASDAdjoint.CovariantTensor E 0) - (b.val.val : ASDAdjoint.CovariantTensor E 0) →
      coreJet diff = coreJet a - coreJet b := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad μ Adj k Core coreJet a b diff hdiff
  let D := Dref.val
  let Ta : ASDAdjoint.CovariantTensor E 0 := a.val.val
  let Tb : ASDAdjoint.CovariantTensor E 0 := b.val.val
  let Tc : ASDAdjoint.CovariantTensor E 0 := diff.val.val
  have ha : CovariantSobolev.SmoothTensor ad Ta := a.val.property.1
  have hb : CovariantSobolev.SmoothTensor ad Tb := b.val.property.1
  have hc : CovariantSobolev.SmoothTensor ad Tc := diff.val.property.1
  have hHigher (m : ℕ) :
      AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref Tc hc m =
        AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref Ta ha m -
          AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref Tb hb m := by
    induction m with
    | zero =>
      rw [AdjointHigherCovariantJets.smoothJetTensor_zero, AdjointHigherCovariantJets.smoothJetTensor_zero,
        AdjointHigherCovariantJets.smoothJetTensor_zero]
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      change Tc q v = Ta q v - Tb q v
      exact congrArg (fun t : ASDAdjoint.CovariantTensor E 0 => t q v) hdiff
    | succ m ih =>
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ, AdjointHigherCovariantJets.smoothJetTensor_succ,
        AdjointHigherCovariantJets.smoothJetTensor_succ]
      exact first_native_tensor_sub S _ _ _ _ _ _ ih
  have hSlot (x : Core) (j : Fin (k + 1)) :
      (fun q : P => (coreJet x).ofLp j q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g D ASDDomains.coefficientBasis (fun _ => 1)
          (x.val.val : ASDAdjoint.CovariantTensor E 0) j.val :=
    MemLp.coeFn_toLp (x.val.property.2 j)
  apply PiLp.ext
  intro j
  change (coreJet diff).ofLp j = (coreJet a).ofLp j - (coreJet b).ofLp j
  apply Lp.ext
  filter_upwards [hSlot diff j, hSlot a j, hSlot b j,
    Lp.coeFn_sub ((coreJet a).ofLp j) ((coreJet b).ofLp j)] with q hcq haq hbq hsub
  rw [hsub]
  change (coreJet diff).ofLp j q = (coreJet a).ofLp j q - (coreJet b).ofLp j q
  rw [hcq, haq, hbq]
  apply PiLp.ext
  intro index
  let w := fun i => CovariantSobolev.metricFrame g q (index.1 i)
  have hEval := congrArg (fun T : ASDAdjoint.CovariantTensor E (CovariantSobolev.tensorRank 0 j.val) =>
    T q w) (hHigher j.val)
  change AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref Tc hc j.val q w =
      AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref Ta ha j.val q w -
        AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref Tb hb j.val q w at hEval
  rw [congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref Tc hc j.val q) w,
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref Ta ha j.val q) w,
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref Tb hb j.val q) w] at hEval
  simp only [WithLp.ofLp_sub, Pi.sub_apply, CovariantSobolev.weightedJet, WithLp.ofLp_toLp, one_mul]
  change CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
      (CovariantSobolev.jetAt ad g D Tc j.val q w) index.2 =
    CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
      (CovariantSobolev.jetAt ad g D Ta j.val q w) index.2 -
    CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
      (CovariantSobolev.jetAt ad g D Tb j.val q w) index.2
  rw [hEval]
  simp [CovariantSobolev.metricFiberCoefficient, map_sub, mul_sub, Finset.sum_sub_distrib, D, ad]



set_option maxHeartbeats 2500000

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_cutoff_regular_high_scalar_solution_returns_its_actual_native_patch :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  ∀ a : P,
    let V := Model 4;
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let r := Fintype.card I0;
    let A := EuclideanSpace ℝ (Fin r);
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let vol := (volume : Measure V);
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
    let δ := fun (i : Fin 4) (f : V → A) x => fderiv ℝ f x (d i);
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let native0 := fun (T : Tensor) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
        ad g q ASDDomains.coefficientBasis (T q);
    ∀ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] A) (radius : ℝ), 0 < radius →
      let coord := fun z : V => c a + L z;
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
      0 < jac → Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol →
      let W := Metric.ball (0 : V) radius;
      Metric.closedBall (0 : V) radius ⊆ box →
      coord '' Metric.closedBall (0 : V) radius ⊆ U →
      ContDiffOn ℝ ∞ (fun z : V => S.weight (c.symm (coord z))) W →
      ∀ Q : Set V, IsCompact Q → Q ⊆ W →
      let PhQ := c.symm '' (coord '' Q);
      ∀ (β : P → ℝ) (χ : V → ℝ),
        Measurable β → (∀ q ∉ PhQ, β q = 0) →
        ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
        (∀ z ∈ W, χ z = β (c.symm (coord z))) →
        let flat := vol.restrict W;
        ∀ k : ℕ,
          let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
          let Jet := ASDDomains.JetSpace μ 0 k;
          let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
          let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
          ∀ X : Submodule ℝ Jet, (X : Set Jet) = Native →
            ∃ Q' : Set V, IsCompact Q' ∧ Q ⊆ Q' ∧ Q' ⊆ W ∧
              ∃ D > (0 : ℝ), ∀ T : Tensor,
                MemLp (native0 T) 2 μ →
                ∀ jets : List (Fin 4) → Lp A 2 flat,
                  (fun z : V => jets [] z) =ᵐ[flat] (fun z => R (read0 T (coord z))) →
                  (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                    ∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                      (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                        -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat)) →
                  ∃ (out : X) (seq : ℕ → Core),
                    Tendsto (fun n => coreJet (seq n)) atTop (𝓝 out.val) ∧
                    ‖out‖ ≤ D *
                      ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ ∧
                    (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ c.symm '' (coord '' Q') →
                      out.val.ofLp j q = 0) ∧
                    (fun q : P => out.val.ofLp 0 q) =ᵐ[μ]
                      native0 (fun q => (β q * S.weight q) • T q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad μ Adj Tan AdjMap TanMap adjPreferred tanFixed
    hgeometry hadj htan a V c U I0 W0 bF read0 r A d vol box δ Tensor native0
    L R radius hr coord jac hjac hmap W hbox hchart hweight Q hQ hQW PhQ
    β χ hβ hβzero hχ hχQ hχβ flat k Core Jet Native coreJet X hX
  let weight (z : V) := S.weight (c.symm (coord z))
  let η (z : V) := χ z * weight z
  have hη : ContDiff ℝ ∞ η ∧ tsupport η ⊆ Q :=
    smooth_cutoff_product Metric.isOpen_ball hQ hQW hχ hχQ hweight
  have normalized := approximate_weighted_jets r k hr hbox hQ hQW hη.1 hη.2
  let Q' := normalized.choose
  have normalizedData := normalized.choose_spec
  have hQ' : IsCompact Q' := normalizedData.1
  have hQQ' : Q ⊆ Q' := normalizedData.2.1
  have hQ'W : Q' ⊆ W := normalizedData.2.2.1
  have normalizedBound := normalizedData.2.2.2
  let Cweighted := normalizedBound.choose
  have hCweighted := normalizedBound.choose_spec.1
  have hallWeighted := normalizedBound.choose_spec.2
  let back (z : V) := L.symm (z - c a)
  let Qx := coord '' Q'
  let flatx := vol.restrict Qx
  let Phys := c.symm '' Qx
  have hc : Continuous coord := continuous_const.add L.continuous
  have hQx : IsCompact Qx := hQ'.image hc
  have hQxU : Qx ⊆ U := (image_mono (hQ'W.trans Metric.ball_subset_closedBall)).trans hchart
  have hQxTarget : Qx ⊆ c.target := fun z hz => (hQxU hz).1
  have changed := transport_smooth_approximation (k := k) R (c a) L
    Metric.isOpen_ball hQ' hQ'W hjac hmap
  let Caffine := changed.choose
  have hCaffine := changed.choose_spec.1
  have hallChanged := changed.choose_spec.2
  have returned :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRegularSmoothCompactFunctionHasItsAllOrderNativeCore.the_same_regular_smooth_compact_scalar_function_returns_every_original_native_core_with_a_bound
      S hgeometry hadj htan a Qx hQx hQxU k
  let Ccore := returned.choose
  have hCcore := returned.choose_spec.1
  have returnCore := returned.choose_spec.2
  let Cnative := ((k + 1 : ℕ) : ℝ) * Ccore
  have hCnative : 0 < Cnative := by
    dsimp [Cnative]
    positivity
  let Cinput := Caffine * (slotCount k * Cweighted)
  let D := Cnative * (slotCount k * Cinput) + 1
  have hD : 0 < D := by
    have hg : 0 ≤ Cnative * (slotCount k * Cinput) :=
      mul_nonneg hCnative.le (mul_nonneg (slotCount_nonneg k)
        (mul_nonneg hCaffine.le (mul_nonneg (slotCount_nonneg k) hCweighted.le)))
    dsimp [D]
    linarith
  refine ⟨Q', hQ', hQQ', hQ'W, D, hD, ?_⟩
  intro T hT jets hjets0 hjets
  have hjetsWeak : weakJets W k jets := fun word i hw v hv =>
    hjets word i hw v hv.1 hv.2.1 hv.2.2
  obtain ⟨v, approx, weighted, hv, hApprox, hWeighted0, hWeightedNorm⟩ :=
    hallWeighted jets hjetsWeak
  obtain ⟨transport, limit, hTransport, hLimit, hLimitNorm, hLimit0⟩ :=
    hallChanged v weighted approx hv hApprox
  let f (n : ℕ) (z : V) := R.symm (v n (back z))
  have hCore (n : ℕ) := returnCore (f n) (hTransport n).1 (hTransport n).2
    (fun w => transport w n) (fun w hw => (hLimit w hw).1 n)
  let seq (n : ℕ) : Core := (hCore n).choose
  have coreData (n : ℕ) := (hCore n).choose_spec
  have slotEstimate (x : Jet) {M : ℝ} (h : ∀ j : Fin (k + 1), ‖x.ofLp j‖ ≤ Ccore * M) :
      ‖x‖ ≤ Cnative * M := by
    calc
      ‖x‖ ≤ ∑ j : Fin (k + 1), ‖x.ofLp j‖ := norm_le_sum_slots x
      _ ≤ ∑ _ : Fin (k + 1), Ccore * M := Finset.sum_le_sum (fun j _ => h j)
      _ = Cnative * M := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Cnative]
        ring
  have hNativeBound (n : ℕ) :
      ‖coreJet (seq n)‖ ≤ Cnative * ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4,
        ‖transport (List.ofFn i) n‖ :=
    slotEstimate _ (coreData n).2.2.2.1
  have diffJets (m n : ℕ) (word : List (Fin 4)) (hw : word.length ≤ k) :
      (fun z : V => (transport word m - transport word n) z) =ᵐ[flatx] ordered word (f m - f n) := by
    have hsub := Lp.coeFn_sub (transport word m) (transport word n)
    filter_upwards [hsub, (hLimit word hw).1 m, (hLimit word hw).1 n] with z hz hm hn
    rw [ordered_sub (hTransport m).1 (hTransport n).1]
    change (transport word m - transport word n) z = ordered word (f m) z - ordered word (f n) z
    refine hz.trans ?_
    change transport word m z - transport word n z = _
    rw [hm, hn]
  have supportDiff (m n : ℕ) : tsupport (f m - f n) ⊆ Qx := by
    apply closure_minimal _ hQx.isClosed
    intro z hz
    by_contra hzQ
    have hm : f m z = 0 := by
      by_contra h
      exact hzQ ((hTransport m).2 (subset_closure h))
    have hn : f n z = 0 := by
      by_contra h
      exact hzQ ((hTransport n).2 (subset_closure h))
    exact hz (by change f m z - f n z = 0; rw [hm, hn, sub_self])
  have hCoreDiff (m n : ℕ) := returnCore (f m - f n) ((hTransport m).1.sub (hTransport n).1)
    (supportDiff m n) (fun w => transport w m - transport w n) (diffJets m n)
  let diffCore (m n : ℕ) : Core := (hCoreDiff m n).choose
  have diffCoreData (m n : ℕ) := (hCoreDiff m n).choose_spec
  have hTensorDiff (m n : ℕ) :
      ((diffCore m n).val.val : Tensor) = ((seq m).val.val : Tensor) - ((seq n).val.val : Tensor) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro directions
    change ((diffCore m n).val.val q) directions =
      ((seq m).val.val q) directions - ((seq n).val.val q) directions
    rw [(diffCoreData m n).1 q directions, (coreData m).1 q directions, (coreData n).1 q directions]
    dsimp only
    split_ifs
    · let x : W0 := f m (c q)
      let y : W0 := f n (c q)
      let readBack := (trivializationAt ad Adj a).symmL ℝ q
      change readBack (∑ j, (x - y).ofLp (fun i => i.elim0, j) • bF j) =
        readBack (∑ j, x.ofLp (fun i => i.elim0, j) • bF j) -
        readBack (∑ j, y.ofLp (fun i => i.elim0, j) • bF j)
      rw [WithLp.ofLp_sub]
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, map_sub]
    · exact (sub_zero (0 : Adj q)).symm
  have hNativeDiff (m n : ℕ) :
      ‖coreJet (seq m) - coreJet (seq n)‖ ≤
        Cnative * ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4,
          ‖transport (List.ofFn i) m - transport (List.ofFn i) n‖ := by
    rw [← native_jet_sub_of_tensor_sub S k
      (seq m) (seq n) (diffCore m n) (hTensorDiff m n)]
    exact slotEstimate _ (diffCoreData m n).2.2.2.1
  obtain ⟨limitNative, hNative, hNativeNorm⟩ := bounded_limit_of_jet_approximation
    (fun n => coreJet (seq n))
    (fun n _ i => transport (List.ofFn i) n) (fun _ i => limit (List.ofFn i)) hCnative.le
    (fun j i => (hLimit (List.ofFn i) (by simpa using Nat.le_of_lt_succ j.isLt)).2)
    hNativeBound hNativeDiff
  have hIn : limitNative ∈ Native := by
    apply mem_closure_of_tendsto hNative
    exact Eventually.of_forall (fun n => ⟨seq n, rfl⟩)
  let out : X := ⟨limitNative, by
    change limitNative ∈ (X : Set Jet)
    rw [hX]
    exact hIn⟩
  have hSlotLimit (j : Fin (k + 1)) :
      Tendsto (fun n => (coreJet (seq n)).ofLp j) atTop (𝓝 (limitNative.ofLp j)) :=
    ((PiLp.continuous_apply 2 _ j).tendsto _).comp hNative
  have hSupp (j : Fin (k + 1)) : ∀ᵐ q ∂μ, q ∉ Phys → limitNative.ofLp j q = 0 :=
    supported_Lp_limit (hSlotLimit j) (fun n => (coreData n).2.2.1 j)
  let inputNorm := ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖
  have hInputNorm : 0 ≤ inputNorm :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hWeightedSum (j : Fin (k + 1)) :
      (∑ i : Fin j.val → Fin 4, ‖weighted (List.ofFn i)‖) ≤ slotCount k * (Cweighted * inputNorm) := by
    apply le_trans (Finset.single_le_sum (f := fun j : Fin (k + 1) =>
      ∑ i : Fin j.val → Fin 4, ‖weighted (List.ofFn i)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
    exact sum_slot_bounds hWeightedNorm
  have hEachLimit (j : Fin (k + 1)) (i : Fin j.val → Fin 4) :
      ‖limit (List.ofFn i)‖ ≤ Cinput * inputNorm := by
    calc
      ‖limit (List.ofFn i)‖ ≤ Caffine * ∑ ai : Fin j.val → Fin 4, ‖weighted (List.ofFn ai)‖ :=
        hLimitNorm j i
      _ ≤ Caffine * (slotCount k * (Cweighted * inputNorm)) :=
        mul_le_mul_of_nonneg_left (hWeightedSum j) hCaffine.le
      _ = Cinput * inputNorm := by dsimp [Cinput]; ring
  have hBound : ‖out‖ ≤ D * inputNorm := by
    change ‖limitNative‖ ≤ D * inputNorm
    calc
      ‖limitNative‖ ≤ Cnative * ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4,
          ‖limit (List.ofFn i)‖ := hNativeNorm
      _ ≤ Cnative * (slotCount k * (Cinput * inputNorm)) :=
        mul_le_mul_of_nonneg_left (sum_slot_bounds hEachLimit) hCnative.le
      _ = (Cnative * (slotCount k * Cinput)) * inputNorm := by ring
      _ ≤ D * inputNorm := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hInputNorm
  refine ⟨out, seq, hNative, hBound, hSupp, ?_⟩
  let cutTensor : Tensor := fun q => (β q * S.weight q) • T q
  have hWeightedValue : (fun z : V => weighted [] z) =ᵐ[flat]
      (fun z => η z • R (read0 T (coord z))) :=
    hWeighted0.trans (hjets0.mono (fun z h => congrArg (η z • ·) h))
  have hChart0 : (fun z : V => limit [] z) =ᵐ[flatx] read0 cutTensor := by
    have hb (z : V) : back (coord z) = z := by simp [back, coord]
    have h := hLimit0 (fun z => η z • R (read0 T (coord z))) hWeightedValue
    filter_upwards [h, ae_restrict_mem hQx.measurableSet] with z hz hzQx
    obtain ⟨w, hw, rfl⟩ := hzQx
    rw [hz]
    change R.symm (η (back (coord w)) • R (read0 T (coord (back (coord w))))) =
      read0 cutTensor (coord w)
    rw [hb, map_smul, R.symm_apply_apply]
    change (χ w * S.weight (c.symm (coord w))) • read0 T (coord w) = read0 cutTensor (coord w)
    rw [hχβ w (hQ'W hw)]
    let scale := β (c.symm (coord w)) * S.weight (c.symm (coord w))
    have heq : read0 cutTensor (coord w) = read0 (scale • T) (coord w) := by
      apply PiLp.ext
      intro i
      rfl
    rw [heq, map_smul]
    rfl
  have physical :=
    KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
      S hgeometry a Qx hQx hQxTarget
  letI : BorelSpace P := ⟨rfl⟩
  let Ph := c.source ∩ c ⁻¹' Qx
  have hPhys : Phys = Ph := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨c.map_target (hQxTarget hz), by change c (c.symm z) ∈ Qx; rw [c.right_inv (hQxTarget hz)]; exact hz⟩
    · rintro ⟨hq, hz⟩
      exact ⟨c q, hz, c.left_inv hq⟩
  have hPhCompact : IsCompact Ph := physical.1
  have hPhysMeasure := physical.2.1
  have hPhysicalBound := physical.2.2
  let lo := hPhysicalBound.choose
  let hi := hPhysicalBound.choose_spec.choose
  have densityData := hPhysicalBound.choose_spec.choose_spec
  have hUpper := densityData.2.2.2.2.1
  have hExtendData := densityData.2.2.2.2.2 I0
  let extBounds := hExtendData.choose_spec.2
  let extMaps := extBounds.choose_spec.2
  let reader := extMaps.choose
  let extension := extMaps.choose_spec.choose
  have hExtend := extMaps.choose_spec.choose_spec.2.1
  have apply_chart_ae {p : V → Prop} (hp : ∀ᵐ z ∂flatx, p z) :
      ∀ᵐ q ∂μ, q ∈ Phys → p (c q) := by
    have hcAE : AEMeasurable (⇑c) (μ.restrict Ph) :=
      ((continuousOn_extChartAt (I := 𝓡 4) a).mono inter_subset_left).aemeasurable
        hPhCompact.measurableSet
    have hmapAE : ∀ᵐ z ∂(Measure.map (⇑c) (μ.restrict Ph)), p z := by
      rw [hPhysMeasure]
      exact (Measure.absolutelyContinuous_of_le_smul hUpper).ae_le hp
    rw [hPhys, ← ae_restrict_iff' hPhCompact.measurableSet]
    exact ae_of_ae_map hcAE hmapAE
  let extSeq := fun n : ℕ => extension (transport [] n)
  let extLimit := extension (limit [])
  have hExtTendsto : Tendsto extSeq atTop (𝓝 extLimit) :=
    (extension.continuous.tendsto _).comp (hLimit [] (Nat.zero_le k)).2
  have hZeroOff (q : P) (hq : q ∉ Phys) : native0 cutTensor q = 0 := by
    have hb : β q = 0 := hβzero q (fun h => hq (image_mono (image_mono hQQ') h))
    change (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
      ad g q ASDDomains.coefficientBasis) ((β q * S.weight q) • T q) = 0
    simp [hb]
  let zeroSlot (x : Jet) : Lp W0 2 μ := x.ofLp 0
  let nativeSeq (n : ℕ) : Lp W0 2 μ := zeroSlot (coreJet (seq n))
  let nativeValue (q : P) : W0 := native0 cutTensor q
  have hDistances (n : ℕ) : ∀ᵐ q ∂μ, q ∈ Phys →
      ‖nativeSeq n q - nativeValue q‖ = ‖extSeq n q - extLimit q‖ := by
    have hfn := apply_chart_ae ((hLimit [] (Nat.zero_le k)).1 n)
    have hfl := apply_chart_ae hChart0
    filter_upwards [(coreData n).2.2.2.2, hExtend (transport [] n), hExtend (limit []),
      hfn, hfl] with q hn hsn hsl hcn hcl hq
    have hq' : q ∈ Ph := hPhys ▸ hq
    have hzU : c q ∈ U := hQxU hq'.2
    have hleft : c.symm (c q) = q := c.left_inv hq'.1
    have hloc := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF
      ASDDomains.coefficientBasis (((seq n).val.val : Tensor) - cutTensor) (c q) hzU
    change nativeSeq n q = native0 (seq n).val.val q at hn
    change extSeq n q = Ph.indicator (fun p => transport [] n (c p)) q at hsn
    change extLimit q = Ph.indicator (fun p => limit [] (c p)) q at hsl
    rw [hn, hsn, hsl, indicator_of_mem hq', indicator_of_mem hq', hcn hq, hcl hq]
    let approxTensor : Tensor := (seq n).val.val
    change ‖native0 approxTensor q - nativeValue q‖ =
      ‖f n (c q) - read0 cutTensor (c q)‖
    have hf : read0 approxTensor (c q) = f n (c q) := (coreData n).2.1 hzU
    have hNativeSub : native0 (approxTensor - cutTensor) q =
        native0 approxTensor q - nativeValue q :=
      map_sub (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
        ad g q ASDDomains.coefficientBasis) (approxTensor q) (cutTensor q)
    have hFlatSub : read0 (approxTensor - cutTensor) (c q) =
        read0 approxTensor (c q) - read0 cutTensor (c q) :=
      congrFun (map_sub read0 approxTensor cutTensor) (c q)
    have hNorm : ‖read0 (approxTensor - cutTensor) (c q)‖ =
        ‖native0 (approxTensor - cutTensor) (c.symm (c q))‖ := hloc
    calc
      ‖native0 approxTensor q - nativeValue q‖ =
          ‖native0 (approxTensor - cutTensor) q‖ :=
        congrArg (fun y : W0 => ‖y‖) hNativeSub.symm
      _ = ‖read0 (approxTensor - cutTensor) (c q)‖ :=
        (hNorm.trans (congrArg (fun p : P => ‖native0 (approxTensor - cutTensor) p‖) hleft)).symm
      _ = ‖f n (c q) - read0 cutTensor (c q)‖ := by rw [hFlatSub, hf]
  have hnTendsto : Tendsto nativeSeq atTop (𝓝 (zeroSlot limitNative)) := hSlotLimit 0
  have hnSupport : ∀ᵐ q ∂μ, q ∉ Phys → zeroSlot limitNative q = 0 := hSupp 0
  have hnOff : ∀ q ∉ Phys, nativeValue q = 0 := hZeroOff
  exact Lp_limit_from_chart_distances hnTendsto hExtTendsto hnSupport hnOff hDistances



end KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch
