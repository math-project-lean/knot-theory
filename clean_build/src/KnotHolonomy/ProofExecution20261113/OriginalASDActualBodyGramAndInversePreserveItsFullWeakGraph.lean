import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyHasItsPrimalDualMetricGrams
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryBodyUnitaryDensity

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyGramAndInversePreserveItsFullWeakGraph

universe u

section Analysis

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem positive_invertible [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (hA : ∀ v : E, v ≠ 0 → 0 < inner ℝ (A v) v) : A.IsInvertible := by
  have hinj : Function.Injective A.toLinearMap := by
    intro v w hv
    by_contra hn
    have hp := hA (v-w) (sub_ne_zero.mpr hn)
    change A v = A w at hv
    rw [map_sub, hv, sub_self, inner_zero_left] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  let e := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  exact ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

private theorem inverse_adjoint (A : E →L[ℝ] E) (hA : A.IsInvertible)
    (hsa : A.adjoint = A) : A.inverse.adjoint = A.inverse := by
  have hr (v : E) : A (A.inverse v) = v :=
    DFunLike.congr_fun hA.self_comp_inverse v
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  calc
    inner ℝ (A.inverse v) w = inner ℝ (A.inverse v) (A (A.inverse w)) := by rw [hr]
    _ = inner ℝ (A (A.inverse v)) (A.inverse w) := by
      rw [← A.adjoint_inner_right, hsa]
    _ = inner ℝ v (A.inverse w) := by rw [hr]

private def direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Fin 4 → X) (i : Fin 4) (f : X → F) (x : X) : F :=
  fderiv ℝ f x (d i)

omit [CompleteSpace E] in
private theorem smooth_ordered (d : Fin 4 → X) {U : Set X} (hU : IsOpen U)
    {A : X → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A U) (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (w.foldr (direction d) A) U := by
  induction w with
  | nil => exact hA
  | cons i w hw =>
    exact (hw.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [NormedSpace ℝ X] [CompleteSpace E] in
/-- Pointwise multiplication on a restricted measure, with the bound of the coefficient. -/
private theorem bounded_multiplication (μ : Measure X) {O : Set X}
    (hO : MeasurableSet O) (A : X → E →L[ℝ] E) (hA : ContinuousOn A O)
    (b : ℝ) (hbound : ∀ x ∈ O, ‖A x‖ ≤ b) :
    ∃ M : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O),
      (∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O]
        fun x => A x (z x)) ∧
      ∀ z, ‖M z‖ ≤ b * ‖z‖ := by
  have hpt (z : Lp E 2 (μ.restrict O)) :
      ∀ᵐ x ∂μ.restrict O, ‖A x (z x)‖ ≤ b * ‖z x‖ := by
    filter_upwards [self_mem_ae_restrict (μ := μ) hO] with x hx
    exact ((A x).le_opNorm (z x)).trans
      (mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg _))
  have hm (z : Lp E 2 (μ.restrict O)) :
      MemLp (fun x => A x (z x)) 2 (μ.restrict O) :=
    (Lp.memLp z).of_le_mul
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable ((hA.aestronglyMeasurable hO).prodMk (Lp.aestronglyMeasurable z)))
      (hpt z)
  let m : Lp E 2 (μ.restrict O) →ₗ[ℝ] Lp E 2 (μ.restrict O) :=
    { toFun := fun z => (hm z).toLp _
      map_add' := by
        intro z w
        apply Lp.ext
        filter_upwards [(hm (z+w)).coeFn_toLp, (hm z).coeFn_toLp, (hm w).coeFn_toLp,
          Lp.coeFn_add z w, Lp.coeFn_add ((hm z).toLp _) ((hm w).toLp _)] with x hzw hz hw h1 h2
        simpa only [Pi.add_apply] using
          (show (hm (z+w)).toLp _ x = (((hm z).toLp _) + ((hm w).toLp _)) x by
            rw [hzw, h2, Pi.add_apply, hz, hw, h1, Pi.add_apply, map_add])
      map_smul' := by
        intro c z
        apply Lp.ext
        filter_upwards [(hm (c • z)).coeFn_toLp, (hm z).coeFn_toLp, Lp.coeFn_smul c z,
          Lp.coeFn_smul c ((hm z).toLp _)] with x hcz hz h1 h2
        change (hm (c • z)).toLp _ x = (c • (hm z).toLp _) x
        rw [hcz, h2, Pi.smul_apply, hz, h1, Pi.smul_apply, map_smul] }
  have hnorm (z : Lp E 2 (μ.restrict O)) : ‖m z‖ ≤ b * ‖z‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(hm z).coeFn_toLp, hpt z] with x hx hb
    change ‖(hm z).toLp _ x‖ ≤ b * ‖z x‖
    rwa [hx]
  exact ⟨m.mkContinuous b hnorm, fun z => (hm z).coeFn_toLp, hnorm⟩

omit [NormedSpace ℝ X] [CompleteSpace E] in
private theorem multiplication_on_window (μ : Measure X) {U O : Set X} (hO : IsOpen O)
    (hc : IsCompact (closure O)) (hOU : closure O ⊆ U) {A : X → E →L[ℝ] E}
    (hA : ContinuousOn A U) :
    ∃ (b : ℝ) (M : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)),
      0 ≤ b ∧
      (∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O]
        fun x => A x (z x)) ∧
      ∀ z, ‖M z‖ ≤ b * ‖z‖ := by
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn (hA.mono hOU)
  obtain ⟨M, hm, hnorm⟩ := bounded_multiplication μ hO.measurableSet A
    (hA.mono (subset_closure.trans hOU)) (max b 0) fun x hx =>
      (hb x (subset_closure hx)).trans (le_max_left _ _)
  exact ⟨max b 0, M, le_max_right _ _, hm, hnorm⟩

omit [NormedSpace ℝ X] [SecondCountableTopology X] in
private theorem multiplication_green {μ : Measure X} {O : Set X} (hO : IsOpen O)
    {A : X → E →L[ℝ] E} (hA : ∀ x ∈ O, (A x).adjoint = A x)
    {M : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)}
    (hM : ∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O]
      fun x => A x (z x)) (z w : Lp E 2 (μ.restrict O)) :
    inner ℝ (M z) w = inner ℝ z (M w) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hM z, hM w, self_mem_ae_restrict (μ := μ) hO.measurableSet] with x hz hw hx
  rw [hz, hw, ← (A x).adjoint_inner_right, hA x hx]

omit [NormedSpace ℝ X] [CompleteSpace E] [SecondCountableTopology X] in
private theorem multiplication_composition {μ : Measure X} {O : Set X} (hO : IsOpen O)
    {A B : X → E →L[ℝ] E} (hAB : ∀ x ∈ O, (A x).comp (B x) = ContinuousLinearMap.id ℝ E)
    {M N : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)}
    (hM : ∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O]
      fun x => A x (z x))
    (hN : ∀ z : Lp E 2 (μ.restrict O), (fun x : X => N z x) =ᵐ[μ.restrict O]
      fun x => B x (z x)) :
    M.comp N = ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict O)) := by
  ext z : 1
  apply Lp.ext
  change (fun x : X => M (N z) x) =ᵐ[μ.restrict O] z
  filter_upwards [hM (N z), hN z, self_mem_ae_restrict (μ := μ) hO.measurableSet]
    with x hmx hnx hx
  rw [hmx, hnx]
  exact DFunLike.congr_fun (hAB x hx) (z x)

end Analysis






section WeakDerivative

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def adjointL : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.adjoint :
    (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E)).toContinuousLinearEquiv.toContinuousLinearMap

omit [MeasurableSpace X] [BorelSpace X] in
/-- An operator smooth on the chart acts on any test supported inside it. -/
private theorem adjoint_test (d : Fin 4 → X) (i : Fin 4) {U O : Set X}
    (hU : IsOpen U) (hOU : O ⊆ U) {B : X → E →L[ℝ] E}
    (hB : ContDiffOn ℝ ∞ B U) {v : X → E}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvo : tsupport v ⊆ O) :
    let t := fun x => (B x).adjoint (v x);
    ContDiff ℝ ∞ t ∧ HasCompactSupport t ∧ tsupport t ⊆ O ∧
      ∀ x ∈ O, direction d i t x =
        (direction d i B x).adjoint (v x) + (B x).adjoint (direction d i v x) := by
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := adjointL
  let t := fun x => L (B x) (v x)
  change ContDiff ℝ ∞ t ∧ HasCompactSupport t ∧ tsupport t ⊆ O ∧ _
  have hsub : tsupport t ⊆ tsupport v := by
    apply closure_mono
    intro x hx
    change t x ≠ 0 at hx
    change v x ≠ 0
    intro h
    exact hx (by simp [t, h])
  refine ⟨?_, hvc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hvo, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (L.contDiff.contDiffAt.comp x (hB.contDiffAt (hU.mem_nhds hx))).clm_apply
        hv.contDiffAt
    · have hx' : x ∈ (tsupport v)ᶜ := fun h => hx (hOU (hvo h))
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx'] with a ha
      simp [t, image_eq_zero_of_notMem_tsupport ha]
  · intro x hx
    have hb : DifferentiableAt ℝ B x :=
      (hB.contDiffAt (hU.mem_nhds (hOU hx))).differentiableAt (by simp)
    have hv' : DifferentiableAt ℝ v x := hv.differentiable (by simp) x
    have hl := (L.hasFDerivAt.comp x hb.hasFDerivAt)
    have ht := hl.clm_apply hv'.hasFDerivAt
    change fderiv ℝ t x (d i) = L (fderiv ℝ B x (d i)) (v x) + L (B x) (fderiv ℝ v x (d i))
    rw [show fderiv ℝ t x = _ from ht.fderiv]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    exact add_comm _ _

private def pairing (μ : Measure X) (z : Lp E 2 μ) (v : X → E) : ℝ :=
  ∫ x : X, inner ℝ (z x) (v x) ∂μ

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [CompleteSpace E] in
private theorem pairing_toLp {μ : Measure X} (z : Lp E 2 μ) {v : X → E}
    (hv : MemLp v 2 μ) : pairing μ z v = inner ℝ z (hv.toLp v) := by
  rw [pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [CompleteSpace E] in
private theorem pairing_integrable {μ : Measure X} (z : Lp E 2 μ) {v : X → E}
    (hv : MemLp v 2 μ) : Integrable (fun x => inner ℝ (z x) (v x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) z (hv.toLp v)).congr ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [CompleteSpace E] in
private theorem pairing_sum {μ : Measure X} {ι : Type*} (s : Finset ι)
    (z : ι → Lp E 2 μ) {v : X → E} (hv : MemLp v 2 μ) :
    pairing μ (∑ j ∈ s, z j) v = ∑ j ∈ s, pairing μ (z j) v := by
  simp only [pairing_toLp _ hv, sum_inner]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
private theorem pairing_multiply {μ : Measure X} {A : X → E →L[ℝ] E}
    {y z : Lp E 2 μ} (hy : (fun x : X => y x) =ᵐ[μ] fun x => A x (z x))
    (v : X → E) : pairing μ y v = pairing μ z (fun x => (A x).adjoint (v x)) := by
  unfold pairing
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  rw [hx, (A x).adjoint_inner_right]

private def weakJets (d : Fin 4 → X) (μ : Measure X) (O : Set X)
    (r : ℕ) (z : List (Fin 4) → Lp E 2 μ) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
    ∀ v : X → E, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      pairing μ (z (i :: word)) v = -pairing μ (z word) (direction d i v)

/-- One distributional Leibniz step, using the adjoint of the coefficient on the same test. -/
private theorem weak_leibniz_step (d : Fin 4 → X) (i : Fin 4) (μ : Measure X)
    {U O : Set X} (hU : IsOpen U) (hO : IsOpen O) (hOU : O ⊆ U)
    [IsFiniteMeasureOnCompacts (μ.restrict O)]
    {B : X → E →L[ℝ] E} (hB : ContDiffOn ℝ ∞ B U)
    {z zi p pi pd : Lp E 2 (μ.restrict O)}
    (hp : (fun x : X => p x) =ᵐ[μ.restrict O] fun x => B x (z x))
    (hpi : (fun x : X => pi x) =ᵐ[μ.restrict O] fun x => B x (zi x))
    (hpd : (fun x : X => pd x) =ᵐ[μ.restrict O] fun x => direction d i B x (z x))
    (hw : ∀ v : X → E, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      pairing (μ.restrict O) zi v = -pairing (μ.restrict O) z (direction d i v))
    {v : X → E} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvo : tsupport v ⊆ O) :
    pairing (μ.restrict O) pi v + pairing (μ.restrict O) pd v =
      -pairing (μ.restrict O) p (direction d i v) := by
  let t := fun x => (B x).adjoint (v x)
  have ht : ContDiff ℝ ∞ t ∧ HasCompactSupport t ∧ tsupport t ⊆ O ∧
      ∀ x ∈ O, direction d i t x =
        (direction d i B x).adjoint (v x) + (B x).adjoint (direction d i v x) :=
    adjoint_test d i hU hOU hB hv hvc hvo
  have hv2 : MemLp v 2 (μ.restrict O) := hv.continuous.memLp_of_hasCompactSupport hvc
  have hdv2 : MemLp (direction d i v) 2 (μ.restrict O) :=
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply ℝ hvc (d i))
  have he : pairing (μ.restrict O) z (direction d i t) =
      pairing (μ.restrict O) pd v + pairing (μ.restrict O) p (direction d i v) := by
    unfold pairing
    rw [← integral_add (pairing_integrable pd hv2) (pairing_integrable p hdv2)]
    apply integral_congr_ae
    filter_upwards [hpd, hp, self_mem_ae_restrict (μ := μ) hO.measurableSet] with x hdx hpx hx
    rw [ht.2.2.2 x hx, inner_add_right, hdx, hpx,
      (direction d i B x).adjoint_inner_right, (B x).adjoint_inner_right]
  rw [pairing_multiply hpi v, hw t ht.1 ht.2.1 ht.2.2.1, he]
  ring

end WeakDerivative



private def selected (word : List (Fin 4)) (mask : Fin word.length → Bool)
    (flag : Bool) : List (Fin 4) :=
  ((word.zip (List.ofFn mask)).filter (fun ia => ia.2 == flag)).map Prod.fst

private theorem selected_length (w : List (Fin 4)) (m : Fin w.length → Bool) (b : Bool) :
    (selected w m b).length ≤ w.length := by
  rw [selected, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp [List.length_zip])

private theorem selected_cons (i : Fin 4) (w : List (Fin 4))
    (m : Fin w.length → Bool) (b flag : Bool) :
    selected (i :: w) (Fin.cons b m) flag =
      if b = flag then i :: selected w m flag else selected w m flag := by
  cases b <;> cases flag <;> simp [selected, List.ofFn_succ]

private theorem sum_mask_cons {F : Type*} [AddCommMonoid F] (n : ℕ)
    (f : (Fin (n+1) → Bool) → F) :
    ∑ m, f m = (∑ m : Fin n → Bool, f (Fin.cons true m)) +
      ∑ m : Fin n → Bool, f (Fin.cons false m) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  calc
    ∑ m, f m = ∑ p : Bool × (Fin n → Bool), f (e p) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.univ_bool, e, Fin.consEquiv]

private def BoundedWords (r : ℕ) := Σ k : Fin (r+1), Fin k.val → Fin 4

private noncomputable instance (r : ℕ) : Fintype (BoundedWords r) :=
  inferInstanceAs (Fintype (Σ k : Fin (r+1), Fin k.val → Fin 4))

private theorem word_in_range {r : ℕ} (w : List (Fin 4)) (hw : w.length ≤ r) :
    ∃ a : BoundedWords r, List.ofFn a.2 = w :=
  ⟨⟨⟨w.length, by omega⟩, w.get⟩, List.ofFn_get w⟩

section OrderedGraph

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem ordered_multiplication (d : Fin 4 → X) (μ : Measure X)
    {U O : Set X} (hU : IsOpen U) (hO : IsOpen O)
    (hc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    [IsFiniteMeasureOnCompacts (μ.restrict O)]
    {A : X → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A U)
    {M : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)}
    (hM : ∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O]
      fun x => A x (z x)) (r : ℕ) :
    ∃ D > (0 : ℝ), ∀ jets : List (Fin 4) → Lp E 2 (μ.restrict O),
      weakJets d (μ.restrict O) O r jets →
      ∃ moved : List (Fin 4) → Lp E 2 (μ.restrict O),
        weakJets d (μ.restrict O) O r moved ∧ moved [] = M (jets []) ∧
        (∀ word, word.length ≤ r →
          (fun x : X => moved word x) =ᵐ[μ.restrict O] fun x =>
            ∑ m : Fin word.length → Bool,
              ((selected word m true).foldr (direction d) A x) (jets (selected word m false) x)) ∧
        (∀ word, word.length ≤ r → ‖moved word‖ ^ 2 ≤
          D * ∑ a : BoundedWords r, ‖jets (List.ofFn a.2)‖ ^ 2) ∧
        ∀ K : Set X,
          (∀ word, word.length ≤ r → ∀ᵐ x : X ∂μ.restrict O, x ∉ K → jets word x = 0) →
            ∀ word, word.length ≤ r → ∀ᵐ x : X ∂μ.restrict O, x ∉ K → moved word x = 0 := by
  classical
  let B := fun w : List (Fin 4) => w.foldr (direction d) A
  have hs (w : List (Fin 4)) : ContDiffOn ℝ ∞ (B w) U := smooth_ordered d hU hA w
  have hex (w : List (Fin 4)) : ∃ (b : ℝ) (P : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)),
      0 ≤ b ∧
      (∀ z : Lp E 2 (μ.restrict O), (fun x : X => P z x) =ᵐ[μ.restrict O] fun x => B w x (z x)) ∧
      ∀ z, ‖P z‖ ≤ b * ‖z‖ :=
    multiplication_on_window μ hO hc hOU (hs w).continuousOn
  choose b P hb0 hP hPn using hex
  let bound : ℝ := 1 + ∑ a : BoundedWords r, b (List.ofFn a.2)
  have hb : 0 < bound :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun a _ => hb0 (List.ofFn a.2))
  have hbP (w : List (Fin 4)) (hw : w.length ≤ r) : b w ≤ bound := by
    obtain ⟨a, ha⟩ := word_in_range w hw
    rw [← ha]
    exact (Finset.single_le_sum (f := fun a : BoundedWords r => b (List.ofFn a.2))
      (fun a _ => hb0 (List.ofFn a.2)) (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨((2 : ℝ)^r * bound)^2, sq_pos_of_pos (mul_pos (by positivity) hb), ?_⟩
  intro jets hw
  let term := fun (w : List (Fin 4)) (m : Fin w.length → Bool) =>
    P (selected w m true) (jets (selected w m false))
  let moved : List (Fin 4) → Lp E 2 (μ.restrict O) := fun w => ∑ m : Fin w.length → Bool, term w m
  have hpoint (w : List (Fin 4)) : (fun x : X => moved w x) =ᵐ[μ.restrict O]
      fun x => ∑ m : Fin w.length → Bool, B (selected w m true) x (jets (selected w m false) x) := by
    have hm : ∀ᵐ x ∂μ.restrict O, ∀ m : Fin w.length → Bool,
        term w m x = B (selected w m true) x (jets (selected w m false) x) :=
      ae_all_iff.mpr fun m => hP _ _
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (term w), hm] with x hsum hmx
    change ((∑ m : Fin w.length → Bool, term w m) : Lp E 2 (μ.restrict O)) x = _
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ => hmx m
  refine ⟨moved, ?_, ?_, fun w _ => hpoint w, ?_, ?_⟩
  · intro w i hwi v hv hvc hvo
    have hv2 : MemLp v 2 (μ.restrict O) := hv.continuous.memLp_of_hasCompactSupport hvc
    have hdv2 : MemLp (direction d i v) 2 (μ.restrict O) :=
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hvc (d i))
    have hsplit : moved (i :: w) =
        (∑ m : Fin w.length → Bool,
          P (i :: selected w m true) (jets (selected w m false))) +
        ∑ m : Fin w.length → Bool,
          P (selected w m true) (jets (i :: selected w m false)) := by
      dsimp only [moved, term, List.length_cons]
      rw [sum_mask_cons]
      simp only [selected_cons, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
    rw [hsplit]
    simp only [pairing_toLp _ hv2, inner_add_left, sum_inner]
    simp only [← pairing_toLp _ hv2]
    change _ = -pairing (μ.restrict O) (∑ m : Fin w.length → Bool, term w m) (direction d i v)
    rw [pairing_sum _ _ hdv2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    have hshort := (selected_length w m false).trans_lt hwi
    have hh := weak_leibniz_step d i μ hU hO (subset_closure.trans hOU)
      (hs (selected w m true))
      (hP (selected w m true) (jets (selected w m false)))
      (hP (selected w m true) (jets (i :: selected w m false)))
      (hP (i :: selected w m true) (jets (selected w m false)))
      (hw (selected w m false) i hshort) hv hvc hvo
    exact (add_comm _ _).trans hh
  · apply Lp.ext
    filter_upwards [hpoint [], hM (jets [])] with x hx hm
    rw [hx, hm]
    simp [selected, B]
  · intro w hwr
    let S : ℝ := ∑ a : BoundedWords r, ‖jets (List.ofFn a.2)‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hjet (l : List (Fin 4)) (hl : l.length ≤ r) : ‖jets l‖ ≤ Real.sqrt S := by
      obtain ⟨a, ha⟩ := word_in_range l hl
      rw [← ha]
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun a : BoundedWords r => ‖jets (List.ofFn a.2)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    have hterm (m : Fin w.length → Bool) : ‖term w m‖ ≤ bound * Real.sqrt S :=
      (hPn (selected w m true) _).trans
        (mul_le_mul (hbP _ ((selected_length w m true).trans hwr))
          (hjet _ ((selected_length w m false).trans hwr)) (norm_nonneg _) hb.le)
    have hcount : (Fintype.card (Fin w.length → Bool) : ℝ) ≤ (2 : ℝ)^r := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hwr
    have hn : ‖moved w‖ ≤ (2 : ℝ)^r * bound * Real.sqrt S := by
      calc
        ‖moved w‖ ≤ ∑ m : Fin w.length → Bool, ‖term w m‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _ : Fin w.length → Bool, bound * Real.sqrt S :=
          Finset.sum_le_sum fun m _ => hterm m
        _ = (Fintype.card (Fin w.length → Bool) : ℝ) * (bound * Real.sqrt S) := by simp
        _ ≤ (2 : ℝ)^r * (bound * Real.sqrt S) :=
          mul_le_mul_of_nonneg_right hcount (mul_nonneg hb.le (Real.sqrt_nonneg _))
        _ = _ := (mul_assoc _ _ _).symm
    calc
      ‖moved w‖ ^ 2 ≤ ((2 : ℝ)^r * bound * Real.sqrt S)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = ((2 : ℝ)^r * bound)^2 * S := by rw [mul_pow, Real.sq_sqrt hS]
  · intro K hK w hwr
    have hm : ∀ᵐ x ∂μ.restrict O, ∀ m : Fin w.length → Bool,
        x ∉ K → jets (selected w m false) x = 0 :=
      ae_all_iff.mpr fun m => hK _ ((selected_length w m false).trans hwr)
    filter_upwards [hpoint w, hm] with x hx hk hxK
    rw [hx]
    exact Finset.sum_eq_zero fun m _ => by rw [hk m hxK, map_zero]

end OrderedGraph




section GramWindow

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

private theorem gram_on_window (d : Fin 4 → X) (μ : Measure X)
    {U O : Set X} (hU : IsOpen U) (hO : IsOpen O)
    (hc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    [IsFiniteMeasureOnCompacts (μ.restrict O)]
    (A : X → E →L[ℝ] E) (hA : ContDiffOn ℝ ∞ A U)
    (hsa : ∀ x ∈ U, (A x).adjoint = A x)
    (hpos : ∀ x ∈ U, ∀ v : E, v ≠ 0 → 0 < inner ℝ (A x v) v) :
    let flat := μ.restrict O;
    let L2 := Lp E 2 flat;
    ∃ (inverse : X → E →L[ℝ] E) (M N : L2 →L[ℝ] L2),
      ContDiffOn ℝ ∞ inverse U ∧
      (∀ x ∈ U,
        (A x).comp (inverse x) = ContinuousLinearMap.id ℝ E ∧
        (inverse x).comp (A x) = ContinuousLinearMap.id ℝ E ∧
        (inverse x).adjoint = inverse x) ∧
      (∀ z : L2, (fun x : X => M z x) =ᵐ[flat] fun x => A x (z x)) ∧
      (∀ z : L2, (fun x : X => N z x) =ᵐ[flat] fun x => inverse x (z x)) ∧
      (M.comp N = ContinuousLinearMap.id ℝ L2 ∧ N.comp M = ContinuousLinearMap.id ℝ L2) ∧
      (∀ z w : L2, inner ℝ (M z) w = inner ℝ z (M w) ∧ inner ℝ (N z) w = inner ℝ z (N w)) ∧
      ∀ (r : ℕ) (rev : Bool),
        let g := if rev then inverse else A;
        let mult := if rev then N else M;
        ∃ D > (0 : ℝ), ∀ jets : List (Fin 4) → L2, weakJets d flat O r jets →
          ∃ moved : List (Fin 4) → L2,
            weakJets d flat O r moved ∧ moved [] = mult (jets []) ∧
            (∀ word, word.length ≤ r →
              (fun x : X => moved word x) =ᵐ[flat] fun x =>
                ∑ mask : Fin word.length → Bool,
                  ((selected word mask true).foldr (direction d) g x) (jets (selected word mask false) x)) ∧
            (∀ word, word.length ≤ r → ‖moved word‖ ^ 2 ≤
              D * ∑ a : BoundedWords r, ‖jets (List.ofFn a.2)‖ ^ 2) ∧
            ∀ K : Set X,
              (∀ word, word.length ≤ r → ∀ᵐ x : X ∂flat, x ∉ K → jets word x = 0) →
                ∀ word, word.length ≤ r → ∀ᵐ x : X ∂flat, x ∉ K → moved word x = 0 := by
  let inv := fun x => (A x).inverse
  have hI (x : X) (hx : x ∈ U) : (A x).IsInvertible := positive_invertible (A x) (hpos x hx)
  have hInv : ContDiffOn ℝ ∞ inv U := by
    intro x hx
    exact ((hI x hx).contDiffAt_map_inverse.comp x
      (hA.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  have hR (x : X) (hx : x ∈ U) : (A x).comp (inv x) = ContinuousLinearMap.id ℝ E :=
    (hI x hx).self_comp_inverse
  have hL (x : X) (hx : x ∈ U) : (inv x).comp (A x) = ContinuousLinearMap.id ℝ E :=
    (hI x hx).inverse_comp_self
  have hIS (x : X) (hx : x ∈ U) : (inv x).adjoint = inv x :=
    inverse_adjoint (A x) (hI x hx) (hsa x hx)
  have hOsub : O ⊆ U := subset_closure.trans hOU
  obtain ⟨_, M, _, hM, _⟩ := multiplication_on_window μ hO hc hOU hA.continuousOn
  obtain ⟨_, N, _, hN, _⟩ := multiplication_on_window μ hO hc hOU hInv.continuousOn
  refine ⟨inv, M, N, hInv, fun x hx => ⟨hR x hx, hL x hx, hIS x hx⟩, hM, hN, ?_, ?_, ?_⟩
  · exact ⟨multiplication_composition hO (fun x hx => hR x (hOsub hx)) hM hN,
      multiplication_composition hO (fun x hx => hL x (hOsub hx)) hN hM⟩
  · intro z w
    exact ⟨multiplication_green hO (fun x hx => hsa x (hOsub hx)) hM z w,
      multiplication_green hO (fun x hx => hIS x (hOsub hx)) hN z w⟩
  · intro r rev
    cases rev
    · exact ordered_multiplication d μ hU hO hc hOU hA hM r
    · exact ordered_multiplication d μ hU hO hc hOU hInv hN r

end GramWindow


/-- The original body Grams and their inverses act on the same full weak graph. -/
theorem the_original_primal_and_dual_grams_act_inversely_on_their_full_ordered_weak_jets :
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
  let _Dref := S.nativeAdjoint;
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let V := Model 4;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let C := EuclideanSpace ℝ (Fin 3 × Fin 4);
  let F0 := EuclideanSpace ℝ (Fin 3);
  let F6 := EuclideanSpace ℝ (Fin 3 × Fin 6);
  let Y := WithLp 2 (F0 × F6);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  let Form := ASDClosedGraph.TwoForm E;
  let b := stdOrthonormalBasis ℝ ad;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let low := fun i : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) i : Fin 6);
  let high := fun i : Fin 3 => (Fin.natAdd 3 i : Fin 6);
  let H := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
  ∃ (hcolor : Module.finrank ℝ ad = 3) (ε : ℝ), 0 < ε ∧
    (∀ Gm : G4, ‖Gm - (1 : G4)‖ < ε →
      Matrix.det (fun i j : Fin 3 => H Gm (low i) (high j)) ≠ 0) ∧
    ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat O : Set V),
      let c := extChartAt (𝓡 4) a₀;
      let coord := fun x : V => c a₀ + L x;
      let qMap := fun x : V => c.symm (coord x);
      let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
      let fiber := fun x : V =>
        (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
      let dir := fun (x : V) (i : Fin 4) => mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
      let gram : V → G4 := fun x => fun i j => g.tensor (qMap x) (dir x i) (dir x j);
      let frameMat : V → G4 := fun x => fun i j =>
        ((ASDGeometry.tangentCoordinates G (qMap x)) (dir x j)).ofLp i;
      IsOpen Uhat → Uhat ⊆ U → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
      (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
        Real.sqrt (Matrix.det (gram x))) →
      (∀ x ∈ Uhat, ‖gram x - (1 : G4)‖ < ε) →
      let color := fun (x : V) (u : ASDAdjoint.Fiber E (qMap x)) (i : Fin 3) =>
        b.repr (fiber x u) (Fin.cast hcolor.symm i);
      let coeff := fun (T : Form) (x : V) =>
        (WithLp.toLp 2 (fun ci : Fin 3 × Fin 6 =>
          color x (T (qMap x) ![dir x (ASDGeometry.pairFirst ci.2),
            dir x (ASDGeometry.pairSecond ci.2)]) ci.1) : F6);
      let phys := fun (u : T0) (T : Form) (x : V) =>
        (WithLp.toLp 2
          ((WithLp.toLp 2 (fun ci : Fin 3 => color x (u (qMap x) 0) ci) : F0), coeff T x) : Y);
      let SD := fun (x : V) (y : Y) =>
        ∀ i : Fin 3, ∀ l : Fin 6,
          (∑ j : Fin 6, H (gram x) l j * (WithLp.ofLp y).2.ofLp (i,j)) =
            (WithLp.ofLp y).2.ofLp (i,l);
      let T1 := ASDAdjoint.CovariantTensor E 1;
      let T2 := ASDAdjoint.CovariantTensor E 2;
      let Source := fun (T : T1) (x : V) =>
        (WithLp.toLp 2 (fun ci : Fin 3 × Fin 4 => color x (T (qMap x) ![dir x ci.2]) ci.1) : C);
      let Native0 := fun (T : T0) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (T q);
      let Native1 := fun (T : T1) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
          ad g q ASDDomains.coefficientBasis (T q);
      let Native2 := fun (T : T2) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
          ad g q ASDDomains.coefficientBasis (T q);
      let two := fun (T : Form) (q : P) => ((ASDClosedGraph.selfDualPart E g T) q).toContinuousMultilinearMap;
      let PairVal := fun (y : Y) (c : Fin 3) (i j : Fin 4) =>
        ∑ l : Fin 6, ((if ASDGeometry.pairFirst l = i ∧ ASDGeometry.pairSecond l = j then (1 : ℝ) else 0) -
          (if ASDGeometry.pairSecond l = i ∧ ASDGeometry.pairFirst l = j then (1 : ℝ) else 0)) *
          (WithLp.ofLp y).2.ofLp (c,l);
      ∃ (encode : Y →L[ℝ] C) (restore : V → C →L[ℝ] Y)
        (Gsrc Gtgt : V → C →L[ℝ] C),
        (∀ y i r, (encode y).ofLp (i,r) =
          Fin.cases ((WithLp.ofLp y).1.ofLp i)
            (fun j : Fin 3 => 2 * (WithLp.ofLp y).2.ofLp (i,low j)) r) ∧
        ContDiffOn ℝ ∞ restore Uhat ∧
        (∀ x ∈ Uhat, ∀ a : C, SD x (restore x a) ∧ encode (restore x a) = a) ∧
        (∀ x ∈ Uhat, ∀ y : Y, SD x y → restore x (encode y) = y) ∧
        ContDiffOn ℝ ∞ Gsrc Uhat ∧ ContDiffOn ℝ ∞ Gtgt Uhat ∧
        (∀ x ∈ Uhat, (Gsrc x).adjoint = Gsrc x ∧ (Gtgt x).adjoint = Gtgt x) ∧
        (∀ x ∈ Uhat, ∀ v : C, v ≠ 0 →
          0 < inner ℝ (Gsrc x v) v ∧ 0 < inner ℝ (Gtgt x v) v) ∧
        (∀ x ∈ Uhat, ∀ v w : C,
          inner ℝ (Gsrc x v) w =
            ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4,
              ((gram x)⁻¹ i j) * (v.ofLp (c,i)) * (w.ofLp (c,j))) ∧
        (∀ x ∈ Uhat, ∀ v w : C,
          inner ℝ (Gtgt x v) w =
            inner ℝ (WithLp.ofLp (restore x v)).1 (WithLp.ofLp (restore x w)).1 +
            ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
              ((gram x)⁻¹ i k) * ((gram x)⁻¹ j l) *
                PairVal (restore x v) c i j * PairVal (restore x w) c k l) ∧
        (∀ x ∈ Uhat, ∀ T R : T1,
          inner ℝ (Native1 T (qMap x)) (Native1 R (qMap x)) =
            inner ℝ (Gsrc x (Source T x)) (Source R x)) ∧
        (∀ x ∈ Uhat, ∀ (T R : T0) (A B : Form),
          inner ℝ (Native0 T (qMap x)) (Native0 R (qMap x)) +
            inner ℝ (Native2 (two A) (qMap x)) (Native2 (two B) (qMap x)) =
            inner ℝ (Gtgt x (encode (phys T (ASDClosedGraph.selfDualPart E g A) x)))
              (encode (phys R (ASDClosedGraph.selfDualPart E g B) x))) ∧
        (∃ (lower upper : ℝ), 0 < lower ∧ 0 < upper ∧
          ∀ x ∈ closure O, ∀ v : C,
            lower * ‖v‖^2 ≤ inner ℝ (Gsrc x v) v ∧
            lower * ‖v‖^2 ≤ inner ℝ (Gtgt x v) v ∧
            ‖Gsrc x‖ ≤ upper ∧ ‖Gtgt x‖ ≤ upper) ∧
        let family := fun (tgt : Bool) => if tgt then Gtgt else Gsrc;
        let flat := (volume : Measure V).restrict O;
        let L2 := Lp C 2 flat;
        let δ := fun (i : Fin 4) (f : V → C) x => fderiv ℝ f x (d i);
        let δG := fun (i : Fin 4) (f : V → C →L[ℝ] C) x => fderiv ℝ f x (d i);
        let Weak := fun (r : ℕ) (jets : List (Fin 4) → L2) =>
          ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
            ∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
              (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat);
        let chooseWord := fun (word : List (Fin 4)) (mask : Fin word.length → Bool) (flag : Bool) =>
          ((word.zip (List.ofFn mask)).filter (fun ia => ia.2 == flag)).map Prod.fst;
        let Words := fun r : ℕ => Σ k : Fin (r+1), Fin k.val → Fin 4;
        ∀ tgt : Bool,
          let G := family tgt;
          ∃ (inverse : V → C →L[ℝ] C) (M N : L2 →L[ℝ] L2),
            ContDiffOn ℝ ∞ inverse Uhat ∧
            (∀ x ∈ Uhat,
              (G x).comp (inverse x) = ContinuousLinearMap.id ℝ C ∧
              (inverse x).comp (G x) = ContinuousLinearMap.id ℝ C ∧
              (inverse x).adjoint = inverse x) ∧
            (∀ z : L2, (fun x : V => M z x) =ᵐ[flat] fun x => G x (z x)) ∧
            (∀ z : L2, (fun x : V => N z x) =ᵐ[flat] fun x => inverse x (z x)) ∧
            (M.comp N = ContinuousLinearMap.id ℝ L2 ∧ N.comp M = ContinuousLinearMap.id ℝ L2) ∧
            (∀ z w : L2, inner ℝ (M z) w = inner ℝ z (M w) ∧ inner ℝ (N z) w = inner ℝ z (N w)) ∧
            ∀ (r : ℕ) (rev : Bool),
              let g := if rev then inverse else G;
              let mult := if rev then N else M;
              ∃ D > (0 : ℝ), ∀ jets : List (Fin 4) → L2, Weak r jets →
                ∃ moved : List (Fin 4) → L2,
                  Weak r moved ∧ moved [] = mult (jets []) ∧
                  (∀ word, word.length ≤ r →
                    (fun x : V => moved word x) =ᵐ[flat] fun x =>
                      ∑ mask : Fin word.length → Bool,
                        ((chooseWord word mask true).foldr δG g x) (jets (chooseWord word mask false) x)) ∧
                  (∀ word, word.length ≤ r → ‖moved word‖ ^ 2 ≤
                    D * ∑ a : Words r, ‖jets (List.ofFn a.2)‖ ^ 2) ∧
                  ∀ K : Set V,
                    (∀ word, word.length ≤ r → ∀ᵐ x : V ∂flat, x ∉ K → jets word x = 0) →
                      ∀ word, word.length ≤ r → ∀ᵐ x : V ∂flat, x ∉ K → moved word x = 0
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := G.ambientSecondCountable
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro E J g _Dref _μ ad hGeo V d C F0 F6 Y T0 Form b G4 low high H
  obtain ⟨hcolor, ε, hε, hBlock, hBody⟩ :=
    OriginalASDActualBodyHasItsPrimalDualMetricGrams.the_same_actual_body_primal_and_selfdual_target_slots_have_their_physical_grams S hGeo
  refine ⟨hcolor, ε, hε, hBlock, ?_⟩
  intro a₀ L Uhat O c coord qMap U fiber dir gram frameMat hUhat hSub hO hCompact hCU hOrient hNear
    color coeff phys SD T1 T2 Source Native0 Native1 Native2 two PairVal
  have hBodyWindow := hBody a₀ L Uhat O hUhat hSub hO hCompact hCU hOrient hNear
  obtain ⟨encode, restore, Gsrc, Gtgt, he, hrs, hr1, hr2, hGS, hGT, hsa, hpos,
    hpS, hpT, hnS, hnT, hbounds⟩ := hBodyWindow
  refine ⟨encode, restore, Gsrc, Gtgt, he, hrs, hr1, hr2, hGS, hGT, hsa, hpos,
    hpS, hpT, hnS, hnT, hbounds, ?_⟩
  intro family flat L2 δ δG Weak chooseWord Words tgt A
  cases tgt
  · exact gram_on_window d (volume : Measure V) hUhat hO hCompact hCU Gsrc hGS
      (fun x hx => (hsa x hx).1) (fun x hx v hv => (hpos x hx v hv).1)
  · exact gram_on_window d (volume : Measure V) hUhat hO hCompact hCU Gtgt hGT
      (fun x hx => (hsa x hx).2) (fun x hx v hv => (hpos x hx v hv).2)



end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyGramAndInversePreserveItsFullWeakGraph
