import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointIsItsActualPeriodicGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyWeakAdjointRaisesTheSameJets

section BasicHelpers

private theorem ae_at_body_read {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    {μ : Measure X} {ν : Measure T} {mass : ℝ≥0∞} {O box : Set X} {readBox : T → X}
    (hO : MeasurableSet O) (hOBox : O ⊆ box)
    (hRead : MeasurePreserving readBox ν (mass • μ.restrict box))
    {p : X → Prop} (hp : ∀ᵐ x ∂(μ.restrict O), p x) :
    ∀ᵐ z ∂ν, readBox z ∈ O → p (readBox z) := by
  have hOnBody : ∀ᵐ x ∂(mass • μ.restrict box), x ∈ O → p x := by
    apply (ae_restrict_iff' hO).mp
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hOBox]
    exact Measure.ae_smul_measure hp mass
  exact hRead.quasiMeasurePreserving.ae hOnBody

private theorem periodized_support {X T C : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure X} {ν : Measure T} {mass : ℝ≥0∞} {O box K : Set X} {readBox : T → X}
    (hO : MeasurableSet O) (hOBox : O ⊆ box)
    (hRead : MeasurePreserving readBox ν (mass • μ.restrict box))
    {v : Lp C 2 (μ.restrict O)} {g : Lp C 2 ν}
    (hPeriodize : (fun z => g z) =ᵐ[ν] fun z => O.indicator (fun x => v x) (readBox z))
    (hSupport : ∀ᵐ x ∂(μ.restrict O), x ∉ K → v x = 0) :
    ∀ᵐ z ∂ν, readBox z ∉ K → g z = 0 := by
  filter_upwards [hPeriodize, ae_at_body_read hO hOBox hRead hSupport] with z hz hLocal
  intro hK
  by_cases hO' : readBox z ∈ O
  · rw [hz, Set.indicator_of_mem hO']
    exact hLocal hO' hK
  · rw [hz, Set.indicator_of_notMem hO']

private theorem sum_sq_le_sq_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i : ι, a i ^ 2 ≤ (∑ i : ι, a i) ^ 2 := by
  let L : ℝ := ∑ i : ι, a i
  calc
    ∑ i : ι, a i ^ 2 ≤ ∑ i : ι, a i * L := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)) (ha i)
    _ = L ^ 2 := by rw [← Finset.sum_mul, sq]

private theorem le_of_sq_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have hs := Real.le_sqrt_of_sq_le h
  rwa [Real.sqrt_sq hy] at hs

end BasicHelpers

section OrderedGramHelpers

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem positive_invertible [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (hA : ∀ v : E, v ≠ 0 → 0 < inner ℝ (A v) v) : A.IsInvertible := by
  have hinj : Function.Injective A.toLinearMap := by
    intro v w hv
    by_contra hn
    have hp := hA (v - w) (sub_ne_zero.mpr hn)
    change A v = A w at hv
    rw [map_sub, hv, sub_self, inner_zero_left] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  let e := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  exact ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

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

private def adjointL : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.adjoint :
    (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E)).toContinuousLinearEquiv.toContinuousLinearMap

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
    have hl := L.hasFDerivAt.comp x hb.hasFDerivAt
    have ht := hl.clm_apply hv'.hasFDerivAt
    change fderiv ℝ t x (d i) = L (fderiv ℝ B x (d i)) (v x) + L (B x) (fderiv ℝ v x (d i))
    rw [show fderiv ℝ t x = _ from ht.fderiv]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    exact add_comm _ _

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
    (f : (Fin (n + 1) → Bool) → F) :
    ∑ m, f m = (∑ m : Fin n → Bool, f (Fin.cons true m)) +
      ∑ m : Fin n → Bool, f (Fin.cons false m) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  calc
    ∑ m, f m = ∑ p : Bool × (Fin n → Bool), f (e p) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.univ_bool, e, Fin.consEquiv]

private abbrev BoundedWords (r : ℕ) := Σ k : Fin (r + 1), Fin k.val → Fin 4

private theorem word_in_range {r : ℕ} (w : List (Fin 4)) (hw : w.length ≤ r) :
    ∃ a : BoundedWords r, List.ofFn a.2 = w :=
  ⟨⟨⟨w.length, by omega⟩, w.get⟩, List.ofFn_get w⟩

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [NormedSpace ℝ X] [CompleteSpace E] in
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
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hA.aestronglyMeasurable hO).prodMk (Lp.aestronglyMeasurable z)))
      (hpt z)
  let m : Lp E 2 (μ.restrict O) →ₗ[ℝ] Lp E 2 (μ.restrict O) :=
    { toFun := fun z => (hm z).toLp _
      map_add' := by
        intro z w
        apply Lp.ext
        filter_upwards [(hm (z + w)).coeFn_toLp, (hm z).coeFn_toLp, (hm w).coeFn_toLp,
          Lp.coeFn_add z w, Lp.coeFn_add ((hm z).toLp _) ((hm w).toLp _)] with x hzw hz hw h1 h2
        simpa only [Pi.add_apply] using
          (show (hm (z + w)).toLp _ x = (((hm z).toLp _) + ((hm w).toLp _)) x by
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

private def pairing (μ : Measure X) (z : Lp E 2 μ) (v : X → E) : ℝ :=
  ∫ x : X, inner ℝ (z x) (v x) ∂μ

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] in
private theorem pairing_toLp {μ : Measure X} (z : Lp E 2 μ) {v : X → E}
    (hv : MemLp v 2 μ) : pairing μ z v = inner ℝ z (hv.toLp v) := by
  rw [pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] in
private theorem pairing_integrable {μ : Measure X} (z : Lp E 2 μ) {v : X → E}
    (hv : MemLp v 2 μ) : Integrable (fun x => inner ℝ (z x) (v x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) z (hv.toLp v)).congr ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] in
private theorem pairing_sum {μ : Measure X} {ι : Type*} (s : Finset ι)
    (z : ι → Lp E 2 μ) {v : X → E} (hv : MemLp v 2 μ) :
    pairing μ (∑ j ∈ s, z j) v = ∑ j ∈ s, pairing μ (z j) v := by
  simp only [pairing_toLp _ hv, sum_inner]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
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

omit [SecondCountableTopology X] in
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
  refine ⟨((2 : ℝ) ^ r * bound) ^ 2, sq_pos_of_pos (mul_pos (by positivity) hb), ?_⟩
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
  refine ⟨moved, ?_, ?_, ?_, ?_⟩
  · intro w i hwi v hv hvc hvo
    have hv2 : MemLp v 2 (μ.restrict O) := hv.continuous.memLp_of_hasCompactSupport hvc
    have hdv2 : MemLp (direction d i v) 2 (μ.restrict O) :=
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (HasCompactSupport.fderiv_apply ℝ hvc (d i))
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
    have hcount : (Fintype.card (Fin w.length → Bool) : ℝ) ≤ (2 : ℝ) ^ r := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hwr
    have hn : ‖moved w‖ ≤ (2 : ℝ) ^ r * bound * Real.sqrt S := by
      calc
        ‖moved w‖ ≤ ∑ m : Fin w.length → Bool, ‖term w m‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _ : Fin w.length → Bool, bound * Real.sqrt S :=
          Finset.sum_le_sum fun m _ => hterm m
        _ = (Fintype.card (Fin w.length → Bool) : ℝ) * (bound * Real.sqrt S) := by simp
        _ ≤ (2 : ℝ) ^ r * (bound * Real.sqrt S) :=
          mul_le_mul_of_nonneg_right hcount (mul_nonneg hb.le (Real.sqrt_nonneg _))
        _ = _ := (mul_assoc _ _ _).symm
    calc
      ‖moved w‖ ^ 2 ≤ ((2 : ℝ) ^ r * bound * Real.sqrt S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = ((2 : ℝ) ^ r * bound) ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS]
  · intro K hK w hwr
    have hm : ∀ᵐ x ∂μ.restrict O, ∀ m : Fin w.length → Bool,
        x ∉ K → jets (selected w m false) x = 0 :=
      ae_all_iff.mpr fun m => hK _ ((selected_length w m false).trans hwr)
    filter_upwards [hpoint w, hm] with x hx hk hxK
    rw [hx]
    exact Finset.sum_eq_zero fun m _ => by rw [hk m hxK, map_zero]

private theorem pointwise_inverse_of_left_inverse [FiniteDimensional ℝ E] (μ : Measure X)
    {U O : Set X} (hU : IsOpen U) (hO : IsOpen O)
    (hc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    {A : X → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A U)
    (hpos : ∀ x ∈ U, ∀ v : E, v ≠ 0 → 0 < inner ℝ (A x v) v)
    {M N : Lp E 2 (μ.restrict O) →L[ℝ] Lp E 2 (μ.restrict O)}
    (hM : ∀ z : Lp E 2 (μ.restrict O), (fun x : X => M z x) =ᵐ[μ.restrict O] fun x => A x (z x))
    (hNM : N.comp M = ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict O))) :
    ∃ inv : X → E →L[ℝ] E, ContDiffOn ℝ ∞ inv U ∧
      ∀ z : Lp E 2 (μ.restrict O), (fun x : X => N z x) =ᵐ[μ.restrict O] fun x => inv x (z x) := by
  let inv : X → E →L[ℝ] E := fun x => (A x).inverse
  have hI (x : X) (hx : x ∈ U) : (A x).IsInvertible := positive_invertible (A x) (hpos x hx)
  have hInv : ContDiffOn ℝ ∞ inv U := by
    intro x hx
    exact ((hI x hx).contDiffAt_map_inverse.comp x
      (hA.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  have hR (x : X) (hx : x ∈ U) : (A x).comp (inv x) = ContinuousLinearMap.id ℝ E :=
    (hI x hx).self_comp_inverse
  obtain ⟨_, N', _, hN', _⟩ := multiplication_on_window μ hO hc hOU hInv.continuousOn
  have hMN' : M.comp N' = ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict O)) :=
    multiplication_composition hO (fun x hx => hR x ((subset_closure.trans hOU) hx)) hM hN'
  have hEq : N' = N := by
    calc
      N' = (ContinuousLinearMap.id ℝ _).comp N' := (ContinuousLinearMap.id_comp _).symm
      _ = (N.comp M).comp N' := by rw [hNM]
      _ = N.comp (M.comp N') := ContinuousLinearMap.comp_assoc _ _ _
      _ = N.comp (ContinuousLinearMap.id ℝ _) := by rw [hMN']
      _ = N := ContinuousLinearMap.comp_id _
  exact ⟨inv, hInv, hEq ▸ hN'⟩

end OrderedGramHelpers

section RegularityTransfer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local instance fixedUnitCircleMeasureReg : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem agy75_dual_regularity_on_body (κ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    let Words := fun r : ℕ => Σ k : Fin (r + 1), Fin k.val → Fin 4
    let G := fun (r : ℕ) => PiLp 2 (fun _ : Words r => H)
    let zword := fun r : ℕ => (⟨⟨0, Nat.succ_pos r⟩, fun i : Fin 0 => Fin.elim0 i⟩ : Words r)
    let mword := fun (r : ℕ) (a : Words r) (k : Fin 4 → ℤ) =>
      ∏ i : Fin a.1.val, mult (a.2 i) k
    let jeth := fun (r : ℕ) (z : G r) =>
      ∀ (a : Words r) (i : I) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp z a) i k = mword r a k * fc (WithLp.ofLp z (zword r)) i k
    ∃ δ > (0 : ℝ), ∀ (U O : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ ρ : E → ℝ),
    IsOpen U → IsOpen O → IsCompact (closure O) → closure O ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U → ContDiffOn ℝ ∞ ρ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x ∧ 0 < ρ x) →
    let ψ := fun x : E => Real.sqrt (ρ x)
    let weight := fun x : E => φ x / ψ x
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ weight x (d j) / weight x) • ContinuousLinearMap.id ℝ C)
    ∀ (Aper : Fin 4 → E → M) (Bper : E → M),
      (∀ x ∈ O, (∀ j, Aper j x = Aphys j x) ∧ Bper x = lower x) →
    ∀ (S1 : Submodule ℝ W1) (J P : S1 →L[ℝ] H),
      (∀ u : W1, u ∈ S1 ↔ jet1 u) →
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) →
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) →
    ∀ (S : ∀ r : ℕ, Submodule ℝ (G r)) (Jr : ∀ r : ℕ, S r →L[ℝ] H),
      (∀ r z, z ∈ S r ↔ jeth r z) →
      (∀ r (z : S r), Jr r z = WithLp.ofLp (z : G r) (zword r)) →
    ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ (u : H) (f : S r),
      (∀ᵐ z : T ∂ν, readBox z ∉ O → u z = 0) →
      (∀ v : S1, inner ℝ u (P v) = inner ℝ (Jr r f) (J v)) →
      ∃ z : S (r + 1), Jr (r + 1) z = u ∧ ‖z‖ ≤ c * (‖f‖ + ‖u‖) := by
  intro E I C M G4 d w box _Hodge _b _raw a T ν readBox H W1 _fc _mult _jet1
    Words G zword _mword _jeth
  obtain ⟨δ, hδ, hBody75⟩ :=
    OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators.the_same_actual_periodic_body_cutoff_has_all_order_primal_and_dual_compact_defects κ
  refine ⟨δ, hδ, ?_⟩
  intro U O g Γ Aref φ ρ hU _hO hCompact hClosure hUbox hg hΓ hAref hφ hρ hData
    ψ weight Aphys _cov lower Aper Bper hMatch83 S1 J P hS1 hJ hP S Jr hS hJr
  have hψPos (x : E) (hx : x ∈ U) : 0 < ψ x := Real.sqrt_pos.mpr (hData x hx).2.2.2
  have hψSmooth : ContDiffOn ℝ ∞ ψ U := hρ.sqrt (fun x hx => (hData x hx).2.2.2.ne')
  have hWeightSmooth : ContDiffOn ℝ ∞ weight U :=
    hφ.div hψSmooth (fun x hx => (hψPos x hx).ne')
  have hData75 (x : E) (hx : x ∈ U) : (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < weight x :=
    ⟨(hData x hx).1, (hData x hx).2.1, div_pos (hData x hx).2.2.1 (hψPos x hx)⟩
  have hInst := hBody75 U (closure O) g Γ Aref weight hU hCompact hClosure hUbox
    hg hΓ hAref hWeightSmooth hData75
  obtain ⟨θ', _, _, _, _, hθ'One, r1⟩ := hInst
  obtain ⟨Aper', Bper', _, _, _, hCoeff', _, _, _, r2⟩ := r1
  obtain ⟨S1', _, _, _, hS1', _, r3⟩ := r2
  obtain ⟨J', _, P', _, _, hJ', _, hP', _, _, _, _, _, r4⟩ := r3
  obtain ⟨S', _, hS', r5⟩ := r4
  obtain ⟨Jr', _, hJr', _, hChi⟩ := r5
  have hZeroSupp : tsupport (fun _ : E => (0 : ℝ)) ⊆ interior {x : E | θ' x = 1} ∩ U := by
    change tsupport (0 : E → ℝ) ⊆ _
    rw [tsupport_zero]
    exact empty_subset _
  have hAtZero := hChi (fun _ : E => (0 : ℝ)) contDiff_const HasCompactSupport.zero hZeroSupp
  obtain ⟨_, _, _, _, _, _, _, _, hAllReg⟩ := hAtZero
  have hOBox : O ⊆ box := (subset_closure.trans hClosure).trans hUbox
  have hMatch75 (x : E) (hx : x ∈ O) :
      (∀ j, Aper' j x = Aphys j x) ∧ Bper' x = lower x := by
    have hθ'x : θ' x = 1 :=
      show x ∈ {y : E | θ' y = 1} from interior_subset (hθ'One (subset_closure hx))
    have hClosed : x ∈ {y : E | ∀ j : Fin 4, WithLp.ofLp y j ∈ Icc (-Real.pi) Real.pi} :=
      fun j => Ioo_subset_Icc_self (hOBox hx j)
    obtain ⟨hFirst, hZeroth⟩ := hCoeff' x hClosed
    constructor
    · intro j
      rw [hFirst j, hθ'x, one_smul, add_comm (a (1 : G4) j), sub_add_cancel]
    · rw [hZeroth, hθ'x, one_smul]
  intro r
  obtain ⟨c, hc, hRegR⟩ := hAllReg r
  refine ⟨c, hc, ?_⟩
  intro u f huSupp hDual
  let f' : S' r := ⟨(f : G r), (hS' r (f : G r)).mpr ((hS r (f : G r)).mp f.2)⟩
  have hfJr : Jr' r f' = Jr r f := (hJr' r f').trans (hJr r f).symm
  have hDual' : ∀ v' : S1', inner ℝ u (P' v') = inner ℝ (Jr' r f') (J' v') := by
    intro v'
    let v : S1 := ⟨(v' : W1), (hS1 (v' : W1)).mpr ((hS1' (v' : W1)).mp v'.2)⟩
    have hvJ : J' v' = J v := (hJ' v').trans (hJ v).symm
    have hInnerEq : inner ℝ u (P' v') = inner ℝ u (P v) := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [huSupp, hP v, hP' v'] with z hz0 hPv hPv'
      by_cases hzO : readBox z ∈ O
      · obtain ⟨hA83, hB83⟩ := hMatch83 (readBox z) hzO
        obtain ⟨hA75, hB75⟩ := hMatch75 (readBox z) hzO
        have hVal : P' v' z = P v z := by
          rw [hPv', hPv, hB75, hB83, hvJ]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [hA75 j, hA83 j]
        rw [hVal]
      · rw [hz0 hzO, inner_zero_left, inner_zero_left]
    rw [hInnerEq, hfJr, hvJ]
    exact hDual v
  obtain ⟨z', hz'Jr, hz'Norm⟩ := (hRegR u f').2 hDual'
  let z : S (r + 1) := ⟨(z' : G (r + 1)), (hS (r + 1) (z' : G (r + 1))).mpr
    ((hS' (r + 1) (z' : G (r + 1))).mp z'.2)⟩
  refine ⟨z, ?_, ?_⟩
  · exact (hJr (r + 1) z).trans ((hJr' (r + 1) z').symm.trans hz'Jr)
  · exact hz'Norm

private theorem body_adjoint_higher_regularity
    {U O K : Set (EuclideanSpace ℝ (Fin 4))}
    (hU : IsOpen U) (hO : IsOpen O) (hCompact : IsCompact (closure O))
    (hClosure : closure O ⊆ U) (hK : IsCompact K) (hKO : K ⊆ O)
    (hOBox : O ⊆ {x : EuclideanSpace ℝ (Fin 4) | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi})
    {χ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hχCompact : HasCompactSupport χ) (hχSupport : tsupport χ ⊆ O)
    (hχOne : K ⊆ interior {x | χ x = 1})
    (hRead : MeasurePreserving
      (fun z : UnitAddTorus (Fin 4) =>
        (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
          (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : EuclideanSpace ℝ (Fin 4)))
      (volume : Measure (UnitAddTorus (Fin 4)))
      (ENNReal.ofReal (((2 * Real.pi) ^ 4)⁻¹) •
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
          {x : EuclideanSpace ℝ (Fin 4) | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}))
    (hReadInverse : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 4) | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi},
      (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ))
        (fun j : Fin 4 => ((WithLp.ofLp x j / (2 * Real.pi) : ℝ) : UnitAddCircle))).1) :
        EuclideanSpace ℝ (Fin 4)) = x)
    {S1 : Submodule ℝ (PiLp 2 (fun _ : Option (Fin 4) =>
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))))}
    {J P Pstar : S1 →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))}
    (hJInj : Function.Injective J)
    (hGraph2 : ∀ u f : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4))),
      (∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔ ∃ x : S1, J x = u ∧ Pstar x = f)
    {S : ∀ r : ℕ, Submodule ℝ (PiLp 2 (fun _ : Σ k : Fin (r + 1), Fin k.val → Fin 4 =>
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))))}
    (hS : ∀ r z, z ∈ S r ↔
      ∀ (a : Σ k : Fin (r + 1), Fin k.val → Fin 4) (i : Fin 3 × Fin 4) (k : Fin 4 → ℤ),
        UnitAddTorus.mFourierCoeff
          (fun p : UnitAddTorus (Fin 4) => (WithLp.ofLp (WithLp.ofLp z a p) i : ℂ)) k =
        (∏ j : Fin a.1.val, Complex.I * (k (a.2 j) : ℂ)) *
          UnitAddTorus.mFourierCoeff
            (fun p : UnitAddTorus (Fin 4) =>
              (WithLp.ofLp (WithLp.ofLp z ⟨⟨0, Nat.succ_pos r⟩, fun q : Fin 0 => Fin.elim0 q⟩ p) i : ℂ)) k)
    {Jr : ∀ r : ℕ, S r →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))}
    (hJrInj : ∀ r, Function.Injective (Jr r))
    (hJr : ∀ r (z : S r), Jr r z = WithLp.ofLp (z : PiLp 2 (fun _ : Σ k : Fin (r + 1), Fin k.val → Fin 4 =>
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))))
      ⟨⟨0, Nat.succ_pos r⟩, fun q : Fin 0 => Fin.elim0 q⟩)
    {periodize : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))}
    {restrictBody : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O)}
    (hPeriodize : ∀ u, (fun z => periodize u z) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
      fun z => O.indicator (fun x => u x)
        (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
          (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)))
    (hRestrict : ∀ u, (fun x => restrictBody u x) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O]
      fun x => u (fun j : Fin 4 => ((WithLp.ofLp x j / (2 * Real.pi) : ℝ) : UnitAddCircle)))
    (hLeft : restrictBody.comp periodize = ContinuousLinearMap.id ℝ _)
    (hNorm : ∀ u, ‖periodize u‖ ^ 2 = (((2 * Real.pi) ^ 4)⁻¹) * ‖u‖ ^ 2)
    {Cut : ∀ r : ℕ, S r →L[ℝ] S r} {Psh : ∀ r : ℕ, S (r + 1) →L[ℝ] S r}
    (hCutValue : ∀ r (u : S r), (fun z => Jr r (Cut r u) z) =ᵐ[(volume : Measure (UnitAddTorus (Fin 4)))]
      fun z => χ (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)) • Jr r u z)
    (hCutSupport : ∀ r (u : S r) (a : Σ k : Fin (r + 1), Fin k.val → Fin 4),
      ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin 4))),
        (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
          (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : EuclideanSpace ℝ (Fin 4)) ∉ tsupport χ →
        WithLp.ofLp (Cut r u : PiLp 2 (fun _ : Σ k : Fin (r + 1), Fin k.val → Fin 4 =>
          Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4))))) a z = 0)
    (hHighPsh : ∀ r (u : S (r + 1)), ∃ u1 : S1, J u1 = Jr (r + 1) u ∧ Jr r (Psh r u) = Pstar u1)
    {Gs Gt : EuclideanSpace ℝ (Fin 4) → (EuclideanSpace ℝ (Fin 3 × Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 4))}
    (hGsSmooth : ContDiffOn ℝ ∞ Gs U) (hGtSmooth : ContDiffOn ℝ ∞ Gt U)
    (hGtPos : ∀ x ∈ U, ∀ z : EuclideanSpace ℝ (Fin 3 × Fin 4), z ≠ 0 → 0 < inner ℝ (Gt x z) z)
    {Ms Mt Nt : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O)}
    (hMs : ∀ f, (fun x => Ms f x) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O] fun x => Gs x (f x))
    (hMt : ∀ f, (fun x => Mt f x) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O] fun x => Gt x (f x))
    (hNtMt : Nt.comp Mt = ContinuousLinearMap.id ℝ _)
    {Adj : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) →
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O) → Prop}
    (hAdjFwd : ∀ y z,
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O, x ∉ K → y x = 0) →
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict O, x ∉ K → z x = 0) →
      Adj y z → ∃ v : S1, J v = periodize (Mt y) ∧ Pstar v = periodize (Ms z))
    (hReg : ∀ r : ℕ, ∃ c > (0 : ℝ),
      ∀ (u : Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (volume : Measure (UnitAddTorus (Fin 4)))) (f : S r),
        (∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin 4))),
          (WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc
            (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : EuclideanSpace ℝ (Fin 4)) ∉ O → u z = 0) →
        (∀ v : S1, inner ℝ u (P v) = inner ℝ (Jr r f) (J v)) →
        ∃ z : S (r + 1), Jr (r + 1) z = u ∧ ‖z‖ ≤ c * (‖f‖ + ‖u‖)) :
    let E := EuclideanSpace ℝ (Fin 4)
    let C := EuclideanSpace ℝ (Fin 3 × Fin 4)
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let flat := (volume : Measure E).restrict O
    let F := Lp C 2 flat
    let Words := fun r : ℕ => Σ k : Fin (r + 1), Fin k.val → Fin 4
    let Weak := fun (r : ℕ) (jets : List (Fin 4) → F) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
        ∀ v : E → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
          (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
            -(∫ x : E, inner ℝ (jets word x) (fderiv ℝ v x (d i)) ∂flat)
    ∀ r : ℕ, ∃ Cr > (0 : ℝ), ∀ (y : F) (rhs : List (Fin 4) → F),
      (∀ᵐ x : E ∂flat, x ∉ K → y x = 0) → Weak r rhs →
      (∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ K → rhs word x = 0) → Adj y (rhs []) →
      ∃ (v : S (r + 1)) (yjets : List (Fin 4) → F),
        Weak (r + 1) yjets ∧ yjets [] = y ∧
        Jr (r + 1) v = periodize (Mt y) ∧
        Jr r (Psh r v) = periodize (Ms (rhs [])) ∧
        (∀ word, word.length ≤ r + 1 → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → yjets word x = 0) ∧
        ∀ word, word.length ≤ r + 1 →
          ‖yjets word‖ ≤ Cr * (‖y‖ + ∑ a : Words r, ‖rhs (List.ofFn a.2)‖) := by
  intro E C d flat F Words Weak
  let w : ℝ := 2 * Real.pi
  let T := UnitAddTorus (Fin 4)
  let ν : Measure T := volume
  let H := Lp C 2 ν
  let G := fun r : ℕ => PiLp 2 (fun _ : Words r => H)
  let zword := fun r : ℕ => (⟨⟨0, Nat.succ_pos r⟩, fun i : Fin 0 => Fin.elim0 i⟩ : Words r)
  let readBox : T → E := fun z =>
    (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
      (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
  have hOHaar : O ⊆ {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi} :=
    fun x hx j => Ioo_subset_Ioc_self (hOBox hx j)
  have hχK (x : E) (hx : x ∈ K) : χ x = 1 :=
    show x ∈ {y : E | χ y = 1} from interior_subset (hχOne hx)
  obtain ⟨periodize', restrictBody', hPeriodize', hRestrict', _, _, _, hTransport'⟩ :=
    OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph.the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent
      hRead hReadInverse S hS O hO hOBox
  have hPerEq : periodize' = periodize := by
    ext u : 1
    apply Lp.ext
    filter_upwards [hPeriodize' u, hPeriodize u] with z h1 h2
    exact h1.trans h2.symm
  have hResEq : restrictBody' = restrictBody := by
    ext u : 1
    apply Lp.ext
    filter_upwards [hRestrict' u, hRestrict u] with x h1 h2
    exact h1.trans h2.symm
  rw [hPerEq, hResEq] at hTransport'
  have hEmptyWord (r : ℕ) : List.ofFn (zword r).2 = [] := List.ofFn_zero
  obtain ⟨GtInv, hGtInvSmooth, hNtPointwise⟩ :=
    pointwise_inverse_of_left_inverse (volume : Measure E) hU hO hCompact hClosure
      hGtSmooth hGtPos hMt hNtMt
  have hwPos : (0 : ℝ) < w := by positivity
  have hw2Pos : (0 : ℝ) < w ^ 2 := by positivity
  have hw4Pos : (0 : ℝ) < w ^ 4 := by positivity
  have hw4Ne : (w ^ 4 : ℝ) ≠ 0 := hw4Pos.ne'
  intro r
  obtain ⟨Ds, hDsPos, hMulGs⟩ :=
    ordered_multiplication d (volume : Measure E) hU hO hCompact hClosure hGsSmooth hMs r
  obtain ⟨DtInv, hDtInvPos, hMulGtInv⟩ :=
    ordered_multiplication d (volume : Measure E) hU hO hCompact hClosure hGtInvSmooth hNtPointwise (r + 1)
  obtain ⟨c75, hc75Pos, hLift⟩ := hReg r
  let Kcard : ℝ := (Fintype.card (Words r) : ℝ) * Ds
  have hKcard : 0 ≤ Kcard := mul_nonneg (Nat.cast_nonneg _) hDsPos.le
  let Acoef : ℝ := Real.sqrt Kcard + ‖Mt‖ + 1
  have hAcoefPos : 0 < Acoef := by positivity
  let Cr : ℝ := Real.sqrt DtInv * c75 * Acoef
  have hCrPos : 0 < Cr := mul_pos (mul_pos (Real.sqrt_pos.mpr hDtInvPos) hc75Pos) hAcoefPos
  refine ⟨Cr, hCrPos, ?_⟩
  intro y rhs hySupp hrhsWeak hrhsSupp hAdj
  obtain ⟨v1, hv1J, hv1Pstar⟩ := hAdjFwd y (rhs []) hySupp (hrhsSupp [] (by simp)) hAdj
  have hWeakDual : ∀ u : S1, inner ℝ (periodize (Mt y)) (P u) =
      inner ℝ (periodize (Ms (rhs []))) (J u) :=
    (hGraph2 (periodize (Mt y)) (periodize (Ms (rhs [])))).mpr ⟨v1, hv1J, hv1Pstar⟩
  obtain ⟨mrhs, hmrhsWeak, hmrhs0, hmrhsBound, hmrhsSuppGen⟩ := hMulGs rhs hrhsWeak
  have hmrhsSupp : ∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ K → mrhs word x = 0 :=
    hmrhsSuppGen K hrhsSupp
  obtain ⟨f, hfSlots, hfEnergy⟩ := (hTransport' r K hK hKO).1 mrhs hmrhsWeak hmrhsSupp
  have hfJr : Jr r f = periodize (Ms (rhs [])) := by
    rw [hJr r f, ← hmrhs0, ← hEmptyWord r]
    exact hfSlots (zword r)
  have hPerMtyO : ∀ᵐ z : T ∂ν, readBox z ∉ O → periodize (Mt y) z = 0 := by
    filter_upwards [hPeriodize (Mt y)] with z hz hzO
    rw [hz, Set.indicator_of_notMem hzO]
  obtain ⟨v, hvJr, hvNorm⟩ := hLift (periodize (Mt y)) f hPerMtyO (by rwa [hfJr])
  obtain ⟨u1, hu1J, hu1Pstar⟩ := hHighPsh r v
  have hu1Eq : u1 = v1 := hJInj (hu1J.trans (hvJr.trans hv1J.symm))
  have hvPsh : Jr r (Psh r v) = periodize (Ms (rhs [])) := by
    rw [hu1Pstar, hu1Eq, hv1Pstar]
  have hMtyK : ∀ᵐ x : E ∂flat, x ∉ K → Mt y x = 0 := by
    filter_upwards [hMt y, hySupp] with x hmt hyx hxK
    rw [hmt, hyx hxK, map_zero]
  have hPerMtyK : ∀ᵐ z : T ∂ν, readBox z ∉ K → periodize (Mt y) z = 0 :=
    periodized_support hO.measurableSet hOHaar hRead (hPeriodize (Mt y)) hMtyK
  have hFixed : Cut (r + 1) v = v := by
    apply hJrInj (r + 1)
    apply Lp.ext
    filter_upwards [hCutValue (r + 1) v, hPerMtyK] with z hz hSupp
    rw [hz, hvJr]
    by_cases hx : readBox z ∈ K
    · rw [hχK _ hx, one_smul]
    · rw [hSupp hx, smul_zero]
  have hvSupp (a : Words (r + 1)) : ∀ᵐ z : T ∂ν, readBox z ∉ tsupport χ →
      WithLp.ofLp (v : G (r + 1)) a z = 0 := by
    simpa only [hFixed] using hCutSupport (r + 1) v a
  obtain ⟨mtyjets, hmtyWeak, hmtyRead, hmtySupp, hmtyPer⟩ :=
    (hTransport' (r + 1) (tsupport χ) hχCompact hχSupport).2 v hvSupp
  have hmty0 : mtyjets [] = Mt y := by
    have h0 := hmtyRead (zword (r + 1))
    rw [hEmptyWord (r + 1)] at h0
    rw [h0, ← hJr (r + 1) v, hvJr]
    exact DFunLike.congr_fun hLeft (Mt y)
  obtain ⟨yjets, hyjetsWeak, hyjets0, hyjetsBound, hyjetsSuppGen⟩ := hMulGtInv mtyjets hmtyWeak
  have hyjetsZero : yjets [] = y := by
    rw [hyjets0, hmty0]
    exact DFunLike.congr_fun hNtMt y
  have hyjetsSupp : ∀ word, word.length ≤ r + 1 → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → yjets word x = 0 :=
    hyjetsSuppGen (tsupport χ) hmtySupp
  refine ⟨v, yjets, hyjetsWeak, hyjetsZero, hvJr, hvPsh, hyjetsSupp, ?_⟩
  have hmtySumEq : (∑ a : Words (r + 1), ‖mtyjets (List.ofFn a.2)‖ ^ 2) = w ^ 4 * ‖v‖ ^ 2 := by
    have hTerm (a : Words (r + 1)) :
        ‖mtyjets (List.ofFn a.2)‖ ^ 2 = w ^ 4 * ‖WithLp.ofLp (v : G (r + 1)) a‖ ^ 2 := by
      have hN := hNorm (mtyjets (List.ofFn a.2))
      rw [hmtyPer a] at hN
      have hMul := congrArg (w ^ 4 * ·) hN
      dsimp only at hMul
      rw [← mul_assoc, mul_inv_cancel₀ hw4Ne, one_mul] at hMul
      exact hMul.symm
    calc
      ∑ a : Words (r + 1), ‖mtyjets (List.ofFn a.2)‖ ^ 2
          = ∑ a : Words (r + 1), w ^ 4 * ‖WithLp.ofLp (v : G (r + 1)) a‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => hTerm a
      _ = w ^ 4 * ∑ a : Words (r + 1), ‖WithLp.ofLp (v : G (r + 1)) a‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ = w ^ 4 * ‖(v : G (r + 1))‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
      _ = w ^ 4 * ‖v‖ ^ 2 := rfl
  have hPerMtyBound : w ^ 2 * ‖periodize (Mt y)‖ ≤ ‖Mt‖ * ‖y‖ := by
    have hSq : (w ^ 2 * ‖periodize (Mt y)‖) ^ 2 ≤ ‖Mt y‖ ^ 2 := by
      have hEq : (w ^ 2 * ‖periodize (Mt y)‖) ^ 2 = ‖Mt y‖ ^ 2 := by
        calc
          (w ^ 2 * ‖periodize (Mt y)‖) ^ 2 = w ^ 4 * ‖periodize (Mt y)‖ ^ 2 := by ring
          _ = w ^ 4 * ((w ^ 4)⁻¹ * ‖Mt y‖ ^ 2) := by rw [hNorm (Mt y)]
          _ = (w ^ 4 * (w ^ 4)⁻¹) * ‖Mt y‖ ^ 2 := by ring
          _ = ‖Mt y‖ ^ 2 := by rw [mul_inv_cancel₀ hw4Ne, one_mul]
      exact hEq.le
    exact (le_of_sq_le_sq (norm_nonneg _) hSq).trans (Mt.le_opNorm y)
  have hfBound : w ^ 2 * ‖f‖ ≤ Real.sqrt Kcard * ∑ b : Words r, ‖rhs (List.ofFn b.2)‖ := by
    let Rsum : ℝ := ∑ b : Words r, ‖rhs (List.ofFn b.2)‖
    have hRsum : 0 ≤ Rsum := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hSumSq : (∑ b : Words r, ‖rhs (List.ofFn b.2)‖ ^ 2) ≤ Rsum ^ 2 :=
      sum_sq_le_sq_sum (fun b : Words r => ‖rhs (List.ofFn b.2)‖) (fun _ => norm_nonneg _)
    have hMrhsSum : (∑ a : Words r, ‖mrhs (List.ofFn a.2)‖ ^ 2) ≤
        Kcard * ∑ b : Words r, ‖rhs (List.ofFn b.2)‖ ^ 2 := by
      calc
        ∑ a : Words r, ‖mrhs (List.ofFn a.2)‖ ^ 2
            ≤ ∑ _ : Words r, Ds * ∑ b : Words r, ‖rhs (List.ofFn b.2)‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          apply hmrhsBound (List.ofFn a.2)
          rw [List.length_ofFn]
          exact Nat.le_of_lt_succ a.1.isLt
        _ = (Fintype.card (Words r) : ℝ) * (Ds * ∑ b : Words r, ‖rhs (List.ofFn b.2)‖ ^ 2) := by simp
        _ = Kcard * ∑ b : Words r, ‖rhs (List.ofFn b.2)‖ ^ 2 := by dsimp only [Kcard]; ring
    have hSq : (w ^ 2 * ‖f‖) ^ 2 ≤ (Real.sqrt Kcard * Rsum) ^ 2 := by
      calc
        (w ^ 2 * ‖f‖) ^ 2 = w ^ 4 * ‖f‖ ^ 2 := by ring
        _ = w ^ 4 * ((w ^ 4)⁻¹ * ∑ a : Words r, ‖mrhs (List.ofFn a.2)‖ ^ 2) := by rw [hfEnergy]
        _ = (w ^ 4 * (w ^ 4)⁻¹) * ∑ a : Words r, ‖mrhs (List.ofFn a.2)‖ ^ 2 := by ring
        _ = ∑ a : Words r, ‖mrhs (List.ofFn a.2)‖ ^ 2 := by rw [mul_inv_cancel₀ hw4Ne, one_mul]
        _ ≤ Kcard * ∑ b : Words r, ‖rhs (List.ofFn b.2)‖ ^ 2 := hMrhsSum
        _ ≤ Kcard * Rsum ^ 2 := mul_le_mul_of_nonneg_left hSumSq hKcard
        _ = (Real.sqrt Kcard * Rsum) ^ 2 := by rw [mul_pow, Real.sq_sqrt hKcard]
    exact le_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) hRsum) hSq
  have hvScaled : w ^ 2 * ‖v‖ ≤ c75 * (Acoef * (‖y‖ + ∑ b : Words r, ‖rhs (List.ofFn b.2)‖)) := by
    let Rsum : ℝ := ∑ b : Words r, ‖rhs (List.ofFn b.2)‖
    have hRsum : 0 ≤ Rsum := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hInner : w ^ 2 * ‖f‖ + w ^ 2 * ‖periodize (Mt y)‖ ≤ Acoef * (‖y‖ + Rsum) := by
      have h1 : w ^ 2 * ‖f‖ ≤ Acoef * Rsum := by
        refine hfBound.trans (mul_le_mul_of_nonneg_right ?_ hRsum)
        dsimp only [Acoef]
        linarith only [norm_nonneg Mt]
      have h2 : w ^ 2 * ‖periodize (Mt y)‖ ≤ Acoef * ‖y‖ := by
        refine hPerMtyBound.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
        dsimp only [Acoef]
        linarith only [Real.sqrt_nonneg Kcard]
      linarith only [h1, h2]
    calc
      w ^ 2 * ‖v‖ ≤ w ^ 2 * (c75 * (‖f‖ + ‖periodize (Mt y)‖)) :=
        mul_le_mul_of_nonneg_left hvNorm hw2Pos.le
      _ = c75 * (w ^ 2 * ‖f‖ + w ^ 2 * ‖periodize (Mt y)‖) := by ring
      _ ≤ c75 * (Acoef * (‖y‖ + Rsum)) := mul_le_mul_of_nonneg_left hInner hc75Pos.le
  intro word hword
  have hYjetsSq : ‖yjets word‖ ^ 2 ≤ (Real.sqrt DtInv * (w ^ 2 * ‖v‖)) ^ 2 := by
    calc
      ‖yjets word‖ ^ 2 ≤ DtInv * ∑ a : Words (r + 1), ‖mtyjets (List.ofFn a.2)‖ ^ 2 :=
        hyjetsBound word hword
      _ = DtInv * (w ^ 4 * ‖v‖ ^ 2) := by rw [hmtySumEq]
      _ = (Real.sqrt DtInv * (w ^ 2 * ‖v‖)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hDtInvPos.le]
        ring
  have hYjetsLe : ‖yjets word‖ ≤ Real.sqrt DtInv * (w ^ 2 * ‖v‖) :=
    le_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hw2Pos.le (norm_nonneg _))) hYjetsSq
  calc
    ‖yjets word‖ ≤ Real.sqrt DtInv * (w ^ 2 * ‖v‖) := hYjetsLe
    _ ≤ Real.sqrt DtInv * (c75 * (Acoef * (‖y‖ + ∑ b : Words r, ‖rhs (List.ofFn b.2)‖))) :=
      mul_le_mul_of_nonneg_left hvScaled (Real.sqrt_nonneg _)
    _ = Cr * (‖y‖ + ∑ b : Words r, ‖rhs (List.ofFn b.2)‖) := by dsimp only [Cr]; ring

end RegularityTransfer

section PublicTheorem

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000

/-- On the same original density-conjugated physical body chart and physical Gram operators of AGY83,
any compactly supported weak adjoint pair `Adj y (rhs [])` with order-`r` weak jets for `rhs`
raises `y` to the same order-`r + 1` periodic and local physical weak jets with uniform norm
control and unchanged `Psh` evaluation. -/
theorem the_same_original_physical_weak_body_adjoint_gains_one_jet_order :
let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let a0 := a (1 : G4)
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let W2 := PiLp 2 (fun _ : Option (Fin 4 × Option (Fin 4)) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    let jet2 := fun (u : W2) =>
      (∀ (r : I) (i : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, none))) r k = mult i k * fc (WithLp.ofLp u none) r k) ∧
      (∀ (r : I) (i j : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, some j))) r k =
          mult j k * fc (WithLp.ofLp u (some (i, none))) r k)
    ∀ (κ : Fin 3 → Fin 3 → Fin 3 → ℝ),
    ∃ δ > 0, ∀ (U O : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ ρ : E → ℝ),
    IsOpen U → IsOpen O → IsCompact (closure O) → closure O ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U → ContDiffOn ℝ ∞ ρ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x ∧ 0 < ρ x) →
    let ψ := fun x : E => Real.sqrt (ρ x)
    let weight := fun x : E => φ x / ψ x
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ weight x (d j) / weight x) • ContinuousLinearMap.id ℝ C)
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ closure O ⊆ interior {x : E | θ x = 1} ∧
    ∃ (Aper : Fin 4 → E → M) (Bper : E → M),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        let t : E := WithLp.toLp 2 (fun i => w * (n i : ℝ))
        (∀ j, Aper j (x + t) = Aper j x) ∧ Bper (x + t) = Bper x) ∧
      (∀ x ∈ closedBox, (∀ j, Aper j x = a0 j + θ x • (Aphys j x - a0 j)) ∧
        Bper x = θ x • lower x) ∧
      (∀ j x, ‖Aper j x - a0 j‖ ≤ (1 / 16 : ℝ)) ∧
      MeasurePreserving readBox ν (ENNReal.ofReal ((w ^ 4)⁻¹) • (volume : Measure E).restrict haarBox) ∧
      (∀ x ∈ haarBox, readBox (toT x) = x) ∧
    ∃ (S1 : Submodule ℝ W1) (S2 : Submodule ℝ W2),
      IsClosed (S1 : Set W1) ∧ IsClosed (S2 : Set W2) ∧
      (∀ u : W1, u ∈ S1 ↔ jet1 u) ∧ (∀ u : W2, u ∈ S2 ↔ jet2 u) ∧
    ∃ (J : S1 →L[ℝ] H) (I21 : S2 →L[ℝ] S1) (P Pstar : S1 →L[ℝ] H),
      Function.Injective J ∧
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) ∧
      (∀ z : S2, J (I21 z) = WithLp.ofLp (z : W2) none ∧ ∀ j : Fin 4,
        WithLp.ofLp (I21 z : W1) (some j) = WithLp.ofLp (z : W2) (some (j, none))) ∧
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) ∧
      (∀ v : S1, (fun z => Pstar v z) =ᵐ[ν] fun z =>
        -(∑ j : Fin 4, (Aper j (readBox z)).adjoint (WithLp.ofLp (v : W1) (some j) z)) +
          ((Bper (readBox z)).adjoint -
            ∑ j : Fin 4, (fderiv ℝ (Aper j) (readBox z) (d j)).adjoint) (J v z)) ∧
      (∀ u v : S1, inner ℝ (P u) (J v) = inner ℝ (J u) (Pstar v)) ∧
      (∀ f : E → C, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ interior {x : E | θ x = 1} ∩ U →
        ∃ u : S1, (fun z => J u z) =ᵐ[ν] f ∘ readBox ∧
        (∀ j : Fin 4, (fun z => WithLp.ofLp (u : W1) (some j) z) =ᵐ[ν]
          fun z => fderiv ℝ f (readBox z) (d j)) ∧
        (fun z => P u z) =ᵐ[ν] fun z =>
          (∑ j : Fin 4, Aphys j (readBox z) (fderiv ℝ f (readBox z) (d j))) +
            lower (readBox z) (f (readBox z))) ∧
      (∃ c > 0, ∀ u : S1, ‖u‖ ≤ c * (‖P u‖ + ‖J u‖) ∧
        ‖u‖ ≤ c * (‖Pstar u‖ + ‖J u‖)) ∧
      (∀ u f : H,
        ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ P x = f) ∧
        ((∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ Pstar x = f)) ∧
      let Words := fun r : ℕ => Σ k : Fin (r + 1), Fin k.val → Fin 4
      let G := fun (r : ℕ) => PiLp 2 (fun _ : Words r => H)
      let zword := fun r : ℕ => (⟨⟨0, Nat.succ_pos r⟩, fun i : Fin 0 => Fin.elim0 i⟩ : Words r)
      let mword := fun (r : ℕ) (a : Words r) (k : Fin 4 → ℤ) =>
        ∏ i : Fin a.1.val, mult (a.2 i) k
      let jeth := fun (r : ℕ) (z : G r) =>
        ∀ (a : Words r) (i : I) (k : Fin 4 → ℤ),
          fc (WithLp.ofLp z a) i k = mword r a k * fc (WithLp.ofLp z (zword r)) i k
      ∃ (S : ∀ r : ℕ, Submodule ℝ (G r)),
        (∀ r, IsClosed (S r : Set (G r))) ∧
        (∀ r z, z ∈ S r ↔ jeth r z) ∧
        ∃ (Jr : ∀ r : ℕ, S r →L[ℝ] H),
          (∀ r, Function.Injective (Jr r)) ∧
          (∀ r (z : S r), Jr r z = WithLp.ofLp (z : G r) (zword r)) ∧
          (∀ r, ∃ Idown : S (r + 1) →L[ℝ] S r,
            Function.Injective Idown ∧ (Jr r).comp Idown = Jr (r + 1) ∧
            ∀ (z : S (r + 1)) (a : Words r),
              WithLp.ofLp (Idown z : G r) a =
                WithLp.ofLp (z : G (r + 1)) ⟨Fin.castLE (Nat.le_succ (r + 1)) a.1, a.2⟩) ∧

          let flat := (volume : Measure E).restrict O
          let F := Lp C 2 flat
          let deltaLocal := fun (j : Fin 4) (v : E → C) x => fderiv ℝ v x (d j)
          let Weak := fun (r : ℕ) (jets : List (Fin 4) → F) =>
            ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
              ∀ v : E → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ x : E, inner ℝ (jets (i::word) x) (v x) ∂flat) =
                  -(∫ x : E, inner ℝ (jets word x) (deltaLocal i v x) ∂flat);
          let slot := fun (r : ℕ) (j : Fin 4) =>
            (⟨⟨1, by omega⟩, fun _ => j⟩ : Words (r + 1))
          ∃ (periodize : F →L[ℝ] H) (restrictBody : H →L[ℝ] F),
            (∀ u : F, (fun z : T => periodize u z) =ᵐ[ν]
              fun z => O.indicator (fun x : E => u x) (readBox z)) ∧
            (∀ u : H, (fun x : E => restrictBody u x) =ᵐ[flat] fun x => u (toT x)) ∧
            restrictBody.comp periodize = ContinuousLinearMap.id ℝ F ∧
            (∀ u : F, ‖periodize u‖^2 = ((w^4)⁻¹) * ‖u‖^2) ∧
            ∀ (K : Set E), IsCompact K → K ⊆ O →
              ∃ (χ : E → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
                K ⊆ interior {x : E | χ x = 1} ∧
              ∃ (Cut : ∀ r : ℕ, S r →L[ℝ] S r)
                (Ph Psh : ∀ r : ℕ, S (r + 1) →L[ℝ] S r),
                (∀ r (u : S r), (fun z : T => Jr r (Cut r u) z) =ᵐ[ν]
                  fun z => χ (readBox z) • Jr r u z) ∧
                (∀ r (u : S r) (a : Words r), ∀ᵐ z : T ∂ν, readBox z ∉ tsupport χ →
                  WithLp.ofLp (Cut r u : G r) a z = 0) ∧
                (∀ r (u : S (r + 1)),
                  ∃ u1 : S1, J u1 = Jr (r + 1) u ∧
                    (∀ j : Fin 4, WithLp.ofLp (u1 : W1) (some j) = WithLp.ofLp (u : G (r + 1)) (slot r j)) ∧
                    Jr r (Ph r u) = P u1 ∧ Jr r (Psh r u) = Pstar u1) ∧
                ∀ (A : Fin 4 → F →L[ℝ] F) (B : F →L[ℝ] F),
                  (∀ j (u : F), (fun x : E => A j u x) =ᵐ[flat] fun x => Aphys j x (u x)) →
                  (∀ u : F, (fun x : E => B u x) =ᵐ[flat] fun x => lower x (u x)) →
                  let Q := fun (jets : List (Fin 4) → F) =>
                    (∑ j : Fin 4, A j (jets [j])) + B (jets []);
                  (∀ r : ℕ,
                    (∀ (jets : List (Fin 4) → F), Weak (r+1) jets →
                      (∀ word, word.length ≤ r+1 → ∀ᵐ x : E ∂flat, x ∉ K → jets word x = 0) →
                      ∃ u : S (r+1),
                        (∀ a : Words (r+1),
                          WithLp.ofLp (u : G (r+1)) a = periodize (jets (List.ofFn a.2))) ∧
                        ‖u‖^2 = ((w^4)⁻¹) * ∑ a : Words (r+1), ‖jets (List.ofFn a.2)‖^2 ∧
                        Jr r (Ph r u) = periodize (Q jets) ∧
                        ∃ out : List (Fin 4) → F,
                          Weak r out ∧ out [] = Q jets ∧
                          (∀ a : Words r, periodize (out (List.ofFn a.2)) =
                            WithLp.ofLp (Ph r u : G r) a) ∧
                          (∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → out word x = 0)) ∧
                    (∀ u : S (r+1),
                      (∀ a : Words (r+1), ∀ᵐ z : T ∂ν, readBox z ∉ K →
                        WithLp.ofLp (u : G (r+1)) a z = 0) →
                      ∃ jets : List (Fin 4) → F,
                        Weak (r+1) jets ∧
                        (∀ a : Words (r+1), jets (List.ofFn a.2) =
                          restrictBody (WithLp.ofLp (u : G (r+1)) a)) ∧
                        (∀ word, word.length ≤ r+1 → ∀ᵐ x : E ∂flat, x ∉ K → jets word x = 0) ∧
                        restrictBody (Jr r (Ph r u)) = Q jets)) ∧
                  ∀ (Gs Gt : E → M),
                    ContDiffOn ℝ ∞ Gs U → ContDiffOn ℝ ∞ Gt U →
                    (∀ x ∈ U, (Gs x).adjoint = Gs x ∧ (Gt x).adjoint = Gt x) →
                    (∀ x ∈ U, ∀ z : C, z ≠ 0 →
                      0 < inner ℝ (Gs x z) z ∧ 0 < inner ℝ (Gt x z) z) →
                    ∀ (Ms Ns Mt Nt : F →L[ℝ] F),
                    (∀ f : F, (fun x : E => Ms f x) =ᵐ[flat] fun x => Gs x (f x)) →
                    (∀ f : F, (fun x : E => Mt f x) =ᵐ[flat] fun x => Gt x (f x)) →
                    Ms.comp Ns = ContinuousLinearMap.id ℝ F →
                    Ns.comp Ms = ContinuousLinearMap.id ℝ F →
                    Mt.comp Nt = ContinuousLinearMap.id ℝ F →
                    Nt.comp Mt = ContinuousLinearMap.id ℝ F →
                    let Test := fun (v : E → C) =>
                      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
                    let Pair := F × (Fin 4 → F);
                    let Core := {u : Pair | ∃ v : E → C, Test v ∧
                      ((fun x : E => u.1 x) =ᵐ[flat] v) ∧
                      ∀ j, (fun x : E => u.2 j x) =ᵐ[flat] deltaLocal j v};
                    let Q1 := fun (u : Pair) => (∑ j : Fin 4, A j (u.2 j)) + B u.1;
                    let Adj := fun (y z : F) =>
                      ∀ u ∈ closure Core, inner ℝ (Q1 u) (Mt y) = inner ℝ u.1 (Ms z);
                    let supported := fun (f : F) => ∀ᵐ x : E ∂flat, x ∉ K → f x = 0;
                    (∀ y z : F, supported y → supported z →
                      (Adj y z ↔ ∃ v : S1, J v = periodize (Mt y) ∧ Pstar v = periodize (Ms z))) ∧
                    (∀ r : ℕ, ∃ Cr > (0 : ℝ), ∀ (jets : List (Fin 4) → F),
                      Weak (r+1) jets → (∀ word, word.length ≤ r+1 → supported (jets word)) →
                      ∃ (v : S (r+1)) (out : List (Fin 4) → F),
                        Jr (r+1) v = periodize (Mt (jets [])) ∧
                        Jr r (Psh r v) = periodize (Ms (out [])) ∧
                        Weak r out ∧ Adj (jets []) (out []) ∧
                        (∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → out word x = 0) ∧
                        ∀ word, word.length ≤ r →
                          ‖out word‖ ≤ Cr * ∑ a : Words (r+1), ‖jets (List.ofFn a.2)‖) ∧
                    ∀ r : ℕ, ∃ Cr > (0 : ℝ), ∀ (y : F) (rhs : List (Fin 4) → F),
                      supported y → Weak r rhs →
                      (∀ word, word.length ≤ r → supported (rhs word)) → Adj y (rhs []) →
                      ∃ (v : S (r+1)) (yjets : List (Fin 4) → F),
                        Weak (r+1) yjets ∧ yjets [] = y ∧
                        Jr (r+1) v = periodize (Mt y) ∧
                        Jr r (Psh r v) = periodize (Ms (rhs [])) ∧
                        (∀ word, word.length ≤ r+1 →
                          ∀ᵐ x : E ∂flat, x ∉ tsupport χ → yjets word x = 0) ∧
                        ∀ word, word.length ≤ r+1 →
                          ‖yjets word‖ ≤ Cr * (‖y‖ + ∑ a : Words r, ‖rhs (List.ofFn a.2)‖)
:= by
  intro E _I _C _M _G4 _d _w box closedBox _haarBox _Hodge _b _raw _a a0 _T _ν _readBox _toT _H _W1 _W2
    _fc _mult _jet1 _jet2 κ
  obtain ⟨δ83, hδ83, hBody83⟩ :=
    OriginalASDPhysicalBodyAdjointIsItsActualPeriodicGraph.the_same_original_physical_body_adjoint_is_the_periodic_weak_and_higher_graph κ
  obtain ⟨δ75, hδ75, hBody75⟩ := agy75_dual_regularity_on_body κ
  refine ⟨min δ83 δ75, lt_min hδ83 hδ75, ?_⟩
  intro U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox hg hΓ hAref hφ hρ hData
    _ψ _weight Aphys _cov lower
  have hData83 : ∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ83 ∧ 0 < φ x ∧ 0 < ρ x :=
    fun x hx => ⟨(hData x hx).1, lt_of_lt_of_le (hData x hx).2.1 (min_le_left _ _),
      (hData x hx).2.2.1, (hData x hx).2.2.2⟩
  have hData75 : ∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ75 ∧ 0 < φ x ∧ 0 < ρ x :=
    fun x hx => ⟨(hData x hx).1, lt_of_lt_of_le (hData x hx).2.1 (min_le_right _ _),
      (hData x hx).2.2.1, (hData x hx).2.2.2⟩
  have hInst83 := hBody83 U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox
    hg hΓ hAref hφ hρ hData83
  obtain ⟨θ, hθ, hθCompact, hθSupport, hθBounds, hθOne, r1⟩ := hInst83
  obtain ⟨Aper, Bper, hAper, hBper, hPeriodic, hCoeff, hSmall, hRead, hReadInverse, r2⟩ := r1
  obtain ⟨S1, S2, hS1Closed, hS2Closed, hS1, hS2, r3⟩ := r2
  obtain ⟨J, I21, P, Pstar, hJInj, hJ, hI21, hP, hPstar, hPair, hCore, hEstimate, hGraph, r4⟩ := r3
  obtain ⟨S, hSClosed, hS, r5⟩ := r4
  obtain ⟨Jr, hJrInj, hJr, hDown, r6⟩ := r5
  obtain ⟨periodize, restrictBody, hPeriodize, hRestrict, hLeft, hNorm, hCompactBody⟩ := r6
  have hOBox : O ⊆ box := (subset_closure.trans hClosure).trans hUbox
  have hMatch83 (x : E) (hx : x ∈ O) :
      (∀ j, Aper j x = Aphys j x) ∧ Bper x = lower x := by
    have hθx : θ x = 1 :=
      show x ∈ {y : E | θ y = 1} from interior_subset (hθOne (subset_closure hx))
    have hClosed : x ∈ closedBox := fun j => Ioo_subset_Icc_self (hOBox hx j)
    obtain ⟨hFirst, hZeroth⟩ := hCoeff x hClosed
    constructor
    · intro j
      rw [hFirst j, hθx, one_smul, add_comm (a0 j), sub_add_cancel]
    · rw [hZeroth, hθx, one_smul]
  have hReg75 := hBody75 U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox
    hg hΓ hAref hφ hρ hData75 Aper Bper hMatch83 S1 J P hS1 hJ hP S Jr hS hJr
  refine ⟨θ, hθ, hθCompact, hθSupport, hθBounds, hθOne, Aper, Bper,
    hAper, hBper, hPeriodic, hCoeff, hSmall, hRead, hReadInverse, ?_⟩
  refine ⟨S1, S2, hS1Closed, hS2Closed, hS1, hS2, J, I21, P, Pstar,
    hJInj, hJ, hI21, hP, hPstar, hPair, hCore, hEstimate, hGraph, ?_⟩
  intro _Words _G _zword _mword _jeth
  refine ⟨S, hSClosed, hS, Jr, hJrInj, hJr, hDown, ?_⟩
  intro _flat _F _deltaLocal _Weak _slot
  refine ⟨periodize, restrictBody, hPeriodize, hRestrict, hLeft, hNorm, ?_⟩
  intro K hK hKO
  obtain ⟨χ, hχ, hχCompact, hχSupport, hχOne, Cut, Ph, Psh,
      hCutValue, hCutSupport, hHighRows, hOps⟩ :=
    hCompactBody K hK hKO
  refine ⟨χ, hχ, hχCompact, hχSupport, hχOne, Cut, Ph, Psh,
    hCutValue, hCutSupport, hHighRows, ?_⟩
  intro A B hA hB _Q
  obtain ⟨hPrimal, hGram⟩ := hOps A B hA hB
  refine ⟨hPrimal, ?_⟩
  intro Gs Gt hGsSmooth hGtSmooth hGramSym hGramPos Ms Ns Mt Nt hMs hMt hMsNs hNsMs hMtNt hNtMt
    _Test _Pair _Core _Q1 _Adj _supported
  obtain ⟨hAdjChar, hAdjFwdJets⟩ :=
    hGram Gs Gt hGsSmooth hGtSmooth hGramSym hGramPos Ms Ns Mt Nt hMs hMt hMsNs hNsMs hMtNt hNtMt
  refine ⟨hAdjChar, hAdjFwdJets, ?_⟩
  exact body_adjoint_higher_regularity hU hO hCompact hClosure hK hKO hOBox
    hχCompact hχSupport hχOne hRead hReadInverse hJInj (fun u f => (hGraph u f).2)
    hS hJrInj hJr hPeriodize hRestrict hLeft hNorm hCutValue hCutSupport
    (fun r u => by
      obtain ⟨u1, hu1J, _, _, hu1Pstar⟩ := hHighRows r u
      exact ⟨u1, hu1J, hu1Pstar⟩)
    hGsSmooth hGtSmooth (fun x hx z hz => (hGramPos x hx z hz).2)
    hMs hMt hNtMt (fun y z hy hz h => (hAdjChar y z hy hz).mp h) hReg75

end PublicTheorem

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyWeakAdjointRaisesTheSameJets
