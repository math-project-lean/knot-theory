import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalASDTwoActualEndsHaveTheirRightCompactCutoffGraphDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention KnotHolonomy.Dots.Development SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113 ChernSimonsFunctional SourceMarkedFamilyAlignment SourceGenericRealTimeInverse Task0606TimeConvolution
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTwoEndsHaveAllOrderRightCompactCutoffGraphDefects

private abbrev JetWords (k : ℕ) := Σ i : Fin (k + 1), Fin (k + 1 - i.val)

private abbrev JetCarrier (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  PiLp 2 (fun _ : JetWords k => TimeL2 E)

private def jetIdx (k i j : ℕ) (h : i + j ≤ k) : JetWords k :=
  ⟨⟨i, by omega⟩, ⟨j, by change j < k + 1 - i; omega⟩⟩

private theorem jetWord_bound (k : ℕ) (x : JetWords k) : x.1.val + x.2.val ≤ k := by
  have hi := x.1.isLt
  have hj := x.2.isLt
  change x.2.val < k + 1 - x.1.val at hj
  omega

private def jetProj
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k i j : ℕ) (h : i + j ≤ k) : JetCarrier E k →L[ℝ] TimeL2 E :=
  PiLp.proj 2 (fun _ : JetWords k => TimeL2 E) (jetIdx k i j h)

private def jetSingle
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (x : JetWords k) : TimeL2 E →L[ℝ] JetCarrier E k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : JetWords k => TimeL2 E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun y : JetWords k =>
      if y = x then ContinuousLinearMap.id ℝ (TimeL2 E) else 0)

private def derivN (χ : ℝ → ℝ) : ℕ → ℝ → ℝ :=
  fun i => Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) i

private theorem contDiff_deriv_of_infty (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (deriv g) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have heq : deriv g = fun x : ℝ => ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ g x) := by
    funext x
    exact (hg.differentiable (by simp) x).hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hf

private theorem derivN_contDiff (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ∀ n : ℕ, ContDiff ℝ ∞ (derivN χ n)
  | 0 => hχ
  | n + 1 => contDiff_deriv_of_infty (derivN χ n) (derivN_contDiff χ hχ n)

private theorem derivN_hasCompactSupport (χ : ℝ → ℝ) (hcχ : HasCompactSupport χ) :
    ∀ n : ℕ, HasCompactSupport (derivN χ n)
  | 0 => hcχ
  | n + 1 => (derivN_hasCompactSupport χ hcχ n).deriv

private theorem tsupport_deriv_subset_self (g : ℝ → ℝ) :
    tsupport (deriv g) ⊆ tsupport g := by
  refine closure_minimal ?_ (isClosed_tsupport g)
  intro t ht
  by_contra hnt
  have hzero : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnt] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hd0 : deriv g t = 0 :=
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero).deriv
  exact ht hd0

private theorem derivN_tsupport_subset (χ : ℝ → ℝ) :
    ∀ n : ℕ, tsupport (derivN χ n) ⊆ tsupport χ
  | 0 => Subset.rfl
  | n + 1 => (tsupport_deriv_subset_self (derivN χ n)).trans (derivN_tsupport_subset χ n)

private theorem derivN_eq_zero_of_notMem (χ : ℝ → ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∉ tsupport χ) : derivN χ n t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => ht (derivN_tsupport_subset χ n hm)

private theorem lp_coeFn_sum
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → TimeL2 E) :
    (fun t : ℝ => (∑ i ∈ s, f i : TimeL2 E) t) =ᵐ[volume]
      fun t => ∑ i ∈ s, (f i : TimeL2 E) t := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 (volume : Measure ℝ)] with t ht
    simpa only [Finset.sum_empty, Pi.zero_apply] using ht
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t hadd hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hadd.trans (congrArg ((f a : TimeL2 E) t + ·) hsum)

private theorem isCompactOperator_finset_sum
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → U →L[ℝ] V)
    (hF : ∀ i ∈ s, IsCompactOperator (F i : U → V)) :
    IsCompactOperator ((∑ i ∈ s, F i : U →L[ℝ] V) : U → V) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ((0 : U →L[ℝ] V) : U → V) = 0 := funext fun _ => rfl
    rw [Finset.sum_empty, h0]
    exact isCompactOperator_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hadd : ((F a + ∑ x ∈ s, F x : U →L[ℝ] V) : U → V) =
        (F a : U → V) + ((∑ x ∈ s, F x : U →L[ℝ] V) : U → V) :=
      funext fun _ => rfl
    rw [hadd]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem isCompactOperator_of_closedSubmodule_subtype
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ClosedSubmodule ℝ V) (F : U →L[ℝ] M)
    (hF : IsCompactOperator ((M.toSubmodule.subtypeL.comp F : U →L[ℝ] V) : U → V)) :
    IsCompactOperator (F : U → M) := by
  have hcl : IsClosedEmbedding (Subtype.val : M → V) := M.isClosed.isClosedEmbedding_subtypeVal
  have hcomp : IsCompact (closure ((M.toSubmodule.subtypeL.comp F) '' Metric.closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (M.toSubmodule.subtypeL.comp F).toLinearMap zero_lt_one).mp hF
  have himg : ((Subtype.val : M → V) '' closure (F '' Metric.closedBall 0 1)) =
      closure ((M.toSubmodule.subtypeL.comp F) '' Metric.closedBall 0 1) := by
    rw [← hcl.closure_image_eq, ← Set.image_comp]
    rfl
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall F.toLinearMap zero_lt_one).mpr
  exact hcl.isInducing.isCompact_iff.mpr (himg ▸ hcomp)

private theorem pascal_leibniz_sum
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : ℕ → ℕ → V) (i : ℕ) :
    (∑ l : Fin (i + 1),
      (i.choose l.val : ℝ) • (F (i - l.val) (l.val + 1) + F (i - l.val + 1) l.val)) =
    ∑ m : Fin (i + 2),
      ((i + 1).choose m.val : ℝ) • F (i + 1 - m.val) m.val := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (i.choose l : ℝ) • (F (i - l) (l + 1) + F (i - l + 1) l)) (i + 1),
    Fin.sum_univ_eq_sum_range (fun m => ((i + 1).choose m : ℝ) • F (i + 1 - m) m) (i + 2)]
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun m => ((i + 1).choose m : ℝ) • F (i + 1 - m) m) (i + 1)]
  have hsplit :
      (∑ l ∈ Finset.range (i + 1), ((i + 1).choose (l + 1) : ℝ) • F (i + 1 - (l + 1)) (l + 1)) =
      (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) • F (i - l) (l + 1)) +
      (∑ l ∈ Finset.range (i + 1), (i.choose (l + 1) : ℝ) • F (i - l) (l + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    have hsub : i + 1 - (l + 1) = i - l := by omega
    rw [hsub, Nat.choose_succ_succ, Nat.cast_add, add_smul]
  rw [hsplit]
  have hsecond :
      (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) • F (i - l + 1) l) =
      (∑ l ∈ Finset.range (i + 1), (i.choose (l + 1) : ℝ) • F (i - l) (l + 1)) +
      ((i + 1).choose 0 : ℝ) • F (i + 1 - 0) 0 := by
    rw [Finset.sum_range_succ' (fun l => (i.choose l : ℝ) • F (i - l + 1) l) i]
    rw [Finset.sum_range_succ (fun l => (i.choose (l + 1) : ℝ) • F (i - l) (l + 1)) i]
    have hzero : (i.choose (i + 1) : ℝ) • F (i - i) (i + 1) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i), Nat.cast_zero, zero_smul]
    rw [hzero, add_zero]
    congr 1
    · apply Finset.sum_congr rfl
      intro l hl
      have hlt : l < i := Finset.mem_range.mp hl
      have hsub : i - (l + 1) + 1 = i - l := by omega
      rw [hsub]
    · simp only [Nat.choose_zero_right, Nat.sub_zero]
  rw [hsecond, ← add_assoc]

private theorem weakTime_finset_sum
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → TimeL2 E)
    (hfg : ∀ i ∈ s, Task0606GenericRegularity.WeakTimeDerivative E (f i) (g i)) :
    Task0606GenericRegularity.WeakTimeDerivative E (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have hmem : (∑ i ∈ s, f i, ∑ i ∈ s, g i) ∈ Task0606GenericRegularity.weakTimeSubmodule E := by
    have hp : (∑ i ∈ s, (f i, g i)) = (∑ i ∈ s, f i, ∑ i ∈ s, g i) :=
      Prod.ext (by simp only [Prod.fst_sum]) (by simp only [Prod.snd_sum])
    rw [← hp]
    exact (Task0606GenericRegularity.weakTimeSubmodule E).sum_mem fun i hi =>
      (Task0606GenericRegularity.mem_weakTimeSubmodule_iff E (f i, g i)).mpr (hfg i hi)
  exact (Task0606GenericRegularity.mem_weakTimeSubmodule_iff E _).mp hmem

private theorem weakTime_smul
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) (u v : TimeL2 E)
    (huv : Task0606GenericRegularity.WeakTimeDerivative E u v) :
    Task0606GenericRegularity.WeakTimeDerivative E (c • u) (c • v) := by
  have hmem : c • (u, v) ∈ Task0606GenericRegularity.weakTimeSubmodule E :=
    (Task0606GenericRegularity.weakTimeSubmodule E).smul_mem c
      ((Task0606GenericRegularity.mem_weakTimeSubmodule_iff E (u, v)).mpr huv)
  exact (Task0606GenericRegularity.mem_weakTimeSubmodule_iff E (c • u, c • v)).mp hmem

private theorem all_order_right_cutoff_defects_from_slots
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (σ coeff : ℝ)
    (S : ∀ k : ℕ, ClosedSubmodule ℝ (JetCarrier E k))
    (hS : ∀ k w, w ∈ (S k).toSubmodule ↔
      (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
        Task0606GenericRegularity.WeakTimeDerivative E
          (WithLp.ofLp w (jetIdx k i j (by omega))) (WithLp.ofLp w (jetIdx k (i + 1) j h))) ∧
      (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
        ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
          (WithLp.ofLp w (jetIdx k i j (by omega)) r,
            WithLp.ofLp w (jetIdx k i (j + 1) h) r) ∈ T.graph))
    (P : ∀ k : ℕ, S (k + 1) →L[ℝ] S k)
    (R : ∀ k : ℕ, S k →L[ℝ] S (k + 1))
    (hP : ∀ k (u : S (k + 1)) i j (h : i + j ≤ k),
      WithLp.ofLp (P k u : JetCarrier E k) (jetIdx k i j h) =
        σ • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) (i + 1) j (by omega)) +
        WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i (j + 1) (by omega)) +
        coeff • WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) i j (by omega)))
    (hPR : ∀ k, (P k).comp (R k) = ContinuousLinearMap.id ℝ (S k))
    (X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E))
    (hX : ∀ v : TimeL2 E × TimeL2 E × TimeL2 E, v ∈ X.toSubmodule ↔
      Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
      (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.1 r, v.2.2 r) ∈ T.graph))
    (hlow : ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioi 1 →
      let Half := Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi 1))
      ∃ (res₁ : TimeL2 E →L[ℝ] Half) (D₁ : X →L[ℝ] TimeL2 E),
        (∀ u : TimeL2 E, (fun t : ℝ => res₁ u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)]
          fun t => u t) ∧
        (∀ v : X, (fun t : ℝ => D₁ v t) =ᵐ[volume]
          fun t => (σ * deriv ψ t) • (v : TimeL2 E × TimeL2 E × TimeL2 E).1 t) ∧
        IsCompactOperator (D₁ : X → TimeL2 E))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hχsupp : tsupport χ ⊆ Set.Ioi 1) :
    ∃ Cut : ∀ k : ℕ, S k →L[ℝ] S k,
      (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k),
        (fun t : ℝ => WithLp.ofLp (Cut k u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
          fun t => ∑ l : Fin (i + 1),
            ((i.choose l.val : ℝ) * derivN χ (i - l.val) t) •
              WithLp.ofLp (u : JetCarrier E k) (jetIdx k l.val j (by omega)) t) ∧
      (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k), ∀ᵐ t : ℝ ∂volume,
        t ∉ tsupport χ → WithLp.ofLp (Cut k u : JetCarrier E k) (jetIdx k i j h) t = 0) ∧
      ∀ k : ℕ, ∃ D : S (k + 1) →L[ℝ] S k,
        D = (P k).comp (Cut (k + 1)) - (Cut k).comp (P k) ∧
        IsCompactOperator (D : S (k + 1) → S k) ∧
        (∀ (u : S (k + 1)) (i j : ℕ) (h : i + j ≤ k),
          (fun t : ℝ => WithLp.ofLp (D u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
            fun t => ∑ l : Fin (i + 1),
              ((i.choose l.val : ℝ) * (σ * derivN χ (i - l.val + 1) t)) •
                WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) l.val j (by omega)) t) ∧
        let Rc := (Cut (k + 1)).comp (R k)
        let err := D.comp (R k)
        (P k).comp Rc = Cut k + err ∧ IsCompactOperator (err : S k → S k) ∧
        let Half := Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi 1))
        let HalfWords := PiLp 2 (fun _ : JetWords k => Half)
        ∃ res : S k →L[ℝ] HalfWords,
          (∀ (u : S k) (i j : ℕ) (h : i + j ≤ k),
            (fun t : ℝ => WithLp.ofLp (res u) (jetIdx k i j h) t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)]
              fun t => WithLp.ofLp (u : JetCarrier E k) (jetIdx k i j h) t) ∧
          res.comp ((P k).comp Rc) = res.comp (Cut k) + res.comp err ∧
          IsCompactOperator (res.comp err : S k → HalfWords) := by
  classical
  let L := TimeL2 E
  let Half := Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ)))
  have hM_ex (n : ℕ) :
      ∃ M : L →L[ℝ] L, ∀ u : L, (fun t : ℝ => M u t) =ᵐ[volume] fun t => derivN χ n t • u t := by
    have hcd := derivN_contDiff χ hχ n
    have hcs := derivN_hasCompactSupport χ hcχ n
    obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hcd.continuous
    obtain ⟨M, _, hM⟩ := OriginalASDEndHessianCylinderParametrix.scalar_time_multiplier
      E (derivN χ n) hcd.continuous.measurable (max B 0) (le_max_right B 0)
      (fun t => by simpa only [Real.norm_eq_abs] using (hB t).trans (le_max_left B 0))
    exact ⟨M, hM⟩
  choose M hM using hM_ex
  have hDlow_ex (n : ℕ) :
      ∃ (res₁ : L →L[ℝ] Half) (D₁ : X →L[ℝ] L),
        (∀ u : L, (fun t : ℝ => res₁ u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)] fun t => u t) ∧
        (∀ v : X, (fun t : ℝ => D₁ v t) =ᵐ[volume]
          fun t => (σ * derivN χ (n + 1) t) • (v : L × L × L).1 t) ∧
        IsCompactOperator (D₁ : X → L) :=
    hlow (derivN χ n) (derivN_contDiff χ hχ n) (derivN_hasCompactSupport χ hcχ n)
      ((derivN_tsupport_subset χ n).trans hχsupp)
  choose resFamily Dlow hResFamily hDlow_ae hDlow_compact using hDlow_ex
  let res₁ : L →L[ℝ] Half := resFamily 0
  have hres₁ : ∀ u : L, (fun t : ℝ => res₁ u t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)]
      fun t => u t := hResFamily 0
  let cutCoord : ∀ (k : ℕ) (x : JetWords k), JetCarrier E k →L[ℝ] L := fun k x =>
    ∑ l : Fin (x.1.val + 1),
      ((x.1.val.choose l.val : ℝ) • M (x.1.val - l.val)).comp
        (jetProj E k l.val x.2.val
          ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) x.2.val).trans (jetWord_bound k x)))
  let cutRaw : ∀ k : ℕ, JetCarrier E k →L[ℝ] JetCarrier E k := fun k =>
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : JetWords k => L)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun x : JetWords k => cutCoord k x)
  have hcutRaw_eval (k : ℕ) (w : JetCarrier E k) (i j : ℕ) (h : i + j ≤ k) :
      WithLp.ofLp (cutRaw k w) (jetIdx k i j h) =
        ∑ l : Fin (i + 1),
          (i.choose l.val : ℝ) • M (i - l.val) (WithLp.ofLp w (jetIdx k l.val j
            ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h))) := by
    change (∑ l : Fin (i + 1),
      ((i.choose l.val : ℝ) • M (i - l.val)).comp
        (jetProj E k l.val j
          ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h))) w = _
    rw [sum_apply]
    rfl
  have hcutRaw_ae (k : ℕ) (w : JetCarrier E k) (i j : ℕ) (h : i + j ≤ k) :
      (fun t : ℝ => WithLp.ofLp (cutRaw k w) (jetIdx k i j h) t) =ᵐ[volume]
        fun t => ∑ l : Fin (i + 1),
          ((i.choose l.val : ℝ) * derivN χ (i - l.val) t) •
            WithLp.ofLp w (jetIdx k l.val j
              ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h)) t := by
    rw [hcutRaw_eval k w i j h]
    have hterm (l : Fin (i + 1)) :
        (fun t : ℝ => ((i.choose l.val : ℝ) •
          M (i - l.val) (WithLp.ofLp w (jetIdx k l.val j
            ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h)))) t) =ᵐ[volume]
        fun t => ((i.choose l.val : ℝ) * derivN χ (i - l.val) t) •
          WithLp.ofLp w (jetIdx k l.val j
            ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h)) t := by
      filter_upwards [Lp.coeFn_smul (i.choose l.val : ℝ)
          (M (i - l.val) (WithLp.ofLp w (jetIdx k l.val j
            ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h)))),
        hM (i - l.val) (WithLp.ofLp w (jetIdx k l.val j
          ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h)))] with t hs hm
      simp only [Pi.smul_apply] at hs
      rw [hs, hm, smul_smul]
    have hall := ae_all_iff.mpr hterm
    filter_upwards [lp_coeFn_sum Finset.univ (fun l : Fin (i + 1) =>
        (i.choose l.val : ℝ) • M (i - l.val) (WithLp.ofLp w (jetIdx k l.val j
          ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h)))),
      hall] with t hsum hl
    rw [hsum]
    exact Finset.sum_congr rfl fun l _ => hl l
  have hcutRaw_mem (k : ℕ) (u : S k) : cutRaw k u.val ∈ (S k).toSubmodule := by
    have hu := (hS k u.val).mp u.property
    apply (hS k _).mpr
    constructor
    · intro i j h
      have hij : i + j ≤ k := Nat.le_trans (Nat.add_le_add_right (Nat.le_succ i) j) h
      rw [hcutRaw_eval k u.val i j hij, hcutRaw_eval k u.val (i + 1) j h]
      have hterm (l : Fin (i + 1)) :
          Task0606GenericRegularity.WeakTimeDerivative E
            ((i.choose l.val : ℝ) •
              M (i - l.val) (WithLp.ofLp u.val (jetIdx k l.val j
                ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hij))))
            ((i.choose l.val : ℝ) •
              (M (i - l.val) (WithLp.ofLp u.val (jetIdx k (l.val + 1) j
                ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) 1) j).trans h))) +
               M (i - l.val + 1) (WithLp.ofLp u.val (jetIdx k l.val j
                ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hij))))) := by
        have hl1 : l.val + 1 + j ≤ k :=
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) 1) j).trans h
        have hl0 : l.val + j ≤ k :=
          (Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hij
        apply weakTime_smul E (i.choose l.val : ℝ)
        apply OriginalASDEndHessianCylinderParametrix.weak_time_cutoff_product
          E (derivN χ (i - l.val)) (derivN_contDiff χ hχ (i - l.val))
          (WithLp.ofLp u.val (jetIdx k l.val j hl0))
          (WithLp.ofLp u.val (jetIdx k (l.val + 1) j hl1))
          _ _ (hu.1 l.val j hl1) (hM (i - l.val) _)
        filter_upwards [Lp.coeFn_add
            (M (i - l.val) (WithLp.ofLp u.val (jetIdx k (l.val + 1) j hl1)))
            (M (i - l.val + 1) (WithLp.ofLp u.val (jetIdx k l.val j hl0))),
          hM (i - l.val) (WithLp.ofLp u.val (jetIdx k (l.val + 1) j hl1)),
          hM (i - l.val + 1) (WithLp.ofLp u.val (jetIdx k l.val j hl0))] with t hadd hm1 hm2
        simp only [Pi.add_apply] at hadd
        rw [hadd, hm1, hm2]
        rfl
      have hsum := weakTime_finset_sum E Finset.univ
        (fun l : Fin (i + 1) =>
          (i.choose l.val : ℝ) • M (i - l.val) (WithLp.ofLp u.val (jetIdx k l.val j
            ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hij))))
        (fun l : Fin (i + 1) =>
          (i.choose l.val : ℝ) •
            (M (i - l.val) (WithLp.ofLp u.val (jetIdx k (l.val + 1) j
              ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) 1) j).trans h))) +
             M (i - l.val + 1) (WithLp.ofLp u.val (jetIdx k l.val j
              ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hij)))))
        (fun l _ => hterm l)
      let F : ℕ → ℕ → L := fun a b =>
        if hb : b ≤ i + 1 then
          M a (WithLp.ofLp u.val (jetIdx k b j ((Nat.add_le_add_right hb j).trans h)))
        else 0
      have hpascal := pascal_leibniz_sum F i
      have hEq1 :
          (∑ l : Fin (i + 1),
            (i.choose l.val : ℝ) •
              (M (i - l.val) (WithLp.ofLp u.val (jetIdx k (l.val + 1) j
                ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) 1) j).trans h))) +
               M (i - l.val + 1) (WithLp.ofLp u.val (jetIdx k l.val j
                ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hij))))) =
          ∑ l : Fin (i + 1),
            (i.choose l.val : ℝ) • (F (i - l.val) (l.val + 1) + F (i - l.val + 1) l.val) := by
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [F]
        split_ifs <;> first | rfl | omega
      have hEq2 :
          (∑ m : Fin (i + 2),
            ((i + 1).choose m.val : ℝ) • F (i + 1 - m.val) m.val) =
          ∑ m : Fin (i + 2),
            ((i + 1).choose m.val : ℝ) •
              M (i + 1 - m.val) (WithLp.ofLp u.val (jetIdx k m.val j
                ((Nat.add_le_add_right (Nat.le_of_lt_succ m.isLt) j).trans h))) := by
        apply Finset.sum_congr rfl
        intro m _
        dsimp only [F]
        split_ifs <;> first | rfl | omega
      rw [hEq1, hpascal, hEq2] at hsum
      exact hsum
    · intro i j h
      have hgr : ∀ᵐ r : ℝ ∂volume, ∀ l : Fin (i + 1),
          (WithLp.ofLp u.val (jetIdx k l.val j
            ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans
              (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ j) i) h))) r,
            WithLp.ofLp u.val (jetIdx k l.val (j + 1)
              ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) (j + 1)).trans h)) r) ∈ T.graph :=
        ae_all_iff.mpr fun l =>
          hu.2 l.val j ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) (j + 1)).trans h)
      filter_upwards [hcutRaw_ae k u.val i j
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ j) i) h),
        hcutRaw_ae k u.val i (j + 1) h, hgr] with r h1 h2 h3
      rw [h1, h2]
      have hp :
          (∑ l : Fin (i + 1),
            ((i.choose l.val : ℝ) * derivN χ (i - l.val) r) •
              WithLp.ofLp u.val (jetIdx k l.val j
                ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans
                  (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ j) i) h))) r,
           ∑ l : Fin (i + 1),
            ((i.choose l.val : ℝ) * derivN χ (i - l.val) r) •
              WithLp.ofLp u.val (jetIdx k l.val (j + 1)
                ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) (j + 1)).trans h)) r) =
          ∑ l : Fin (i + 1),
            ((i.choose l.val : ℝ) * derivN χ (i - l.val) r) •
              (WithLp.ofLp u.val (jetIdx k l.val j
                ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans
                  (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ j) i) h))) r,
                WithLp.ofLp u.val (jetIdx k l.val (j + 1)
                  ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) (j + 1)).trans h)) r) :=
        Prod.ext (by simp only [Prod.fst_sum, Prod.smul_fst])
          (by simp only [Prod.snd_sum, Prod.smul_snd])
      rw [hp]
      exact T.graph.sum_mem fun l _ => T.graph.smul_mem _ (h3 l)
  let Cut : ∀ k : ℕ, S k →L[ℝ] S k := fun k =>
    ((cutRaw k).comp (S k).toSubmodule.subtypeL).codRestrict (S k).toSubmodule (hcutRaw_mem k)
  have hCut_ae (k : ℕ) (u : S k) (i j : ℕ) (h : i + j ≤ k) :
      (fun t : ℝ => WithLp.ofLp (Cut k u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
        fun t => ∑ l : Fin (i + 1),
          ((i.choose l.val : ℝ) * derivN χ (i - l.val) t) •
            WithLp.ofLp (u : JetCarrier E k) (jetIdx k l.val j (by omega)) t :=
    hcutRaw_ae k u.val i j h
  have hCut_supp (k : ℕ) (u : S k) (i j : ℕ) (h : i + j ≤ k) :
      ∀ᵐ t : ℝ ∂volume, t ∉ tsupport χ →
        WithLp.ofLp (Cut k u : JetCarrier E k) (jetIdx k i j h) t = 0 := by
    filter_upwards [hCut_ae k u i j h] with t ht hnt
    rw [ht]
    apply Finset.sum_eq_zero
    intro l _
    rw [derivN_eq_zero_of_notMem χ (i - l.val) hnt, mul_zero, zero_smul]
  refine ⟨Cut, hCut_ae, hCut_supp, ?_⟩
  intro k
  let D : S (k + 1) →L[ℝ] S k := (P k).comp (Cut (k + 1)) - (Cut k).comp (P k)
  have hD_exact (u : S (k + 1)) (i j : ℕ) (h : i + j ≤ k) :
      WithLp.ofLp (D u : JetCarrier E k) (jetIdx k i j h) =
        ∑ l : Fin (i + 1),
          ((i.choose l.val : ℝ) * σ) •
            M (i - l.val + 1) (WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) l.val j
              (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h).trans (Nat.le_succ k)))) := by
    change WithLp.ofLp (P k (Cut (k + 1) u) : JetCarrier E k) (jetIdx k i j h) -
      WithLp.ofLp (Cut k (P k u) : JetCarrier E k) (jetIdx k i j h) = _
    rw [hP k (Cut (k + 1) u) i j h]
    change σ • WithLp.ofLp (cutRaw (k + 1) u.val) (jetIdx (k + 1) (i + 1) j (by omega)) +
      WithLp.ofLp (cutRaw (k + 1) u.val) (jetIdx (k + 1) i (j + 1) (by omega)) +
      coeff • WithLp.ofLp (cutRaw (k + 1) u.val) (jetIdx (k + 1) i j (by omega)) -
      WithLp.ofLp (cutRaw k (P k u).val) (jetIdx k i j h) = _
    rw [hcutRaw_eval (k + 1) u.val (i + 1) j (by omega),
      hcutRaw_eval (k + 1) u.val i (j + 1) (by omega),
      hcutRaw_eval (k + 1) u.val i j (by omega),
      hcutRaw_eval k (P k u).val i j h]
    have hCP :
        (∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
          M (i - l.val) (WithLp.ofLp (P k u : JetCarrier E k) (jetIdx k l.val j
            ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h)))) =
        σ • (∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
          M (i - l.val) (WithLp.ofLp u.val (jetIdx (k + 1) (l.val + 1) j
            (by have hl := l.isLt; omega)))) +
        (∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
          M (i - l.val) (WithLp.ofLp u.val (jetIdx (k + 1) l.val (j + 1)
            (by have hl := l.isLt; omega)))) +
        coeff • (∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
          M (i - l.val) (WithLp.ofLp u.val (jetIdx (k + 1) l.val j
            (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h).trans (Nat.le_succ k))))) := by
      simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [hP k u l.val j ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h),
        map_add, map_add, map_smul, map_smul,
        smul_add, smul_add, smul_comm (i.choose l.val : ℝ) σ,
        smul_comm (i.choose l.val : ℝ) coeff]
    rw [hCP]
    let F : ℕ → ℕ → L := fun a b =>
      if hb : b ≤ i + 1 then
        M a (WithLp.ofLp u.val (jetIdx (k + 1) b j (by omega)))
      else 0
    have hpascal := pascal_leibniz_sum F i
    have hL :
        (∑ m : Fin (i + 2), ((i + 1).choose m.val : ℝ) •
          M (i + 1 - m.val) (WithLp.ofLp u.val (jetIdx (k + 1) m.val j
            (by have hm := m.isLt; omega)))) =
        (∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
          M (i - l.val) (WithLp.ofLp u.val (jetIdx (k + 1) (l.val + 1) j
            (by have hl := l.isLt; omega)))) +
        (∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
          M (i - l.val + 1) (WithLp.ofLp u.val (jetIdx (k + 1) l.val j
            (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h).trans (Nat.le_succ k))))) := by
      have h1 :
          (∑ m : Fin (i + 2), ((i + 1).choose m.val : ℝ) •
            M (i + 1 - m.val) (WithLp.ofLp u.val (jetIdx (k + 1) m.val j
              (by have hm := m.isLt; omega)))) =
          ∑ m : Fin (i + 2), ((i + 1).choose m.val : ℝ) • F (i + 1 - m.val) m.val := by
        apply Finset.sum_congr rfl
        intro m _
        dsimp only [F]
        split_ifs <;> first | rfl | omega
      rw [h1, ← hpascal]
      simp_rw [smul_add, Finset.sum_add_distrib]
      congr 1 <;>
      · apply Finset.sum_congr rfl
        intro l _
        dsimp only [F]
        split_ifs <;> first | rfl | omega
    rw [hL, smul_add]
    have hcancel :
        ∀ a b c d : L, (a + b) + c + d - (a + c + d) = b := fun a b c d => by abel
    have hsub := hcancel
      (σ • ∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
        M (i - l.val) (WithLp.ofLp u.val (jetIdx (k + 1) (l.val + 1) j (by have hl := l.isLt; omega))))
      (σ • ∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
        M (i - l.val + 1) (WithLp.ofLp u.val (jetIdx (k + 1) l.val j
          (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h).trans (Nat.le_succ k)))))
      (∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
        M (i - l.val) (WithLp.ofLp u.val (jetIdx (k + 1) l.val (j + 1) (by have hl := l.isLt; omega))))
      (coeff • ∑ l : Fin (i + 1), (i.choose l.val : ℝ) •
        M (i - l.val) (WithLp.ofLp u.val (jetIdx (k + 1) l.val j
          (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h).trans (Nat.le_succ k)))))
    rw [hsub, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_smul, mul_comm σ (i.choose l.val : ℝ)]
  have hD_ae (u : S (k + 1)) (i j : ℕ) (h : i + j ≤ k) :
      (fun t : ℝ => WithLp.ofLp (D u : JetCarrier E k) (jetIdx k i j h) t) =ᵐ[volume]
        fun t => ∑ l : Fin (i + 1),
          ((i.choose l.val : ℝ) * (σ * derivN χ (i - l.val + 1) t)) •
            WithLp.ofLp (u : JetCarrier E (k + 1)) (jetIdx (k + 1) l.val j (by omega)) t := by
    rw [hD_exact u i j h]
    have hterm (l : Fin (i + 1)) :
        (fun t : ℝ => (((i.choose l.val : ℝ) * σ) •
          M (i - l.val + 1) (WithLp.ofLp u.val (jetIdx (k + 1) l.val j
            (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h).trans (Nat.le_succ k))))) t) =ᵐ[volume]
        fun t => ((i.choose l.val : ℝ) * (σ * derivN χ (i - l.val + 1) t)) •
          WithLp.ofLp u.val (jetIdx (k + 1) l.val j
            (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h).trans (Nat.le_succ k))) t := by
      have hlj : l.val + j ≤ k + 1 :=
        ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h).trans (Nat.le_succ k)
      filter_upwards [Lp.coeFn_smul ((i.choose l.val : ℝ) * σ)
          (M (i - l.val + 1) (WithLp.ofLp u.val (jetIdx (k + 1) l.val j hlj))),
        hM (i - l.val + 1) (WithLp.ofLp u.val (jetIdx (k + 1) l.val j hlj))] with t hs hm
      simp only [Pi.smul_apply] at hs
      rw [hs, hm, smul_smul, mul_assoc]
    have hall := ae_all_iff.mpr hterm
    filter_upwards [lp_coeFn_sum Finset.univ (fun l : Fin (i + 1) =>
        ((i.choose l.val : ℝ) * σ) •
          M (i - l.val + 1) (WithLp.ofLp u.val (jetIdx (k + 1) l.val j
            (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans h).trans (Nat.le_succ k))))),
      hall] with t hsum hl
    rw [hsum]
    exact Finset.sum_congr rfl fun l _ => hl l
  have hslot_mem (l j : ℕ) (hlj : l + j ≤ k) (u : S (k + 1)) :
      (WithLp.ofLp u.val (jetIdx (k + 1) l j (hlj.trans (Nat.le_succ k))),
        WithLp.ofLp u.val (jetIdx (k + 1) (l + 1) j (by omega)),
        WithLp.ofLp u.val (jetIdx (k + 1) l (j + 1) (by omega))) ∈ X.toSubmodule := by
    have hu := (hS (k + 1) u.val).mp u.property
    exact (hX _).mpr ⟨hu.1 l j (by omega), hu.2 l j (by omega)⟩
  let slot (l j : ℕ) (hlj : l + j ≤ k) : S (k + 1) →L[ℝ] X :=
    ((((jetProj E (k + 1) l j (hlj.trans (Nat.le_succ k))).comp (S (k + 1)).toSubmodule.subtypeL).prod
      (((jetProj E (k + 1) (l + 1) j (by omega)).comp (S (k + 1)).toSubmodule.subtypeL).prod
        ((jetProj E (k + 1) l (j + 1) (by omega)).comp (S (k + 1)).toSubmodule.subtypeL)))).codRestrict
      X.toSubmodule (hslot_mem l j hlj)
  have hcoord_compact (x : JetWords k) :
      IsCompactOperator
        (((PiLp.proj 2 (fun _ : JetWords k => L) x).comp
          ((S k).toSubmodule.subtypeL.comp D) : S (k + 1) →L[ℝ] L) : S (k + 1) → L) := by
    let i := x.1.val
    let j := x.2.val
    have hx : i + j ≤ k := jetWord_bound k x
    let F : S (k + 1) →L[ℝ] L :=
      ∑ l : Fin (i + 1),
        (((i.choose l.val : ℝ) • ContinuousLinearMap.id ℝ L).comp (Dlow (i - l.val))).comp
          (slot l.val j ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hx))
    have hF_compact : IsCompactOperator (F : S (k + 1) → L) := by
      apply isCompactOperator_finset_sum Finset.univ
      intro l _
      exact ((hDlow_compact (i - l.val)).clm_comp
        ((i.choose l.val : ℝ) • ContinuousLinearMap.id ℝ L)).comp_clm
        (slot l.val j ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hx))
    have hF_eq :
        (PiLp.proj 2 (fun _ : JetWords k => L) x).comp ((S k).toSubmodule.subtypeL.comp D) = F := by
      apply ContinuousLinearMap.ext
      intro u
      apply Lp.ext
      have hxidx : x = jetIdx k i j hx := by
        cases x
        rfl
      have hterm (l : Fin (i + 1)) :
          (fun t : ℝ => (((i.choose l.val : ℝ) • ContinuousLinearMap.id ℝ L)
            (Dlow (i - l.val) (slot l.val j
              ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hx) u))) t) =ᵐ[volume]
          fun t => ((i.choose l.val : ℝ) * (σ * derivN χ (i - l.val + 1) t)) •
            WithLp.ofLp u.val (jetIdx (k + 1) l.val j
              (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hx).trans (Nat.le_succ k))) t := by
        have hlj : l.val + j ≤ k := (Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hx
        filter_upwards [Lp.coeFn_smul (i.choose l.val : ℝ) (Dlow (i - l.val) (slot l.val j hlj u)),
          hDlow_ae (i - l.val) (slot l.val j hlj u)] with t hs hd
        simp only [Pi.smul_apply] at hs
        change ((i.choose l.val : ℝ) • Dlow (i - l.val) (slot l.val j hlj u)) t = _
        rw [hs, hd, smul_smul]
        rfl
      have hall := ae_all_iff.mpr hterm
      have hFu :
          (fun t : ℝ => F u t) =ᵐ[volume]
          fun t => ∑ l : Fin (i + 1),
            ((i.choose l.val : ℝ) * (σ * derivN χ (i - l.val + 1) t)) •
              WithLp.ofLp u.val (jetIdx (k + 1) l.val j
                (((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hx).trans (Nat.le_succ k))) t := by
        have hFapply : F u =
            ∑ l : Fin (i + 1),
              ((i.choose l.val : ℝ) • ContinuousLinearMap.id ℝ L)
                (Dlow (i - l.val) (slot l.val j
                  ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hx) u)) := by
          change (∑ l : Fin (i + 1),
            (((i.choose l.val : ℝ) • ContinuousLinearMap.id ℝ L).comp (Dlow (i - l.val))).comp
              (slot l.val j ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hx))) u = _
          rw [sum_apply]
          rfl
        rw [hFapply]
        filter_upwards [lp_coeFn_sum Finset.univ (fun l : Fin (i + 1) =>
            ((i.choose l.val : ℝ) • ContinuousLinearMap.id ℝ L)
              (Dlow (i - l.val) (slot l.val j
                ((Nat.add_le_add_right (Nat.le_of_lt_succ l.isLt) j).trans hx) u))),
          hall] with t hsum hl
        rw [hsum]
        exact Finset.sum_congr rfl fun l _ => hl l
      have hDu := hD_ae u i j hx
      rw [← hxidx] at hDu
      exact hDu.trans hFu.symm
    rw [hF_eq]
    exact hF_compact
  have hD_sub_compact :
      IsCompactOperator (((S k).toSubmodule.subtypeL.comp D : S (k + 1) →L[ℝ] JetCarrier E k) :
        S (k + 1) → JetCarrier E k) := by
    have hdecomp :
        (S k).toSubmodule.subtypeL.comp D =
          ∑ x : JetWords k,
            (jetSingle E k x).comp
              ((PiLp.proj 2 (fun _ : JetWords k => L) x).comp ((S k).toSubmodule.subtypeL.comp D)) := by
      apply ContinuousLinearMap.ext
      intro u
      apply PiLp.ext
      intro y
      rw [sum_apply]
      let py : JetCarrier E k →L[ℝ] L := PiLp.proj 2 (fun _ : JetWords k => L) y
      change py (D u : JetCarrier E k) =
        py (∑ x : JetWords k, jetSingle E k x (WithLp.ofLp (D u : JetCarrier E k) x))
      rw [map_sum]
      have hterm (x : JetWords k) :
          py (jetSingle E k x (WithLp.ofLp (D u : JetCarrier E k) x)) =
            if y = x then WithLp.ofLp (D u : JetCarrier E k) x else 0 := by
        change (if y = x then ContinuousLinearMap.id ℝ L else 0)
          (WithLp.ofLp (D u : JetCarrier E k) x) = _
        split_ifs <;> rfl
      simp_rw [hterm]
      rw [Finset.sum_ite_eq Finset.univ y (fun x => WithLp.ofLp (D u : JetCarrier E k) x)]
      simp only [Finset.mem_univ, ite_true]
      rfl
    rw [hdecomp]
    apply isCompactOperator_finset_sum Finset.univ
    intro x _
    exact (hcoord_compact x).clm_comp (jetSingle E k x)
  have hD_compact : IsCompactOperator (D : S (k + 1) → S k) :=
    isCompactOperator_of_closedSubmodule_subtype (S k) D hD_sub_compact
  let Rc := (Cut (k + 1)).comp (R k)
  let err := D.comp (R k)
  have hPRc : (P k).comp Rc = Cut k + err := by
    apply ContinuousLinearMap.ext
    intro f
    have h1 : P k (R k f) = f := congrArg (fun F : S k →L[ℝ] S k => F f) (hPR k)
    change P k (Cut (k + 1) (R k f)) =
      Cut k f + (P k (Cut (k + 1) (R k f)) - Cut k (P k (R k f)))
    rw [h1]
    abel
  have herr_compact : IsCompactOperator (err : S k → S k) := hD_compact.comp_clm (R k)
  let HalfWords := PiLp 2 (fun _ : JetWords k => Half)
  let res : S k →L[ℝ] HalfWords :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : JetWords k => Half)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun x : JetWords k =>
        res₁.comp (PiLp.proj 2 (fun _ : JetWords k => L) x))).comp (S k).toSubmodule.subtypeL
  refine ⟨D, rfl, hD_compact, hD_ae, hPRc, herr_compact, res, ?_, ?_, herr_compact.clm_comp res⟩
  · intro u i j h
    exact hres₁ (WithLp.ofLp (u : JetCarrier E k) (jetIdx k i j h))
  · rw [hPRc, ContinuousLinearMap.comp_add]

set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_rc_end_inverses_have_all_order_compact_right_cutoff_defects :
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (_hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let A := fun s : Bool => if s then
    SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let T := fun s : Bool =>
    minimalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth
  let L := TimeL2 E
  ∃ eta : ℝ, 0 < eta ∧
  ∀ (δ : ℝ), 0 < δ → δ < eta / 2 →
  ∀ (s : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let shift := if s then (0 : ℝ) else -δ
  let gap := if s then eta else δ
  let a : ℝ := 0
  let Words := fun k : ℕ => Σ i : Fin (k + 1), Fin (k + 1 - i.val)
  let W := fun k : ℕ => PiLp 2 (fun _ : Words k => L)
  let idx := fun (k i j : ℕ) (h : i + j ≤ k) =>
    (⟨⟨i, by omega⟩, ⟨j, by change j < k + 1 - i; omega⟩⟩ : Words k)
  let jet := fun (k : ℕ) (w : W k) =>
    (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
      Task0606GenericRegularity.WeakTimeDerivative E
        (WithLp.ofLp w (idx k i j (by omega))) (WithLp.ofLp w (idx k (i + 1) j h))) ∧
    (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
        (WithLp.ofLp w (idx k i j (by omega)) r,
          WithLp.ofLp w (idx k i (j + 1) h) r) ∈ (T s).graph)
  ∃ S : ∀ k : ℕ, ClosedSubmodule ℝ (W k),
    (∀ k w, w ∈ (S k).toSubmodule ↔ jet k w) ∧
    ∃ (J : ∀ k : ℕ, S k →L[ℝ] L) (P : ∀ k : ℕ, S (k + 1) →L[ℝ] S k)
      (R : ∀ k : ℕ, S k →L[ℝ] S (k + 1)),
      (∀ k, Function.Injective (J k)) ∧
      (∀ k u, J k u = WithLp.ofLp (u : W k) (idx k 0 0 (by omega))) ∧
      (∀ k (u : S (k + 1)) i j (h : i + j ≤ k),
        WithLp.ofLp (P k u : W k) (idx k i j h) =
          σ • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) (i + 1) j (by omega)) +
          WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i (j + 1) (by omega)) +
          (shift - a) • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i j (by omega))) ∧
      (∀ k, (R k).comp (P k) = ContinuousLinearMap.id ℝ (S (k + 1)) ∧
        (P k).comp (R k) = ContinuousLinearMap.id ℝ (S k)) ∧
      (∀ k, ∃ C > (0 : ℝ), ∀ (f : S k), ‖R k f‖ ≤ C * ‖f‖) ∧
      (∀ k (u : S 1) (f : S k), J 0 (P 0 u) = J k f →
        ∃ v : S (k + 1), J (k + 1) v = J 1 u) ∧
      ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Set.Ioi 1 →
      let derivN : ℕ → ℝ → ℝ := fun i => Nat.rec (motive := fun _ => ℝ → ℝ) χ (fun _ g => deriv g) i
      ∃ Cut : ∀ k : ℕ, S k →L[ℝ] S k,
        (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k),
          (fun t : ℝ => WithLp.ofLp (Cut k u : W k) (idx k i j h) t) =ᵐ[volume]
            fun t => ∑ l : Fin (i + 1),
              ((i.choose l.val : ℝ) * derivN (i - l.val) t) •
                WithLp.ofLp (u : W k) (idx k l.val j (by omega)) t) ∧
        (∀ k (u : S k) (i j : ℕ) (h : i + j ≤ k), ∀ᵐ t : ℝ ∂volume,
          t ∉ tsupport χ → WithLp.ofLp (Cut k u : W k) (idx k i j h) t = 0) ∧
        ∀ k : ℕ, ∃ D : S (k + 1) →L[ℝ] S k,
          D = (P k).comp (Cut (k + 1)) - (Cut k).comp (P k) ∧
          IsCompactOperator (D : S (k + 1) → S k) ∧
          (∀ (u : S (k + 1)) (i j : ℕ) (h : i + j ≤ k),
            (fun t : ℝ => WithLp.ofLp (D u : W k) (idx k i j h) t) =ᵐ[volume]
              fun t => ∑ l : Fin (i + 1),
                ((i.choose l.val : ℝ) * (σ * derivN (i - l.val + 1) t)) •
                  WithLp.ofLp (u : W (k + 1)) (idx (k + 1) l.val j (by omega)) t) ∧
          let Rc := (Cut (k + 1)).comp (R k)
          let err := D.comp (R k)
          (P k).comp Rc = Cut k + err ∧ IsCompactOperator (err : S k → S k) ∧
          let Half := Lp E 2 ((volume : Measure ℝ).restrict (Set.Ioi 1))
          let HalfWords := PiLp 2 (fun _ : Words k => Half)
          ∃ res : S k →L[ℝ] HalfWords,
            (∀ (u : S k) (i j : ℕ) (h : i + j ≤ k),
              (fun t : ℝ => WithLp.ofLp (res u) (idx k i j h) t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)]
                fun t => WithLp.ofLp (u : W k) (idx k i j h) t) ∧
            res.comp ((P k).comp Rc) = res.comp (Cut k) + res.comp err ∧
            IsCompactOperator (res.comp err : S k → HalfWords) := by
  intro m hm n hnu hlarge z₀ lambda hlo
  dsimp only
  have h22 := OriginalASDEndHigherGraphAndPhysicalDecay.original_rc_shifted_cylinder_has_all_finite_graph_inverses
    m hm n hnu hlarge z₀ lambda hlo
  have h74 := OriginalASDTwoActualEndsHaveTheirRightCompactCutoffGraphDefects.the_same_actual_rc_end_inverses_supply_the_physical_right_compact_cutoff_defects.{0}
    m hm n hnu hlarge z₀ lambda hlo
  let eta₁ : ℝ := Classical.choose h22
  have heta₁ : 0 < eta₁ := (Classical.choose_spec h22).1
  have h22_body := (Classical.choose_spec h22).2
  let eta₂ : ℝ := Classical.choose h74
  have heta₂ : 0 < eta₂ := (Classical.choose_spec h74).1
  have h74_body := (Classical.choose_spec h74).2
  refine ⟨min eta₁ eta₂, lt_min heta₁ heta₂, ?_⟩
  intro δ hδ hδsmall s σ hσ
  have hδ₁ : δ < eta₁ / 2 := lt_of_lt_of_le hδsmall (by linarith [min_le_left eta₁ eta₂])
  have hδ₂ : δ < eta₂ / 2 := lt_of_lt_of_le hδsmall (by linarith [min_le_right eta₁ eta₂])
  have hzero_lt : |(0 : ℝ)| < if s then eta₁ else δ := by
    rw [abs_zero]
    cases s <;> assumption
  have hhigh := h22_body δ hδ hδ₁ s σ hσ 0 hzero_lt
  have hlow_slot := (h74_body δ hδ hδ₂ (fun _ => σ) (fun _ => hσ) s).2.2
  let S := Classical.choose hhigh
  have hS_char := (Classical.choose_spec hhigh).1
  have hJPR := (Classical.choose_spec hhigh).2
  let J := Classical.choose hJPR
  have hPR_ex := Classical.choose_spec hJPR
  let P := Classical.choose hPR_ex
  have hR_ex := Classical.choose_spec hPR_ex
  let R := Classical.choose hR_ex
  have hhigh_props := Classical.choose_spec hR_ex
  let X := Classical.choose hlow_slot
  have hX_char := (Classical.choose_spec hlow_slot).1
  have hX_rest := (Classical.choose_spec hlow_slot).2
  let P_low := Classical.choose hX_rest
  have hX_rest2 := Classical.choose_spec hX_rest
  let R_low := Classical.choose hX_rest2
  have hlow_cut := (Classical.choose_spec hX_rest2).2.2.2.2.2.2
  refine ⟨S, hS_char, J, P, R,
    hhigh_props.1, hhigh_props.2.1, hhigh_props.2.2.1,
    hhigh_props.2.2.2.1, hhigh_props.2.2.2.2.1, hhigh_props.2.2.2.2.2, ?_⟩
  intro χ hχ hcχ hχsupp
  exact all_order_right_cutoff_defects_from_slots
    (H (SourceMarkedFamilyAlignment.sourceRepresentative m) (n : ℝ))
    (minimalHessian (SourceMarkedFamilyAlignment.sourceRepresentative m) hnu z₀
      ((if s then SourceOriginalCollarGaugeNormalization.residueB m hm lambda
        else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val).form)
      ((if s then SourceOriginalCollarGaugeNormalization.residueB m hm lambda
        else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val).mem_su2)
      ((if s then SourceOriginalCollarGaugeNormalization.residueB m hm lambda
        else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val).smooth))
    σ ((if s then (0 : ℝ) else -δ) - 0)
    S hS_char P R hhigh_props.2.2.1 (fun k => (hhigh_props.2.2.2.1 k).2)
    X hX_char
    (fun ψ hψ hcψ hψsupp => by
      have hc := hlow_cut ψ hψ hcψ hψsupp
      let res₁ := Classical.choose hc
      have hc1 := Classical.choose_spec hc
      let ext₁ := Classical.choose hc1
      have hc2 := Classical.choose_spec hc1
      let Mhalf₁ := Classical.choose hc2
      have hc3 := Classical.choose_spec hc2
      let MX₁ := Classical.choose hc3
      have hc4 := Classical.choose_spec hc3
      let ML₁ := Classical.choose hc4
      have hc5 := Classical.choose_spec hc4
      let C₁ := Classical.choose hc5
      have hc6 := Classical.choose_spec hc5
      let D₁ := Classical.choose hc6
      have hcs := Classical.choose_spec hc6
      refine ⟨res₁, D₁, hcs.1, ?_, hcs.2.2.2.2.2.2.2.2.2.2.1⟩
      intro v
      have hCJ : D₁ = C₁.comp ((ContinuousLinearMap.fst ℝ _ _).comp X.toSubmodule.subtypeL) :=
        hcs.2.2.2.2.2.2.2.2.2.1
      rw [hCJ]
      exact hcs.2.2.2.2.2.1 v.val.1)
    χ hχ hcχ hχsupp

end KnotHolonomy.ProofExecution20261113.OriginalASDTwoEndsHaveAllOrderRightCompactCutoffGraphDefects
