import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators NNReal
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
open OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompactComplexFourRowHasACommonStrongFirstSmoothCore

private abbrev A (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Word := List (Fin 4)
private abbrev D {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E4 → F) (i : Fin 4) (x : E4) :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

private theorem deriv_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (D f i) :=
  (ContinuousLinearMap.apply ℝ F (S4StereographicMetric.basis i)).contDiff.comp
    (hf.fderiv_right (by simp))

private theorem deriv_map {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : E4) :
    D (L ∘ f) i x = L (D f i x) := by
  unfold D
  rw [(L.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt).fderiv]
  rfl

private theorem pair_integrable {f g : E4 → C4}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner ℂ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem real_pair {r : ℕ} (e : C4 ≃ₗᵢ[ℝ] A r)
    (he : ∀ a b : C4, inner ℝ (e a) (e b) = (inner ℂ a b).re)
    (φ : E4 → A r) (v : E4 → C4)
    (hφ : MemLp (e.symm ∘ φ) 2 volume) (hv : MemLp v 2 volume) :
    (∫ x, inner ℝ (e (v x)) (φ x)) =
      (∫ x, inner ℂ (e.symm (φ x)) (v x)).re := by
  have hp := pair_integrable hφ hv
  refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm hp)
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change inner ℝ (e (v x)) (φ x) = (inner ℂ (e.symm (φ x)) (v x)).re
    rw [← he, e.apply_symm_apply, real_inner_comm]

private theorem weak_transport {r : ℕ} (e : C4 ≃ₗᵢ[ℝ] A r)
    (he : ∀ a b : C4, inner ℝ (e a) (e b) = (inner ℂ a b).re)
    {v j : E4 → C4} {i : Fin 4}
    (hv : MemLp v 2 volume) (hj : MemLp j 2 volume)
    (hw : firstWeakJet v j i)
    (φ : E4 → A r) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, inner ℝ (e (j x)) (φ x)) =
      -(∫ x, inner ℝ (e (v x)) (D φ i x)) := by
  let L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hs : ContDiff ℝ ∞ (L ∘ φ) := L.contDiff.comp hφ
  have hk : HasCompactSupport (L ∘ φ) := hc.comp_left (map_zero L)
  have h₀ : MemLp (e.symm ∘ φ) 2 volume :=
    hs.continuous.memLp_of_hasCompactSupport hk
  have hd : HasCompactSupport (D φ i) :=
    hc.fderiv_apply (𝕜 := ℝ) (S4StereographicMetric.basis i)
  have h₁ : MemLp (e.symm ∘ D φ i) 2 volume :=
    ((L.contDiff.comp (deriv_smooth hφ i)).continuous.memLp_of_hasCompactSupport
      (hd.comp_left (map_zero L)))
  rw [real_pair e he φ j h₀ hj, real_pair e he (D φ i) v h₁ hv]
  have h := hw (L ∘ φ) hs hk
  change (∫ x, inner ℂ (e.symm (φ x)) (j x)) =
    -(∫ x, inner ℂ (D (L ∘ φ) i x) (v x)) at h
  simp_rw [deriv_map L hφ i] at h
  rw [h, Complex.neg_re]
  rfl

private theorem local_pair {r : ℕ} {B : Set E4}
    {f : E4 → A r} (hf : Function.support f ⊆ B)
    {g : Lp (A r) 2 (volume.restrict B)} (hg : ⇑g =ᵐ[volume.restrict B] f)
    (φ : E4 → A r) :
    (∫ x in B, inner ℝ (g x) (φ x)) = ∫ x, inner ℝ (f x) (φ x) := by
  calc
    _ = ∫ x in B, inner ℝ (f x) (φ x) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : f x = 0 := Classical.byContradiction fun hn => hx (hf hn)
      rw [hz, inner_zero_left]

/- A cutoff Leibniz sum cannot create any values outside the original support.
   This argument works for all the words supplied to the core. -/
private theorem sum_zero {r : ℕ} (s : List (Word × Word)) (a : Word → ℝ)
    (b : Word → A r) (hb : ∀ w, b w = 0) :
    (s.map fun p => a p.1 • b p.2).sum = 0 := by
  induction s with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.sum_cons, ih, hb, smul_zero, zero_add]

private theorem recover {r : ℕ} {B K : Set E4} (hK : IsCompact K)
    (j : Word → E4 → A r) (hj : ∀ w, Function.support (j w) ⊆ K)
    (jets : Word → Lp (A r) 2 (volume.restrict B))
    (hjets : ∀ w, ⇑(jets w) =ᵐ[volume.restrict B] j w)
    (w : Word) (g : Lp (A r) 2 (volume.restrict B))
    (s : List (Word × Word)) (a : Word → E4 → ℝ)
    (hformula : ⇑g =ᵐ[volume.restrict B] fun x =>
      (s.map fun p => a p.1 x • jets p.2 x).sum)
    (hagree : ⇑g =ᵐ[volume.restrict K] ⇑(jets w)) :
    ⇑g =ᵐ[volume.restrict B] j w := by
  have hall : ∀ᵐ x ∂volume.restrict B, ∀ w : Word, jets w x = j w x :=
    ae_all_iff.mpr hjets
  have hon : ∀ᵐ x : E4 ∂volume, x ∈ K → g x = jets w x :=
    (ae_restrict_iff' hK.measurableSet).mp hagree
  filter_upwards [hall, hformula, ae_restrict_of_ae hon] with x hx hs hk
  by_cases h : x ∈ K
  · exact (hk h).trans (hx w)
  have hz : ∀ p, j p x = 0 := fun p => Classical.byContradiction fun hn => h (hj p hn)
  exact hs.trans ((sum_zero s (fun p => a p x) (fun p => jets p x)
    (fun p => (hx p).trans (hz p))).trans (hz w).symm)

private theorem global_convergence {r : ℕ} {B : Set E4}
    (f : ℕ → E4 → A r) (v : E4 → A r)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hs : ∀ n, tsupport (f n) ⊆ B)
    (hv : MemLp v 2 volume) (hvs : Function.support v ⊆ B)
    (g : Lp (A r) 2 (volume.restrict B)) (a : ℕ → Lp (A r) 2 (volume.restrict B))
    (hg : ⇑g =ᵐ[volume.restrict B] v)
    (ha : ∀ n, ⇑(a n) =ᵐ[volume.restrict B] f n)
    (ht : Tendsto a atTop (𝓝 g)) :
    Tendsto (fun n => eLpNorm (f n - v) 2 volume) atTop (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' a g).mp ht).congr
    (fun n => ?_)
  refine (eLpNorm_congr_ae ((ha n).sub hg)).trans ?_
  refine eLpNorm_restrict_eq_of_support_subset
    ((hf n).continuous.aestronglyMeasurable.sub hv.aestronglyMeasurable) ?_
  intro x hx
  by_contra h
  have hf0 : f n x = 0 := Classical.byContradiction fun hn => h (hs n (subset_tsupport _ hn))
  have hv0 : v x = 0 := Classical.byContradiction fun hn => h (hvs hn)
  exact hx (by simp [hf0, hv0])

private theorem real_core {r : ℕ}
    (x₀ : E4) (R : ℝ) (hR : 0 < R)
    (hbox : Metric.closedBall x₀ R ⊆
      {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi})
    (K : Set E4) (hK : IsCompact K) (hKB : K ⊆ Metric.ball x₀ R)
    (v : E4 → A r) (J : Fin 4 → E4 → A r)
    (hvK : Function.support v ⊆ K) (hv : MemLp v 2 volume)
    (hJK : ∀ i, Function.support (J i) ⊆ K) (hJ : ∀ i, MemLp (J i) 2 volume)
    (hw : ∀ (i : Fin 4) (φ : E4 → A r), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, inner ℝ (J i x) (φ x)) = -(∫ x, inner ℝ (v x) (D φ i x))) :
    ∃ u : ℕ → E4 → A r,
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧
        tsupport (u n) ⊆ Metric.ball x₀ R) ∧
      Tendsto (fun n => eLpNorm (u n - v) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (D (u n) i - J i) 2 volume) atTop (𝓝 0) := by
  classical
  let B := Metric.ball x₀ R
  let μ := (volume : Measure E4).restrict B
  let j : Word → E4 → A r := fun w => match w with
    | [] => v
    | i :: _ => J i
  have hj : ∀ w, MemLp (j w) 2 μ := by
    intro w
    cases w with
    | nil => exact hv.restrict B
    | cons i _ => exact (hJ i).restrict B
  have hsupp : ∀ w, Function.support (j w) ⊆ K := by
    intro w
    cases w with
    | nil => exact hvK
    | cons i _ => exact hJK i
  let jets := fun w => (hj w).toLp (j w)
  have hjets : ∀ w, ⇑(jets w) =ᵐ[μ] j w := fun w => (hj w).coeFn_toLp
  obtain ⟨χ, η, _, _, _, _, _, hηB, _, _, core⟩ :=
    the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
      r x₀ R hR hbox K hK hKB
  obtain ⟨_, _, hcore⟩ := core 1
  have htest : ∀ (w : Word) (i : Fin 4), w.length < 1 →
      ∀ φ : E4 → A r, (ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ B) →
      (∫ x, inner ℝ (jets (i :: w) x) (φ x) ∂μ) =
        -(∫ x, inner ℝ (jets w x) (D φ i x) ∂μ) := by
    intro w i hwlen φ hφ
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact (local_pair (f := J i) ((hJK i).trans hKB)
      (g := jets [i]) (hjets [i]) φ).trans
      ((hw i φ hφ.1 hφ.2.1).trans (congrArg Neg.neg
        (local_pair (f := v) (hvK.trans hKB) (g := jets []) (hjets []) (D φ i)).symm))
  obtain ⟨g, u, a, hu, hwords, _⟩ := hcore jets htest
  have hlocal : ∀ w : Word, w.length ≤ 1 → ⇑(g w) =ᵐ[μ] j w := by
    intro w hwlen
    obtain ⟨hf, _, heq, _, _⟩ := hwords w hwlen
    let a := fun t : Word => t.foldr (fun i f => D f i) χ
    let s := w.foldr (fun i (ps : List (Word × Word)) =>
      (ps.map fun p => (i :: p.1, p.2)) ++
      (ps.map fun p => (p.1, i :: p.2))) [([], [])]
    exact recover hK j hsupp jets hjets w (g w) s a hf heq
  have hs : ∀ n, tsupport (u n) ⊆ B := fun n => (hu n).2.2.trans hηB
  refine ⟨u, fun n => ⟨(hu n).1, (hu n).2.1, hs n⟩, ?_, ?_⟩
  · obtain ⟨_, _, _, ha, ht⟩ := hwords [] (by simp)
    exact global_convergence u v (fun n => (hu n).1) hs hv (hvK.trans hKB)
      (g []) (a []) (hlocal [] (by simp)) ha ht
  · intro i
    obtain ⟨_, _, _, ha, ht⟩ := hwords [i] (by simp)
    have hds : ∀ n, tsupport (D (u n) i) ⊆ B := fun n =>
      (tsupport_fderiv_apply_subset (f := u n) ℝ (S4StereographicMetric.basis i)).trans (hs n)
    exact global_convergence (fun n => D (u n) i) (J i)
      (fun n => deriv_smooth (hu n).1 i) hds (hJ i) ((hJK i).trans hKB)
      (g [i]) (a [i]) (hlocal [i] (by simp)) ha ht

/- Select the real structure locally, so that the scalar product used to
   construct the orthonormal basis is definitionally the real part. -/
private theorem real_coordinates :
    ∃ (r : ℕ) (e : C4 ≃ₗᵢ[ℝ] A r),
      ∀ a b : C4, inner ℝ (e a) (e b) = (inner ℂ a b).re := by
  let _ : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
  let e := (stdOrthonormalBasis ℝ C4).repr
  refine ⟨Module.finrank ℝ C4, e, fun a b => ?_⟩
  exact e.inner_map_map a b

private theorem return_limit {r : ℕ} (e : C4 ≃ₗᵢ[ℝ] A r)
    (u : ℕ → E4 → A r) (v : E4 → C4)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hv : MemLp v 2 volume)
    (ht : Tendsto (fun n => eLpNorm (u n - e ∘ v) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((e.symm ∘ u n) - v) 2 volume) atTop (𝓝 0) := by
  refine ht.congr (fun n => ?_)
  have he : MemLp (e ∘ v) 2 volume :=
    hv.continuousLinearMap_comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : Continuous (e.symm ∘ u n) := e.symm.continuous.comp (hu n).continuous
  apply eLpNorm_congr_norm_ae ((hu n).continuous.aestronglyMeasurable.sub he.aestronglyMeasurable)
    (hc.aestronglyMeasurable.sub hv.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    change ‖u n x - e (v x)‖ = ‖e.symm (u n x) - v x‖
    rw [← e.norm_map (e.symm (u n x) - v x), map_sub, e.apply_symm_apply]

theorem the_compact_complex_four_row_has_a_common_strong_first_smooth_core :
∀ (x₀ : E4) (R : ℝ), 0 < R →
  Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ K : Set E4, IsCompact K → K ⊆ Metric.ball x₀ R →
  ∀ (v : E4 → C4) (J : Fin 4 → E4 → C4),
    Function.support v ⊆ K → MemLp v 2 volume →
    (∀ i, Function.support (J i) ⊆ K) → (∀ i, MemLp (J i) 2 volume) →
    (∀ i, firstWeakJet v (J i) i) →
    ∃ u : ℕ → E4 → C4,
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧
        tsupport (u n) ⊆ Metric.ball x₀ R) ∧
      Tendsto (fun n => eLpNorm (u n - v) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm
        ((fun x => fderiv ℝ (u n) x (S4StereographicMetric.basis i)) - J i)
        2 volume) atTop (𝓝 0) := by
  intro x₀ R hR hbox K hK hKB v J hvK hv hJK hJ hw
  obtain ⟨r, e, he⟩ := real_coordinates
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  let T := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hvs : Function.support (e ∘ v) ⊆ K := by
    intro x hx
    apply hvK
    intro hz
    exact hx (by simp [hz])
  have hjs : ∀ i, Function.support (e ∘ J i) ⊆ K := by
    intro i x hx
    apply hJK i
    intro hz
    exact hx (by simp [hz])
  obtain ⟨u, hu, ht, hd⟩ := real_core x₀ R hR hbox K hK hKB
    (e ∘ v) (fun i => e ∘ J i) hvs (hv.continuousLinearMap_comp L)
    hjs (fun i => (hJ i).continuousLinearMap_comp L)
    (fun i => weak_transport e he hv (hJ i) (hw i))
  refine ⟨fun n => T ∘ u n, ?_, return_limit e u v (fun n => (hu n).1) hv ht, ?_⟩
  · intro n
    exact ⟨T.contDiff.comp (hu n).1, (hu n).2.1.comp_left (map_zero T),
      (tsupport_comp_subset (map_zero T) (u n)).trans (hu n).2.2⟩
  · intro i
    have hlim := return_limit e (fun n => D (u n) i) (J i)
      (fun n => deriv_smooth (hu n).1 i) (hJ i) (hd i)
    refine hlim.congr (fun n => ?_)
    have hid : D (T ∘ u n) i = e.symm ∘ D (u n) i :=
      funext (deriv_map T (hu n).1 i)
    change _ = eLpNorm (D (T ∘ u n) i - J i) 2 volume
    rw [hid]

private theorem checkedExpected :
  ∀ (x₀ : E4) (R : ℝ), 0 < R →
  Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ K : Set E4, IsCompact K → K ⊆ Metric.ball x₀ R →
  ∀ (v : E4 → C4) (J : Fin 4 → E4 → C4),
    Function.support v ⊆ K → MemLp v 2 volume →
    (∀ i, Function.support (J i) ⊆ K) → (∀ i, MemLp (J i) 2 volume) →
    (∀ i, firstWeakJet v (J i) i) →
    ∃ u : ℕ → E4 → C4,
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧
        tsupport (u n) ⊆ Metric.ball x₀ R) ∧
      Tendsto (fun n => eLpNorm (u n - v) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm
        ((fun x => fderiv ℝ (u n) x (S4StereographicMetric.basis i)) - J i)
        2 volume) atTop (𝓝 0) := the_compact_complex_four_row_has_a_common_strong_first_smooth_core

end KnotHolonomy.ProofExecution20261113.OriginalTheCompactComplexFourRowHasACommonStrongFirstSmoothCore
