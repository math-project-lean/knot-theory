import KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalJetsControlTheirActualProducts

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedSobolevRowsHaveTheirActualSmoothRepresentative

universe u

open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (E4 Ball)

def ExpectedActualStrongOrderedSobolevRowsHaveTheirSameSmoothRepresentative : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] (n : ℕ) (F : ℕ → E4 → V) (J : List (Fin 4) → E4 → V),
    let δ := fun (w : List (Fin 4)) (f : E4 → V) =>
      w.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f
    (∀ k, ContDiff ℝ ∞ (F k) ∧ HasCompactSupport (F k) ∧ tsupport (F k) ⊆ Ball) →
    (∀ w, w.length ≤ n + 3 → MemLp (J w) 2 volume ∧
      Tendsto (fun k => eLpNorm (fun x => δ w (F k) x - J w x) 2 volume) atTop (𝓝 0)) →
    ∃ G : E4 → V, ContDiff ℝ n G ∧
      ∀ w, w.length ≤ n →
        TendstoUniformly (fun k => δ w (F k)) (δ w G) atTop ∧
        δ w G =ᵐ[volume] J w

open OriginalCompactFourDimensionalJetsControlTheirActualProducts
  (the_actual_compact_four_dimensional_jets_control_their_l4_and_uniform_values)
open private coordinateDerivative coordinate_smooth coordinate_compact coordinate_support from
  KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalJetsControlTheirActualProducts
open private opNorm_le_sum_basis from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

set_option maxHeartbeats 12000000

local notation "Word" => List (Fin 4)

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def orderedDerivative (w : Word) (f : E4 → V) : E4 → V :=
  w.foldr (fun i g => coordinateDerivative g i) f

private theorem ordered_smooth_support {f : E4 → V}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : Word) :
    ContDiff ℝ ∞ (orderedDerivative w f) ∧ HasCompactSupport (orderedDerivative w f) ∧
      tsupport (orderedDerivative w f) ⊆ tsupport f := by
  induction w with
  | nil => exact ⟨hf, hc, Subset.rfl⟩
  | cons i w ih =>
    exact ⟨coordinate_smooth ih.1 i, coordinate_compact ih.2.1 i,
      (coordinate_support i).trans ih.2.2⟩

private theorem ordered_derivative_sub {f g : E4 → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfc : HasCompactSupport f)
    (hgc : HasCompactSupport g) (w : Word) :
    orderedDerivative w (f - g) = orderedDerivative w f - orderedDerivative w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change coordinateDerivative (orderedDerivative w (f - g)) i =
      coordinateDerivative (orderedDerivative w f) i - coordinateDerivative (orderedDerivative w g) i
    rw [ih]
    funext x
    change fderiv ℝ (orderedDerivative w f - orderedDerivative w g) x
        (S4StereographicMetric.basis i) = _
    have hf' := (ordered_smooth_support hf hfc w).1
    have hg' := (ordered_smooth_support hg hgc w).1
    simp only [fderiv_sub (hf'.differentiable (by simp) x) (hg'.differentiable (by simp) x),
      sub_apply, Pi.sub_apply]

omit [NormedSpace ℝ V] in
private theorem strong_two_cauchy_real {F : ℕ → E4 → V} {J : E4 → V}
    (hF : ∀ k, MemLp (F k) 2 volume) (hJ : MemLp J 2 volume)
    (hLim : Tendsto (fun k => eLpNorm (F k - J) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => (eLpNorm (F p.1 - F p.2) 2 volume).toReal)
      (atTop ×ˢ atTop) (𝓝 0) := by
  let a := fun k => eLpNorm (F k - J) 2 volume
  have ha : Tendsto (fun k => (a k).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, a, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLim
  have hSum : Tendsto (fun p : ℕ × ℕ => (a p.1).toReal + (a p.2).toReal)
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using (ha.comp tendsto_fst).add (ha.comp tendsto_snd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => ENNReal.toReal_nonneg) ?_
  intro p
  have hTop₁ : a p.1 ≠ ⊤ := ((hF p.1).sub hJ).eLpNorm_ne_top
  have hTop₂ : a p.2 ≠ ⊤ := ((hF p.2).sub hJ).eLpNorm_ne_top
  change (eLpNorm (F p.1 - F p.2) 2 volume).toReal ≤ (a p.1).toReal + (a p.2).toReal
  rw [← ENNReal.toReal_add hTop₁ hTop₂]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hTop₁, hTop₂⟩)
  have hSub : F p.1 - F p.2 = (F p.1 - J) - (F p.2 - J) := by abel
  rw [hSub]
  exact eLpNorm_sub_le (by norm_num)

private def coordinateAssembler [FiniteDimensional ℝ V] :
    (Fin 4 → V) →L[ℝ] (E4 →L[ℝ] V) :=
  (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr ℝ).trans
    LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

private theorem coordinateAssembler_read [FiniteDimensional ℝ V] (v : Fin 4 → V) (i : Fin 4) :
    coordinateAssembler v (S4StereographicMetric.basis i) = v i := by
  change (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.constr ℝ) v)
    (S4StereographicMetric.basis i) = v i
  have h : S4StereographicMetric.basis i = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i := by
    change EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.basisFun (Fin 4) ℝ i
    rw [EuclideanSpace.basisFun_apply]
  rw [h, Module.Basis.constr_basis]

private theorem coordinate_uniform_fderiv [FiniteDimensional ℝ V]
    {f : ℕ → E4 → V} {g : Fin 4 → E4 → V}
    (h : ∀ i, TendstoUniformly (fun k => coordinateDerivative (f k) i) (g i) atTop) :
    TendstoUniformly (fun k x => fderiv ℝ (f k) x)
      (fun x => coordinateAssembler (fun i => g i x)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have hRows : ∀ᶠ k in atTop, ∀ (i : Fin 4) x,
      dist (g i x) (coordinateDerivative (f k) i x) < ε / 8 :=
    Filter.eventually_all.mpr fun i => Metric.tendstoUniformly_iff.mp (h i) _ (by positivity)
  filter_upwards [hRows] with k hk x
  let M := coordinateAssembler (fun i => g i x) - fderiv ℝ (f k) x
  rw [dist_eq_norm]
  change ‖M‖ < ε
  calc
    ‖M‖ ≤ ∑ i : Fin 4, ‖M (S4StereographicMetric.basis i)‖ := opNorm_le_sum_basis M
    _ ≤ ∑ _i : Fin 4, ε / 8 := by
      apply Finset.sum_le_sum
      intro i _
      change ‖coordinateAssembler (fun i => g i x) (S4StereographicMetric.basis i) -
        coordinateDerivative (f k) i x‖ ≤ ε / 8
      rw [coordinateAssembler_read, ← dist_eq_norm]
      exact (hk i x).le
    _ < ε := by norm_num; linarith

omit [NormedSpace ℝ V] in
private theorem uniform_limit_eq_strong_two {F : ℕ → E4 → V} {G J : E4 → V}
    (hUniform : TendstoUniformly F G atTop)
    (hStrong : Tendsto (fun k => eLpNorm (F k - J) 2 volume) atTop (𝓝 0)) :
    G =ᵐ[volume] J := by
  have hMeasure := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hStrong
  obtain ⟨s, hs, hAE⟩ := hMeasure.exists_seq_tendsto_ae
  exact hAE.mono fun x hx => tendsto_nhds_unique ((hUniform.tendsto_at x).comp hs.tendsto_atTop) hx

theorem the_actual_strong_ordered_sobolev_rows_have_their_same_smooth_representative :
    ExpectedActualStrongOrderedSobolevRowsHaveTheirSameSmoothRepresentative.{u} := by
  intro V _ _ _ _ n F J δ hSmooth hStrong
  have hSlot (w : Word) (k : ℕ) :
      ContDiff ℝ ∞ (orderedDerivative w (F k)) ∧ HasCompactSupport (orderedDerivative w (F k)) ∧
        tsupport (orderedDerivative w (F k)) ⊆ Ball := by
    obtain ⟨hs, hc, hB⟩ := hSmooth k
    obtain ⟨hs', hc', hSub⟩ := ordered_smooth_support hs hc w
    exact ⟨hs', hc', hSub.trans hB⟩
  have hSlotLp (w : Word) (k : ℕ) : MemLp (orderedDerivative w (F k)) 2 volume :=
    (hSlot w k).1.continuous.memLp_of_hasCompactSupport (hSlot w k).2.1
  obtain ⟨C, hC, hEstimate⟩ := the_actual_compact_four_dimensional_jets_control_their_l4_and_uniform_values V
  let d := fun (w : Word) (p : ℕ × ℕ) =>
    (eLpNorm (orderedDerivative w (F p.1) - orderedDerivative w (F p.2)) 2 volume).toReal
  have hStrongRow (w : Word) (hw : w.length ≤ n + 3) :
      Tendsto (fun k => eLpNorm (orderedDerivative w (F k) - J w) 2 volume) atTop (𝓝 0) :=
    (hStrong w hw).2
  have hPair (w : Word) (hw : w.length ≤ n + 3) :
      Tendsto (d w) (atTop ×ˢ atTop) (𝓝 0) :=
    strong_two_cauchy_real (F := fun k => orderedDerivative w (F k)) (J := J w)
      (hSlotLp w) (hStrong w hw).1 (hStrongRow w hw)
  have hLimit (w : Word) (hw : w.length ≤ n) :
      ∃ g : E4 → V, TendstoUniformly (fun k => orderedDerivative w (F k)) g atTop := by
    let S := fun p => (∑ i : Fin 4, ∑ j : Fin 4, d (j :: i :: w) p) +
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, d (l :: j :: i :: w) p
    have hTwo (i : Fin 4) :
        Tendsto (fun p => ∑ j : Fin 4, d (j :: i :: w) p) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => hPair (j :: i :: w) (by simp; omega))
    have hThree (i j : Fin 4) :
        Tendsto (fun p => ∑ l : Fin 4, d (l :: j :: i :: w) p) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun l (_ : l ∈ Finset.univ) => hPair (l :: j :: i :: w) (by simp; omega))
    have hLeft : Tendsto (fun p => ∑ i : Fin 4, ∑ j : Fin 4, d (j :: i :: w) p)
        (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => hTwo i)
    have hRight : Tendsto (fun p => ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, d (l :: j :: i :: w) p)
        (atTop ×ˢ atTop) (𝓝 0) := by
      have hInner (i : Fin 4) :
          Tendsto (fun p => ∑ j : Fin 4, ∑ l : Fin 4, d (l :: j :: i :: w) p)
            (atTop ×ˢ atTop) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => hThree i j)
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => hInner i)
    have hSmall : Tendsto (fun p => C * S p) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [zero_add, mul_zero] using (hLeft.add hRight).const_mul C
    have hBound (p : ℕ × ℕ) (x : E4) :
        dist (orderedDerivative w (F p.1) x) (orderedDerivative w (F p.2) x) ≤ C * S p := by
      let f := orderedDerivative w (F p.1)
      let g := orderedDerivative w (F p.2)
      have hf := hSlot w p.1
      have hg := hSlot w p.2
      have hSupport : tsupport (f - g) ⊆ Ball :=
        (tsupport_sub f g).trans (union_subset hf.2.2 hg.2.2)
      have hE := (hEstimate (f - g) (hf.1.sub hg.1) (hf.2.1.sub hg.2.1) hSupport).2 x
      have hD₂ (i j : Fin 4) :
          coordinateDerivative (coordinateDerivative (f - g) i) j =
            orderedDerivative (j :: i :: w) (F p.1) - orderedDerivative (j :: i :: w) (F p.2) :=
        ordered_derivative_sub hf.1 hg.1 hf.2.1 hg.2.1 [j, i]
      have hD₃ (i j l : Fin 4) :
          coordinateDerivative (coordinateDerivative (coordinateDerivative (f - g) i) j) l =
            orderedDerivative (l :: j :: i :: w) (F p.1) - orderedDerivative (l :: j :: i :: w) (F p.2) :=
        ordered_derivative_sub hf.1 hg.1 hf.2.1 hg.2.1 [l, j, i]
      let N₂ (a : E4 → V) := (eLpNorm a 2 volume).toReal
      have hS₂ : (∑ i : Fin 4, ∑ j : Fin 4,
          N₂ (coordinateDerivative (coordinateDerivative (f - g) i) j)) =
          ∑ i : Fin 4, ∑ j : Fin 4, d (j :: i :: w) p := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg N₂ (hD₂ i j)
      have hS₃ : (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          N₂ (coordinateDerivative (coordinateDerivative (coordinateDerivative (f - g) i) j) l)) =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, d (l :: j :: i :: w) p := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        exact congrArg N₂ (hD₃ i j l)
      change ‖(f - g) x‖ ≤ C *
        ((∑ i : Fin 4, ∑ j : Fin 4, N₂ (coordinateDerivative (coordinateDerivative (f - g) i) j)) +
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          N₂ (coordinateDerivative (coordinateDerivative (coordinateDerivative (f - g) i) j) l)) at hE
      rw [hS₂, hS₃] at hE
      simpa only [dist_eq_norm, Pi.sub_apply, f, g, S] using hE
    have hCauchy : UniformCauchySeqOn (fun k => orderedDerivative w (F k)) atTop Set.univ := by
      intro u hu
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hu
      filter_upwards [(tendsto_order.mp hSmall).2 ε hε] with p hp x _
      exact hεU ((hBound p x).trans_lt hp)
    have hEach (x : E4) : ∃ g : V, Tendsto (fun k => orderedDerivative w (F k) x) atTop (𝓝 g) :=
      cauchySeq_tendsto_of_complete (hCauchy.cauchySeq (Set.mem_univ x))
    choose g hg using hEach
    exact ⟨g, tendstoUniformlyOn_univ.mp (hCauchy.tendstoUniformlyOn_of_tendsto (fun x _ => hg x))⟩
  classical
  let G : Word → E4 → V := fun w => if h : w.length ≤ n then (hLimit w h).choose else fun _ => 0
  have hG (w : Word) (hw : w.length ≤ n) :
      TendstoUniformly (fun k => orderedDerivative w (F k)) (G w) atTop := by
    simpa [G, hw] using (hLimit w hw).choose_spec
  have hDiff (w : Word) (hw : w.length < n) (x : E4) :
      HasFDerivAt (G w) (coordinateAssembler (fun i => G (i :: w) x)) x := by
    have hDu := coordinate_uniform_fderiv (f := fun k => orderedDerivative w (F k))
      (g := fun i => G (i :: w)) (fun i => hG (i :: w) (by simp; omega))
    exact hasFDerivAt_of_tendstoUniformly (f := fun k => orderedDerivative w (F k)) (g := G w) hDu
      (fun k y => ((hSlot w k).1.differentiable (by simp) y).hasFDerivAt)
      (fun y => (hG w hw.le).tendsto_at y) x
  have hReg (d : ℕ) (w : Word) (hw : w.length + d ≤ n) : ContDiff ℝ d (G w) := by
    induction d generalizing w with
    | zero =>
      simpa only [Nat.cast_zero, contDiff_zero] using
        (hG w (by omega)).continuous (Eventually.of_forall fun k => (hSlot w k).1.continuous).frequently
    | succ d ih =>
      have hW : w.length < n := by omega
      have hD : fderiv ℝ (G w) = fun x => coordinateAssembler (fun i => G (i :: w) x) :=
        funext fun x => (hDiff w hW x).fderiv
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv, hD]
      refine ⟨fun x => (hDiff w hW x).differentiableAt, fun h => by simp at h, ?_⟩
      exact coordinateAssembler.contDiff.comp (contDiff_pi.mpr fun i => ih (i :: w) (by simp; omega))
  have hExact (w : Word) (hw : w.length ≤ n) : orderedDerivative w (G []) = G w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      have hW : w.length < n := by simp only [List.length_cons] at hw; omega
      change coordinateDerivative (orderedDerivative w (G [])) i = G (i :: w)
      rw [ih hW.le]
      funext x
      change fderiv ℝ (G w) x (S4StereographicMetric.basis i) = G (i :: w) x
      rw [(hDiff w hW x).fderiv, coordinateAssembler_read]
  refine ⟨G [], hReg n [] (by simp), fun w hw => ?_⟩
  change TendstoUniformly (fun k => orderedDerivative w (F k)) (orderedDerivative w (G [])) atTop ∧
    orderedDerivative w (G []) =ᵐ[volume] J w
  rw [hExact w hw]
  exact ⟨hG w hw, uniform_limit_eq_strong_two (hG w hw) (hStrongRow w (by omega))⟩

end KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedSobolevRowsHaveTheirActualSmoothRepresentative
