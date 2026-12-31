import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmCoverApproximation

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped ContDiff BigOperators _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1157:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7acb5eb011ca_B1157_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Base := Model 4

private abbrev TensorZero (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Base) F

private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private def L2Converges {W : Type*} [NormedAddCommGroup W]
    (μ : Measure Base) (f : ℕ → Base → W) (v : Base → W) : Prop :=
  (∀ n, MemLp (f n) 2 μ) ∧ MemLp v 2 μ ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - v x) 2 μ) atTop (𝓝 0)

private theorem finite_linear_combinations_converge {I W Z : Type*} [Fintype I]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : I → W →L[ℝ] Z) (μ : Measure Base) (f : I → ℕ → Base → W)
    (v : I → Base → W) (h : ∀ i, L2Converges μ (f i) (v i)) :
    L2Converges μ (fun n x => fullCoverFiniteCombination L (fun i => f i n x))
      (fun x => fullCoverFiniteCombination L (fun i => v i x)) :=
  ⟨fun n => full_cover_finite_combination_memLp L μ (fun i => f i n) (fun i => (h i).1 n),
    full_cover_finite_combination_memLp L μ v (fun i => (h i).2.1),
    full_cover_finite_combination_L2_convergence L μ f v
      (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2)⟩

private theorem evaluated_linear_maps_converge {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Base) (f : ℕ → Base → Base →L[ℝ] W)
    (v : Base → Base →L[ℝ] W) (w : Base)
    (h : ∀ i : Fin 4, L2Converges μ (fun n x => f n x (axis i)) (fun x => v x (axis i))) :
    L2Converges μ (fun n x => f n x w) (fun x => v x w) := by
  let L (i : Fin 4) := w i • ContinuousLinearMap.id ℝ W
  have hread (a : Base → Base →L[ℝ] W) (x : Base) :
      fullCoverFiniteCombination L (fun i => a x (axis i)) = a x w := by
    rw [full_cover_finite_combination_apply, full_cover_linear_map_basis_expansion (a x) w]
    rfl
  simpa only [hread] using finite_linear_combinations_converge L μ
    (fun i n x => f n x (axis i)) (fun i x => v x (axis i)) h

private theorem transformed_jets_converge {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Base ≃ₗᵢ[ℝ] Base) × (F ≃ₗᵢ[ℝ] F)) (μ : Measure Base)
    (hmp : MeasurePreserving (g.1.symm : Base → Base) μ μ)
    (f : ℕ → Base → TensorZero F) (v : Base → TensorZero F) (h : L2Converges μ f v) :
    L2Converges μ (fun n => fullCoverTensorDeckTransform 0 g (f n))
      (fullCoverTensorDeckTransform 0 g v) :=
  ⟨fun n => full_cover_tensor_deck_transform_memLp 0 g μ hmp (f n) (h.1 n),
    full_cover_tensor_deck_transform_memLp 0 g μ hmp v h.2.1,
    full_cover_tensor_deck_transform_L2_convergence 0 g μ hmp f v h.1 h.2.1 h.2.2⟩

run_cmd recordBoundary "FINITE_LINEAR_LIMITS_AND_DECK_ISOMETRY_CHECKED"

private abbrev along {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Base → W) (w : Base) : Base → W := fun x => fderiv ℝ a x w

private theorem along_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : Base → W} (ha : ContDiff ℝ ∞ a) (w : Base) : ContDiff ℝ ∞ (along a w) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

private theorem along_twice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : Base → W} (ha : ContDiff ℝ ∞ a) (w z x : Base) :
    along (along a z) w x = (fderiv ℝ (fderiv ℝ a) x w) z := by
  let ev := ContinuousLinearMap.apply ℝ W z
  have hDiff : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  have he := (ev.hasFDerivAt.comp x ((hDiff.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun L : Base →L[ℝ] W => L w) he

private theorem along_deck {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Base ≃ₗᵢ[ℝ] Base) × (F ≃ₗᵢ[ℝ] F))
    {a : Base → TensorZero F} (ha : ContDiff ℝ ∞ a) (w : Base) :
    along (fullCoverTensorDeckTransform 0 g a) w =
      fullCoverTensorDeckTransform 0 g (along a (g.1.symm w)) := by
  funext x
  exact full_cover_tensor_deck_transform_fderiv 0 g a x w
    (ha.differentiable (by simp) (g.1.symm x))

private theorem along_linear_combination {I W : Type*} [Fintype I]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : I → W →L[ℝ] W) (a : I → Base → W) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (w : Base) :
    along (fun x => fullCoverFiniteCombination L (fun i => a i x)) w =
      (fun x => fullCoverFiniteCombination L (fun i => along (a i) w x)) := by
  funext x
  exact full_cover_finite_combination_fderiv L a x w (fun i => (ha i).differentiable (by simp) x)

run_cmd recordBoundary "EXACT_FIXED_DIRECTION_CHAIN_RULES_CHECKED"

/-- The original finite degree-zero deck average preserves the three measured
limits, evaluating the first and second fields in the actual rotated directions. -/
theorem the_same_finite_full_axis_average_preserves_value_and_both_derivative_limits :
∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F],
  let E := Model 4;
  let C := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F;
  let d := EuclideanSpace.basisFun (Fin 4) ℝ;
  ∀ (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma]
    (μ : Measure E),
    (∀ g : Gamma, MeasurePreserving (g.val.1.symm : E → E) μ μ) →
    ∀ (Q : Set E), IsCompact Q → (∀ g : Gamma, MapsTo (g.val.1 : E → E) Q Q) →
    ∀ (f : ℕ → E → C) (v : E → C) (A : E → E →L[ℝ] C)
      (B : E → E →L[ℝ] E →L[ℝ] C),
    let D := fun (a : E → C) (i : Fin 4) (x : E) => fderiv ℝ a x (d i);
    let T := fun (a : E → C) (i j : Fin 4) (x : E) => fderiv ℝ (D a j) x (d i);
    (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ Q ∧ MemLp (f n) 2 μ ∧
      (∀ i, MemLp (D (f n) i) 2 μ) ∧ (∀ i j, MemLp (T (f n) i j) 2 μ)) →
    MemLp v 2 μ → (∀ i, MemLp (fun x => A x (d i)) 2 μ) →
    (∀ i j, MemLp (fun x => B x (d i) (d j)) 2 μ) →
    Tendsto (fun n => eLpNorm (fun x => f n x - v x) 2 μ) atTop (𝓝 0) →
    (∀ i, Tendsto (fun n => eLpNorm (fun x => D (f n) i x - A x (d i)) 2 μ) atTop (𝓝 0)) →
    (∀ i j, Tendsto (fun n => eLpNorm (fun x => T (f n) i j x - B x (d i) (d j)) 2 μ) atTop (𝓝 0)) →
    let theta := fun n => fullCoverTensorDeckAverage 0 Gamma (f n);
    let V := fullCoverTensorDeckAverage 0 Gamma v;
    let Aavg := fun (i : Fin 4) (x : E) => (Fintype.card Gamma : ℝ)⁻¹ •
      ∑ g : Gamma, fullCoverTensorDeckValue 0 g.val (A (g.val.1.symm x) (g.val.1.symm (d i)));
    let Bavg := fun (i j : Fin 4) (x : E) => (Fintype.card Gamma : ℝ)⁻¹ •
      ∑ g : Gamma, fullCoverTensorDeckValue 0 g.val
        (B (g.val.1.symm x) (g.val.1.symm (d i)) (g.val.1.symm (d j)));
    (∀ n, ContDiff ℝ ∞ (theta n) ∧ tsupport (theta n) ⊆ Q ∧
      (∀ g : Gamma, fullCoverTensorDeckTransform 0 g.val (theta n) = theta n) ∧
      MemLp (theta n) 2 μ ∧ (∀ i, MemLp (D (theta n) i) 2 μ) ∧
      ∀ i j, MemLp (T (theta n) i j) 2 μ) ∧
    MemLp V 2 μ ∧ (∀ i, MemLp (Aavg i) 2 μ) ∧ (∀ i j, MemLp (Bavg i j) 2 μ) ∧
    Tendsto (fun n => eLpNorm (fun x => theta n x - V x) 2 μ) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun n => eLpNorm (fun x => D (theta n) i x - Aavg i x) 2 μ) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => eLpNorm (fun x => T (theta n) i j x - Bavg i j x) 2 μ) atTop (𝓝 0)) := by
  intro F normF realF E C d Gamma finiteGamma μ hmp Q _hCompact hQ f v A B D T
  intro hf hv hA hB hl hDl hTl theta V Aavg Bavg
  let transform (g : Gamma) (a : E → C) := fullCoverTensorDeckTransform 0 g.val a
  let rotate (g : Gamma) (w : E) := g.val.1.symm w
  let L (_ : Gamma) := (Fintype.card Gamma : ℝ)⁻¹ • ContinuousLinearMap.id ℝ C
  have hSmooth (n : ℕ) := (hf n).1
  have hValue : L2Converges μ f v := ⟨fun n => (hf n).2.2.1, hv, hl⟩
  have hD (w : E) :
      L2Converges μ (fun n => along (f n) w) (fun x => A x w) :=
    evaluated_linear_maps_converge μ (fun n => fderiv ℝ (f n)) A w
      (fun i => ⟨fun n => (hf n).2.2.2.1 i, hA i, hDl i⟩)
  have hSecondAxis (i j : Fin 4) :
      L2Converges μ (fun n x => (fderiv ℝ (fderiv ℝ (f n)) x (d i)) (d j))
        (fun x => B x (d i) (d j)) := by
    have he (n : ℕ) : (fun x => (fderiv ℝ (fderiv ℝ (f n)) x (d i)) (d j)) =
        T (f n) i j := funext (fun x => (along_twice (hSmooth n) (d i) (d j) x).symm)
    rw [show (fun n x => (fderiv ℝ (fderiv ℝ (f n)) x (d i)) (d j)) =
      (fun n => T (f n) i j) from funext he]
    exact ⟨fun n => (hf n).2.2.2.2 i j, hB i j, hTl i j⟩
  have hT (w z : E) :
      L2Converges μ (fun n x => (fderiv ℝ (fderiv ℝ (f n)) x w) z)
        (fun x => B x w z) := by
    let ev := ContinuousLinearMap.apply ℝ C z
    change L2Converges μ
      (fun n x => (ev.comp (fderiv ℝ (fderiv ℝ (f n)) x)) w)
      (fun x => (ev.comp (B x)) w)
    apply evaluated_linear_maps_converge μ _ _ w
    intro i
    exact evaluated_linear_maps_converge μ (fun n x => fderiv ℝ (fderiv ℝ (f n)) x (d i))
      (fun x => B x (d i)) z (hSecondAxis i)
  have hF (g : Gamma) :
      L2Converges μ (fun n => transform g (f n)) (transform g v) :=
    transformed_jets_converge g.val μ (hmp g) f v hValue
  have hAD (i : Fin 4) (g : Gamma) :
      L2Converges μ (fun n => transform g (along (f n) (rotate g (d i))))
        (transform g (fun x => A x (rotate g (d i)))) :=
    transformed_jets_converge g.val μ (hmp g) _ _ (hD (rotate g (d i)))
  have hBT (i j : Fin 4) (g : Gamma) :
      L2Converges μ
        (fun n => transform g (fun x => (fderiv ℝ (fderiv ℝ (f n)) x (rotate g (d i))) (rotate g (d j))))
        (transform g (fun x => B x (rotate g (d i)) (rotate g (d j)))) :=
    transformed_jets_converge g.val μ (hmp g) _ _ (hT (rotate g (d i)) (rotate g (d j)))
  have hWeighted (a : Gamma → E → C) (x : E) :
      fullCoverFiniteCombination L (fun g => a g x) =
        (Fintype.card Gamma : ℝ)⁻¹ • ∑ g : Gamma, a g x := by
    simp only [full_cover_finite_combination_apply, L, smul_apply, ContinuousLinearMap.id_apply,
      Finset.smul_sum]
  have hAverage (a : E → C) :
      fullCoverTensorDeckAverage 0 Gamma a =
        (fun x => fullCoverFiniteCombination L (fun g => transform g a x)) :=
    funext (fun x => (hWeighted (fun g => transform g a) x).symm)
  have hSmoothTransform (n : ℕ) (g : Gamma) : ContDiff ℝ ∞ (transform g (f n)) :=
    full_cover_tensor_deck_transform_smooth 0 g.val (f n) (hSmooth n)
  have hFirstAverage (n : ℕ) (w : E) :
      along (theta n) w =
        (fun x => fullCoverFiniteCombination L (fun g => along (transform g (f n)) w x)) := by
    change along (fullCoverTensorDeckAverage 0 Gamma (f n)) w = _
    rw [hAverage]
    exact along_linear_combination L (fun g => transform g (f n)) (hSmoothTransform n) w
  have hDerivative (n : ℕ) (i : Fin 4) :
      D (theta n) i = (fun x => fullCoverFiniteCombination L
        (fun g => transform g (along (f n) (rotate g (d i))) x)) := by
    change along (theta n) (d i) = _
    rw [hFirstAverage]
    funext x
    apply congrArg (fullCoverFiniteCombination L)
    funext g
    exact congrFun (along_deck g.val (hSmooth n) (d i)) x
  have hHessian (n : ℕ) (i j : Fin 4) :
      T (theta n) i j = (fun x => fullCoverFiniteCombination L
        (fun g => transform g (fun y =>
          (fderiv ℝ (fderiv ℝ (f n)) y (rotate g (d i))) (rotate g (d j))) x)) := by
    change along (along (theta n) (d j)) (d i) = _
    rw [hFirstAverage]
    rw [along_linear_combination L (fun g => along (transform g (f n)) (d j))
      (fun g => along_smooth (hSmoothTransform n g) _) (d i)]
    funext x
    apply congrArg (fullCoverFiniteCombination L)
    funext g
    change along (along (fullCoverTensorDeckTransform 0 g.val (f n)) (d j)) (d i) x = _
    rw [along_deck g.val (hSmooth n) (d j)]
    rw [along_deck g.val (along_smooth (hSmooth n) (rotate g (d j))) (d i)]
    exact congrArg (fullCoverTensorDeckValue 0 g.val)
      (along_twice (hSmooth n) (rotate g (d i)) (rotate g (d j)) (g.val.1.symm x))
  have hTheta : L2Converges μ theta V := by
    change L2Converges μ (fun n => fullCoverTensorDeckAverage 0 Gamma (f n))
      (fullCoverTensorDeckAverage 0 Gamma v)
    simp only [hAverage]
    exact finite_linear_combinations_converge L μ (fun g n => transform g (f n))
      (fun g => transform g v) hF
  have hThetaD (i : Fin 4) : L2Converges μ (fun n => D (theta n) i) (Aavg i) := by
    have he : Aavg i = fun x => fullCoverFiniteCombination L
        (fun g => transform g (fun y => A y (rotate g (d i))) x) :=
      funext (fun x => (hWeighted (fun g => transform g (fun y => A y (rotate g (d i)))) x).symm)
    simp only [hDerivative, he]
    exact finite_linear_combinations_converge L μ
      (fun g n => transform g (along (f n) (rotate g (d i))))
      (fun g => transform g (fun y => A y (rotate g (d i)))) (hAD i)
  have hThetaT (i j : Fin 4) : L2Converges μ (fun n => T (theta n) i j) (Bavg i j) := by
    have he : Bavg i j = fun x => fullCoverFiniteCombination L
        (fun g => transform g (fun y => B y (rotate g (d i)) (rotate g (d j))) x) :=
      funext (fun x => (hWeighted (fun g => transform g (fun y =>
        B y (rotate g (d i)) (rotate g (d j)))) x).symm)
    simp only [hHessian, he]
    exact finite_linear_combinations_converge L μ
      (fun g n => transform g (fun y =>
        (fderiv ℝ (fderiv ℝ (f n)) y (rotate g (d i))) (rotate g (d j))))
      (fun g => transform g (fun y => B y (rotate g (d i)) (rotate g (d j)))) (hBT i j)
  refine ⟨?_, hTheta.2.1, fun i => (hThetaD i).2.1, fun i j => (hThetaT i j).2.1,
    hTheta.2.2, fun i => (hThetaD i).2.2, fun i j => (hThetaT i j).2.2⟩
  intro n
  refine ⟨full_cover_tensor_deck_average_smooth 0 Gamma (f n) (hSmooth n), ?_,
    fun g => full_cover_tensor_deck_average_invariant 0 Gamma (f n) g,
    hTheta.1 n, fun i => (hThetaD i).1 n, fun i j => (hThetaT i j).1 n⟩
  intro x hx
  obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.mp
    (full_cover_tensor_deck_average_tsupport_subset 0 Gamma (f n) hx)
  exact hQ g ((hf n).2.1 hy)

run_cmd recordBoundary "ORIGINAL_SMOOTH_INVARIANT_AVERAGE_AND_ALL_THREE_LIMITS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets
