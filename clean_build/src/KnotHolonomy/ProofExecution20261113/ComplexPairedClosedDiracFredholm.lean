import KnotHolonomy.ProofExecution20261113.ComplexPhysicalKernelComplement
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.ComplexPairedClosedDiracFredholm

universe u

open Set Filter Submodule
open scoped _root_.Topology

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B403:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "CLOSED_GRAPH_ESTIMATE_START"

private theorem estimate_from_closed_graph
    {E S Y : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (i : E →L[ℂ] S) (F : E →L[ℂ] Y) (T : S →ₗ.[ℂ] Y)
    (hi : Function.Injective i) (hclosed : IsClosed (T.graph : Set (S × Y)))
    (hgraph : ∀ s t, (s, t) ∈ T.graph ↔ ∃ x : E, i x = s ∧ F x = t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, ‖x‖ ≤ C * (‖i x‖ + ‖F x‖) := by
  let graphMap : E →L[ℂ] T.graph :=
    (i.prod F).codRestrict T.graph fun x => (hgraph (i x) (F x)).2 ⟨x, rfl, rfl⟩
  have hInjective : Function.Injective graphMap := by
    intro x y h
    apply hi
    exact congrArg (fun z : T.graph => (z : S × Y).1) h
  have hSurjective : Function.Surjective graphMap := by
    intro z
    obtain ⟨x, hx, hy⟩ := (hgraph z.val.1 z.val.2).1 z.property
    exact ⟨x, Subtype.ext (Prod.ext hx hy)⟩
  let _ : CompleteSpace T.graph := IsClosed.completeSpace_coe (hs := hclosed)
  let e : E ≃L[ℂ] T.graph := ContinuousLinearEquiv.ofBijective graphMap
    (LinearMap.ker_eq_bot.mpr hInjective) (LinearMap.range_eq_top.mpr hSurjective)
  let inverse : T.graph →L[ℂ] E := e.symm.toContinuousLinearMap
  refine ⟨‖inverse‖ + 1, by positivity, fun x => ?_⟩
  have hInv (x : E) : inverse (graphMap x) = x := by
    change e.symm (graphMap x) = x
    exact e.symm_apply_apply x
  have hNorm (x : E) : ‖graphMap x‖ ≤ ‖i x‖ + ‖F x‖ := by
    change max ‖i x‖ ‖F x‖ ≤ ‖i x‖ + ‖F x‖
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc
    ‖x‖ = ‖inverse (graphMap x)‖ := congrArg norm (hInv x).symm
    _ ≤ ‖inverse‖ * ‖graphMap x‖ := inverse.le_opNorm _
    _ ≤ ‖inverse‖ * (‖i x‖ + ‖F x‖) := mul_le_mul_of_nonneg_left (hNorm x) inverse.opNorm_nonneg
    _ ≤ (‖inverse‖ + 1) * (‖i x‖ + ‖F x‖) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (add_nonneg (norm_nonneg _) (norm_nonneg _))

run_cmd recordBoundary "ADJOINT_GRAPH_RANGE_START"

private theorem orthogonal_range_eq_opposite_kernel
    {E D S Y : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (i : E →L[ℂ] S) (j : D →L[ℂ] Y)
    (F : E →L[ℂ] Y) (G : D →L[ℂ] S)
    (T : S →ₗ.[ℂ] Y) (U : Y →ₗ.[ℂ] S)
    (hdense : Dense (T.domain : Set S)) (hadjoint : T.adjoint = U)
    (hgraph : ∀ s t, (s, t) ∈ T.graph ↔ ∃ x : E, i x = s ∧ F x = t)
    (hopposite : ∀ s t, (s, t) ∈ U.graph ↔ ∃ x : D, j x = s ∧ G x = t) :
    F.rangeᗮ = G.ker.map j.toLinearMap := by
  have hAdjointGraph : T.graph.adjoint = U.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hdense, hadjoint]
  ext z
  calc
    z ∈ F.rangeᗮ ↔ (z, (0 : S)) ∈ T.graph.adjoint := by
      rw [Submodule.mem_orthogonal, Submodule.mem_adjoint_iff]
      constructor
      · intro h a b hab
        obtain ⟨x, _, hx⟩ := (hgraph a b).1 hab
        have hb : b ∈ F.range := ⟨x, hx⟩
        change inner ℂ b z - inner ℂ a (0 : S) = 0
        simpa only [inner_zero_right, sub_zero] using h b hb
      · intro h b hb
        obtain ⟨x, hx⟩ := hb
        have hx' : F x = b := hx
        have hab : (i x, b) ∈ T.graph := (hgraph _ _).2 ⟨x, rfl, hx'⟩
        have hInner : inner ℂ b z - inner ℂ (i x) (0 : S) = 0 := h (i x) b hab
        simpa only [inner_zero_right, sub_zero] using hInner
    _ ↔ (z, (0 : S)) ∈ U.graph := by rw [hAdjointGraph]
    _ ↔ z ∈ G.ker.map j.toLinearMap := by
      rw [hopposite]
      constructor
      · rintro ⟨x, hx, hGx⟩
        exact ⟨x, hGx, hx⟩
      · rintro ⟨x, hx, hjx⟩
        exact ⟨x, hjx, hx⟩

run_cmd recordBoundary "PAIRED_PROJECTION_AND_RANGE_START"

theorem physical_fredholm_from_actual_closed_adjoint_graph_pair :
∀ (HP HM SP SM : Type u)
  [NormedAddCommGroup HP] [InnerProductSpace ℂ HP] [CompleteSpace HP]
  [NormedAddCommGroup HM] [InnerProductSpace ℂ HM] [CompleteSpace HM]
  [NormedAddCommGroup SP] [InnerProductSpace ℂ SP] [CompleteSpace SP]
  [NormedAddCommGroup SM] [InnerProductSpace ℂ SM] [CompleteSpace SM]
  (iP : HP →L[ℂ] SP) (iM : HM →L[ℂ] SM)
  (FP : HP →L[ℂ] SM) (FM : HM →L[ℂ] SP)
  (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP),
  Function.Injective iP → Function.Injective iM →
  Dense (TP.domain : Set SP) → Dense (TM.domain : Set SM) →
  IsClosed (TP.graph : Set (SP × SM)) → IsClosed (TM.graph : Set (SM × SP)) →
  TP.adjoint = TM → TM.adjoint = TP →
  (∀ s t, (s, t) ∈ TP.graph ↔ ∃ x : HP, iP x = s ∧ FP x = t) →
  (∀ s t, (s, t) ∈ TM.graph ↔ ∃ x : HM, iM x = s ∧ FM x = t) →
  (∀ x : ℕ → HP, (∀ n, ‖x n‖ ≤ 1) →
    ∃ (y : SP) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => iP (x (φ n))) atTop (𝓝 y)) →
  (∀ x : ℕ → HM, (∀ n, ‖x n‖ ≤ 1) →
    ∃ (y : SM) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => iM (x (φ n))) atTop (𝓝 y)) →
  let WP := FP.ker.map iP.toLinearMap;
  let WM := FM.ker.map iM.toLinearMap;
  let NP := WPᗮ.comap iP.toLinearMap;
  let NM := WMᗮ.comap iM.toLinearMap;
  FiniteDimensional ℂ FP.ker ∧ FiniteDimensional ℂ FM.ker ∧
  FiniteDimensional ℂ WP ∧ FiniteDimensional ℂ WM ∧
  IsClosed (WP : Set SP) ∧ IsClosed (WM : Set SM) ∧
  IsClosed (NP : Set HP) ∧ IsClosed (NM : Set HM) ∧
  IsClosed (FP.range : Set SM) ∧ IsClosed (FM.range : Set SP) ∧
  FP.rangeᗮ = WM ∧ FM.rangeᗮ = WP ∧
  FP.range = WMᗮ ∧ FM.range = WPᗮ ∧
  (∃ e : FP.ker ≃L[ℂ] WP, ∀ x : FP.ker, (e x : SP) = iP x) ∧
  (∃ e : FM.ker ≃L[ℂ] WM, ∀ x : FM.ker, (e x : SM) = iM x) ∧
  (∃ (P : HP →L[ℂ] HP) (R : FP.range →L[ℂ] HP) (B : ℝ), 0 < B ∧
    (∀ x : HP, P x ∈ FP.ker ∧ x - P x ∈ NP) ∧
    (∀ x : HP, x ∈ FP.ker → P x = x) ∧
    (∀ x : HP, P x = 0 ↔ x ∈ NP) ∧
    (∀ x : HP, x ∈ NP → ‖x‖ ≤ B * ‖FP x‖) ∧
    (∀ y : FP.range, R y ∈ NP ∧ FP (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
    (∀ x : HP, ∀ h : FP x ∈ FP.range, R ⟨FP x, h⟩ = x - P x)) ∧
  (∃ (P : HM →L[ℂ] HM) (R : FM.range →L[ℂ] HM) (B : ℝ), 0 < B ∧
    (∀ x : HM, P x ∈ FM.ker ∧ x - P x ∈ NM) ∧
    (∀ x : HM, x ∈ FM.ker → P x = x) ∧
    (∀ x : HM, P x = 0 ↔ x ∈ NM) ∧
    (∀ x : HM, x ∈ NM → ‖x‖ ≤ B * ‖FM x‖) ∧
    (∀ y : FM.range, R y ∈ NM ∧ FM (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
    (∀ x : HM, ∀ h : FM x ∈ FM.range, R ⟨FM x, h⟩ = x - P x)) := by
  intro HP HM SP SM _ _ _ _ _ _ _ _ _ _ _ _ iP iM FP FM TP TM
    hiP hiM hDenseP hDenseM hClosedP hClosedM hAdjP hAdjM hGraphP hGraphM hCompactP hCompactM
  dsimp only
  obtain ⟨CP, hCP, hEstimateP⟩ := estimate_from_closed_graph iP FP TP hiP hClosedP hGraphP
  obtain ⟨CM, hCM, hEstimateM⟩ := estimate_from_closed_graph iM FM TM hiM hClosedM hGraphM
  obtain ⟨hKerP, hFiniteWP, hClosedWP, hClosedNP, hRangeP, heP,
      PP, BP, hBP, hProjectionP, hFixP, hZeroP, hCoerciveP, _, RP, hRP, hRPApply⟩ :=
    ComplexPhysicalKernelComplement.physical_kernel_complement_and_range_inverse
      HP SP SM iP FP CP hiP hCP hEstimateP hCompactP
  obtain ⟨hKerM, hFiniteWM, hClosedWM, hClosedNM, hRangeM, heM,
      PM, BM, hBM, hProjectionM, hFixM, hZeroM, hCoerciveM, _, RM, hRM, hRMApply⟩ :=
    ComplexPhysicalKernelComplement.physical_kernel_complement_and_range_inverse
      HM SM SP iM FM CM hiM hCM hEstimateM hCompactM
  have hOrthP : FP.rangeᗮ = FM.ker.map iM.toLinearMap :=
    orthogonal_range_eq_opposite_kernel iP iM FP FM TP TM hDenseP hAdjP hGraphP hGraphM
  have hOrthM : FM.rangeᗮ = FP.ker.map iP.toLinearMap :=
    orthogonal_range_eq_opposite_kernel iM iP FM FP TM TP hDenseM hAdjM hGraphM hGraphP
  have hSameRangeP : FP.range = (FM.ker.map iM.toLinearMap)ᗮ := by
    rw [← hOrthP, Submodule.orthogonal_orthogonal_eq_closure, hRangeP.submodule_topologicalClosure_eq]
  have hSameRangeM : FM.range = (FP.ker.map iP.toLinearMap)ᗮ := by
    rw [← hOrthM, Submodule.orthogonal_orthogonal_eq_closure, hRangeM.submodule_topologicalClosure_eq]
  exact ⟨hKerP, hKerM, hFiniteWP, hFiniteWM, hClosedWP, hClosedWM, hClosedNP, hClosedNM,
    hRangeP, hRangeM, hOrthP, hOrthM, hSameRangeP, hSameRangeM, heP, heM,
    ⟨PP, RP, BP, hBP, hProjectionP, hFixP, hZeroP, hCoerciveP, hRP, hRPApply⟩,
    ⟨PM, RM, BM, hBM, hProjectionM, hFixM, hZeroM, hCoerciveM, hRM, hRMApply⟩⟩

run_cmd recordBoundary "EXACT_WHOLE_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.ComplexPairedClosedDiracFredholm
