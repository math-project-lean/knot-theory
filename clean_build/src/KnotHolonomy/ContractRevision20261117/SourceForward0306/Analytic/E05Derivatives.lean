import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E05Distribution

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeMollifiers
open NativeCompactTestStages

def directionalTestValue (d r : ℕ) (v : NativeE d) (f : NativeE d → NativeE r)
    (x : NativeE d) : NativeE r := fderiv ℝ f x v

theorem directionalTest_smooth (d r : ℕ) (v : NativeE d)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (directionalTestValue d r v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem directionalTest_support (d r : ℕ) (v : NativeE d)
    (K : Set (NativeE d)) (hK : IsCompact K)
    (f : NativeE d → NativeE r) (hf : ∀ x ∉ K, f x = 0) :
    ∀ x ∉ K, directionalTestValue d r v f x = 0 := by
  intro x hx
  have heq : f =ᶠ[𝓝 x] (fun _ => (0 : NativeE r)) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hf y hy
  unfold directionalTestValue
  rw [heq.fderiv_eq]
  simp

def directionalStage (d r : ℕ) (v : NativeE d)
    (K : Set (NativeE d)) (hK : IsCompact K) (f : testStage d r K) : testStage d r K :=
  ⟨directionalTestValue d r v f, directionalTest_smooth d r v f f.property.1,
    directionalTest_support d r v K hK f f.property.2⟩

def directionalCompactTest (d r : ℕ) (v : NativeE d)
    (f : compactTests d r) : compactTests d r := by
  refine ⟨directionalTestValue d r v f, directionalTest_smooth d r v f f.property.1, ?_⟩
  obtain ⟨K,hK,hf⟩ := f.property.2
  exact ⟨K,hK,directionalTest_support d r v K hK f hf⟩

theorem directionalTest_jet_bound (d r : ℕ) (v : NativeE d)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : NativeE d) :
    ‖iteratedFDeriv ℝ n (directionalTestValue d r v f) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro m
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x m‖ ≤ _
  rw [iteratedFDeriv_clm_apply_const_apply hd (by simp)]
  calc
    ‖(iteratedFDeriv ℝ n (fderiv ℝ f) x m) v‖ ≤
        ‖iteratedFDeriv ℝ n (fderiv ℝ f) x m‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖iteratedFDeriv ℝ n (fderiv ℝ f) x‖ * ∏ j, ‖m j‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = (‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖) * ∏ j, ‖m j‖ := by
      rw [norm_iteratedFDeriv_fderiv]
      ring

theorem directionalStage_jetMax (d r : ℕ) (v : NativeE d)
    (K : Set (NativeE d)) (hK : IsCompact K) (f : testStage d r K) (N : ℕ) :
    jetMax N (directionalStage d r v K hK f) ≤ ‖v‖ * jetMax (N + 1) f := by
  apply jetMax_le _ _ _ (mul_nonneg (norm_nonneg _) (jetMax_nonneg hK _ _))
  intro n hn x hx
  exact (directionalTest_jet_bound d r v f f.property.1 n x).trans
    (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_jetMax hK (N+1) f (n+1)
      (Nat.add_le_add_right hn 1) x hx) (norm_nonneg _))

def directionalCompactLinear (d r : ℕ) (v : NativeE d) :
    compactTests d r →ₗ[ℝ] compactTests d r where
  toFun := directionalCompactTest d r v
  map_add' f g := by
    apply Subtype.ext
    funext x
    change (fderiv ℝ (f.val + g.val) x) v = _
    rw [(f.property.1.differentiable (by simp) x).hasFDerivAt.add
      (g.property.1.differentiable (by simp) x).hasFDerivAt |>.fderiv]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change (fderiv ℝ (c • f.val) x) v = _
    rw [((f.property.1.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv]
    rfl

/-- The distribution derivative is constructed on the actual E01 carrier;
its finite order increases by one, with the explicit directional norm factor. -/
def distributionDerivative (d r : ℕ) (v : NativeE d)
    (T : ChartDistribution d r) : ChartDistribution d r where
  toLinearMap := -(T.toLinearMap.comp (directionalCompactLinear d r v))
  stagewise K hK := by
    obtain ⟨N,C,hC,hbound⟩ := T.stagewise K hK
    refine ⟨N+1,C*‖v‖,mul_nonneg hC (norm_nonneg _),?_⟩
    intro f
    have hh := hbound (directionalStage d r v K hK f)
    change ‖-T.toLinearMap (directionalCompactTest d r v (stageInclusion hK f))‖ ≤ _
    rw [norm_neg]
    have heq : directionalCompactTest d r v (stageInclusion hK f) =
        stageInclusion hK (directionalStage d r v K hK f) := rfl
    rw [heq]
    calc
      _ ≤ C * jetMax N (directionalStage d r v K hK f) := hh
      _ ≤ C * (‖v‖ * jetMax (N+1) f) :=
        mul_le_mul_of_nonneg_left (directionalStage_jetMax d r v K hK f N) hC
      _ = (C * ‖v‖) * jetMax (N+1) f := by ring

/-- Any requested finite sequence of derivatives stays on the SAME K. -/
def repeatedDirectionalStage (d r : ℕ) (K : Set (NativeE d)) (hK : IsCompact K) :
    List (NativeE d) → testStage d r K → testStage d r K
  | [], f => f
  | v :: vs, f => directionalStage d r v K hK (repeatedDirectionalStage d r K hK vs f)

theorem repeatedDirectionalStage_bound (d r : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (vs : List (NativeE d)) (f : testStage d r K) (N : ℕ) :
    jetMax N (repeatedDirectionalStage d r K hK vs f) ≤
      (vs.map (fun v => ‖v‖)).prod * jetMax (N + vs.length) f := by
  induction vs generalizing N with
  | nil => simp [repeatedDirectionalStage]
  | cons v vs ih =>
    have hp : 0 ≤ (vs.map (fun v => ‖v‖)).prod :=
      List.prod_nonneg (by intro x hx; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
    calc
      _ ≤ ‖v‖ * jetMax (N+1) (repeatedDirectionalStage d r K hK vs f) :=
        directionalStage_jetMax d r v K hK _ N
      _ ≤ ‖v‖ * ((vs.map (fun v => ‖v‖)).prod * jetMax ((N+1)+vs.length) f) :=
        mul_le_mul_of_nonneg_left (ih (N+1)) (norm_nonneg _)
      _ = _ := by simp [List.map_cons, List.prod_cons, List.length_cons, Nat.add_assoc, Nat.add_comm, mul_assoc]

#print axioms directionalStage
#print axioms directionalCompactTest
#print axioms directionalTest_jet_bound
#print axioms distributionDerivative
#print axioms repeatedDirectionalStage_bound
end NativeMollifiers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
