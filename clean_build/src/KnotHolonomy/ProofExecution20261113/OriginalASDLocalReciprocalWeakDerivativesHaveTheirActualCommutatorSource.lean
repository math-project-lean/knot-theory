import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReciprocalCoverOperatorIsItsDensityFormalAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1379:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_496a03804a74_B1379_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Coord := Model 4
private abbrev axis (i : Fin 4) : Coord := EuclideanSpace.single i (1 : ℝ)

private abbrev coordinateDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : Coord → F) (x : Coord) : F := fderiv ℝ f x (axis i)

private theorem partial_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Coord → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (coordinateDeriv i f) := by
  apply contDiffOn_univ.mp
  exact (hf.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)).clm_apply contDiffOn_const

private theorem partial_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Coord → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 4) (x : Coord) :
    coordinateDeriv i (fun y => f y + g y) x = coordinateDeriv i f x + coordinateDeriv i g x :=
  congrArg (fun A : Coord →L[ℝ] F => A (axis i))
    (fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x))

private theorem partial_sum {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (f : ι → Coord → F) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (i : Fin 4) (x : Coord) :
    coordinateDeriv i (fun y => ∑ j, f j y) x = ∑ j, coordinateDeriv i (f j) x := by
  classical
  have h := congrArg (fun A : Coord →L[ℝ] F => A (axis i))
    (fderiv_fun_sum (u := (Finset.univ : Finset ι))
      (fun j _ => (hf j).differentiable (by simp) x))
  simpa only [sum_apply] using h

private theorem partial_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Coord → ℝ} {f : Coord → F} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (i : Fin 4) (x : Coord) :
    coordinateDeriv i (fun y => a y • f y) x = a x • coordinateDeriv i f x + coordinateDeriv i a x • f x :=
  congrArg (fun A : Coord →L[ℝ] F => A (axis i))
    (fderiv_fun_smul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x))

private theorem partial_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Coord → F →L[ℝ] F} {f : Coord → F} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (i : Fin 4) (x : Coord) :
    coordinateDeriv i (fun y => a y (f y)) x = a x (coordinateDeriv i f x) + coordinateDeriv i a x (f x) :=
  congrArg (fun A : Coord →L[ℝ] F => A (axis i))
    (fderiv_clm_apply (ha.differentiable (by simp) x) (hf.differentiable (by simp) x))

private theorem partial_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (A : F →L[ℝ] G)
    {f : Coord → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : Coord) :
    coordinateDeriv i (fun y => A (f y)) x = A (coordinateDeriv i f x) :=
  congrArg (fun M : Coord →L[ℝ] G => M (axis i))
    ((A.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv)

private theorem partial_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Coord → F} (hf : ContDiff ℝ ∞ f) (i j : Fin 4) (x : Coord) :
    coordinateDeriv i (coordinateDeriv j f) x = coordinateDeriv j (coordinateDeriv i f) x := by
  let ev (j : Fin 4) := ContinuousLinearMap.apply ℝ F (axis j)
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) :=
    contDiffOn_univ.mp (hf.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
  have h (i j : Fin 4) : coordinateDeriv i (coordinateDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := partial_comp (ev j) hf' i x
  rw [h i j,h j i]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (axis i) (axis j)

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
set_option linter.unusedSectionVars false

private abbrev Test (U : Set Coord) (f : Coord → F) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

private theorem test_of_subset {U : Set Coord} {f g : Coord → F} (hg : Test U g)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ tsupport g) : Test U f :=
  ⟨hf,hg.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hg.2.2⟩

private theorem support_by_zero {f : Coord → F} {S : Set Coord} (hs : IsClosed S)
    (hf : ∀ x ∉ S, f x = 0) : tsupport f ⊆ S :=
  closure_minimal (fun x hx => by by_contra h; exact hx (hf x h)) hs

private theorem test_partial {U : Set Coord} {f : Coord → F} (hf : Test U f) (i : Fin 4) :
    Test U (coordinateDeriv i f) := test_of_subset hf (partial_smooth hf.1 i) (tsupport_fderiv_apply_subset ℝ _)

private theorem test_smul {U : Set Coord} {f : Coord → F} (hf : Test U f)
    {a : Coord → ℝ} (ha : ContDiff ℝ ∞ a) : Test U (fun x => a x • f x) :=
  test_of_subset hf (ha.smul hf.1) (support_by_zero (isClosed_tsupport _) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx,smul_zero])

private theorem test_apply {U : Set Coord} {f : Coord → F} (hf : Test U f)
    {a : Coord → F →L[ℝ] F} (ha : ContDiff ℝ ∞ a) : Test U (fun x => a x (f x)) :=
  test_of_subset hf (ha.clm_apply hf.1) (support_by_zero (isClosed_tsupport _) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx,map_zero])

private theorem test_add {U : Set Coord} {f g : Coord → F} (hf : Test U f) (hg : Test U g) :
    Test U (fun x => f x + g x) := by
  have hs : tsupport (fun x => f x + g x) ⊆ tsupport f ∪ tsupport g :=
    support_by_zero ((isClosed_tsupport f).union (isClosed_tsupport g)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h)),
        image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h)),add_zero]
  exact ⟨hf.1.add hg.1,(hf.2.1.union hg.2.1).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (union_subset hf.2.2 hg.2.2)⟩

private theorem test_sum {U : Set Coord} {ι : Type*} [Fintype ι] (f : ι → Coord → F)
    (hf : ∀ i, Test U (f i)) : Test U (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset ι, Test U (fun x => ∑ i ∈ s, f i x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      rw [show (fun x : Coord => ∑ i ∈ (∅ : Finset ι), f i x) = (0 : Coord → F) from
        funext (fun _ => Finset.sum_empty)]
      exact ⟨contDiff_const,HasCompactSupport.zero,by simp only [tsupport_zero,empty_subset]⟩
  | insert j s hj hs => simpa only [Finset.sum_insert hj] using test_add (hf j) hs

private abbrev adjointCLM : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
  ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap

private theorem adjoint_smooth {a : Coord → F →L[ℝ] F} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x => (a x).adjoint) := (adjointCLM (F := F)).contDiff.comp ha

private def pair (μ : Measure Coord) (f g : Coord → F) : ℝ := ∫ x, inner ℝ (f x) (g x) ∂μ

private abbrev LocalL2 (μ : Measure Coord) (f : Coord → F) :=
  ∀ K : Set Coord, IsCompact K → MemLp f 2 (μ.restrict K)

private theorem local_of_memLp {μ : Measure Coord} {f : Coord → F} (hf : MemLp f 2 μ) :
    LocalL2 μ f := fun K _ => hf.restrict K

private theorem local_smul {μ : Measure Coord} {f : Coord → F} (hf : LocalL2 μ f)
    {a : Coord → ℝ} (ha : Continuous a) : LocalL2 μ (fun x => a x • f x) := by
  intro K hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hfK := hf K hK
  apply (hfK.const_smul C).of_le (ha.aestronglyMeasurable.smul hfK.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := μ) hK.isClosed.measurableSet] with x hx
  change ‖a x • f x‖ ≤ ‖C • f x‖
  rw [norm_smul,norm_smul,Real.norm_eq_abs C]
  exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_abs_self C)) (norm_nonneg _)

private theorem local_apply {μ : Measure Coord} {f : Coord → F} (hf : LocalL2 μ f)
    {a : Coord → F →L[ℝ] F} (ha : Continuous a) : LocalL2 μ (fun x => a x (f x)) := by
  intro K hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hfK := hf K hK
  have hCont : Continuous (fun p : (F →L[ℝ] F) × F => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm := hCont.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk hfK.aestronglyMeasurable)
  apply (hfK.const_smul C).of_le hm
  filter_upwards [ae_restrict_mem (μ := μ) hK.isClosed.measurableSet] with x hx
  change ‖a x (f x)‖ ≤ ‖C • f x‖
  rw [norm_smul,Real.norm_eq_abs C]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_abs_self C)) (norm_nonneg _))

private theorem local_add {μ : Measure Coord} {f g : Coord → F}
    (hf : LocalL2 μ f) (hg : LocalL2 μ g) : LocalL2 μ (fun x => f x + g x) :=
  fun K hK => (hf K hK).add (hg K hK)

private theorem local_sub {μ : Measure Coord} {f g : Coord → F}
    (hf : LocalL2 μ f) (hg : LocalL2 μ g) : LocalL2 μ (fun x => f x - g x) :=
  fun K hK => (hf K hK).sub (hg K hK)

private theorem local_sum {μ : Measure Coord} {ι : Type*} [Fintype ι] (f : ι → Coord → F)
    (hf : ∀ i, LocalL2 μ (f i)) : LocalL2 μ (fun x => ∑ i, f i x) := by
  intro K hK
  exact memLp_finsetSum (s := Finset.univ) (fun i _ => hf i K hK)

private theorem pair_integrable {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {f g : Coord → F} (hf : LocalL2 μ f) (hg : Test U g) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  let K := tsupport g
  have hK : IsCompact K := hg.2.1
  have hMes := hK.isClosed.measurableSet
  have hF := hf K hK
  have hG : MemLp g 2 (μ.restrict K) := (hg.1.continuous.memLp_of_hasCompactSupport hg.2.1 :
    MemLp g 2 μ).restrict K
  have hInt : Integrable (fun x => inner ℝ (f x) (g x)) (μ.restrict K) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hF.toLp f) (hG.toLp g)).congr
    filter_upwards [hF.coeFn_toLp,hG.coeFn_toLp] with x hfx hgx
    change (hF.toLp f) x = f x at hfx
    change (hG.toLp g) x = g x at hgx
    change inner ℝ ((hF.toLp f) x) ((hG.toLp g) x) = _
    rw [hfx,hgx]
  have hEq : K.indicator (fun x => inner ℝ (f x) (g x)) = fun x => inner ℝ (f x) (g x) := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx,inner_zero_right]
  rw [← hEq]
  exact (integrable_indicator_iff hMes).mpr hInt

private theorem pair_add_right {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {f g h : Coord → F} (hf : LocalL2 μ f) (hg : Test U g) (hh : Test U h) :
    pair μ f (fun x => g x + h x) = pair μ f g + pair μ f h := by
  simp only [pair,inner_add_right]
  exact integral_add (pair_integrable hf hg) (pair_integrable hf hh)

private theorem pair_add_left {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {f g h : Coord → F} (hf : LocalL2 μ f) (hg : LocalL2 μ g) (hh : Test U h) :
    pair μ (fun x => f x + g x) h = pair μ f h + pair μ g h := by
  simp only [pair,inner_add_left]
  exact integral_add (pair_integrable hf hh) (pair_integrable hg hh)

private theorem pair_sub_left {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {f g h : Coord → F} (hf : LocalL2 μ f) (hg : LocalL2 μ g) (hh : Test U h) :
    pair μ (fun x => f x - g x) h = pair μ f h - pair μ g h := by
  simp only [pair,inner_sub_left]
  exact integral_sub (pair_integrable hf hh) (pair_integrable hg hh)

private theorem pair_sum_right {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {ι : Type*} [Fintype ι] {f : Coord → F} (g : ι → Coord → F)
    (hf : LocalL2 μ f) (hg : ∀ j, Test U (g j)) :
    pair μ f (fun x => ∑ j, g j x) = ∑ j, pair μ f (g j) := by
  simp only [pair,inner_sum]
  exact integral_finsetSum _ (fun j _ => pair_integrable hf (hg j))

private theorem pair_sum_left {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {ι : Type*} [Fintype ι] (f : ι → Coord → F) {g : Coord → F}
    (hf : ∀ j, LocalL2 μ (f j)) (hg : Test U g) :
    pair μ (fun x => ∑ j, f j x) g = ∑ j, pair μ (f j) g := by
  simp only [pair,sum_inner]
  exact integral_finsetSum _ (fun j _ => pair_integrable (hf j) hg)

private theorem pair_scalar (μ : Measure Coord) (a : Coord → ℝ) (u w : Coord → F) :
    pair μ u (fun x => a x • w x) = pair μ (fun x => a x • u x) w := by
  simp only [pair,real_inner_smul_right,real_inner_smul_left]

private theorem pair_adjoint (μ : Measure Coord) (a : Coord → F →L[ℝ] F) (u w : Coord → F) :
    pair μ u (fun x => a x (w x)) = pair μ (fun x => (a x).adjoint (u x)) w := by
  apply integral_congr_ae
  exact ae_of_all _ fun x => ((a x).adjoint_inner_left (w x) (u x)).symm

private abbrev Weak (μ : Measure Coord) (U : Set Coord) (i : Fin 4) (f df : Coord → F) :=
  ∀ w : Coord → F, Test U w → pair μ df w = -pair μ f (coordinateDeriv i w)

private theorem scalar_ibp {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {f df w : Coord → F} (hf : LocalL2 μ f) {i : Fin 4} (h : Weak μ U i f df)
    (hw : Test U w) {a : Coord → ℝ} (ha : ContDiff ℝ ∞ a) :
    pair μ f (fun x => a x • coordinateDeriv i w x) =
      -(pair μ (fun x => a x • df x) w + pair μ (fun x => coordinateDeriv i a x • f x) w) := by
  have h₁ := h _ (test_smul hw ha)
  rw [show coordinateDeriv i (fun x => a x • w x) = (fun x =>
    a x • coordinateDeriv i w x + coordinateDeriv i a x • w x) from funext (partial_smul ha hw.1 i),
    pair_add_right hf (test_smul (test_partial hw i) ha) (test_smul hw (partial_smooth ha i)),
    pair_scalar μ a df w,pair_scalar μ (coordinateDeriv i a) f w] at h₁
  linarith

private theorem operator_ibp {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {f df w : Coord → F} (hf : LocalL2 μ f) {i : Fin 4} (h : Weak μ U i f df)
    (hw : Test U w) {a : Coord → F →L[ℝ] F} (ha : ContDiff ℝ ∞ a) :
    pair μ f (fun x => a x (coordinateDeriv i w x)) =
      -(pair μ (fun x => (a x).adjoint (df x)) w +
        pair μ (fun x => (coordinateDeriv i a x).adjoint (f x)) w) := by
  have h₁ := h _ (test_apply hw ha)
  rw [show coordinateDeriv i (fun x => a x (w x)) = (fun x =>
    a x (coordinateDeriv i w x) + coordinateDeriv i a x (w x)) from funext (partial_apply ha hw.1 i),
    pair_add_right hf (test_apply (test_partial hw i) ha) (test_apply hw (partial_smooth ha i)),
    pair_adjoint μ a df w,pair_adjoint μ (coordinateDeriv i a) f w] at h₁
  linarith

private def principalProduct (a : Coord → ℝ) (j k : Fin 4)
    (f fj fk fkj : Coord → F) (x : Coord) : F :=
  (coordinateDeriv k (coordinateDeriv j a) x • f x + coordinateDeriv j a x • fk x) +
    (coordinateDeriv k a x • fj x + a x • fkj x)

private theorem principal_product_local {μ : Measure Coord}
    {a : Coord → ℝ} (ha : ContDiff ℝ ∞ a) (j k : Fin 4)
    {f fj fk fkj : Coord → F} (hf : LocalL2 μ f) (hj : LocalL2 μ fj)
    (hk : LocalL2 μ fk) (hkj : LocalL2 μ fkj) :
    LocalL2 μ (principalProduct a j k f fj fk fkj) :=
  local_add (local_add (local_smul hf (partial_smooth (partial_smooth ha j) k).continuous)
    (local_smul hk (partial_smooth ha j).continuous))
    (local_add (local_smul hj (partial_smooth ha k).continuous) (local_smul hkj ha.continuous))

private theorem principal_ibp {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {f fj fk fkj w : Coord → F} {j k : Fin 4}
    (hf : LocalL2 μ f) (hfJ : LocalL2 μ fj) (hfK : LocalL2 μ fk) (hfKJ : LocalL2 μ fkj)
    (hj : Weak μ U j f fj) (hk : Weak μ U k f fk) (hkj : Weak μ U k fj fkj)
    (hw : Test U w) {a : Coord → ℝ} (ha : ContDiff ℝ ∞ a) :
    pair μ f (fun x => a x • coordinateDeriv j (coordinateDeriv k w) x) =
      pair μ (principalProduct a j k f fj fk fkj) w := by
  have h₁ := scalar_ibp hf hj (test_partial hw k) ha
  rw [← pair_scalar μ a fj (coordinateDeriv k w),← pair_scalar μ (coordinateDeriv j a) f (coordinateDeriv k w),
    scalar_ibp hfJ hkj hw ha,scalar_ibp hf hk hw (partial_smooth ha j)] at h₁
  have he := local_smul hf (partial_smooth (partial_smooth ha j) k).continuous
  have hf' := local_smul hfK (partial_smooth ha j).continuous
  have hg := local_smul hfJ (partial_smooth ha k).continuous
  have hh := local_smul hfKJ ha.continuous
  unfold principalProduct
  rw [pair_add_left (local_add he hf') (local_add hg hh) hw,
    pair_add_left he hf' hw,pair_add_left hg hh hw]
  linarith

private def firstProduct (a : Coord → F →L[ℝ] F) (j : Fin 4)
    (f fj : Coord → F) (x : Coord) : F :=
  (coordinateDeriv j a x).adjoint (f x) + (a x).adjoint (fj x)

private theorem first_product_local {μ : Measure Coord}
    {a : Coord → F →L[ℝ] F} (ha : ContDiff ℝ ∞ a) (j : Fin 4)
    {f fj : Coord → F} (hf : LocalL2 μ f) (hj : LocalL2 μ fj) :
    LocalL2 μ (firstProduct a j f fj) :=
  local_add (local_apply hf (adjoint_smooth (partial_smooth ha j)).continuous)
    (local_apply hj (adjoint_smooth ha).continuous)

private theorem first_ibp {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {f fj w : Coord → F} {j : Fin 4}
    (hf : LocalL2 μ f) (hfJ : LocalL2 μ fj) (hj : Weak μ U j f fj)
    (hw : Test U w) {a : Coord → F →L[ℝ] F} (ha : ContDiff ℝ ∞ a) :
    pair μ f (fun x => a x (coordinateDeriv j w x)) = -pair μ (firstProduct a j f fj) w := by
  unfold firstProduct
  rw [pair_add_left (local_apply hf (adjoint_smooth (partial_smooth ha j)).continuous)
    (local_apply hfJ (adjoint_smooth ha).continuous) hw]
  have h := operator_ibp hf hj hw ha
  linarith

private def operator (a : Fin 4 → Fin 4 → Coord → ℝ)
    (b : Fin 4 → Coord → F →L[ℝ] F) (c : Coord → F →L[ℝ] F)
    (w : Coord → F) (x : Coord) : F :=
  (∑ j : Fin 4, ∑ k : Fin 4, a j k x • coordinateDeriv j (coordinateDeriv k w) x) +
    (∑ j : Fin 4, b j x (coordinateDeriv j w x)) + c x (w x)

private theorem operator_test {U : Set Coord} {w : Coord → F} (hw : Test U w)
    {a : Fin 4 → Fin 4 → Coord → ℝ} {b : Fin 4 → Coord → F →L[ℝ] F} {c : Coord → F →L[ℝ] F}
    (ha : ∀ j k, ContDiff ℝ ∞ (a j k)) (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ContDiff ℝ ∞ c) :
    Test U (operator a b c w) := by
  refine test_add (test_add ?_ ?_) (test_apply hw hc)
  · exact test_sum _ fun j => test_sum _ fun k => test_smul (test_partial (test_partial hw k) j) (ha j k)
  · exact test_sum _ fun j => test_apply (test_partial hw j) (hb j)

private theorem derivative_of_operator {w : Coord → F} (hw : ContDiff ℝ ∞ w)
    {a : Fin 4 → Fin 4 → Coord → ℝ} {b : Fin 4 → Coord → F →L[ℝ] F} {c : Coord → F →L[ℝ] F}
    (ha : ∀ j k, ContDiff ℝ ∞ (a j k)) (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ContDiff ℝ ∞ c)
    (i : Fin 4) : coordinateDeriv i (operator a b c w) = (fun x =>
      operator a b c (coordinateDeriv i w) x +
        operator (fun j k => coordinateDeriv i (a j k)) (fun j => coordinateDeriv i (b j)) (coordinateDeriv i c) w x) := by
  let pa (j k : Fin 4) (x : Coord) := a j k x • coordinateDeriv j (coordinateDeriv k w) x
  let pb (j : Fin 4) (x : Coord) := b j x (coordinateDeriv j w x)
  let pc (x : Coord) := c x (w x)
  have hpa (j k : Fin 4) : ContDiff ℝ ∞ (pa j k) :=
    (ha j k).smul (partial_smooth (partial_smooth hw k) j)
  have hpb (j : Fin 4) : ContDiff ℝ ∞ (pb j) := (hb j).clm_apply (partial_smooth hw j)
  have hpc : ContDiff ℝ ∞ pc := hc.clm_apply hw
  have hpaSum : ContDiff ℝ ∞ (fun x => ∑ j : Fin 4, ∑ k : Fin 4, pa j k x) :=
    ContDiff.sum fun j _ => ContDiff.sum fun k _ => hpa j k
  have hpbSum : ContDiff ℝ ∞ (fun x => ∑ j : Fin 4, pb j x) := ContDiff.sum fun j _ => hpb j
  have hpaDer (j k : Fin 4) (x : Coord) : coordinateDeriv i (pa j k) x =
      a j k x • coordinateDeriv j (coordinateDeriv k (coordinateDeriv i w)) x +
        coordinateDeriv i (a j k) x • coordinateDeriv j (coordinateDeriv k w) x := by
    have h := partial_smul (ha j k) (partial_smooth (partial_smooth hw k) j) i x
    change coordinateDeriv i (pa j k) x = _ at h
    rw [partial_comm (partial_smooth hw k) i j x,
      show coordinateDeriv i (coordinateDeriv k w) = coordinateDeriv k (coordinateDeriv i w) from funext (partial_comm hw i k)] at h
    exact h
  have hpbDer (j : Fin 4) (x : Coord) : coordinateDeriv i (pb j) x =
      b j x (coordinateDeriv j (coordinateDeriv i w) x) + coordinateDeriv i (b j) x (coordinateDeriv j w x) := by
    have h := partial_apply (hb j) (partial_smooth hw j) i x
    change coordinateDeriv i (pb j) x = _ at h
    rw [partial_comm hw i j x] at h
    exact h
  funext x
  change coordinateDeriv i (fun y => (∑ j : Fin 4, ∑ k : Fin 4, pa j k y) +
    (∑ j : Fin 4, pb j y) + pc y) x = _
  rw [partial_add (hpaSum.add hpbSum) hpc,partial_add hpaSum hpbSum,
    partial_sum (fun j y => ∑ k : Fin 4, pa j k y) (fun j => ContDiff.sum fun k _ => hpa j k),
    partial_sum pb hpb,show coordinateDeriv i pc x = _ from partial_apply hc hw i x]
  simp_rw [partial_sum (fun k => pa _ k) (hpa _),hpaDer,hpbDer,Finset.sum_add_distrib]
  dsimp only [operator]
  abel

private theorem pair_operator {μ : Measure Coord} [IsFiniteMeasureOnCompacts μ] {U : Set Coord}
    {u w : Coord → F} (hu : LocalL2 μ u) (hw : Test U w)
    {a : Fin 4 → Fin 4 → Coord → ℝ} {b : Fin 4 → Coord → F →L[ℝ] F} {c : Coord → F →L[ℝ] F}
    (ha : ∀ j k, ContDiff ℝ ∞ (a j k)) (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ContDiff ℝ ∞ c) :
    pair μ u (operator a b c w) =
      (∑ j : Fin 4, ∑ k : Fin 4, pair μ u (fun x => a j k x • coordinateDeriv j (coordinateDeriv k w) x)) +
      (∑ j : Fin 4, pair μ u (fun x => b j x (coordinateDeriv j w x))) + pair μ u (fun x => c x (w x)) := by
  let pa (j k : Fin 4) (x : Coord) := a j k x • coordinateDeriv j (coordinateDeriv k w) x
  let pb (j : Fin 4) (x : Coord) := b j x (coordinateDeriv j w x)
  let pc (x : Coord) := c x (w x)
  have ha' (j k : Fin 4) : Test U (pa j k) := test_smul (test_partial (test_partial hw k) j) (ha j k)
  have hb' (j : Fin 4) : Test U (pb j) := test_apply (test_partial hw j) (hb j)
  have hc' : Test U pc := test_apply hw hc
  have haSum (j : Fin 4) : Test U (fun x => ∑ k : Fin 4, pa j k x) := test_sum _ (ha' j)
  have hS₁ : Test U (fun x => ∑ j : Fin 4, ∑ k : Fin 4, pa j k x) := test_sum _ haSum
  have hS₂ : Test U (fun x => ∑ j : Fin 4, pb j x) := test_sum _ hb'
  change pair μ u (fun x => (∑ j : Fin 4, ∑ k : Fin 4, pa j k x) +
    (∑ j : Fin 4, pb j x) + pc x) = _
  rw [pair_add_right hu (test_add hS₁ hS₂) hc',pair_add_right hu hS₁ hS₂,
    pair_sum_right (fun j x => ∑ k : Fin 4, pa j k x) hu haSum,pair_sum_right pb hu hb']
  congr 2
  exact Finset.sum_congr rfl fun j _ => pair_sum_right (pa j) hu (ha' j)

end

run_cmd recordBoundary "ACTUAL_COMPACT_TESTS_AND_LOCAL_HILBERT_PAIRING_RULES"

set_option linter.style.haveILetI false in
theorem the_same_local_weak_reciprocal_derivatives_have_the_exact_differentiated_coefficient_source :
∀ (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
  let E := Model 4;
  let dir : Fin 4 → E := fun i => EuclideanSpace.single i (1 : ℝ);
  let δ := fun {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : Fin 4) (f : E → G) x => fderiv ℝ f x (dir i);
  let δR := fun (i : Fin 4) (f : E → ℝ) x => fderiv ℝ f x (dir i);
  ∀ (U : Set E), IsOpen U →
    let μ := (volume : Measure E).restrict U;
    let L := Lp F 2 μ;
    let Test := fun v : E → F =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U;
    ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → (F →L[ℝ] F))
      (c : E → (F →L[ℝ] F)),
      (∀ i j, ContDiff ℝ ∞ (a i j)) →
      (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
      let P := fun (v : E → F) (x : E) =>
        (∑ j : Fin 4, ∑ k : Fin 4, a j k x • δ j (δ k v) x) +
          (∑ j : Fin 4, b j x (δ j v x)) + c x (v x);
      ∀ (u g : L) (du dg : Fin 4 → L) (ddu : Fin 4 → Fin 4 → L),
        (∀ v, Test v → (∫ x : E, inner ℝ (u x) (P v x) ∂μ) =
          ∫ x : E, inner ℝ (g x) (v x) ∂μ) →
        (∀ i v, Test v → (∫ x : E, inner ℝ (du i x) (v x) ∂μ) =
          -(∫ x : E, inner ℝ (u x) (δ i v x) ∂μ)) →
        (∀ i j v, Test v → (∫ x : E, inner ℝ (ddu i j x) (v x) ∂μ) =
          -(∫ x : E, inner ℝ (du j x) (δ i v x) ∂μ)) →
        (∀ i v, Test v → (∫ x : E, inner ℝ (dg i x) (v x) ∂μ) =
          -(∫ x : E, inner ℝ (g x) (δ i v x) ∂μ)) →
        let A := fun i j k => δR i (a j k);
        let B := fun i j => δ i (b j);
        let D := fun i => δ i c;
        let adjDiff := fun (i : Fin 4) (x : E) =>
          (∑ j : Fin 4, ∑ k : Fin 4,
            ((δR k (δR j (A i j k)) x • u x +
              δR j (A i j k) x • du k x) +
              (δR k (A i j k) x • du j x + A i j k x • ddu k j x))) -
            (∑ j : Fin 4, ((δ j (B i j) x).adjoint (u x) +
              (B i j x).adjoint (du j x))) + (D i x).adjoint (u x);
        let rhs := fun i x => dg i x - adjDiff i x;
        (∀ i K, IsCompact K → K ⊆ U → MemLp (rhs i) 2 (μ.restrict K)) ∧
        ∀ i v, Test v →
          Integrable (fun x : E => inner ℝ (du i x) (P v x)) μ ∧
          Integrable (fun x : E => inner ℝ (rhs i x) (v x)) μ ∧
          (∫ x : E, inner ℝ (du i x) (P v x) ∂μ) =
            ∫ x : E, inner ℝ (rhs i x) (v x) ∂μ := by
  classical
  intro F nF iF cF E dir δ δR U hU μ L TestS a b c ha hb hc P u g du dg ddu hEquation hDu hDdu hDg A B D adjDiff rhs
  letI : IsFiniteMeasureOnCompacts μ := inferInstanceAs (IsFiniteMeasureOnCompacts ((volume : Measure E).restrict U))
  have hu : LocalL2 μ (fun x => u x) := local_of_memLp (Lp.memLp u)
  have hdu (j : Fin 4) : LocalL2 μ (fun x => du j x) := local_of_memLp (Lp.memLp (du j))
  have hddu (j k : Fin 4) : LocalL2 μ (fun x => ddu j k x) := local_of_memLp (Lp.memLp (ddu j k))
  have hdg (j : Fin 4) : LocalL2 μ (fun x => dg j x) := local_of_memLp (Lp.memLp (dg j))
  have ha' (i j k : Fin 4) : ContDiff ℝ ∞ (A i j k) := partial_smooth (ha j k) i
  have hb' (i j : Fin 4) : ContDiff ℝ ∞ (B i j) := partial_smooth (hb j) i
  have hc' (i : Fin 4) : ContDiff ℝ ∞ (D i) := partial_smooth hc i
  let p (i j k : Fin 4) := principalProduct (A i j k) j k
    (fun x => u x) (fun x => du j x) (fun x => du k x) (fun x => ddu k j x)
  let q (i j : Fin 4) := firstProduct (B i j) j (fun x => u x) (fun x => du j x)
  let z (i : Fin 4) (x : E) := (D i x).adjoint (u x)
  have hp (i j k : Fin 4) : LocalL2 μ (p i j k) :=
    principal_product_local (ha' i j k) j k hu (hdu j) (hdu k) (hddu k j)
  have hq (i j : Fin 4) : LocalL2 μ (q i j) := first_product_local (hb' i j) j hu (hdu j)
  have hz (i : Fin 4) : LocalL2 μ (z i) := local_apply hu (adjoint_smooth (hc' i)).continuous
  have hpSum (i j : Fin 4) : LocalL2 μ (fun x => ∑ k : Fin 4, p i j k x) := local_sum _ (hp i j)
  have hPS (i : Fin 4) : LocalL2 μ (fun x => ∑ j : Fin 4, ∑ k : Fin 4, p i j k x) := local_sum _ (hpSum i)
  have hQS (i : Fin 4) : LocalL2 μ (fun x => ∑ j : Fin 4, q i j x) := local_sum _ (hq i)
  have hAD (i : Fin 4) : LocalL2 μ (adjDiff i) := local_add (local_sub (hPS i) (hQS i)) (hz i)
  have hR (i : Fin 4) : LocalL2 μ (rhs i) := local_sub (hdg i) (hAD i)
  refine ⟨fun i K hK _ => hR i K hK,?_⟩
  run_tac liftM (recordBoundary "EXACT_COMMUTATOR_FIELD_HAS_LOCAL_L2_ALL_SLOTS")
  intro i w hw
  have hw' : Test U w := hw
  let Q := operator (A i) (B i) (D i) w
  have hP : Test U (P w) := operator_test hw' ha hb hc
  have hDerW : Test U (coordinateDeriv i w) := test_partial hw' i
  have hPd : Test U (P (coordinateDeriv i w)) := operator_test hDerW ha hb hc
  have hQ : Test U Q := operator_test hw' (ha' i) (hb' i) (hc' i)
  refine ⟨pair_integrable (hdu i) hP,pair_integrable (hR i) hw',?_⟩
  have hQEq : pair μ (fun x => u x) Q = pair μ (adjDiff i) w := by
    have h₁ : (∑ j : Fin 4, ∑ k : Fin 4, pair μ (fun x => u x)
        (fun x => A i j k x • coordinateDeriv j (coordinateDeriv k w) x)) =
        pair μ (fun x => ∑ j : Fin 4, ∑ k : Fin 4, p i j k x) w := by
      rw [pair_sum_left (fun j x => ∑ k : Fin 4, p i j k x) (hpSum i) hw']
      apply Finset.sum_congr rfl
      intro j _
      rw [pair_sum_left (p i j) (hp i j) hw']
      apply Finset.sum_congr rfl
      intro k _
      exact principal_ibp hu (hdu j) (hdu k) (hddu k j)
        (hDu j) (hDu k) (hDdu k j) hw' (ha' i j k)
    have h₂ : (∑ j : Fin 4, pair μ (fun x => u x) (fun x => B i j x (coordinateDeriv j w x))) =
        -pair μ (fun x => ∑ j : Fin 4, q i j x) w := by
      rw [pair_sum_left (q i) (hq i) hw',← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact first_ibp hu (hdu j) (hDu j) hw' (hb' i j)
    have h₃ : pair μ (fun x => u x) (fun x => D i x (w x)) = pair μ (z i) w :=
      pair_adjoint μ (D i) (fun x => u x) w
    change pair μ (fun x => u x) (operator (A i) (B i) (D i) w) =
      pair μ (fun x => (∑ j : Fin 4, ∑ k : Fin 4, p i j k x) - (∑ j : Fin 4, q i j x) + z i x) w
    rw [pair_operator hu hw' (ha' i) (hb' i) (hc' i),h₁,h₂,h₃,
      pair_add_left (local_sub (hPS i) (hQS i)) (hz i) hw',pair_sub_left (hPS i) (hQS i) hw']
    ring
  run_tac liftM (recordBoundary "ACTUAL_TWO_PRINCIPAL_IBP_AND_ONE_ADJOINT_IBP")
  have hDiffP : coordinateDeriv i (P w) = fun x => P (coordinateDeriv i w) x + Q x :=
    derivative_of_operator hw'.1 ha hb hc i
  have hWeakP : pair μ (fun x => du i x) (P w) = -pair μ (fun x => u x) (coordinateDeriv i (P w)) :=
    hDu i (P w) hP
  rw [hDiffP,pair_add_right hu hPd hQ,hQEq] at hWeakP
  have hOrig : pair μ (fun x => u x) (P (coordinateDeriv i w)) = pair μ (fun x => g x) (coordinateDeriv i w) :=
    hEquation (coordinateDeriv i w) hDerW
  change pair μ (fun x => du i x) (P w) = pair μ (rhs i) w
  rw [show rhs i = (fun x => dg i x - adjDiff i x) from rfl,pair_sub_left (hdg i) (hAD i) hw']
  have hG : pair μ (fun x => dg i x) w = -pair μ (fun x => g x) (coordinateDeriv i w) := hDg i w hw
  linarith

run_cmd recordBoundary "DIFFERENTIATED_SAME_WEAK_EQUATION_WITH_ACTUAL_SIGNED_SOURCE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalReciprocalWeakDerivativesHaveTheirActualCommutatorSource
