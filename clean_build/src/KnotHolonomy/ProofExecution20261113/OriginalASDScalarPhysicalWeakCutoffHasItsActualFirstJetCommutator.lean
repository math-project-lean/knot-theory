import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart

universe u

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance fixedUnitCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev Physical := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev EndColor (r : ℕ) := Color r →L[ℝ] Color r
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev haar := (volume : Measure Torus)
private abbrev period : ℝ := 2 * Real.pi
private abbrev physicalLattice (n : Fin 4 → ℤ) : Physical :=
  WithLp.toLp 2 (fun i => period * (n i : ℝ))
private abbrev basisDir (i : Fin 4) : Physical := EuclideanSpace.single i (1 : ℝ)
private abbrev physicalRead (z : Torus) : Physical :=
  WithLp.toLp 2 (period •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
private def closedCell : Set Physical := {x | ∀ i : Fin 4, x i ∈ Icc (-Real.pi) Real.pi}

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1163:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_259bbd96883e_B1163_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def exactParametrixLemma (suffix : Lean.Name) (levels : List Lean.Level := []) :
    Lean.Elab.Tactic.TacticM Unit := do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
  let name := Lean.mkPrivateNameCore mod (mod ++ suffix)
  Lean.Elab.Tactic.closeMainGoal `exact (.const name levels)

private theorem physicalRead_measurable : Measurable physicalRead := by
  run_tac exactParametrixLemma `physicalRead_measurable

private theorem physicalRead_in_cell (z : Torus) : physicalRead z ∈ closedCell := by
  revert z
  run_tac exactParametrixLemma `physicalRead_in_closed

private theorem closedCell_compact : IsCompact closedCell := by
  run_tac exactParametrixLemma `closedBox_compact

private def partialD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : Physical → F) (x : Physical) : F := fderiv ℝ f x (basisDir i)

private def SmoothPeriodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Physical → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ n x, f (x+physicalLattice n) = f x

private theorem partialD_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) {f : Physical → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialD i f) := by
  apply contDiffOn_univ.mp
  exact (hf.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)).clm_apply contDiffOn_const

private theorem partialD_periodic :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Physical → F),
      ContDiff ℝ ∞ f → (∀ n x, f (x+physicalLattice n) = f x) →
      ∀ (i : Fin 4) n x, partialD i f (x+physicalLattice n) = partialD i f x := by
  run_tac exactParametrixLemma `derivative_periodic [.param `u]

private theorem SmoothPeriodic.partialD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Physical → F} (h : SmoothPeriodic f) (i : Fin 4) : SmoothPeriodic (partialD i f) :=
  ⟨partialD_smooth i h.1,partialD_periodic f h.1 h.2 i⟩

private theorem SmoothPeriodic.smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Physical → ℝ} {f : Physical → F} (ha : SmoothPeriodic a) (hf : SmoothPeriodic f) :
    SmoothPeriodic (fun x => a x • f x) :=
  ⟨ha.1.smul hf.1,fun n x => by simp only [ha.2 n x,hf.2 n x]⟩

private abbrev adjointMap (r : ℕ) : EndColor r →L[ℝ] EndColor r :=
  ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap

private theorem partialD_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Physical → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (x : Physical) :
    partialD i (fun y => f y + g y) x = partialD i f x + partialD i g x :=
  congrArg (fun A : Physical →L[ℝ] F => A (basisDir i))
    (((hf.differentiable (by simp) x).hasFDerivAt.add
      (hg.differentiable (by simp) x).hasFDerivAt).fderiv)

private theorem partialD_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Physical → ℝ} {f : Physical → F} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (i : Fin 4) (x : Physical) :
    partialD i (fun y => a y • f y) x = a x • partialD i f x + partialD i a x • f x :=
  congrArg (fun A : Physical →L[ℝ] F => A (basisDir i))
    (fderiv_fun_smul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x))

private theorem partialD_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (A : F →L[ℝ] G)
    {f : Physical → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) (x : Physical) :
    partialD i (fun y => A (f y)) x = A (partialD i f x) :=
  congrArg (fun M : Physical →L[ℝ] G => M (basisDir i))
    ((A.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv)

private theorem partialD_swap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Physical → F} (hf : ContDiff ℝ ∞ f) (i j : Fin 4) (x : Physical) :
    partialD i (partialD j f) x = partialD j (partialD i f) x := by
  let ev (j : Fin 4) := ContinuousLinearMap.apply ℝ F (basisDir j)
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) :=
    contDiffOn_univ.mp (hf.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
  have h (i j : Fin 4) : partialD i (partialD j f) x =
      fderiv ℝ (fderiv ℝ f) x (basisDir i) (basisDir j) :=
    partialD_comp (ev j) hf' i x
  rw [h i j,h j i]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (basisDir i) (basisDir j)

private theorem partialD_second_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Physical → ℝ} {v : Physical → F} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v)
    (i j : Fin 4) (x : Physical) :
    partialD i (partialD j (fun y => a y • v y)) x =
      (a x • partialD i (partialD j v) x + partialD i a x • partialD j v x) +
      (partialD j a x • partialD i v x + partialD i (partialD j a) x • v x) := by
  rw [show partialD j (fun y => a y • v y) =
    (fun y => a y • partialD j v y + partialD j a y • v y) from funext (partialD_smul ha hv j)]
  have hAdd := partialD_add (f := fun y => a y • partialD j v y)
    (g := fun y => partialD j a y • v y)
    (ha.smul (partialD_smooth j hv)) ((partialD_smooth j ha).smul hv) i x
  rw [hAdd,partialD_smul ha (partialD_smooth j hv),partialD_smul (partialD_smooth j ha) hv]

private abbrev PhysicalLp (r : ℕ) := Lp (Color r) 2 haar

private theorem coefficient_bound {r : ℕ} (a : Physical → (EndColor r)) (ha : Continuous a) :
    ∃ K ≥ 0, ∀ z : Torus, ‖a (physicalRead z)‖ ≤ K := by
  obtain ⟨K,hK⟩ := closedCell_compact.bddAbove_image ha.norm.continuousOn
  exact ⟨max K 0,le_max_right _ _,fun z =>
    (hK ⟨physicalRead z,physicalRead_in_cell z,rfl⟩).trans (le_max_left _ _)⟩
private theorem variable_memLp {r : ℕ} (a : Torus → (EndColor r)) (ha : AEStronglyMeasurable a haar)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : (PhysicalLp r)) :
    MemLp (fun z => a z (u z)) 2 haar := by
  apply ((Lp.memLp u).norm.const_mul K).mono'
  · exact (ContinuousLinearMap.id ℝ (EndColor r)).aestronglyMeasurable_comp₂ ha (Lp.aestronglyMeasurable u)
  · exact ae_of_all _ fun z => ((a z).le_opNorm (u z)).trans
      (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
private def variableLp {r : ℕ} (a : Torus → (EndColor r)) (ha : AEStronglyMeasurable a haar)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : (PhysicalLp r)) : (PhysicalLp r) :=
  (variable_memLp a ha K hb u).toLp (fun z => a z (u z))
private theorem variableLp_value {r : ℕ} (a : Torus → (EndColor r)) (ha : AEStronglyMeasurable a haar)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : (PhysicalLp r)) :
    variableLp a ha K hb u =ᵐ[haar] fun z => a z (u z) :=
  (variable_memLp a ha K hb u).coeFn_toLp
private def variableLinear {r : ℕ} (a : Torus → (EndColor r)) (ha : AEStronglyMeasurable a haar)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) : (PhysicalLp r) →ₗ[ℝ] (PhysicalLp r) where
  toFun := variableLp a ha K hb
  map_add' := by
    intro u v
    apply Lp.ext
    filter_upwards [variableLp_value a ha K hb (u+v),variableLp_value a ha K hb u,
      variableLp_value a ha K hb v,Lp.coeFn_add u v,
      Lp.coeFn_add (variableLp a ha K hb u) (variableLp a ha K hb v)] with z huv hu hv hs ht
    change variableLp a ha K hb (u+v) z = (variableLp a ha K hb u + variableLp a ha K hb v) z
    rw [huv,ht,hs]
    change a z (u z + v z) = variableLp a ha K hb u z + variableLp a ha K hb v z
    rw [hu,hv,map_add]
  map_smul' := by
    intro c u
    apply Lp.ext
    filter_upwards [variableLp_value a ha K hb (c • u),variableLp_value a ha K hb u,
      Lp.coeFn_smul c u,Lp.coeFn_smul c (variableLp a ha K hb u)] with z hcu hu hs ht
    change variableLp a ha K hb (c • u) z = (c • variableLp a ha K hb u) z
    rw [hcu,ht,hs]
    change a z (c • u z) = c • variableLp a ha K hb u z
    rw [hu,map_smul]
private theorem variableLinear_bound {r : ℕ} (a : Torus → (EndColor r)) (ha : AEStronglyMeasurable a haar)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : (PhysicalLp r)) : ‖variableLinear a ha K hb u‖ ≤ K * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [variableLp_value a ha K hb u] with z hz
  change ‖variableLp a ha K hb u z‖ ≤ _
  rw [hz]
  exact ((a z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
private def variableMultiplier {r : ℕ} (a : Torus → (EndColor r)) (ha : AEStronglyMeasurable a haar)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) : (PhysicalLp r) →L[ℝ] (PhysicalLp r) :=
  (variableLinear a ha K hb).mkContinuous K (variableLinear_bound a ha K hb)
private def coefficientMultiplier {r : ℕ} (a : Physical → (EndColor r)) (ha : Continuous a) : (PhysicalLp r) →L[ℝ] (PhysicalLp r) :=
  variableMultiplier (a ∘ physicalRead) (ha.aestronglyMeasurable.comp_measurable physicalRead_measurable)
    (coefficient_bound a ha).choose (coefficient_bound a ha).choose_spec.2
private theorem coefficientMultiplier_value {r : ℕ} (a : Physical → (EndColor r)) (ha : Continuous a) (u : (PhysicalLp r)) :
    coefficientMultiplier a ha u =ᵐ[haar] fun z => a (physicalRead z) (u z) :=
  variableLp_value (a ∘ physicalRead) (ha.aestronglyMeasurable.comp_measurable physicalRead_measurable)
    (coefficient_bound a ha).choose (coefficient_bound a ha).choose_spec.2 u

run_cmd recordBoundary "ACTUAL_HAAR_POINTWISE_L2_MULTIPLIERS_CHECKED"

private abbrev Principal := Fin 4 → Fin 4 → Physical → ℝ
private abbrev FirstField (r : ℕ) := Fin 4 → Physical → EndColor r

private def principalPart (a : Principal) (i j : Fin 4) (x : Physical) : ℝ :=
  a i j x - (if i = j then 1 else 0)

private def principalGradient (a : Principal) (j : Fin 4) (x : Physical) : ℝ :=
  ∑ i : Fin 4, (partialD i (a i j) x + partialD i (a j i) x)

private def adjointFirst {r : ℕ} (a : Principal) (b : FirstField r) (j : Fin 4)
    (x : Physical) : EndColor r :=
  principalGradient a j x • ContinuousLinearMap.id ℝ (Color r) - (b j x).adjoint

private def adjointTest {r : ℕ} (m : Principal) (B : FirstField r)
    (Z : Physical → EndColor r) (v : Physical → Color r) (x : Physical) : Color r :=
  (∑ i : Fin 4, ∑ j : Fin 4, m i j x • partialD i (partialD j v) x) +
  (∑ i : Fin 4, B i x (partialD i v x)) + Z x (v x)

private def cutoffFirst (m : Principal) (χ : Physical → ℝ) (j : Fin 4) (x : Physical) : ℝ :=
  ∑ i : Fin 4, (m i j x + m j i x) * partialD i χ x

private def cutoffScalar (m : Principal) (χ : Physical → ℝ) (x : Physical) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, m i j x * partialD i (partialD j χ) x

private def cutoffZero {r : ℕ} (m : Principal) (b : FirstField r) (χ : Physical → ℝ)
    (x : Physical) : EndColor r :=
  cutoffScalar m χ x • ContinuousLinearMap.id ℝ (Color r) +
    ∑ i : Fin 4, partialD i χ x • b i x

private def cutoffZeroTest {r : ℕ} (m : Principal) (b : FirstField r) (χ : Physical → ℝ)
    (v : Physical → Color r) (x : Physical) : Color r :=
  cutoffScalar m χ x • v x + ∑ i : Fin 4, partialD i χ x • (b i x).adjoint (v x)

private theorem principalPart_smooth_periodic {a : Principal}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (i j : Fin 4) : SmoothPeriodic (principalPart a i j) := by
  refine ⟨(ha i j).1.sub contDiff_const,?_⟩
  intro n x
  simp only [principalPart,(ha i j).2 n x]

private theorem cutoffFirst_smooth_periodic {m : Principal} {χ : Physical → ℝ}
    (hm : ∀ i j, SmoothPeriodic (m i j)) (hχ : SmoothPeriodic χ) (j : Fin 4) :
    SmoothPeriodic (cutoffFirst m χ j) := by
  constructor
  · exact ContDiff.sum fun i _ =>
      ((hm i j).1.add (hm j i).1).mul (hχ.partialD i).1
  · intro n x
    have hM (i k : Fin 4) := (hm i k).2 n x
    have hD (i : Fin 4) := (hχ.partialD i).2 n x
    simp only [cutoffFirst,hM,hD]

private theorem cutoffZero_continuous {r : ℕ} {m : Principal} {b : FirstField r} {χ : Physical → ℝ}
    (hm : ∀ i j, SmoothPeriodic (m i j)) (hb : ∀ i, SmoothPeriodic (b i)) (hχ : SmoothPeriodic χ) :
    Continuous (cutoffZero m b χ) := by
  have hS : Continuous (cutoffScalar m χ) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      (hm i j).1.continuous.mul ((hχ.partialD j).partialD i).1.continuous))
  have hB : Continuous (fun x => ∑ i : Fin 4, partialD i χ x • b i x) :=
    continuous_finsetSum _ (fun i _ => (hχ.partialD i).1.continuous.smul (hb i).1.continuous)
  exact (hS.smul continuous_const).add hB

private theorem adjointTest_continuous {r : ℕ} {m : Principal} {B : FirstField r}
    {Z : Physical → EndColor r} {v : Physical → Color r}
    (hm : ∀ i j, SmoothPeriodic (m i j)) (hB : ∀ i, Continuous (B i)) (hZ : Continuous Z)
    (hv : SmoothPeriodic v) : Continuous (adjointTest m B Z v) := by
  have hP : Continuous (fun x => ∑ i : Fin 4, ∑ j : Fin 4,
      m i j x • partialD i (partialD j v) x) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      ((hm i j).smul ((hv.partialD j).partialD i)).1.continuous))
  have hL : Continuous (fun x => ∑ i : Fin 4, B i x (partialD i v x)) :=
    continuous_finsetSum _ (fun i _ => (hB i).clm_apply (hv.partialD i).1.continuous)
  exact (hP.add hL).add (hZ.clm_apply hv.1.continuous)

private theorem scalar_smul_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Physical → ℝ) (v : Physical → F) :
    tsupport (fun x => f x • v x) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  exact hx (by
    change f x • v x = 0
    rw [image_eq_zero_of_notMem_tsupport hn,zero_smul])

private theorem cutoffFirst_support (m : Principal) (χ : Physical → ℝ) (j : Fin 4) :
    tsupport (cutoffFirst m χ j) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  intro x hx
  by_contra hn
  have hd (i : Fin 4) : partialD i χ x = 0 := by
    unfold partialD
    rw [fderiv_of_notMem_tsupport ℝ hn]
    rfl
  exact hx (by simp only [cutoffFirst,hd,mul_zero,Finset.sum_const_zero])

run_cmd recordBoundary "ACTUAL_CUTOFF_COEFFICIENTS_AND_TEST_SUPPORT_CHECKED"

private theorem partialD_mul {f g : Physical → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : Fin 4) (x : Physical) :
    partialD j (fun y => f y * g y) x = f x * partialD j g x + partialD j f x * g x :=
  partialD_smul hf hg j x

private theorem partialD_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 4) (f : Fin 4 → Physical → F) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : Physical) :
    partialD j (fun y => ∑ i : Fin 4, f i y) x = ∑ i : Fin 4, partialD j (f i) x := by
  have h := (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
      ((hf i).differentiable (by simp) x).hasFDerivAt)).fderiv
  simpa only [partialD,_root_.sum_apply] using
    congrArg (fun L : Physical →L[ℝ] F => L (basisDir j)) h

private theorem partialD_principalPart (a : Principal) (i j k : Fin 4) (x : Physical) :
    partialD k (principalPart a i j) x = partialD k (a i j) x :=
  congrArg (fun L : Physical →L[ℝ] ℝ => L (basisDir k))
    (fderiv_sub_const (f := a i j) (x := x) (if i = j then 1 else 0))

private theorem cutoff_principal_product {r : ℕ} (m : Principal) {χ : Physical → ℝ}
    {v : Physical → Color r} (hχ : ContDiff ℝ ∞ χ) (hv : ContDiff ℝ ∞ v) (x : Physical) :
    (∑ i : Fin 4, ∑ j : Fin 4, m i j x • partialD i (partialD j (fun y => χ y • v y)) x) =
      χ x • (∑ i : Fin 4, ∑ j : Fin 4, m i j x • partialD i (partialD j v) x) +
      (∑ j : Fin 4, cutoffFirst m χ j x • partialD j v x) + cutoffScalar m χ x • v x := by
  have hSwap :
      (∑ i : Fin 4, ∑ j : Fin 4, (m i j x * partialD i χ x) • partialD j v x) =
      ∑ j : Fin 4, ∑ i : Fin 4, (m i j x * partialD i χ x) • partialD j v x := Finset.sum_comm
  have hComm (i j : Fin 4) : m i j x * χ x = χ x * m i j x := mul_comm _ _
  simp only [partialD_second_smul hχ hv,cutoffFirst,cutoffScalar,smul_add,smul_smul,
    Finset.sum_add_distrib,Finset.smul_sum,Finset.sum_smul,add_mul,add_smul,hComm,hSwap]
  abel

private theorem cutoff_divergence {a : Principal} {χ : Physical → ℝ}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hχ : SmoothPeriodic χ) (x : Physical) :
    (∑ j : Fin 4, partialD j (cutoffFirst (principalPart a) χ j) x) =
      (∑ j : Fin 4, partialD j χ x * principalGradient a j x) +
      (cutoffScalar (principalPart a) χ x + cutoffScalar (principalPart a) χ x) := by
  let m := principalPart a
  have hm (i j : Fin 4) := principalPart_smooth_periodic ha i j
  have hTermSmooth (i j : Fin 4) :
      ContDiff ℝ ∞ (fun y => (m i j y + m j i y) * partialD i χ y) :=
    ((hm i j).1.add (hm j i).1).mul (hχ.partialD i).1
  have hTerm (i j : Fin 4) :
      partialD j (fun y => (m i j y + m j i y) * partialD i χ y) x =
        (m i j x + m j i x) * partialD j (partialD i χ) x +
        (partialD j (a i j) x + partialD j (a j i) x) * partialD i χ x := by
    rw [partialD_mul ((hm i j).1.add (hm j i).1) (hχ.partialD i).1,
      partialD_add (hm i j).1 (hm j i).1]
    simp only [m,partialD_principalPart]
  have hEach (j : Fin 4) :
      partialD j (cutoffFirst m χ j) x =
        ∑ i : Fin 4, ((m i j x + m j i x) * partialD j (partialD i χ) x +
          (partialD j (a i j) x + partialD j (a j i) x) * partialD i χ x) := by
    change partialD j (fun y => ∑ i : Fin 4, (m i j y + m j i y) * partialD i χ y) x = _
    rw [partialD_sum j (fun i y => (m i j y + m j i y) * partialD i χ y)
      (fun i => hTermSmooth i j)]
    simp only [hTerm]
  have hGrad :
      (∑ j : Fin 4, ∑ i : Fin 4, (partialD j (a i j) x + partialD j (a j i) x) * partialD i χ x) =
      ∑ i : Fin 4, partialD i χ x * principalGradient a i x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [principalGradient,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hHessFirst :
      (∑ j : Fin 4, ∑ i : Fin 4, m i j x * partialD j (partialD i χ) x) = cutoffScalar m χ x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [partialD_swap hχ.1 j i]
  have hHess :
      (∑ j : Fin 4, ∑ i : Fin 4, (m i j x + m j i x) * partialD j (partialD i χ) x) =
      cutoffScalar m χ x + cutoffScalar m χ x := by
    simp only [add_mul,Finset.sum_add_distrib,hHessFirst]
    rfl
  change (∑ j : Fin 4, partialD j (cutoffFirst m χ j) x) = _
  simp only [hEach,Finset.sum_add_distrib,hGrad,hHess]
  ring

private theorem cutoff_commutator_test {r : ℕ} {a : Principal} (b : FirstField r)
    (Z : Physical → EndColor r) {χ : Physical → ℝ} {v : Physical → Color r}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hχ : SmoothPeriodic χ) (hv : SmoothPeriodic v)
    (x : Physical) :
    adjointTest (principalPart a) (adjointFirst a b) Z (fun y => χ y • v y) x =
      χ x • adjointTest (principalPart a) (adjointFirst a b) Z v x +
      (∑ j : Fin 4, partialD j (fun y => cutoffFirst (principalPart a) χ j y • v y) x) -
      cutoffZeroTest (principalPart a) b χ v x := by
  let m := principalPart a
  have hDiv : (∑ j : Fin 4, partialD j (fun y => cutoffFirst m χ j y • v y) x) =
      (∑ j : Fin 4, cutoffFirst m χ j x • partialD j v x) +
      (∑ j : Fin 4, partialD j (cutoffFirst m χ j) x) • v x := by
    have h (j : Fin 4) : partialD j (fun y => cutoffFirst m χ j y • v y) x =
      cutoffFirst m χ j x • partialD j v x + partialD j (cutoffFirst m χ j) x • v x :=
      partialD_smul (cutoffFirst_smooth_periodic (principalPart_smooth_periodic ha) hχ j).1 hv.1 j x
    simp only [h,Finset.sum_add_distrib,Finset.sum_smul]
  have hLow : (∑ j : Fin 4, adjointFirst a b j x (partialD j (fun y => χ y • v y) x)) =
      χ x • (∑ j : Fin 4, adjointFirst a b j x (partialD j v x)) +
      ∑ j : Fin 4, partialD j χ x • adjointFirst a b j x (v x) := by
    simp only [partialD_smul hχ.1 hv.1,map_add,map_smul,Finset.sum_add_distrib,Finset.smul_sum]
  have hAdj (j : Fin 4) : partialD j χ x • adjointFirst a b j x (v x) =
      (partialD j χ x * principalGradient a j x) • v x -
      partialD j χ x • (b j x).adjoint (v x) := by
    simp only [adjointFirst,_root_.sub_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
      smul_sub,smul_smul]
  change adjointTest m (adjointFirst a b) Z (fun y => χ y • v y) x =
      χ x • adjointTest m (adjointFirst a b) Z v x +
      (∑ j : Fin 4, partialD j (fun y => cutoffFirst m χ j y • v y) x) -
      cutoffZeroTest m b χ v x
  unfold adjointTest
  rw [cutoff_principal_product m hχ.1 hv.1,hLow,hDiv]
  have hFlux : (∑ j : Fin 4, partialD j (cutoffFirst m χ j) x) =
      (∑ j : Fin 4, partialD j χ x * principalGradient a j x) +
      (cutoffScalar m χ x + cutoffScalar m χ x) := cutoff_divergence ha hχ x
  rw [hFlux]
  simp only [hAdj,cutoffZeroTest,map_smul,smul_add,add_smul,Finset.sum_sub_distrib,Finset.sum_smul]
  abel

run_cmd recordBoundary "SIGNED_WEAK_COMMUTATOR_AND_PRINCIPAL_CANCELLATION_CHECKED"

private theorem physical_test_memLp {r : ℕ} (v : Physical → Color r) (hv : Continuous v) :
    MemLp (fun z => v (physicalRead z)) 2 haar := by
  obtain ⟨K,hK⟩ := closedCell_compact.bddAbove_image hv.norm.continuousOn
  apply (memLp_const K).mono' (hv.aestronglyMeasurable.comp_measurable physicalRead_measurable)
  exact ae_of_all _ fun z => hK ⟨physicalRead z,physicalRead_in_cell z,rfl⟩

private theorem physical_pairing_integrable {r : ℕ} (u : PhysicalLp r) {v : Physical → Color r}
    (hv : Continuous v) : Integrable (fun z => inner ℝ (u z) (v (physicalRead z))) haar := by
  have h := physical_test_memLp v hv
  refine (L2.integrable_inner (𝕜 := ℝ) u (h.toLp _)).congr ?_
  filter_upwards [h.coeFn_toLp] with z hz
  rw [hz]

private def weakPair {r : ℕ} (u : PhysicalLp r) (v : Physical → Color r) : ℝ :=
  ∫ z, inner ℝ (u z) (v (physicalRead z)) ∂haar

private theorem weakPair_add_source {r : ℕ} (u g : PhysicalLp r) {v : Physical → Color r}
    (hv : Continuous v) : weakPair (u+g) v = weakPair u v + weakPair g v := by
  unfold weakPair
  rw [← integral_add (physical_pairing_integrable u hv) (physical_pairing_integrable g hv)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u g] with z hz
  rw [hz,Pi.add_apply,inner_add_left]

private theorem weakPair_sum_source {r : ℕ} (u : Fin 4 → PhysicalLp r) {v : Physical → Color r}
    (hv : Continuous v) : weakPair (∑ j : Fin 4, u j) v = ∑ j : Fin 4, weakPair (u j) v := by
  unfold weakPair
  rw [← integral_finsetSum _ (fun j _ => physical_pairing_integrable (u j) hv)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ u] with z hz
  rw [hz,sum_inner]

private theorem weakPair_add_test {r : ℕ} (u : PhysicalLp r) {v w : Physical → Color r}
    (hv : Continuous v) (hw : Continuous w) :
    weakPair u (fun x => v x + w x) = weakPair u v + weakPair u w := by
  simp only [weakPair,inner_add_right]
  exact integral_add (physical_pairing_integrable u hv) (physical_pairing_integrable u hw)

private theorem weakPair_sub_test {r : ℕ} (u : PhysicalLp r) {v w : Physical → Color r}
    (hv : Continuous v) (hw : Continuous w) :
    weakPair u (fun x => v x - w x) = weakPair u v - weakPair u w := by
  simp only [weakPair,inner_sub_right]
  exact integral_sub (physical_pairing_integrable u hv) (physical_pairing_integrable u hw)

private theorem weakPair_sum_test {r : ℕ} (u : PhysicalLp r) {v : Fin 4 → Physical → Color r}
    (hv : ∀ j, Continuous (v j)) :
    weakPair u (fun x => ∑ j : Fin 4, v j x) = ∑ j : Fin 4, weakPair u (v j) := by
  simp only [weakPair,inner_sum]
  exact integral_finsetSum _ (fun j _ => physical_pairing_integrable u (hv j))

private theorem weakPair_decompose_test {r : ℕ} (u : PhysicalLp r)
    {f h : Physical → Color r} {g : Fin 4 → Physical → Color r}
    (hf : Continuous f) (hg : ∀ j, Continuous (g j)) (hh : Continuous h) :
    weakPair u (fun x => f x + (∑ j : Fin 4, g j x) - h x) =
    weakPair u f + (∑ j : Fin 4, weakPair u (g j)) - weakPair u h := by
  have hSum : Continuous (fun x => ∑ j : Fin 4, g j x) :=
    continuous_finsetSum _ (fun j _ => hg j)
  calc
    _ = weakPair u (fun x => f x + ∑ j : Fin 4, g j x) - weakPair u h :=
      weakPair_sub_test u (hf.add hSum) hh
    _ = _ := by rw [weakPair_add_test u hf hSum,weakPair_sum_test u hg]

private theorem exists_scalar_cutoff_multiplier (r : ℕ) (q : Physical → ℝ) (hq : Continuous q) :
    ∃ P : PhysicalLp r →L[ℝ] PhysicalLp r,
      ∀ g : PhysicalLp r, (fun z => P g z) =ᵐ[haar] fun z => q (physicalRead z) • g z := by
  let A (x : Physical) : EndColor r := q x • ContinuousLinearMap.id ℝ (Color r)
  have hA : Continuous A := hq.smul continuous_const
  exact ⟨coefficientMultiplier A hA,fun g => coefficientMultiplier_value A hA g⟩

private theorem weakPair_scalar_read {r : ℕ} (u u' : PhysicalLp r) (q : Physical → ℝ)
    (v : Physical → Color r) (h : (fun z => u' z) =ᵐ[haar] fun z => q (physicalRead z) • u z) :
    weakPair u' v = weakPair u (fun x => q x • v x) := by
  unfold weakPair
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz,real_inner_smul_left,real_inner_smul_right]

private theorem cutoffZeroTest_continuous {r : ℕ} {m : Principal} {b : FirstField r}
    {χ : Physical → ℝ} {v : Physical → Color r}
    (hm : ∀ i j, SmoothPeriodic (m i j)) (hb : ∀ i, SmoothPeriodic (b i))
    (hχ : SmoothPeriodic χ) (hv : Continuous v) : Continuous (cutoffZeroTest m b χ v) := by
  have hS : Continuous (cutoffScalar m χ) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      (hm i j).1.continuous.mul ((hχ.partialD j).partialD i).1.continuous))
  have hB (j : Fin 4) : Continuous (fun x => (b j x).adjoint (v x)) :=
    ((adjointMap r).continuous.comp (hb j).1.continuous).clm_apply hv
  have hLower : Continuous (fun x => ∑ j : Fin 4, partialD j χ x • (b j x).adjoint (v x)) :=
    continuous_finsetSum _ (fun j _ => (hχ.partialD j).1.continuous.smul (hB j))
  exact (hS.smul hv).add hLower

private theorem weakPair_zero_read {r : ℕ} (u u' : PhysicalLp r) (m : Principal)
    (b : FirstField r) (χ : Physical → ℝ) (v : Physical → Color r)
    (h : (fun z => u' z) =ᵐ[haar] fun z => cutoffZero m b χ (physicalRead z) (u z)) :
    weakPair u' v = weakPair u (cutoffZeroTest m b χ v) := by
  unfold weakPair
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]
  simp only [cutoffZero,cutoffZeroTest,_root_.add_apply,_root_.smul_apply,_root_.sum_apply,
    ContinuousLinearMap.id_apply,inner_add_left,inner_add_right,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]

run_cmd recordBoundary "ACTUAL_WEAK_L2_PAIRINGS_AND_ADJOINT_CUTOFF_READS_CHECKED"

theorem the_same_local_scalar_weak_graph_cutoff_has_its_exact_physical_value_and_source :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let EndC := C →L[ℝ] C;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let A := UnitAddTorus (Fin 4);
  let mu := (volume : Measure A);
  let H := Lp C 2 mu;
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let delta := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E → F) x => fderiv ℝ f x (d i);
  let idC := ContinuousLinearMap.id ℝ C;
  ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndC) (c : E → EndC),
    (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
    (∀ (n : Fin 4 → ℤ) x, (∀ i j, a i j (x+lattice n) = a i j x) ∧
      (∀ i, b i (x+lattice n) = b i x) ∧ c (x+lattice n)=c x) →
    let m := fun i j x => a i j x - (if i = j then 1 else 0);
    let bstar := fun (j : Fin 4) (x : E) =>
      ((∑ i : Fin 4, (delta i (a i j) x + delta i (a j i) x)) • idC) - (b j x).adjoint;
    let cstar := fun x : E =>
      ((∑ i : Fin 4, ∑ j : Fin 4, delta i (delta j (a i j)) x) • idC) -
        (∑ i : Fin 4, (delta i (b i) x).adjoint) + (c x).adjoint;
    let adjTest := fun (v : E → C) (x : E) =>
      (∑ i : Fin 4, ∑ j : Fin 4, m i j x • delta i (delta j v) x) +
      (∑ i : Fin 4, bstar i x (delta i v x)) + cstar x (v x);
    ∀ (W : Set E) (chi : E → ℝ),
      ContDiff ℝ ∞ chi → (∀ (n : Fin 4 → ℤ) x, chi (x+lattice n) = chi x) →
      tsupport chi ⊆ W →
      let c0 := fun x => ((∑ i : Fin 4, ∑ j : Fin 4, m i j x * delta i (delta j chi) x) • idC) +
        ∑ i : Fin 4, (delta i chi x) • b i x;
      let c1 := fun (j : Fin 4) x => ∑ i : Fin 4, (m i j x + m j i x) * delta i chi x;
      ∃ (Mchi K0 : H →L[ℝ] H) (K1 : Fin 4 → H →L[ℝ] H),
        (∀ f : H, (fun z : A => Mchi f z) =ᵐ[mu] fun z => chi (physRead z) • f z) ∧
        (∀ f : H, (fun z : A => K0 f z) =ᵐ[mu] fun z => c0 (physRead z) (f z)) ∧
        (∀ (f : H) j, (fun z : A => K1 j f z) =ᵐ[mu] fun z => c1 j (physRead z) • f z) ∧
        ∀ (u g : H) (du : Fin 4 → H),
          (∀ (v : E → C), ContDiff ℝ ∞ v →
            (∀ (n : Fin 4 → ℤ) x, v (x+lattice n) = v x) → tsupport v ⊆ W →
            (∫ z : A, inner ℝ (u z) (adjTest v (physRead z)) ∂mu) =
              ∫ z : A, inner ℝ (g z) (v (physRead z)) ∂mu) →
          (∀ (j : Fin 4) (v : E → C), ContDiff ℝ ∞ v →
            (∀ (n : Fin 4 → ℤ) x, v (x+lattice n) = v x) → tsupport v ⊆ W →
            (∫ z : A, inner ℝ (du j z) (v (physRead z)) ∂mu) =
              -(∫ z : A, inner ℝ (u z) (delta j v (physRead z)) ∂mu)) →
          let gu := Mchi g + K0 u + ∑ j : Fin 4, K1 j (du j);
          ∀ v : E → C, ContDiff ℝ ∞ v → (∀ (n : Fin 4 → ℤ) x, v (x+lattice n)=v x) →
            (∫ z : A, inner ℝ (Mchi u z) (adjTest v (physRead z)) ∂mu) =
              ∫ z : A, inner ℝ (gu z) (v (physRead z)) ∂mu
:= by
  intro r E C EndC d period lattice A mu H physRead delta idC a b c ha hb hc hPer
    m bstar cstar adjTest W chi hChi hChiPer hSupp c0 c1
  have hA (i j : Fin 4) : SmoothPeriodic (a i j) :=
    ⟨ha i j,fun n x => (hPer n x).1 i j⟩
  have hB (i : Fin 4) : SmoothPeriodic (b i) := ⟨hb i,fun n x => (hPer n x).2.1 i⟩
  have hχ : SmoothPeriodic chi := ⟨hChi,hChiPer⟩
  have hM (i j : Fin 4) : SmoothPeriodic (m i j) := principalPart_smooth_periodic hA i j
  have hStar := the_actual_periodic_scalar_operator_and_formal_adjoint_have_the_same_second_order_coefficients
    r a b c ha hb hc hPer
  have hStarB (j : Fin 4) : Continuous (bstar j) := (hStar.1 j).continuous
  have hStarC : Continuous cstar := hStar.2.1.continuous
  have hC1 (j : Fin 4) : SmoothPeriodic (c1 j) := cutoffFirst_smooth_periodic hM hχ j
  have hC0 : Continuous c0 := cutoffZero_continuous hM hB hχ
  obtain ⟨Mchi,hMchi⟩ := exists_scalar_cutoff_multiplier r chi hChi.continuous
  let K0 := coefficientMultiplier c0 hC0
  have hK0 (f : PhysicalLp r) :
      (fun z => K0 f z) =ᵐ[haar] fun z => c0 (physicalRead z) (f z) :=
    coefficientMultiplier_value c0 hC0 f
  choose K1 hK1 using fun j : Fin 4 => exists_scalar_cutoff_multiplier r (c1 j) (hC1 j).1.continuous
  refine ⟨Mchi,K0,K1,hMchi,hK0,fun f j => hK1 j f,?_⟩
  intro u g du hGraph hJet gu v hv hpv
  have hV : SmoothPeriodic v := ⟨hv,hpv⟩
  let chiV (x : Physical) := chi x • v x
  let test (v : Physical → Color r) := adjointTest m bstar cstar v
  let p (x : Physical) := chi x • test v x
  let jtest (j : Fin 4) (x : Physical) := c1 j x • v x
  let djtest (j : Fin 4) := partialD j (jtest j)
  let ztest := cutoffZeroTest m b chi v
  have hChiV : SmoothPeriodic chiV := hχ.smul hV
  have hChiVS : tsupport chiV ⊆ W := (scalar_smul_support chi v).trans hSupp
  have hjtest (j : Fin 4) : SmoothPeriodic (jtest j) := (hC1 j).smul hV
  have hjtestS (j : Fin 4) : tsupport (jtest j) ⊆ W :=
    ((scalar_smul_support (c1 j) v).trans (cutoffFirst_support m chi j)).trans hSupp
  have hOriginal : weakPair u (test chiV) = weakPair g chiV :=
    hGraph chiV hChiV.1 hChiV.2 hChiVS
  have hJetUses (j : Fin 4) : weakPair (du j) (jtest j) = -weakPair u (djtest j) :=
    hJet j (jtest j) (hjtest j).1 (hjtest j).2 (hjtestS j)
  have hJets : (∑ j : Fin 4, weakPair (du j) (jtest j)) =
      -(∑ j : Fin 4, weakPair u (djtest j)) := by
    simp only [hJetUses,Finset.sum_neg_distrib]
  have hAdj : Continuous (test v) := adjointTest_continuous hM hStarB hStarC hV
  have hp : Continuous p := hChi.continuous.smul hAdj
  have hdj (j : Fin 4) : Continuous (djtest j) := ((hjtest j).partialD j).1.continuous
  have hz : Continuous ztest := cutoffZeroTest_continuous hM hB hχ hv.continuous
  have hComm : test chiV = fun x => p x + (∑ j : Fin 4, djtest j x) - ztest x :=
    funext (cutoff_commutator_test b cstar hA hχ hV)
  have hCommPair : weakPair u (test chiV) =
      weakPair u p + (∑ j : Fin 4, weakPair u (djtest j)) - weakPair u ztest := by
    rw [hComm]
    exact weakPair_decompose_test u hp hdj hz
  rw [hCommPair] at hOriginal
  have hKReads (j : Fin 4) : weakPair (K1 j (du j)) v = weakPair (du j) (jtest j) :=
    weakPair_scalar_read (du j) (K1 j (du j)) (c1 j) v (hK1 j (du j))
  have hGu : weakPair gu v =
      weakPair g chiV + weakPair u ztest + ∑ j : Fin 4, weakPair (du j) (jtest j) := by
    change weakPair (Mchi g + K0 u + ∑ j : Fin 4, K1 j (du j)) v = _
    rw [weakPair_add_source _ _ hv.continuous,weakPair_add_source _ _ hv.continuous,
      weakPair_sum_source _ hv.continuous,
      weakPair_scalar_read g (Mchi g) chi v (hMchi g),
      weakPair_zero_read u (K0 u) m b chi v (hK0 u)]
    simp only [hKReads]
    rfl
  change weakPair (Mchi u) (test v) = weakPair gu v
  rw [weakPair_scalar_read u (Mchi u) chi (test v) (hMchi u),hGu]
  change weakPair u p = _
  linarith

run_cmd recordBoundary "ACTUAL_CUTOFF_WEAK_SOURCE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator
