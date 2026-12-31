import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart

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
private abbrev physicalTorus (x : Physical) : Torus :=
  fun i => ((x i / period : ℝ) : UnitAddCircle)
private def closedCell : Set Physical := {x | ∀ i : Fin 4, x i ∈ Icc (-Real.pi) Real.pi}

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1155:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_315b3449e87f_B1155_BOUNDARIES.log" .append fun out => do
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

private theorem same_periodic_read :
    ∀ {F : Type u} (f : Physical → F), (∀ n x, f (x+physicalLattice n) = f x) →
      ∀ x : Physical, f (physicalRead (physicalTorus x)) = f x := by
  run_tac exactParametrixLemma `periodic_read_value [.param `u]

private def partialD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : Physical → F) (x : Physical) : F := fderiv ℝ f x (basisDir i)

private theorem actual_complex_derivative_integral_zero (f : Physical → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ n x, f (x+physicalLattice n) = f x) (i : Fin 4) :
    (∫ z, partialD i f (physicalRead z) ∂haar) = 0 := by
  revert f hf hp i
  run_tac exactParametrixLemma `periodic_integral_derivative_zero

private def cellIntegral (f : Physical → ℝ) : ℝ := ∫ z, f (physicalRead z) ∂haar

private theorem cell_integrable (f : Physical → ℝ) (hf : Continuous f) :
    Integrable (fun z => f (physicalRead z)) haar := by
  obtain ⟨K,hK⟩ := closedCell_compact.bddAbove_image hf.norm.continuousOn
  exact (integrable_const K).mono'
    (hf.aestronglyMeasurable.comp_measurable physicalRead_measurable)
    (ae_of_all _ fun z => hK ⟨physicalRead z,physicalRead_in_cell z,rfl⟩)

private theorem bounded_periodic {F : Type*} [NormedAddCommGroup F]
    (f : Physical → F) (hf : Continuous f) (hp : ∀ n x, f (x+physicalLattice n) = f x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨K,hK⟩ := closedCell_compact.bddAbove_image hf.norm.continuousOn
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro x
  rw [← same_periodic_read f hp x]
  exact (hK ⟨_,physicalRead_in_cell _,rfl⟩).trans (le_max_left _ _)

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

private theorem SmoothPeriodic.inner {r : ℕ} {f g : Physical → Color r}
    (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    SmoothPeriodic (fun x => inner ℝ (f x) (g x)) :=
  ⟨hf.1.inner ℝ hg.1,fun n x => by simp only [hf.2 n x,hg.2 n x]⟩

private abbrev adjointMap (r : ℕ) : EndColor r →L[ℝ] EndColor r :=
  ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap

private theorem SmoothPeriodic.adjoint {r : ℕ} {a : Physical → EndColor r} (ha : SmoothPeriodic a) :
    SmoothPeriodic (fun x => (a x).adjoint) :=
  ⟨(adjointMap r).contDiff.comp ha.1,fun n x => congrArg (adjointMap r) (ha.2 n x)⟩

private theorem SmoothPeriodic.applyMap {r : ℕ} {a : Physical → EndColor r} {f : Physical → Color r}
    (ha : SmoothPeriodic a) (hf : SmoothPeriodic f) : SmoothPeriodic (fun x => a x (f x)) :=
  ⟨ha.1.clm_apply hf.1,fun n x => by simp only [ha.2 n x,hf.2 n x]⟩

run_cmd recordBoundary "ACTUAL_HAAR_CELL_AND_PERIODIC_CALCULUS"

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

private theorem partialD_adjoint_apply {r : ℕ} {b : Physical → EndColor r} {v : Physical → Color r}
    (hb : SmoothPeriodic b) (hv : ContDiff ℝ ∞ v) (i : Fin 4) (x : Physical) :
    partialD i (fun y => (b y).adjoint (v y)) x =
      (b x).adjoint (partialD i v x) + (partialD i b x).adjoint (v x) := by
  have h := congrArg (fun A : Physical →L[ℝ] Color r => A (basisDir i))
    (fderiv_clm_apply (hb.adjoint.1.differentiable (by simp) x) (hv.differentiable (by simp) x))
  have hA : partialD i (fun y => (b y).adjoint) x = (partialD i b x).adjoint :=
    partialD_comp (adjointMap r) hb.1 i x
  change partialD i (fun y => (b y).adjoint (v y)) x =
    (b x).adjoint (partialD i v x) +
      (partialD i (fun y => (b y).adjoint) x) (v x) at h
  rw [h,hA]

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

private theorem cellIntegral_add {f g : Physical → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cellIntegral (fun x => f x + g x) = cellIntegral f + cellIntegral g :=
  integral_add (cell_integrable f hf) (cell_integrable g hg)

private theorem cellIntegral_neg (f : Physical → ℝ) :
    cellIntegral (fun x => - f x) = -cellIntegral f := integral_neg _

private theorem cellIntegral_sum {ι : Type*} [Fintype ι] {f : ι → Physical → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    cellIntegral (fun x => ∑ i, f i x) = ∑ i, cellIntegral (f i) :=
  integral_finsetSum _ (fun i _ => cell_integrable (f i) (hf i))

private theorem real_derivative_integral_zero (f : Physical → ℝ) (hf : SmoothPeriodic f)
    (i : Fin 4) : cellIntegral (partialD i f) = 0 := by
  let fc : Physical → ℂ := fun x => Complex.ofRealCLM (f x)
  have h := actual_complex_derivative_integral_zero fc (Complex.ofRealCLM.contDiff.comp hf.1)
    (fun n x => congrArg Complex.ofRealCLM (hf.2 n x)) i
  have hRead (x : Physical) : partialD i fc x = ((partialD i f x : ℝ) : ℂ) :=
    partialD_comp Complex.ofRealCLM hf.1 i x
  simp_rw [hRead] at h
  have hCast : (∫ z : Torus, ((partialD i f (physicalRead z) : ℝ) : ℂ) ∂haar) =
      ((cellIntegral (partialD i f) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun z : Torus => partialD i f (physicalRead z))
  exact Complex.ofReal_injective (hCast.symm.trans (h.trans Complex.ofReal_zero.symm))

private def pairing {r : ℕ} (u v : Physical → Color r) : ℝ :=
  cellIntegral (fun x => inner ℝ (u x) (v x))

private theorem first_ibp {r : ℕ} {u v : Physical → Color r}
    (hu : SmoothPeriodic u) (hv : SmoothPeriodic v) (i : Fin 4) :
    pairing (partialD i u) v = -pairing u (partialD i v) := by
  have h := real_derivative_integral_zero _ (hu.inner hv) i
  have hEq : partialD i (fun x => inner ℝ (u x) (v x)) =
    (fun x => inner ℝ (u x) (partialD i v x) + inner ℝ (partialD i u x) (v x)) := by
    funext x
    exact fderiv_inner_apply ℝ (hu.1.differentiable (by simp) x)
      (hv.1.differentiable (by simp) x) (basisDir i)
  rw [hEq,cellIntegral_add (hu.inner (hv.partialD i)).1.continuous
    ((hu.partialD i).inner hv).1.continuous] at h
  change pairing u (partialD i v) + pairing (partialD i u) v = 0 at h
  linarith

private theorem pairing_real_scalar {r : ℕ} (a : Physical → ℝ) (u v : Physical → Color r) :
    pairing (fun x => a x • u x) v = pairing u (fun x => a x • v x) := by
  apply congrArg cellIntegral
  funext x
  rw [real_inner_smul_left,real_inner_smul_right]

private theorem pairing_adjoint {r : ℕ} (b : Physical → EndColor r) (u v : Physical → Color r) :
    pairing (fun x => b x (u x)) v = pairing u (fun x => (b x).adjoint (v x)) := by
  apply congrArg cellIntegral
  funext x
  exact ((b x).adjoint_inner_right (u x) (v x)).symm

private theorem pairing_second {r : ℕ} {u v : Physical → Color r}
    (hu : SmoothPeriodic u) (hv : SmoothPeriodic v) (i j : Fin 4) :
    pairing (partialD i (partialD j u)) v = pairing u (partialD i (partialD j v)) := by
  rw [show partialD i (partialD j u) = partialD j (partialD i u) from
    funext (partialD_swap hu.1 i j),first_ibp (hu.partialD i) hv j,
    first_ibp hu (hv.partialD j) i,neg_neg]

private theorem pairing_principal {r : ℕ} {a : Physical → ℝ} {u v : Physical → Color r}
    (ha : SmoothPeriodic a) (hu : SmoothPeriodic u) (hv : SmoothPeriodic v) (i j : Fin 4) :
    pairing (fun x => a x • partialD i (partialD j u) x) v =
      pairing u (partialD i (partialD j (fun x => a x • v x))) := by
  rw [pairing_real_scalar,pairing_second hu (ha.smul hv)]

private theorem pairing_first_order {r : ℕ} {b : Physical → EndColor r}
    {u v : Physical → Color r} (hb : SmoothPeriodic b) (hu : SmoothPeriodic u)
    (hv : SmoothPeriodic v) (i : Fin 4) :
    pairing (fun x => b x (partialD i u x)) v =
      - pairing u (partialD i (fun x => (b x).adjoint (v x))) := by
  rw [pairing_adjoint,first_ibp hu (hb.adjoint.applyMap hv)]

run_cmd recordBoundary "SECOND_ORDER_GREEN_FORMULA_ON_THE_SAME_HAAR_CELL"

private theorem pairing_add_left {r : ℕ} {f g h : Physical → Color r}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    pairing (fun x => f x + g x) h = pairing f h + pairing g h := by
  unfold pairing
  simp_rw [inner_add_left]
  exact cellIntegral_add (hf.inner hh) (hg.inner hh)

private theorem pairing_add_right {r : ℕ} {f g h : Physical → Color r}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    pairing f (fun x => g x + h x) = pairing f g + pairing f h := by
  unfold pairing
  simp_rw [inner_add_right]
  exact cellIntegral_add (hf.inner hg) (hf.inner hh)

private theorem pairing_neg_left {r : ℕ} (f g : Physical → Color r) :
    pairing (fun x => -f x) g = -pairing f g := by
  unfold pairing
  simp_rw [inner_neg_left]
  exact cellIntegral_neg _

private theorem pairing_neg_right {r : ℕ} (f g : Physical → Color r) :
    pairing f (fun x => -g x) = -pairing f g := by
  unfold pairing
  simp_rw [inner_neg_right]
  exact cellIntegral_neg _

private theorem pairing_sum_left {r : ℕ} {ι : Type*} [Fintype ι] {f : ι → Physical → Color r}
    {g : Physical → Color r} (hf : ∀ i, Continuous (f i)) (hg : Continuous g) :
    pairing (fun x => ∑ i, f i x) g = ∑ i, pairing (f i) g := by
  unfold pairing
  simp_rw [sum_inner]
  exact cellIntegral_sum (fun i => (hf i).inner hg)

private theorem pairing_sum_right {r : ℕ} {ι : Type*} [Fintype ι] {f : Physical → Color r}
    {g : ι → Physical → Color r} (hf : Continuous f) (hg : ∀ i, Continuous (g i)) :
    pairing f (fun x => ∑ i, g i x) = ∑ i, pairing f (g i) := by
  unfold pairing
  simp_rw [inner_sum]
  exact cellIntegral_sum (fun i => hf.inner (hg i))

private def bodyOperator {r : ℕ} (a : Fin 4 → Fin 4 → Physical → ℝ)
    (b : Fin 4 → Physical → EndColor r) (c : Physical → EndColor r)
    (shift : ℝ) (u : Physical → Color r) (x : Physical) : Color r :=
  -(∑ i : Fin 4, partialD i (partialD i u) x) +
  (∑ i : Fin 4, ∑ j : Fin 4, a i j x • partialD i (partialD j u) x) +
  (∑ i : Fin 4, b i x (partialD i u x)) + c x (u x) + shift • u x

private def movedOperator {r : ℕ} (a : Fin 4 → Fin 4 → Physical → ℝ)
    (b : Fin 4 → Physical → EndColor r) (c : Physical → EndColor r)
    (shift : ℝ) (v : Physical → Color r) (x : Physical) : Color r :=
  -(∑ i : Fin 4, partialD i (partialD i v) x) +
  (∑ i : Fin 4, ∑ j : Fin 4, partialD i (partialD j (fun y => a i j y • v y)) x) +
  -(∑ i : Fin 4, partialD i (fun y => (b i y).adjoint (v y)) x) +
  (c x).adjoint (v x) + shift • v x

private def adjointFirst {r : ℕ} (a : Fin 4 → Fin 4 → Physical → ℝ)
    (b : Fin 4 → Physical → EndColor r) (j : Fin 4) (x : Physical) : EndColor r :=
  (∑ i : Fin 4, (partialD i (a i j) x + partialD i (a j i) x)) •
    ContinuousLinearMap.id ℝ (Color r) - (b j x).adjoint

private def adjointZero {r : ℕ} (a : Fin 4 → Fin 4 → Physical → ℝ)
    (b : Fin 4 → Physical → EndColor r) (c : Physical → EndColor r) (x : Physical) : EndColor r :=
  (∑ i : Fin 4, ∑ j : Fin 4, partialD i (partialD j (a i j)) x) •
    ContinuousLinearMap.id ℝ (Color r) -
    (∑ i : Fin 4, (partialD i (b i) x).adjoint) + (c x).adjoint

private theorem adjointFirst_smooth_periodic {r : ℕ}
    {a : Fin 4 → Fin 4 → Physical → ℝ} {b : Fin 4 → Physical → EndColor r}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hb : ∀ i, SmoothPeriodic (b i)) (j : Fin 4) :
    SmoothPeriodic (adjointFirst a b j) := by
  constructor
  · have h : ContDiff ℝ ∞ (fun x => ∑ i : Fin 4, (partialD i (a i j) x + partialD i (a j i) x)) :=
      ContDiff.sum fun i _ => ((ha i j).partialD i).1.add ((ha j i).partialD i).1
    exact (h.smul contDiff_const).sub (hb j).adjoint.1
  · intro n x
    have h (i j l : Fin 4) := ((ha i j).partialD l).2 n x
    simp only [adjointFirst,h,(hb j).2 n x]

private theorem adjointZero_smooth_periodic {r : ℕ}
    {a : Fin 4 → Fin 4 → Physical → ℝ} {b : Fin 4 → Physical → EndColor r}
    {c : Physical → EndColor r}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hb : ∀ i, SmoothPeriodic (b i)) (hc : SmoothPeriodic c) :
    SmoothPeriodic (adjointZero a b c) := by
  constructor
  · have hA : ContDiff ℝ ∞ (fun x => ∑ i : Fin 4, ∑ j : Fin 4, partialD i (partialD j (a i j)) x) :=
      ContDiff.sum fun i _ => ContDiff.sum fun j _ => (((ha i j).partialD j).partialD i).1
    have hB : ContDiff ℝ ∞ (fun x => ∑ i : Fin 4, (partialD i (b i) x).adjoint) :=
      ContDiff.sum fun i _ => ((hb i).partialD i).adjoint.1
    exact ((hA.smul contDiff_const).sub hB).add hc.adjoint.1
  · intro n x
    have hA (i j : Fin 4) := (((ha i j).partialD j).partialD i).2 n x
    have hB (i : Fin 4) := ((hb i).partialD i).2 n x
    simp only [adjointZero,hA,hB,hc.2 n x]

private theorem bodyOperator_continuous {r : ℕ}
    {a : Fin 4 → Fin 4 → Physical → ℝ} {b : Fin 4 → Physical → EndColor r}
    {c : Physical → EndColor r} {u : Physical → Color r} (shift : ℝ)
    (ha : ∀ i j, Continuous (a i j)) (hb : ∀ i, Continuous (b i))
    (hc : Continuous c) (hu : ContDiff ℝ ∞ u) : Continuous (bodyOperator a b c shift u) := by
  have hD (i : Fin 4) := (partialD_smooth i hu).continuous
  have hDD (i j : Fin 4) := (partialD_smooth i (partialD_smooth j hu)).continuous
  have hLap : Continuous (fun x => ∑ i : Fin 4, partialD i (partialD i u) x) :=
    continuous_finsetSum _ (fun i _ => hDD i i)
  have hPrincipal : Continuous (fun x => ∑ i : Fin 4, ∑ j : Fin 4, a i j x • partialD i (partialD j u) x) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => (ha i j).smul (hDD i j)))
  have hLower : Continuous (fun x => ∑ i : Fin 4, b i x (partialD i u x)) :=
    continuous_finsetSum _ (fun i _ => (hb i).clm_apply (hD i))
  exact (((hLap.neg.add hPrincipal).add hLower).add (hc.clm_apply hu.continuous)).add
    (hu.continuous.const_smul shift)

private theorem pairing_five_left {r : ℕ} {f g h k l v : Physical → Color r}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k)
    (hl : Continuous l) (hv : Continuous v) :
    pairing (fun x => f x + g x + h x + k x + l x) v =
      pairing f v + pairing g v + pairing h v + pairing k v + pairing l v := by
  have h4 : pairing (fun x => f x + g x + h x + k x + l x) v =
      pairing (fun x => f x + g x + h x + k x) v + pairing l v :=
    pairing_add_left (((hf.add hg).add hh).add hk) hl hv
  have h3 : pairing (fun x => f x + g x + h x + k x) v =
      pairing (fun x => f x + g x + h x) v + pairing k v :=
    pairing_add_left ((hf.add hg).add hh) hk hv
  have h2 : pairing (fun x => f x + g x + h x) v =
      pairing (fun x => f x + g x) v + pairing h v :=
    pairing_add_left (hf.add hg) hh hv
  rw [h4,h3,h2,pairing_add_left hf hg hv]

private theorem pairing_five_right {r : ℕ} {u f g h k l : Physical → Color r}
    (hu : Continuous u) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hk : Continuous k) (hl : Continuous l) :
    pairing u (fun x => f x + g x + h x + k x + l x) =
      pairing u f + pairing u g + pairing u h + pairing u k + pairing u l := by
  have h4 : pairing u (fun x => f x + g x + h x + k x + l x) =
      pairing u (fun x => f x + g x + h x + k x) + pairing u l :=
    pairing_add_right hu (((hf.add hg).add hh).add hk) hl
  have h3 : pairing u (fun x => f x + g x + h x + k x) =
      pairing u (fun x => f x + g x + h x) + pairing u k :=
    pairing_add_right hu ((hf.add hg).add hh) hk
  have h2 : pairing u (fun x => f x + g x + h x) =
      pairing u (fun x => f x + g x) + pairing u h :=
    pairing_add_right hu (hf.add hg) hh
  rw [h4,h3,h2,pairing_add_right hu hf hg]

private theorem periodic_pairing_under_moved_operator {r : ℕ}
    {a : Fin 4 → Fin 4 → Physical → ℝ} {b : Fin 4 → Physical → EndColor r}
    {c : Physical → EndColor r} {u v : Physical → Color r} (shift : ℝ)
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hb : ∀ i, SmoothPeriodic (b i)) (hc : SmoothPeriodic c)
    (hu : SmoothPeriodic u) (hv : SmoothPeriodic v) :
    pairing (bodyOperator a b c shift u) v = pairing u (movedOperator a b c shift v) := by
  have hu0 := hu.1.continuous
  have hv0 := hv.1.continuous
  have hU2 (i j : Fin 4) := (((hu.partialD j).partialD i).1).continuous
  have hV2 (i j : Fin 4) := (((hv.partialD j).partialD i).1).continuous
  have hA (i j : Fin 4) := ((ha i j).smul ((hu.partialD j).partialD i)).1.continuous
  have hAMoved (i j : Fin 4) := ((((ha i j).smul hv).partialD j).partialD i).1.continuous
  have hB (i : Fin 4) := ((hb i).applyMap (hu.partialD i)).1.continuous
  have hBMoved (i : Fin 4) := (((hb i).adjoint.applyMap hv).partialD i).1.continuous
  have hC := (hc.applyMap hu).1.continuous
  have hCMoved := (hc.adjoint.applyMap hv).1.continuous
  have hShiftU : Continuous (fun x => shift • u x) := hu0.const_smul shift
  have hShiftV : Continuous (fun x => shift • v x) := hv0.const_smul shift
  have hLapU : Continuous (fun x => ∑ i : Fin 4, partialD i (partialD i u) x) :=
    continuous_finsetSum _ (fun i _ => hU2 i i)
  have hLapV : Continuous (fun x => ∑ i : Fin 4, partialD i (partialD i v) x) :=
    continuous_finsetSum _ (fun i _ => hV2 i i)
  have hAs (i : Fin 4) : Continuous (fun x => ∑ j : Fin 4, a i j x • partialD i (partialD j u) x) :=
    continuous_finsetSum _ (fun j _ => hA i j)
  have hAMoveds (i : Fin 4) :
      Continuous (fun x => ∑ j : Fin 4, partialD i (partialD j (fun y => a i j y • v y)) x) :=
    continuous_finsetSum _ (fun j _ => hAMoved i j)
  have hAsSum := continuous_finsetSum (Finset.univ : Finset (Fin 4)) (fun i _ => hAs i)
  have hAMovedsSum := continuous_finsetSum (Finset.univ : Finset (Fin 4)) (fun i _ => hAMoveds i)
  have hBs := continuous_finsetSum (Finset.univ : Finset (Fin 4)) (fun i _ => hB i)
  have hBMoveds := continuous_finsetSum (Finset.univ : Finset (Fin 4)) (fun i _ => hBMoved i)
  have hExpandU : pairing (bodyOperator a b c shift u) v =
      pairing (fun x => -(∑ i : Fin 4, partialD i (partialD i u) x)) v +
      pairing (fun x => ∑ i : Fin 4, ∑ j : Fin 4, a i j x • partialD i (partialD j u) x) v +
      pairing (fun x => ∑ i : Fin 4, b i x (partialD i u x)) v +
      pairing (fun x => c x (u x)) v + pairing (fun x => shift • u x) v :=
    pairing_five_left hLapU.neg hAsSum hBs hC hShiftU hv0
  have hExpandV : pairing u (movedOperator a b c shift v) =
      pairing u (fun x => -(∑ i : Fin 4, partialD i (partialD i v) x)) +
      pairing u (fun x => ∑ i : Fin 4, ∑ j : Fin 4,
        partialD i (partialD j (fun y => a i j y • v y)) x) +
      pairing u (fun x => -(∑ i : Fin 4, partialD i (fun y => (b i y).adjoint (v y)) x)) +
      pairing u (fun x => (c x).adjoint (v x)) + pairing u (fun x => shift • v x) :=
    pairing_five_right hu0 hLapV.neg hAMovedsSum hBMoveds.neg hCMoved hShiftV
  rw [hExpandU,hExpandV]
  simp only [pairing_neg_left,pairing_neg_right]
  rw [pairing_sum_left (fun i => hU2 i i) hv0,pairing_sum_left hAs hv0,
    pairing_sum_left hB hv0,pairing_sum_right hu0 (fun i => hV2 i i),
    pairing_sum_right hu0 hAMoveds,pairing_sum_right hu0 hBMoved]
  have hL (i : Fin 4) :
      pairing (fun x => ∑ j : Fin 4, a i j x • partialD i (partialD j u) x) v =
      ∑ j : Fin 4, pairing (fun x => a i j x • partialD i (partialD j u) x) v :=
    pairing_sum_left (hA i) hv0
  have hR (i : Fin 4) :
      pairing u (fun x => ∑ j : Fin 4, partialD i (partialD j (fun y => a i j y • v y)) x) =
      ∑ j : Fin 4, pairing u (partialD i (partialD j (fun y => a i j y • v y))) :=
    pairing_sum_right hu0 (hAMoved i)
  have hMoveA (i j : Fin 4) := pairing_principal (ha i j) hu hv i j
  have hMoveB (i : Fin 4) := pairing_first_order (hb i) hu hv i
  simp_rw [hL,hR,pairing_second hu hv,hMoveA,hMoveB]
  rw [pairing_adjoint c u v,pairing_real_scalar (fun _ => shift) u v,Finset.sum_neg_distrib]

private theorem moved_operator_is_actual_adjoint {r : ℕ}
    {a : Fin 4 → Fin 4 → Physical → ℝ} {b : Fin 4 → Physical → EndColor r}
    {c : Physical → EndColor r} {v : Physical → Color r}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hb : ∀ i, SmoothPeriodic (b i))
    (hv : ContDiff ℝ ∞ v) (shift : ℝ) :
    movedOperator a b c shift v = bodyOperator a (adjointFirst a b) (adjointZero a b c) shift v := by
  funext x
  have hSwap :
      (∑ i : Fin 4, ∑ j : Fin 4, partialD i (a i j) x • partialD j v x) =
      ∑ j : Fin 4, ∑ i : Fin 4, partialD i (a i j) x • partialD j v x := Finset.sum_comm
  have hPrincipal :
      (∑ i : Fin 4, ∑ j : Fin 4, partialD i (partialD j (fun y => a i j y • v y)) x) =
      (∑ i : Fin 4, ∑ j : Fin 4, a i j x • partialD i (partialD j v) x) +
      (∑ j : Fin 4, (∑ i : Fin 4, (partialD i (a i j) x + partialD i (a j i) x)) • partialD j v x) +
      (∑ i : Fin 4, ∑ j : Fin 4, partialD i (partialD j (a i j)) x) • v x := by
    have h (i j : Fin 4) := partialD_second_smul (ha i j).1 hv i j x
    simp only [h,Finset.sum_smul,add_smul,Finset.sum_add_distrib,hSwap]
    abel
  have hLower :
      (∑ i : Fin 4, partialD i (fun y => (b i y).adjoint (v y)) x) =
      (∑ i : Fin 4, (b i x).adjoint (partialD i v x)) +
      (∑ i : Fin 4, (partialD i (b i) x).adjoint) (v x) := by
    have h (i : Fin 4) := partialD_adjoint_apply (hb i) hv i x
    simp only [h,Finset.sum_add_distrib,_root_.sum_apply]
  have hFirst :
      (∑ j : Fin 4, adjointFirst a b j x (partialD j v x)) =
      (∑ j : Fin 4, (∑ i : Fin 4, (partialD i (a i j) x + partialD i (a j i) x)) • partialD j v x) -
      (∑ j : Fin 4, (b j x).adjoint (partialD j v x)) := by
    simp only [adjointFirst,_root_.sub_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
      Finset.sum_sub_distrib]
  unfold movedOperator bodyOperator
  rw [hPrincipal,hLower,hFirst]
  simp only [adjointZero,_root_.add_apply,_root_.sub_apply,_root_.smul_apply,ContinuousLinearMap.id_apply]
  abel

run_cmd recordBoundary "ACTUAL_ADJOINT_COEFFICIENTS_AND_SIGNED_GREEN_PAIRING"

theorem the_actual_periodic_scalar_operator_and_formal_adjoint_have_the_same_second_order_coefficients :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let EndC := C →L[ℝ] C;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndC) (c : E → EndC),
    (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
    (∀ (n : Fin 4 → ℤ) x, (∀ i j, a i j (x+lattice n) = a i j x) ∧
      (∀ i, b i (x+lattice n) = b i x) ∧ c (x+lattice n) = c x) →
    let I := ContinuousLinearMap.id ℝ C;
    let bstar := fun (j : Fin 4) (x : E) =>
      ((∑ i : Fin 4, (fderiv ℝ (a i j) x (d i) + fderiv ℝ (a j i) x (d i))) • I) -
        (b j x).adjoint;
    let cstar := fun x : E =>
      ((∑ i : Fin 4, ∑ j : Fin 4, fderiv ℝ (fun y => fderiv ℝ (a i j) y (d j)) x (d i)) • I) -
        (∑ i : Fin 4, (fderiv ℝ (b i) x (d i)).adjoint) + (c x).adjoint;
    let P := fun (B : Fin 4 → E → EndC) (Z : E → EndC)
        (lambdaShift : ℝ) (u : E → C) (x : E) =>
      -(∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ u y (d i)) x (d i)) +
      (∑ i : Fin 4, ∑ j : Fin 4,
        (a i j x) • fderiv ℝ (fun y => fderiv ℝ u y (d j)) x (d i)) +
      (∑ i : Fin 4, B i x (fderiv ℝ u x (d i))) + Z x (u x) + lambdaShift • u x;
    (∀ j, ContDiff ℝ ∞ (bstar j)) ∧ ContDiff ℝ ∞ cstar ∧
    (∀ (n : Fin 4 → ℤ) x, (∀ j, bstar j (x+lattice n) = bstar j x) ∧
      cstar (x+lattice n) = cstar x) ∧
    (∃ M : ℝ, 0 ≤ M ∧ (∀ j x, ‖bstar j x‖ ≤ M) ∧ (∀ x, ‖cstar x‖ ≤ M)) ∧
    ∀ (lambdaShift : ℝ) (u v : E → C),
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      (∀ (n : Fin 4 → ℤ) x, u (x+lattice n) = u x) →
      (∀ (n : Fin 4 → ℤ) x, v (x+lattice n) = v x) →
      Integrable (fun z : A => inner ℝ (P b c lambdaShift u (physRead z)) (v (physRead z))) μ ∧
      Integrable (fun z : A => inner ℝ (u (physRead z)) (P bstar cstar lambdaShift v (physRead z))) μ ∧
      (∫ z : A, inner ℝ (P b c lambdaShift u (physRead z)) (v (physRead z)) ∂μ) =
        (∫ z : A, inner ℝ (u (physRead z)) (P bstar cstar lambdaShift v (physRead z)) ∂μ)
:= by
  intro r E C EndC d period lattice A μ physRead a b c ha hb hc hPeriodic I bstar cstar P
  have hA (i j : Fin 4) : SmoothPeriodic (a i j) :=
    ⟨ha i j,fun n x => (hPeriodic n x).1 i j⟩
  have hB (i : Fin 4) : SmoothPeriodic (b i) :=
    ⟨hb i,fun n x => (hPeriodic n x).2.1 i⟩
  have hC : SmoothPeriodic c := ⟨hc,fun n x => (hPeriodic n x).2.2⟩
  have hStarB (j : Fin 4) : SmoothPeriodic (bstar j) := adjointFirst_smooth_periodic hA hB j
  have hStarC : SmoothPeriodic cstar := adjointZero_smooth_periodic hA hB hC
  refine ⟨fun j => (hStarB j).1,hStarC.1,
    fun n x => ⟨fun j => (hStarB j).2 n x,hStarC.2 n x⟩,?_,?_⟩
  · choose MB hMB hBBound using
      fun j : Fin 4 => bounded_periodic (bstar j) (hStarB j).1.continuous (hStarB j).2
    obtain ⟨MC,hMC,hCBound⟩ := bounded_periodic cstar hStarC.1.continuous hStarC.2
    have hSum : 0 ≤ ∑ j : Fin 4, MB j := Finset.sum_nonneg (fun j _ => hMB j)
    refine ⟨(∑ j : Fin 4, MB j) + MC,add_nonneg hSum hMC,?_,?_⟩
    · intro j x
      have hSingle := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hMB i)
        (Finset.mem_univ j)
      exact (hBBound j x).trans (hSingle.trans (by linarith))
    · intro x
      exact (hCBound x).trans (by linarith)
  · intro shift u v hu hv hpu hpv
    have hU : SmoothPeriodic u := ⟨hu,hpu⟩
    have hV : SmoothPeriodic v := ⟨hv,hpv⟩
    have hBodyU : Continuous (bodyOperator a b c shift u) :=
      bodyOperator_continuous shift (fun i j => (ha i j).continuous) (fun i => (hb i).continuous)
        hc.continuous hu
    have hBodyV : Continuous (bodyOperator a bstar cstar shift v) :=
      bodyOperator_continuous shift (fun i j => (ha i j).continuous) (fun j => (hStarB j).1.continuous)
        hStarC.1.continuous hv
    refine ⟨cell_integrable _ (hBodyU.inner hv.continuous),
      cell_integrable _ (hu.continuous.inner hBodyV),?_⟩
    change pairing (bodyOperator a b c shift u) v =
      pairing u (bodyOperator a (adjointFirst a b) (adjointZero a b c) shift v)
    rw [periodic_pairing_under_moved_operator shift hA hB hC hU hV,
      moved_operator_is_actual_adjoint hA hB hv shift]

run_cmd recordBoundary "ACTUAL_PERIODIC_FORMAL_ADJOINT_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart
