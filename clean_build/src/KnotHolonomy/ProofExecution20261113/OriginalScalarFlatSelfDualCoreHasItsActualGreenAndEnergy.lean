import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndHasItsActualTailEnergy
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Set MeasureTheory
open scoped _root_.Topology BigOperators ContDiff
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarFlatSelfDualCoreHasItsActualGreenAndEnergy

def ExpectedWholeB2288 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4);
  let e := EuclideanSpace.basisFun (Fin 4) ℝ;
  let derivIn := fun (f : E → ℝ) (j : Fin 4) (x : E) => fderiv ℝ f x (e j);
  ∀ (β : Fin 4 → Fin 4 → E → ℝ) (v : Fin 4 → E → ℝ),
    (∀ i j, ContDiff ℝ ∞ (β i j)) →
    (∀ i j, HasCompactSupport (β i j)) →
    (∀ i, ContDiff ℝ ∞ (v i)) →
    (∀ i, HasCompactSupport (v i)) →
    (∀ x i j, β j i x = -β i j x) →
    (∀ x i, β (pairFirst i) (pairSecond i) x =
      β (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i)) x) →
    let δ := fun i x => -(∑ j : Fin 4, derivIn (β j i) j x);
    let dv := fun i j x => derivIn (v j) i x - derivIn (v i) j x;
    let pairOne := fun x => ∑ i : Fin 4, v i x * δ i x;
    let pairTwo := fun x => ∑ i : Fin 6,
      β (pairFirst i) (pairSecond i) x * dv (pairFirst i) (pairSecond i) x;
    let δEnergy := fun x => ∑ i : Fin 4, (δ i x) ^ 2;
    let jetEnergy := fun x => ∑ j : Fin 4, ∑ i : Fin 6,
      (derivIn (β (pairFirst i) (pairSecond i)) j x) ^ 2;
    Integrable pairOne ∧ Integrable pairTwo ∧
    Integrable δEnergy ∧ Integrable jetEnergy ∧
    (∫ x, pairOne x) = (∫ x, pairTwo x) ∧
    2 * (∫ x, δEnergy x) = ∫ x, jetEnergy x


set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

private abbrev Cell := EuclideanSpace ℝ (Fin 4)

private noncomputable def cellPartial (f : Cell → ℝ) (j : Fin 4) (x : Cell) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j)

private def CellTest (f : Cell → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

private theorem CellTest.add {f g : Cell → ℝ} (hf : CellTest f) (hg : CellTest g) :
    CellTest (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

private theorem CellTest.sub {f g : Cell → ℝ} (hf : CellTest f) (hg : CellTest g) :
    CellTest (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

private theorem CellTest.neg {f : Cell → ℝ} (hf : CellTest f) :
    CellTest (fun x => -f x) :=
  ⟨hf.1.neg, hf.2.neg⟩

private theorem CellTest.mul {f g : Cell → ℝ} (hf : CellTest f) (hg : CellTest g) :
    CellTest (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, hf.2.mul_right⟩

private theorem CellTest.sq {f : Cell → ℝ} (hf : CellTest f) :
    CellTest (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

private theorem CellTest.sum {ι : Type} (s : Finset ι) {f : ι → Cell → ℝ}
    (h : ∀ i ∈ s, CellTest (f i)) : CellTest (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun _ : Cell => (0 : ℝ)) = (0 : Cell → ℝ) := rfl
    simp only [Finset.sum_empty, hzero]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | @insert i s hi ih =>
    rw [show (fun x => ∑ j ∈ insert i s, f j x) =
        (fun x => f i x + ∑ j ∈ s, f j x) from funext fun x => Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem CellTest.cellPartial {f : Cell → ℝ} (hf : CellTest f) (j : Fin 4) :
    CellTest (cellPartial f j) := by
  refine ⟨?_, hf.2.fderiv_apply ℝ (EuclideanSpace.basisFun (Fin 4) ℝ j)⟩
  exact (hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem CellTest.integrable {f : Cell → ℝ} (hf : CellTest f) : Integrable f :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

private theorem integral_cell_partial {f g : Cell → ℝ} (hf : CellTest f) (hg : CellTest g)
    (j : Fin 4) :
    (∫ x, f x * cellPartial g j x) = -∫ x, cellPartial f j x * g x := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := EuclideanSpace.basisFun (Fin 4) ℝ j)
  · exact ((hf.cellPartial j).mul hg).integrable
  · exact (hf.mul (hg.cellPartial j)).integrable
  · exact (hf.mul hg).integrable
  · exact fun x _ => (hf.1.differentiable (by simp)) x
  · exact fun x _ => (hg.1.differentiable (by simp)) x

private theorem partial_twice {f : Cell → ℝ} (hf : CellTest f) (i j : Fin 4) (x : Cell) :
    cellPartial (cellPartial f j) i x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  let ev : (Cell →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 4) ℝ j)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h := (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact congrArg (fun T : Cell →L[ℝ] ℝ => T (EuclideanSpace.basisFun (Fin 4) ℝ i)) h

private theorem partial_comm {f : Cell → ℝ} (hf : CellTest f) (i j : Fin 4) (x : Cell) :
    cellPartial (cellPartial f j) i x = cellPartial (cellPartial f i) j x := by
  rw [partial_twice hf, partial_twice hf]
  exact (hf.1.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem integral_partial_exchange {f g : Cell → ℝ} (hf : CellTest f) (hg : CellTest g)
    (i j : Fin 4) :
    (∫ x, cellPartial f i x * cellPartial g j x) = ∫ x, cellPartial f j x * cellPartial g i x := by
  calc
    (∫ x, cellPartial f i x * cellPartial g j x) =
        -∫ x, cellPartial (cellPartial f i) j x * g x :=
      integral_cell_partial (hf.cellPartial i) hg j
    _ = -∫ x, cellPartial (cellPartial f j) i x * g x := by
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        congrArg (fun z : ℝ => z * g x) (partial_comm hf j i x))
    _ = ∫ x, cellPartial f j x * cellPartial g i x :=
      (integral_cell_partial (hf.cellPartial j) hg i).symm

private def exchangeDifference (f g : Cell → ℝ) (i j : Fin 4) (x : Cell) : ℝ :=
  cellPartial f i x * cellPartial g j x - cellPartial f j x * cellPartial g i x

private theorem exchangeDifference_test {f g : Cell → ℝ} (hf : CellTest f) (hg : CellTest g)
    (i j : Fin 4) : CellTest (exchangeDifference f g i j) :=
  ((hf.cellPartial i).mul (hg.cellPartial j)).sub ((hf.cellPartial j).mul (hg.cellPartial i))

private theorem integral_exchangeDifference {f g : Cell → ℝ} (hf : CellTest f)
    (hg : CellTest g) (i j : Fin 4) : (∫ x, exchangeDifference f g i j x) = 0 := by
  unfold exchangeDifference
  rw [integral_sub ((hf.cellPartial i).mul (hg.cellPartial j)).integrable
    ((hf.cellPartial j).mul (hg.cellPartial i)).integrable, integral_partial_exchange hf hg i j, sub_self]

private def spatialJet (a : Fin 3 → Cell → ℝ) (j i : Fin 3) (x : Cell) : ℝ :=
  cellPartial (a i) j.succ x

private def spatialCurl (a : Fin 3 → Cell → ℝ) (i : Fin 3) (x : Cell) : ℝ :=
  ![spatialJet a 1 2 x - spatialJet a 2 1 x,
    spatialJet a 2 0 x - spatialJet a 0 2 x,
    spatialJet a 0 1 x - spatialJet a 1 0 x] i

private def spatialDiv (a : Fin 3 → Cell → ℝ) (x : Cell) : ℝ :=
  -(∑ i : Fin 3, spatialJet a i i x)

private theorem spatialCurl_test {a : Fin 3 → Cell → ℝ} (ha : ∀ i, CellTest (a i))
    (i : Fin 3) : CellTest (spatialCurl a i) := by
  fin_cases i
  · exact ((ha 2).cellPartial 2).sub ((ha 1).cellPartial 3)
  · exact ((ha 0).cellPartial 3).sub ((ha 2).cellPartial 1)
  · exact ((ha 1).cellPartial 1).sub ((ha 0).cellPartial 2)

private theorem spatialDiv_test {a : Fin 3 → Cell → ℝ} (ha : ∀ i, CellTest (a i)) :
    CellTest (spatialDiv a) :=
  (CellTest.sum Finset.univ (fun i _ => (ha i).cellPartial i.succ)).neg

private theorem integrated_time_curl {a : Fin 3 → Cell → ℝ} (ha : ∀ i, CellTest (a i)) :
    (∫ x, ∑ i : Fin 3, cellPartial (a i) 0 x * spatialCurl a i x) = 0 := by
  let p := exchangeDifference (a 0) (a 2) 0 2
  let q := exchangeDifference (a 1) (a 0) 0 3
  let r := exchangeDifference (a 2) (a 1) 0 1
  have hp : CellTest p := exchangeDifference_test (ha _) (ha _) _ _
  have hq : CellTest q := exchangeDifference_test (ha _) (ha _) _ _
  have hr : CellTest r := exchangeDifference_test (ha _) (ha _) _ _
  have rows (x : Cell) :
      (∑ i : Fin 3, cellPartial (a i) 0 x * spatialCurl a i x) = (p x + q x) + r x := by
    rw [Fin.sum_univ_three]
    change cellPartial (a 0) 0 x * (cellPartial (a 2) 2 x - cellPartial (a 1) 3 x) +
        cellPartial (a 1) 0 x * (cellPartial (a 0) 3 x - cellPartial (a 2) 1 x) +
        cellPartial (a 2) 0 x * (cellPartial (a 1) 1 x - cellPartial (a 0) 2 x) = _
    dsimp only [p, q, r, exchangeDifference]
    ring
  simp_rw [rows]
  rw [integral_add (hp.add hq).integrable hr.integrable, integral_add hp.integrable hq.integrable]
  have hp0 : (∫ x, p x) = 0 := integral_exchangeDifference (ha _) (ha _) _ _
  have hq0 : (∫ x, q x) = 0 := integral_exchangeDifference (ha _) (ha _) _ _
  have hr0 : (∫ x, r x) = 0 := integral_exchangeDifference (ha _) (ha _) _ _
  simp only [hp0, hq0, hr0, add_zero]

private theorem integrated_curl_div {a : Fin 3 → Cell → ℝ} (ha : ∀ i, CellTest (a i)) :
    (∫ x, (∑ i : Fin 3, (spatialCurl a i x)^2) + (spatialDiv a x)^2) =
      ∫ x, ∑ j : Fin 3, ∑ i : Fin 3, (spatialJet a j i x)^2 := by
  let p := exchangeDifference (a 0) (a 1) 1 2
  let q := exchangeDifference (a 0) (a 2) 1 3
  let r := exchangeDifference (a 1) (a 2) 2 3
  let grad := fun x => ∑ j : Fin 3, ∑ i : Fin 3, (spatialJet a j i x)^2
  have hp : CellTest p := exchangeDifference_test (ha _) (ha _) _ _
  have hq : CellTest q := exchangeDifference_test (ha _) (ha _) _ _
  have hr : CellTest r := exchangeDifference_test (ha _) (ha _) _ _
  have hgrad : CellTest grad :=
    CellTest.sum Finset.univ (fun j _ =>
      CellTest.sum Finset.univ (fun i _ => ((ha i).cellPartial j.succ).sq))
  have rows (x : Cell) :
      (∑ i : Fin 3, (spatialCurl a i x)^2) + (spatialDiv a x)^2 =
        grad x + 2 * ((p x + q x) + r x) := by
    simp only [spatialDiv, grad, Fin.sum_univ_three]
    change (cellPartial (a 2) 2 x - cellPartial (a 1) 3 x)^2 +
        (cellPartial (a 0) 3 x - cellPartial (a 2) 1 x)^2 +
        (cellPartial (a 1) 1 x - cellPartial (a 0) 2 x)^2 +
        (-(cellPartial (a 0) 1 x + cellPartial (a 1) 2 x + cellPartial (a 2) 3 x))^2 = _
    dsimp only [p, q, r, exchangeDifference, spatialJet]
    simp only [show (0 : Fin 3).succ = 1 by rfl, show (1 : Fin 3).succ = 2 by rfl,
      show (2 : Fin 3).succ = 3 by rfl]
    ring
  simp_rw [rows]
  rw [integral_add hgrad.integrable (((hp.add hq).add hr).integrable.const_mul 2),
    integral_const_mul, integral_add (hp.add hq).integrable hr.integrable,
    integral_add hp.integrable hq.integrable]
  have hp0 : (∫ x, p x) = 0 := integral_exchangeDifference (ha _) (ha _) _ _
  have hq0 : (∫ x, q x) = 0 := integral_exchangeDifference (ha _) (ha _) _ _
  have hr0 : (∫ x, r x) = 0 := integral_exchangeDifference (ha _) (ha _) _ _
  simp only [hp0, hq0, hr0, add_zero, mul_zero, grad]

private theorem integrated_product_energy {a : Fin 3 → Cell → ℝ} (ha : ∀ i, CellTest (a i)) :
    (∫ x, (∑ i : Fin 3, (cellPartial (a i) 0 x - spatialCurl a i x)^2) + (spatialDiv a x)^2) =
      ∫ x, ∑ j : Fin 4, ∑ i : Fin 3, (cellPartial (a i) j x)^2 := by
  let t := fun x => ∑ i : Fin 3, (cellPartial (a i) 0 x)^2
  let s := fun x => (∑ i : Fin 3, (spatialCurl a i x)^2) + (spatialDiv a x)^2
  let cross := fun x => ∑ i : Fin 3, cellPartial (a i) 0 x * spatialCurl a i x
  let grad := fun x => ∑ j : Fin 3, ∑ i : Fin 3, (spatialJet a j i x)^2
  have ht : CellTest t := CellTest.sum Finset.univ (fun i _ => ((ha i).cellPartial 0).sq)
  have hs : CellTest s := (CellTest.sum Finset.univ (fun i _ => (spatialCurl_test ha i).sq)).add
    (spatialDiv_test ha).sq
  have hcross : CellTest cross :=
    CellTest.sum Finset.univ (fun i _ => ((ha i).cellPartial 0).mul (spatialCurl_test ha i))
  have hgrad : CellTest grad := CellTest.sum Finset.univ (fun j _ =>
    CellTest.sum Finset.univ (fun i _ => ((ha i).cellPartial j.succ).sq))
  have rows (x : Cell) :
      (∑ i : Fin 3, (cellPartial (a i) 0 x - spatialCurl a i x)^2) + (spatialDiv a x)^2 =
        t x + s x - 2 * cross x := by
    simp only [t, s, cross, Fin.sum_univ_three]
    ring
  have merged (x : Cell) :
      (∑ j : Fin 4, ∑ i : Fin 3, (cellPartial (a i) j x)^2) = t x + grad x := by
    rw [Fin.sum_univ_succ]
    rfl
  simp_rw [rows, merged]
  rw [integral_sub (ht.add hs).integrable (hcross.integrable.const_mul 2),
    integral_const_mul, show (∫ x, cross x) = 0 from integrated_time_curl ha,
    mul_zero, sub_zero, integral_add ht.integrable hs.integrable,
    integral_add ht.integrable hgrad.integrable]
  exact congrArg (fun z : ℝ => (∫ x, t x) + z) (integrated_curl_div ha)

private theorem signed_pair_sum (B A : Fin 4 → Fin 4 → ℝ)
    (skew : ∀ i j, B j i = -B i j) :
    (∑ p : Fin 6, B (pairFirst p) (pairSecond p) *
      (A (pairFirst p) (pairSecond p) - A (pairSecond p) (pairFirst p))) =
      ∑ i : Fin 4, ∑ j : Fin 4, B i j * A i j := by
  have diag (i : Fin 4) : B i i = 0 := by linarith [skew i i]
  simp only [Fin.sum_univ_six, Fin.sum_univ_four]
  change B 0 1 * (A 0 1 - A 1 0) + B 0 2 * (A 0 2 - A 2 0) +
      B 0 3 * (A 0 3 - A 3 0) + B 2 3 * (A 2 3 - A 3 2) +
      B 3 1 * (A 3 1 - A 1 3) + B 1 2 * (A 1 2 - A 2 1) = _
  rw [diag 0, diag 1, diag 2, diag 3, skew 0 1, skew 0 2, skew 0 3,
    skew 2 3, skew 3 1, skew 1 2]
  ring

private theorem integrated_green {β : Fin 4 → Fin 4 → Cell → ℝ} {v : Fin 4 → Cell → ℝ}
    (hβ : ∀ i j, CellTest (β i j)) (hv : ∀ i, CellTest (v i))
    (skew : ∀ x i j, β j i x = -β i j x) :
    (∫ x, ∑ i : Fin 4, v i x * (-(∑ j : Fin 4, cellPartial (β j i) j x))) =
      ∫ x, ∑ p : Fin 6, β (pairFirst p) (pairSecond p) x *
        (cellPartial (v (pairSecond p)) (pairFirst p) x -
          cellPartial (v (pairFirst p)) (pairSecond p) x) := by
  let left := fun i j x => v i x * cellPartial (β j i) j x
  let right := fun j i x => β j i x * cellPartial (v i) j x
  have il (i j : Fin 4) : Integrable (left i j) :=
    ((hv i).mul ((hβ j i).cellPartial j)).integrable
  have ir (j i : Fin 4) : Integrable (right j i) :=
    ((hβ j i).mul ((hv i).cellPartial j)).integrable
  have terms (i j : Fin 4) : -(∫ x, left i j x) = ∫ x, right j i x := by
    have hibp := integral_cell_partial (hv i) (hβ j i) j
    change (∫ x, left i j x) = -∫ x, cellPartial (v i) j x * β j i x at hibp
    rw [hibp, neg_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have leftRows (x : Cell) :
      (∑ i : Fin 4, v i x * (-(∑ j : Fin 4, cellPartial (β j i) j x))) =
        -(∑ i : Fin 4, ∑ j : Fin 4, left i j x) := by
    simp only [left, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  have rightRows (x : Cell) :
      (∑ p : Fin 6, β (pairFirst p) (pairSecond p) x *
        (cellPartial (v (pairSecond p)) (pairFirst p) x -
          cellPartial (v (pairFirst p)) (pairSecond p) x)) =
        ∑ j : Fin 4, ∑ i : Fin 4, right j i x :=
    signed_pair_sum (fun j i => β j i x) (fun j i => cellPartial (v i) j x) (skew x)
  simp_rw [leftRows, rightRows, integral_neg]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => il i j)),
    integral_finsetSum Finset.univ (fun j _ =>
      integrable_finsetSum Finset.univ (fun i _ => ir j i))]
  have leftSum (i : Fin 4) : (∫ x, ∑ j : Fin 4, left i j x) = ∑ j : Fin 4, ∫ x, left i j x :=
    integral_finsetSum Finset.univ (fun j _ => il i j)
  have rightSum (j : Fin 4) : (∫ x, ∑ i : Fin 4, right j i x) = ∑ i : Fin 4, ∫ x, right j i x :=
    integral_finsetSum Finset.univ (fun i _ => ir j i)
  simp_rw [leftSum, rightSum, ← Finset.sum_neg_distrib, terms]
  exact Finset.sum_comm

open KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndHasItsActualTailEnergy
  (the_same_self_dual_product_jet_has_its_actual_codifferential_rows)

theorem the_original_scalar_flat_self_dual_core_has_its_actual_green_and_energy :
    ExpectedWholeB2288 := by
  intro β v smoothβ supportβ smoothv supportv skew selfDual
    δ dv pairOne pairTwo δEnergy jetEnergy
  have hβ (i j : Fin 4) : CellTest (β i j) := ⟨smoothβ i j, supportβ i j⟩
  have hv (i : Fin 4) : CellTest (v i) := ⟨smoothv i, supportv i⟩
  have hδ (i : Fin 4) : CellTest (δ i) :=
    (CellTest.sum Finset.univ (fun j _ => (hβ j i).cellPartial j)).neg
  have hdv (i j : Fin 4) : CellTest (dv i j) := ((hv j).cellPartial i).sub ((hv i).cellPartial j)
  have hJet (x : Cell) (k i j : Fin 4) :
      cellPartial (β j i) k x = -cellPartial (β i j) k x := by
    have h : β j i = -(β i j) := funext fun y => skew y i j
    unfold cellPartial
    simp only [h, fderiv_neg, neg_apply]
  have hJetSelf (x : Cell) (k : Fin 4) (i : Fin 6) :
      cellPartial (β (pairFirst i) (pairSecond i)) k x =
        cellPartial (β (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i))) k x :=
    congrArg (fun f : Cell → ℝ => cellPartial f k x) (funext fun y => selfDual y i)
  let a : Fin 3 → Cell → ℝ := fun i => β 0 i.succ
  have ha (i : Fin 3) : CellTest (a i) := hβ 0 i.succ
  have hCodiff (x : Cell) :
      δEnergy x =
        (∑ i : Fin 3, (cellPartial (a i) 0 x - spatialCurl a i x)^2) + (spatialDiv a x)^2 :=
    (the_same_self_dual_product_jet_has_its_actual_codifferential_rows
      (fun i j => β i j x) (fun k i j => cellPartial (β i j) k x)
      (skew x) (selfDual x) (hJet x) (hJetSelf x)).2.2.2
  have hRowEnergy (x : Cell) (j : Fin 4) :
      (∑ i : Fin 6, (cellPartial (β (pairFirst i) (pairSecond i)) j x)^2) =
        2 * (∑ i : Fin 3, (cellPartial (a i) j x)^2) :=
    (the_same_self_dual_product_jet_has_its_actual_codifferential_rows
      (fun i k => cellPartial (β i k) j x) (fun k i l => cellPartial (β i l) k x)
      (hJet x j) (hJetSelf x j) (hJet x) (hJetSelf x)).2.2.1
  have hJetEnergy (x : Cell) :
      jetEnergy x = 2 * (∑ j : Fin 4, ∑ i : Fin 3, (cellPartial (a i) j x)^2) := by
    change (∑ j : Fin 4, ∑ i : Fin 6, (cellPartial (β (pairFirst i) (pairSecond i)) j x)^2) = _
    simp_rw [hRowEnergy]
    exact (Finset.mul_sum _ _ _).symm
  refine ⟨(CellTest.sum Finset.univ (fun i _ => (hv i).mul (hδ i))).integrable,
    (CellTest.sum Finset.univ (fun i _ =>
      (hβ (pairFirst i) (pairSecond i)).mul (hdv (pairFirst i) (pairSecond i)))).integrable,
    (CellTest.sum Finset.univ (fun i _ => (hδ i).sq)).integrable,
    (CellTest.sum Finset.univ (fun j _ => CellTest.sum Finset.univ (fun i _ =>
      ((hβ (pairFirst i) (pairSecond i)).cellPartial j).sq))).integrable,
    integrated_green hβ hv skew, ?_⟩
  simp_rw [hCodiff, hJetEnergy]
  rw [integral_const_mul, integrated_product_energy ha]



end KnotHolonomy.ProofExecution20261113.OriginalScalarFlatSelfDualCoreHasItsActualGreenAndEnergy
