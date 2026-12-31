import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
import KnotHolonomy.ProofExecution20261113.OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryGapIsFixedBeforeBothActualWeights
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import Mathlib.Tactic.FinCases
import KnotHolonomy.ProofExecution20261113.OriginalWeakScalarSlicesSupplyTheSameActualAngularAlternative
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion
open CovariantSobolev
open private bracketSlot bracketSlot_apply from
  KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
open private selectCFCSlot nativeBracketHasFixedCFCValue from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts

open private liftNullToSlices from
  KnotHolonomy.ProofExecution20261113.OriginalWeakScalarSlicesSupplyTheSameActualAngularAlternative
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal NNReal Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryAxisShiftDropsOutOfTheObservedScalarAndItsSlicePower

universe u

private abbrev Z (p n : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p n

theorem observed_scalar :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let _Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let _Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let _jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let _Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let _First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let b := ASDDomains.coefficientBasis;
  let coef := fun (V : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g q b (V q);
  ∀ (k l : ℕ) (j : Tensor 0) (A : X 0 k →L[ℝ] X 0 k) (L : X 0 k →L[ℝ] X 0 l),
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ x, ∀ᵐ q ∂μ,
      (A x).val 0 q = bracketSlot 0 0 (CF q (j q 0)) (x.val 0 q)) →
    (∀ x, ∀ᵐ q ∂μ, (L x).val 0 q = S.weight q • x.val 0 q) →
    ∃ K : ℝ, 0 < K ∧
      ∀ (x : X 0 k) (y : Tensor 0), WPhys 0 k x y →
        ∀ᵐ q ∂μ, ∀ r : ℝ,
          ‖(L (((-1/4:ℝ) • (A.comp A)) x)).val 0 q‖^2 ≤ K * ‖coef y q - r • coef j q‖^2 := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc Phys WPhys First
    CF b coef k l j A L hu hA hL
  let d := ASDDomains.coefficientDimension
  let C := bracketSlot 0 0
  let a := fun q : P => CF q (j q 0)
  let B := fun q => C (a q)
  have hB (q : P) (z : Z 0 0) : ‖B q z‖ ≤ ‖C‖ * ‖z‖ := by
    have h : ‖a q‖ = 1 := ((CF q).norm_map _).trans (hu q)
    have hm := C.le_opNorm (a q)
    rw [h,mul_one] at hm
    exact ((B q).le_opNorm z).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have hj (q : P) : B q (coef j q) = 0 := by
    have h0 : originalAdjointCommutator (E.Fiber q) (j q 0) (j q 0) = 0 := by
      apply Subtype.ext
      change (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)).comp (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)) -
        (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)).comp (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)) = 0
      exact sub_self _
    have hslot (α : Fin 0 → Fin 4) :
        selectCFCSlot d 0 0 α (coef j q) = a q := by
      have he : (fun i => metricFrame g q (α i)) = (0 : Fin 0 → Tan q) := Subsingleton.elim _ _
      apply PiLp.ext
      intro i
      change CF q (j q (fun t => metricFrame g q (α t))) i = CF q (j q 0) i
      rw [he]
    have hz : originalModelCFCCommutator d b (a q) (a q) = 0 := by
      have hc : CF q (originalAdjointCommutator (E.Fiber q) (j q 0) (j q 0)) =
          originalModelCFCCommutator d b (a q) (a q) :=
        nativeBracketHasFixedCFCValue E J d b q _ _
      rw [← hc,h0,map_zero]
    apply PiLp.ext
    intro i
    change bracketSlot 0 0 (a q) (coef j q) i = 0
    rw [bracketSlot_apply,hslot]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i.2) hz
  let axis : P → Z 0 0 := coef j
  have haxis (q : P) : B q (axis q) = 0 := hj q
  let κ : ℝ := (1 + ‖C‖^2)^2
  have hp (q : P) (z : Z 0 0) (r : ℝ) :
      ‖(-1/4:ℝ) • B q (B q z)‖^2 ≤ κ * ‖z - r • axis q‖^2 := by
    let v := z - r • axis q
    have he : B q v = B q z := by
      dsimp only [v]
      rw [map_sub,map_smul,haxis,smul_zero,sub_zero]
    rw [← he]
    have h1 : ‖(-1/4:ℝ) • B q (B q v)‖ ≤ (1 + ‖C‖^2) * ‖v‖ := by
      rw [norm_smul]
      calc
        _ ≤ ‖B q (B q v)‖ := mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
        _ ≤ ‖C‖ * ‖B q v‖ := hB _ _
        _ ≤ ‖C‖ * (‖C‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hB q v) (norm_nonneg C)
        _ ≤ _ := by
          rw [← mul_assoc,← sq]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ _)
  refine ⟨κ,by dsimp [κ]; positivity,?_⟩
  intro x y hxy
  let readY : P → Z 0 0 := coef y
  have hy : readY =ᵐ[μ] (fun q => S.weight q • x.val 0 q) := by
    let raw := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) y
    have he : raw = readY := by
      funext q
      apply PiLp.ext
      intro i
      change (1:ℝ) * coef y q i = coef y q i
      exact one_mul _
    rw [← he]
    exact hxy
  filter_upwards [hL (((-1/4:ℝ) • (A.comp A)) x),hA x,hA (A x),
    Lp.coeFn_smul (-1/4:ℝ) ((A (A x)).val 0),hy] with q h₁ h₂ h₃ h₄ h₅
  intro r
  have h : (L (((-1/4:ℝ) • (A.comp A)) x)).val 0 q = (-1/4:ℝ) • B q (B q (readY q)) := by
    rw [h₁,h₅]
    have hs : (((-1/4:ℝ) • (A.comp A)) x).val 0 q = (-1/4:ℝ) • (A (A x)).val 0 q := h₄
    rw [hs,h₃,h₂]
    change S.weight q • ((-1/4:ℝ) • B q (B q (x.val 0 q))) =
      (-1/4:ℝ) • B q (B q (S.weight q • x.val 0 q))
    rw [map_smul,map_smul,smul_comm]
  rw [h]
  exact hp q (readY q) r

private theorem slice_power.{v₁,v₂,v₃,v₄,v₅}
    {P : Type v₁} {X : Type v₂} {I : Type v₃} {F : Type v₄} {Z : Type v₅}
    [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace I]
    [NormedAddCommGroup F] [NormedAddCommGroup Z]
    (μ : Measure P) (m : Measure X) (l : Measure I) [SigmaFinite m] [SigmaFinite l]
    (R U : Set P) (τ : Set I) (c : X × I → P)
    (hc : Measurable c) (hv : Measure.map c (m.prod l) = μ.restrict R)
    (hR : MeasurableSet R) (hU : MeasurableSet U) (hu : U ⊆ R)
    (ht : ∀ x t, c (x,t) ∈ U ↔ t ∈ τ)
    (z : Lp Z 2 μ) (G : P → F) (w : P → ℝ → ℝ)
    (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hG : MemLp G 2 μ)
    (hz : ∀ᵐ p ∂μ, ∀ r, ‖z p‖^2 ≤ K * w p r)
    (hslice : ∀ᵐ t ∂l, t ∈ τ → MemLp (fun x => G (c (x,t))) 2 m →
      ∃ r, Integrable (fun x => w (c (x,t)) r) m ∧
        (∫ x, w (c (x,t)) r ∂m) ≤ C * (∫ x, ‖G (c (x,t))‖^2 ∂m)) :
    (∫ p, U.indicator (fun q => ‖z q‖^2) p ∂μ) ≤ (K * C) * ∫ p, ‖G p‖^2 ∂μ := by
  let f := U.indicator (fun p => ‖z p‖^2)
  let g := fun p => ‖G p‖^2
  have hf : Integrable f μ := (Lp.memLp z).norm.integrable_sq.indicator hU
  have hg : Integrable g μ := hG.norm.integrable_sq
  have hm (u : P → ℝ) (h : Integrable u μ) :
      Integrable u (Measure.map c (m.prod l)) := by rw [hv]; exact h.restrict
  have hmc (u : P → ℝ) (h : Integrable u μ) :
      Integrable (u ∘ c) (m.prod l) := (hm u h).comp_measurable hc
  have he (u : P → ℝ) (h : Integrable u μ) :
      (∫ p, u p ∂μ.restrict R) = ∫ t, ∫ x, u (c (x,t)) ∂m ∂l := by
    rw [← hv,integral_map hc.aemeasurable (hm u h).aestronglyMeasurable]
    exact integral_prod_symm (u ∘ c) (hmc u h)
  have hfR : (∫ p, f p ∂μ) = ∫ p, f p ∂μ.restrict R := by
    rw [← integral_indicator hR]
    refine integral_congr_ae (ae_of_all μ ?_)
    intro p
    by_cases h : p ∈ R
    · exact (indicator_of_mem h f).symm
    rw [indicator_of_notMem h]
    exact indicator_of_notMem (mt (@hu p) h) (fun q => ‖z q‖^2)
  have hgR : (∫ p, g p ∂μ.restrict R) ≤ ∫ p, g p ∂μ :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all μ fun _ => sq_nonneg _) hg
  have hGc : MemLp (G ∘ c) 2 (m.prod l) :=
    (show MemLp G 2 (Measure.map c (m.prod l)) from hv.symm ▸ hG.restrict R).comp_of_map
      hc.aemeasurable
  have hzs := liftNullToSlices μ m l R c hc hv
    (fun p => ∀ r, ‖z p‖^2 ≤ K * w p r) (ae_restrict_of_ae hz)
  change (∫ p, f p ∂μ) ≤ (K * C) * ∫ p, g p ∂μ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgR (mul_nonneg hK hC))
  rw [hfR,he f hf,he g hg,← integral_const_mul]
  apply integral_mono_ae (hmc f hf).integral_prod_right
    ((hmc g hg).integral_prod_right.const_mul (K * C))
  filter_upwards [hslice,hzs,hGc.aestronglyMeasurable.prodMk_right,
    (hmc f hf).prod_left_ae,(hmc g hg).prod_left_ae] with t hgap hz' hgM htF htG
  change (∫ x, f (c (x,t)) ∂m) ≤ K * C * ∫ x, g (c (x,t)) ∂m
  by_cases hb : t ∈ τ
  · have hg' : MemLp (fun x => G (c (x,t))) 2 m :=
      (memLp_two_iff_integrable_sq_norm hgM).mpr htG
    obtain ⟨r,hi,hr⟩ := hgap hb hg'
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hK)
    rw [← integral_const_mul]
    refine integral_mono_ae htF (hi.const_mul K) ?_
    filter_upwards [hz'] with x hx
    change f (c (x,t)) ≤ K * w (c (x,t)) r
    rw [show f (c (x,t)) = ‖z (c (x,t))‖^2 from indicator_of_mem ((ht x t).mpr hb) _]
    exact hx r
  have hzero (x : X) : f (c (x,t)) = 0 := indicator_of_notMem (mt (ht x t).mp hb) _
  simp_rw [hzero,integral_zero]
  exact mul_nonneg (mul_nonneg hK hC) (integral_nonneg fun _ => sq_nonneg _)

private theorem body_and_ends.{v₁,v₂}
    {P : Type v₁} {Z : Type v₂} [MeasurableSpace P] [NormedAddCommGroup Z]
    (μ : Measure P) (U : Bool → Set P) (hU : ∀ e, MeasurableSet (U e))
    (z : Lp Z 2 μ) (w : P → ℝ) (S H B D : ℝ) (hB : 0 ≤ B)
    (hw : Integrable w μ) (hw₀ : ∀ p, 0 ≤ w p)
    (hweighted : (∫ p, w p ∂μ) ≤ H * D)
    (hbody : ∀ᵐ p ∂μ, p ∉ U false → p ∉ U true → ‖z p‖^2 ≤ B * w p)
    (hends : ∀ e, (∫ p, (U e).indicator (fun q => ‖z q‖^2) p ∂μ) ≤ S * D) :
    (∫ p, ‖z p‖^2 ∂μ) ≤ (B * H + 2 * S) * D := by
  let Z₀ := fun p => ‖z p‖^2
  let t := fun e => (U e).indicator Z₀
  have hz : Integrable Z₀ μ := (Lp.memLp z).norm.integrable_sq
  have hi (e : Bool) : Integrable (t e) μ := hz.indicator (hU e)
  have hsum : Integrable (fun p => B * w p + t false p) μ :=
    (hw.const_mul B).add (hi false)
  have hm : (∫ p, Z₀ p ∂μ) ≤ ∫ p, B * w p + t false p + t true p ∂μ := by
    apply integral_mono_ae hz (hsum.add (hi true))
    filter_upwards [hbody] with p hp
    have hn (e : Bool) : 0 ≤ t e p := Set.indicator_nonneg (fun q _ => sq_nonneg ‖z q‖) p
    have hb := mul_nonneg hB (hw₀ p)
    change Z₀ p ≤ B * w p + t false p + t true p
    by_cases hf : p ∈ U false
    · rw [show t false p = Z₀ p from indicator_of_mem hf _]
      linarith only [hb,hn true]
    by_cases ht : p ∈ U true
    · rw [show t true p = Z₀ p from indicator_of_mem ht _]
      linarith only [hb,hn false]
    have h : Z₀ p ≤ B * w p := hp hf ht
    linarith only [h,hn false,hn true]
  rw [integral_add hsum (hi true),
    integral_add (hw.const_mul B) (hi false),integral_const_mul] at hm
  refine hm.trans ?_
  have h1 : (∫ p, t false p ∂μ) ≤ S * D := hends false
  have h2 : (∫ p, t true p ∂μ) ≤ S * D := hends true
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hweighted hB) h1) h2).trans_eq
    (by ring)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let _Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let _Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let _jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let _Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let _First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let b := ASDDomains.coefficientBasis;
  let coef := fun (V : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g q b (V q);
  ∀ (k l : ℕ) (j : Tensor 0) (A : X 0 k →L[ℝ] X 0 k) (L : X 0 k →L[ℝ] X 0 l),
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ x, ∀ᵐ q ∂μ,
      (A x).val 0 q = bracketSlot 0 0 (CF q (j q 0)) (x.val 0 q)) →
    (∀ x, ∀ᵐ q ∂μ, (L x).val 0 q = S.weight q • x.val 0 q) →
    ∃ K : ℝ, 0 < K ∧
      ∀ (x : X 0 k) (y : Tensor 0), WPhys 0 k x y →
        ∀ᵐ q ∂μ, ∀ r : ℝ,
          ‖(L (((-1/4:ℝ) • (A.comp A)) x)).val 0 q‖^2 ≤ K * ‖coef y q - r • coef j q‖^2 := observed_scalar.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryAxisShiftDropsOutOfTheObservedScalarAndItsSlicePower
