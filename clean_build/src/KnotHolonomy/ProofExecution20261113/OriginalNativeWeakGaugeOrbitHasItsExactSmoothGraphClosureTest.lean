/-
M4: the literal unit-weight configuration quotient.  A smooth arrow means
the exact two-endpoint covariant first-jet identity on *all* fibers;
it does not mean convergence of the two endpoints separately mod gauge.
-/
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
  (same_adjoint_end_measured_slots same_core_end_action_converges)
open private measured_tensor_readout_injective common_three_l2_pointwise_subsequence measured_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private smooth_native_displacement_has_actual_orbifold_lift
  smooth_gauge_first_tensor_is_literal_native_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

/-- The same measured-frame entries used for native admission. -/
def Measured (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    let Z := Model 4
    let T := TangentSpace (𝓡 4) (M := P)
    let F := ASDAdjoint.AdjointModel
    let V := ASDAdjoint.Fiber S.bundle
    let L := Z →L[ℝ] Z
    let M := F →L[ℝ] F
    (∀ a : P,
      @Measurable P M (borel P) (borel M)
        (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V a).symmL ℝ q)) ∧
      @Measurable P M (borel P) (borel M)
        (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V q).symmL ℝ q)) ∧
      @Measurable P L (borel P) (borel L)
        (fun q => ((trivializationAt Z T q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z T a).symmL ℝ q)) ∧
      @Measurable P L (borel P) (borel L)
        (fun q => ((trivializationAt Z T a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z T q).symmL ℝ q))) ∧
    (letI := S.endGeometry.fiberBundle
     letI := S.endGeometry.vectorBundle
     let X := ASDWeightedGauge.EndModel
     let Y := ASDWeightedGauge.EndFiber S.bundle
     ∀ a : P, @Measurable P (X →L[ℝ] X) (borel P) (borel (X →L[ℝ] X))
       (fun q => ((trivializationAt X Y q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt X Y a).symmL ℝ q)))

abbrev ArrowCore := ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas
  S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order

abbrev ConnCore := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1)

abbrev arrowRead := ASDWeightedGauge.coreGraphMap S.bundle S.endGeometry S.atlas
  S.metricData.metric S.measure S.reference.val.val S.nativeEnd S.order

abbrev connRead := ASDDomains.jetMap S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1)

def weakArrow (u : S.Gauge) (a b : S.Configuration) : Prop :=
  ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric S.measure
    S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1) u a b

def coreArrow (u : ArrowCore S) (a b : ConnCore S) : Prop :=
  let G := S.completion
  let E := S.bundle
  let H := S.endGeometry
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let P := ASDGeometry.Complement G
  let g := S.metricData.metric
  ∀ (q : P) (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
    let w := u.val
    let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w)
    let DX := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val X u.property.2.1
    ASDAdjoint.FrobeniusEnd.toEnd _ (DX q (fun _ => v)) s +
      ASDAdjoint.AdjointFiber.toEnd _ (b.val.val q (fun _ => v)) (w.map q s) =
        w.map q (ASDAdjoint.AdjointFiber.toEnd _ (a.val.val q (fun _ => v)) s)

def jointLimit (u : S.Gauge) (a b : S.Configuration) : Prop :=
  ∃ (un : ℕ → ArrowCore S) (an bn : ℕ → ConnCore S),
    (∀ n, coreArrow S (un n) (an n) (bn n)) ∧
    Tendsto (arrowRead S ∘ un) atTop (𝓝 u.val) ∧
    Tendsto (connRead S ∘ an) atTop (𝓝 a.val) ∧
    Tendsto (connRead S ∘ bn) atTop (𝓝 b.val)

def pairLimit (a b : S.Configuration) : Prop :=
  ∃ (un : ℕ → ArrowCore S) (an bn : ℕ → ConnCore S),
    (∀ n, coreArrow S (un n) (an n) (bn n)) ∧
    Tendsto (connRead S ∘ an) atTop (𝓝 a.val) ∧
    Tendsto (connRead S ∘ bn) atTop (𝓝 b.val)

/-- The remaining two-component extraction problem.  No convergence or
regularity of the gauge sequence is required in the antecedent. -/
def GaugeExtraction : Prop :=
  ∀ (un : ℕ → ArrowCore S) (an bn : ℕ → ConnCore S) (a b : S.Configuration),
    (∀ n, coreArrow S (un n) (an n) (bn n)) →
    Tendsto (connRead S ∘ an) atTop (𝓝 a.val) →
    Tendsto (connRead S ∘ bn) atTop (𝓝 b.val) →
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ (g : ASDWeightedGauge.ContinuousGauge S.bundle)
        (v : ASDWeightedGauge.PositiveJetSpace S.measure S.order),
        Tendsto (fun n => arrowRead S (un (f n))) atTop (𝓝 (g,v))

def relation : Set (S.Configuration × S.Configuration) :=
  {z | S.Equivalent z.1 z.2}

def smoothLimitTest : Prop :=
  ∀ a b : S.Configuration, pairLimit S a b → S.Equivalent a b

/-- A convergent actual gauge graph and both unit connection jets recover
the *specified* output, rather than an unspecified displacement. -/
theorem jointLimit_intertwines (hGeom : S.GeometryConditions)
    (hDom : S.OriginalDomainGaugeAdmissionOutput)
    (u : S.Gauge) (a B : S.Configuration)
    (h : jointLimit S u a B) : weakArrow S u a B := by
  classical
  obtain ⟨un,an,bc,hEq,hu,ha,hB⟩ := h
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  let H := S.endGeometry
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let DE := S.nativeEnd
  let m := S.order
  let GCore := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref DE m
  let CCore := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 (m-1)
  let CGraph := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (m-1)
  let GGraph := arrowRead S
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Ad := ASDAdjoint.AdjointModel
  let EB := ASDWeightedGauge.endCoefficientBasis
  let AB := ASDDomains.coefficientBasis
  let AT := ASDAdjoint.CovariantTensor E 1
  let ET := CovariantSobolev.Tensor (n := 4) (V := V) 1
  let D := DE
  let A := Aref
  let b : ℕ → AT := fun n => (bc n).val.val
  have hBMem (n : ℕ) := (bc n).val.property.2
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible
  let k := m - 1
  let ARead (T : AT) (i : ℕ) := CovariantSobolev.weightedJet Ad g Dref.val AB (fun _ => 1) T i
  let Z (i : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i
  obtain ⟨T,hT⟩ := (hDom.gauge_maximal u.val.1 u.val.2).mp u.property
  let j0 : Fin m := ⟨0,hm⟩
  let j1 : Fin (m+1) := ⟨1,by omega⟩
  let aL (n : ℕ) := (CGraph (an n)).ofLp (0 : Fin (k+1))
  let bL₀ (n : ℕ) := (CGraph (bc n)).ofLp (0 : Fin (k+1))
  let dL (n : ℕ) := (GGraph (un n)).2.ofLp j0
  have ha0 : Tendsto aL atTop (𝓝 (a.val.ofLp 0)) :=
    ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).tendsto a.val).comp ha
  have hb0 : Tendsto bL₀ atTop (𝓝 (B.val.ofLp 0)) :=
    ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).tendsto B.val).comp hB
  have hd0 : Tendsto dL atTop (𝓝 (u.val.2.ofLp j0)) :=
    ((PiLp.continuous_apply 2 _ j0).tendsto u.val.2).comp ((continuous_snd.tendsto u.val).comp hu)
  let readA (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) Ad g q AB
  let readE (q : P) := CFCMetricReadout.originalTensorReadout (V := V) (p := 1) F g q EB
  have hReadA (a' : AT) (q : P) : ARead a' 0 q = readA q (a' q) := by
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient Ad AB q
      (a' q (fun x => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (i.1 x)) q)) i.2 = _
    simp only [one_mul,FiberBundle.extend_apply_self]
    rfl
  let X (n : ℕ) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (un n).val)
  let dX (n : ℕ) : ET := EndHigherCovariantJets.endFirstTensor E H g D.val (X n) (un n).property.2.1
  have hdX (n : ℕ) (q : P) : CovariantSobolev.weightedJet F g D.val EB (fun _ => 1)
      (X n) 1 q = readE q (dX n q) := by
    apply PiLp.ext
    intro i
    let args := fun j => CovariantSobolev.metricFrame g q (i.1 j)
    have h := congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g D.val
      (X n) (un n).property.2.1 q) args
    change 1 * CovariantSobolev.metricFiberCoefficient F EB q
      (CovariantSobolev.jetAt F g D.val (X n) 1 q args) i.2 =
      CovariantSobolev.metricFiberCoefficient F EB q (dX n q args) i.2
    rw [one_mul,← h]
  have hAll (n : ℕ) : ∀ᵐ q ∂μ,
      aL n q = readA q ((an n).val.val q) ∧ bL₀ n q = readA q (b n q) ∧
      dL n q = readE q (dX n q) := by
    filter_upwards [((an n).val.property.2 0).coeFn_toLp,(hBMem n 0).coeFn_toLp,
      ((un n).property.2.2 j0).coeFn_toLp] with q ha hb hd
    exact ⟨ha.trans (hReadA _ q),hb.trans (hReadA _ q),hd.trans (hdX n q)⟩
  have hDread : ∀ᵐ q ∂μ, readE q (T j1 q) = u.val.2.ofLp j0 q := by
    filter_upwards [hT.2.2 j0] with q hq
    change CovariantWeakSobolev.weightedTensor F g EB (fun _ => 1) (T j1) q =
      u.val.2.ofLp j0 q at hq
    calc
      readE q (T j1 q) = CovariantWeakSobolev.weightedTensor F g EB (fun _ => 1) (T j1) q := by
        apply PiLp.ext
        intro i
        change CovariantSobolev.metricFiberCoefficient F EB q
          (T j1 q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
          1 * CovariantSobolev.metricFiberCoefficient F EB q
            (T j1 q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
        exact (one_mul _).symm
      _ = _ := hq
  have hInv (q : P) :
      ∃ RA : Z 0 →ₗ[ℝ] (Tan q [×1]→L[ℝ] ASDAdjoint.Fiber E q),
        RA.comp (readA q) = LinearMap.id :=
    (readA q).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (measured_tensor_readout_injective Ad g AB q))
  choose RA hRA using hInv
  have hRAq (q : P) (z : _) : RA q (readA q z) = z :=
    congrArg (fun L => L z) (hRA q)
  let physical (c : S.Configuration) : AT := fun q => RA q (c.val.ofLp 0 q)
  obtain ⟨i,hi,hseq⟩ := common_three_l2_pointwise_subsequence μ _ _ _ _ _ _ ha0 hb0 hd0
  have hPhys
      (c : S.Configuration) (l : ℕ → Lp (Z 0) 2 μ) (u : ℕ → AT)
      (hRead : ∀ n, ∀ᵐ q ∂μ, l n q = readA q (u n q))
      (hSeq : ∀ᵐ q ∂μ, Tendsto (fun n => l (i n) q) atTop (𝓝 (c.val.ofLp 0 q))) :
      ASDDomains.PhysicalRealization E J S.atlas g μ A Dref 1 k (fun _ => 1) c (physical c) := by
    filter_upwards [hSeq,ae_all_iff.mpr hRead] with q hs hread
    have hcont := ((readA q).comp (RA q)).continuous_of_finiteDimensional
    have hlim := (hcont.tendsto (c.val.ofLp 0 q)).comp hs
    have hop (n : ℕ) : readA q (RA q (l (i n) q)) = l (i n) q := by
      rw [hread,hRAq]
    have hh : readA q (physical c q) = c.val.ofLp 0 q :=
      tendsto_nhds_unique (hlim.congr hop) hs
    simpa only [ASDDomains.zeroJet,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value,one_smul,one_mul,readA] using hh
  have haP := hPhys a aL (fun n => (an n).val.val) (fun n => (hAll n).mono (fun q hq => hq.1))
    (hseq.mono fun q hq => hq.1)
  have hbP := hPhys B bL₀ b (fun n => (hAll n).mono (fun q hq => hq.2.1))
    (hseq.mono fun q hq => hq.2.1)
  refine ⟨physical a,physical B,T,haP,hbP,hT,hm,?_⟩
  intro hm'
  filter_upwards [hseq,ae_all_iff.mpr hAll,hDread] with q hq hAeq hRead
  rcases hq with ⟨hqa,hqb,hqd⟩
  obtain ⟨RD,hRD⟩ := (readE q).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (measured_tensor_readout_injective F g EB q))
  have hA' (s : ℕ) : RA q (aL s q) = (an s).val.val q := by rw [(hAeq s).1,hRAq]
  have hB' (s : ℕ) : RA q (bL₀ s q) = b s q := by rw [(hAeq s).2.1,hRAq]
  have hD' (s : ℕ) : RD (dL s q) = dX s q := by
    rw [(hAeq s).2.2]
    exact congrArg (fun L => L (dX s q)) hRD
  have hDL : RD (u.val.2.ofLp j0 q) = T j1 q := by
    rw [← hRead]
    exact congrArg (fun L => L (T j1 q)) hRD
  have hA := ((RA q).continuous_of_finiteDimensional.tendsto _).comp hqa
  have hB := ((RA q).continuous_of_finiteDimensional.tendsto _).comp hqb
  have hD := (RD.continuous_of_finiteDimensional.tendsto _).comp hqd
  rw [hDL] at hD
  have hAn : Tendsto (fun n => (an (i n)).val.val q) atTop (𝓝 (physical a q)) :=
    hA.congr (fun n => hA' (i n))
  have hBn : Tendsto (fun n => b (i n) q) atTop (𝓝 (physical B q)) := hB.congr (fun n => hB' (i n))
  have hDn : Tendsto (fun n => dX (i n) q) atTop (𝓝 (T j1 q)) := hD.congr (fun n => hD' (i n))
  have hUn : Tendsto (fun n => (show V q from ((un (i n)).val.map q).toContinuousLinearMap))
      atTop (𝓝 (show V q from (u.val.1.map q).toContinuousLinearMap)) :=
    (GaugeZeroJetCompactLimit.core_frobenius_evaluation E H S.atlas g μ A D m u un hu q).comp
      hi.tendsto_atTop
  intro v s
  let x : Fin 1 → Tan q := fun _ => v
  let op := ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)
  let inc := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
  let evalA (w : Tan q [×1]→L[ℝ] ASDAdjoint.Fiber E q) := op (inc (w x))
  let evalD (w : Tan q [×1]→L[ℝ] V q) := op (w x)
  have hA0ev : Continuous (fun w : Tan q [×1]→L[ℝ] ASDAdjoint.Fiber E q => w x) :=
    continuous_id.eval_const x
  have hD0ev : Continuous (fun w : Tan q [×1]→L[ℝ] V q => w x) :=
    continuous_id.eval_const x
  have hAev : Continuous evalA := op.continuous.comp (inc.continuous.comp hA0ev)
  have hDev : Continuous evalD := op.continuous.comp hD0ev
  have hUi := (op.continuous.tendsto _).comp hUn
  have hAi := (hAev.tendsto _).comp hAn
  have hBi := (hAev.tendsto _).comp hBn
  have hDi := (hDev.tendsto _).comp hDn
  have hs : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
  have hEval {f : ℕ → E.Fiber q →L[ℂ] E.Fiber q} {f₀ : E.Fiber q →L[ℂ] E.Fiber q}
      {z : ℕ → E.Fiber q} {z₀ : E.Fiber q}
      (hf : Tendsto f atTop (𝓝 f₀)) (hz : Tendsto z atTop (𝓝 z₀)) :
      Tendsto (fun n => f n (z n)) atTop (𝓝 (f₀ z₀)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E.Fiber q) (F := E.Fiber q)).continuous.tendsto
      (f₀,z₀) |>.comp (hf.prodMk_nhds hz)
  have hh₁ := hEval hDi hs
  have hh₂ := hEval hBi (hEval hUi hs)
  have hh₃ := hEval hUi (hEval hAi hs)
  have hRel := (hh₁.add hh₂).congr (fun n => hEq (i n) q v s)
  exact tendsto_nhds_unique hRel hh₃

/-- Approximate one arrow, not two unrelated representatives: use the actual
smooth displacement from the gauge-action proof and identify its limit using
uniqueness of the original action on the same measured raw geometry. -/
theorem intertwines_jointLimit (hGeom : S.GeometryConditions) (hM : Measured S)
    (hDom : S.OriginalDomainGaugeAdmissionOutput)
    (u : S.Gauge) (a c : S.Configuration)
    (hReal : weakArrow S u a c) : jointLimit S u a c := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  let H := S.endGeometry
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let DE := S.nativeEnd
  let m := S.order
  let GCore := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref DE m
  let CCore := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 (m-1)
  let CGraph := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (m-1)
  let Ad := ASDAdjoint.AdjointModel
  let AB := ASDDomains.coefficientBasis
  let AT := ASDAdjoint.CovariantTensor E 1
  let k := m - 1
  let ARead (T : AT) (i : ℕ) := CovariantSobolev.weightedJet Ad g Dref.val AB (fun _ => 1) T i
  have hTan := fun q : P => (hM.1 q).2.2.2
  have hEnd := hM.2
  obtain ⟨un,hu⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence E H S.atlas g μ Aref DE m u
  have ha : a.val ∈ closure (range CGraph) := a.property
  obtain ⟨x,hx,hxLim⟩ := mem_closure_iff_seq_limit.mp ha
  choose an han using hx
  have hAn : Tendsto (fun n => CGraph (an n)) atTop (𝓝 a.val) :=
    hxLim.congr (fun n => (han n).symm)
  obtain ⟨t,ht,htLim,hFormula⟩ := same_core_end_action_converges S hGeom hTan hEnd
    (fun a => (hM.1 a).1) u un hu a an hAn
  choose bn hbSmooth hbOrb hbValue using fun n =>
    smooth_native_displacement_has_actual_orbifold_lift S hGeom (un n).val (un n).property.2.1
      (un n).property.1 (an n).val.val (t n) (an n).property (ht n) (hFormula n)
  have hL : ∀ i, i < m → measured_limit μ 2 (fun n => ARead (bn n) i) := by
    intro i hi
    dsimp only [ARead]
    apply (same_adjoint_end_measured_slots S hTan hEnd (fun a => (hM.1 a).1) 1 bn hbSmooth i).mp
    have hEq : (fun n => CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g DE.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
      (fun q => ((ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL).compContinuousMultilinearMap (bn n q)) i) =
      (fun n => CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g DE.val
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (t n) i) := by
      funext n
      rw [← hbValue n]
    rw [hEq]
    exact htLim i hi
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible
  have hBound (i : Fin (k+1)) : i.val < m := by
    have hi := i.isLt
    dsimp only [k] at hi
    omega
  choose L Llim hLim hRead using fun i : Fin (k+1) => hL i.val (hBound i)
  have hBMem (n : ℕ) (i : Fin (k+1)) : MemLp (ARead (bn n) i.val) 2 μ :=
    MemLp.ae_eq (hRead i n) (Lp.memLp (L i n))
  let bc (n : ℕ) : CCore := ⟨⟨bn n,hbSmooth n,hBMem n⟩,hbOrb n⟩
  let bL : ASDDomains.JetSpace μ 1 k := WithLp.toLp 2 Llim
  have hCGraph (i : Fin (k+1)) (n : ℕ) : (CGraph (bc n)).ofLp i = L i n := by
    apply Lp.ext
    exact ((hBMem n i).coeFn_toLp).trans (hRead i n).symm
  have hB : Tendsto (fun n => CGraph (bc n)) atTop (𝓝 bL) := by
    apply (PiLp.continuous_toLp 2 _ |>.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro i
    exact (hLim i).congr (fun n => (hCGraph i n).symm)
  let B : S.Configuration := ⟨bL, isClosed_closure.mem_of_tendsto hB
    (Eventually.of_forall fun n => subset_closure (mem_range_self (bc n)))⟩
  have hPoint : ∀ n, coreArrow S (un n) (an n) (bc n) := by
    intro n
    change ∀ (q : P) (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
      let w := (un n).val
      let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w)
      let Y := EndHigherCovariantJets.endFirstTensor E H g DE.val X (un n).property.2.1
      ASDAdjoint.FrobeniusEnd.toEnd _ (Y q (fun _ => v)) s +
        ASDAdjoint.AdjointFiber.toEnd _ (bn n q (fun _ => v)) (w.map q s) =
          w.map q (ASDAdjoint.AdjointFiber.toEnd _ ((an n).val.val q (fun _ => v)) s)
    intro q v s w X D
    rw [show D q (fun _ => v) = _ from smooth_gauge_first_tensor_is_literal_native_connection
      S (un n).val (un n).property.2.1 q v]
    have h := hFormula n q v (w.map q s)
    dsimp only at h
    have hArg : ((un n).val.map q).symm (w.map q s) = s :=
      (w.map q).symm_apply_apply s
    rw [hArg] at h
    have hValue : ASDAdjoint.AdjointFiber.toEnd _ (bn n q (fun _ => v)) (w.map q s) =
        ASDAdjoint.FrobeniusEnd.toEnd _ (t n q (fun _ => v)) (w.map q s) := by
      rw [hbValue n]
      rfl
    rw [hValue,h]
    abel
  have hJoint : jointLimit S u a B := ⟨un,an,bc,hPoint,hu,hAn,hB⟩
  have hBack := jointLimit_intertwines S hGeom hDom u a B hJoint
  obtain ⟨_,act,_,_,hAct,_,_,_⟩ :=
    OriginalASDActualGaugeActionGivesItsLocalQuotientTopology.the_same_original_weak_gauge_action_is_affine_and_gives_its_local_quotient.{u,0}
      S hGeom hDom.gauge_action
  have hSame : B = c := ((hAct u a B).mp hBack).symm.trans ((hAct u a c).mp hReal)
  exact hSame ▸ hJoint

def connCorePoint (a : ConnCore S) : S.Configuration :=
  ⟨connRead S a, subset_closure (mem_range_self a)⟩

def arrowCorePoint (u : ArrowCore S) : S.Gauge :=
  ⟨arrowRead S u, subset_closure (mem_range_self u)⟩

def smoothPairs : Set (S.Configuration × S.Configuration) :=
  {z | ∃ (u : ArrowCore S) (a b : ConnCore S),
    coreArrow S u a b ∧ (connCorePoint S a, connCorePoint S b) = z}

theorem core_pair_iff (a b : S.Configuration) :
    (a,b) ∈ closure (smoothPairs S) ↔ pairLimit S a b := by
  classical
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨z,hz,hzL⟩
    have hz' : ∀ n, ∃ (u : ArrowCore S) (x y : ConnCore S),
        coreArrow S u x y ∧ (connCorePoint S x,connCorePoint S y) = z n := hz
    choose u x y heq hxy using hz'
    have hz1 : Tendsto (fun n => (z n).1.val) atTop (𝓝 a.val) :=
      (continuous_subtype_val.tendsto a).comp ((continuous_fst.tendsto (a,b)).comp hzL)
    have hz2 : Tendsto (fun n => (z n).2.val) atTop (𝓝 b.val) :=
      (continuous_subtype_val.tendsto b).comp ((continuous_snd.tendsto (a,b)).comp hzL)
    refine ⟨u,x,y,heq,hz1.congr ?_,hz2.congr ?_⟩
    · intro n
      rw [← hxy n]
      rfl
    · intro n
      rw [← hxy n]
      rfl
  · rintro ⟨u,x,y,heq,hx,hy⟩
    have h1 : Tendsto (connCorePoint S ∘ x) atTop (𝓝 a) :=
      tendsto_subtype_rng.mpr hx
    have h2 : Tendsto (connCorePoint S ∘ y) atTop (𝓝 b) :=
      tendsto_subtype_rng.mpr hy
    exact ⟨fun n => (connCorePoint S (x n),connCorePoint S (y n)),
      fun n => ⟨u n,x n,y n,heq n,rfl⟩, h1.prodMk_nhds h2⟩

theorem actual_smooth_graph_dense (hGeom : S.GeometryConditions) (hM : Measured S)
    (hDom : S.OriginalDomainGaugeAdmissionOutput) :
    smoothPairs S ⊆ relation S ∧ relation S ⊆ closure (smoothPairs S) := by
  constructor
  · rintro z ⟨u,a,b,h,rfl⟩
    refine ⟨arrowCorePoint S u,
      jointLimit_intertwines S hGeom hDom (arrowCorePoint S u)
        (connCorePoint S a) (connCorePoint S b) ?_⟩
    exact ⟨fun _ => u, fun _ => a, fun _ => b, fun _ => h,
      tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  · rintro ⟨a,b⟩ ⟨u,hu⟩
    obtain ⟨un,an,bn,hEq,_,ha,hb⟩ := intertwines_jointLimit S hGeom hM hDom u a b hu
    exact (core_pair_iff S a b).mpr ⟨un,an,bn,hEq,ha,hb⟩

/-- The closedness question for the entire original unit-weight relation
is exactly the converging smooth-pair question.  No compactness of gauge
sequences or closedness of the projected relation is an input or a conclusion. -/
theorem the_same_original_weak_gauge_arrows_give_the_exact_smooth_pair_closure :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    S.OriginalDomainGaugeAdmissionOutput ∧
    (∀ (u : S.Gauge) (a b : S.Configuration),
      weakArrow S u a b ↔ jointLimit S u a b) ∧
    smoothPairs S ⊆ relation S ∧
    closure (relation S) = closure (smoothPairs S) ∧
    (∀ a b : S.Configuration, (a,b) ∈ closure (relation S) ↔ pairLimit S a b) ∧
    (IsClosed (relation S) ↔ smoothLimitTest S) := by
  intro K disk ν omega S hGeom hM
  have hDom : S.OriginalDomainGaugeAdmissionOutput :=
    OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission.the_same_measured_raw_has_its_actual_domain_gauge_admission
      S hGeom hM.1 hM.2
  obtain ⟨hSub,hDense⟩ := actual_smooth_graph_dense S hGeom hM hDom
  have hClose : closure (relation S) = closure (smoothPairs S) :=
    Set.Subset.antisymm (closure_minimal hDense isClosed_closure) (closure_mono hSub)
  have hPairs (a b : S.Configuration) :
      (a,b) ∈ closure (relation S) ↔ pairLimit S a b := by
    rw [hClose]
    exact core_pair_iff S a b
  refine ⟨hDom, fun u a b =>
    ⟨intertwines_jointLimit S hGeom hM hDom u a b, jointLimit_intertwines S hGeom hDom u a b⟩,
    hSub, hClose, hPairs, ?_⟩
  constructor
  · intro h a b hp
    have hm := (hPairs a b).mpr hp
    rw [h.closure_eq] at hm
    exact hm
  · intro h
    have hEq : closure (relation S) = relation S := by
      refine Set.Subset.antisymm ?_ subset_closure
      rintro ⟨a,b⟩ hp
      exact h a b ((hPairs a b).mp hp)
    rw [← hEq]
    exact isClosed_closure

end KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
