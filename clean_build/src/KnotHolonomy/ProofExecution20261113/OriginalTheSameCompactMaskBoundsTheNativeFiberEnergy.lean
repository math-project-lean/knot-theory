import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace
import KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution
import KnotHolonomy.ProofExecution20261113.OriginalCompactBodyEnergySeparatesTheActualTraceAndZeroSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalTheTopOrderedCommutatorCancelsBeforeAnyLimitOfTheNativeJetEnergy
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open private fiber_top_vanishes fiber_bracket_bound inner_by_rows from
  KnotHolonomy.ProofExecution20261113.OriginalTheTopOrderedCommutatorCancelsBeforeAnyLimitOfTheNativeJetEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactMaskBoundsTheNativeFiberEnergy

universe u

private theorem ambient_inverse :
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
  let _J := S.adjoint;
  let _g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let _Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let _Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun _ => True) →
  ∀ j : Tensor 0, CovariantSobolev.SmoothTensor ad j →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    ∀ Q : Set (Completion.Ambient disk), IsCompact Q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ Q → (S.weight q)⁻¹ ≤ C := by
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
  intro E J g Aref Dref ad Tan hGeom Tensor hRegular j hj ho hn Q hQ
  let φ := S.weight
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hinv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) :=
    hφ.inv₀ (fun q => (hW.1.2.1 q).1.ne')
  have hInv : ASDDomains.OrbifoldScalar E S.atlas (fun q => (φ q)⁻¹) :=
    same_full_positive_lift_supplies_the_same_inverse_weight S (fun s => by
      obtain ⟨f,hf,hfr,hfd,hfp,_⟩ := hReg.2.2.2 s
      exact ⟨f,hf,hfr,hfd,hfp⟩)
  let u : Tensor 0 := fun q => (φ q)⁻¹ • j q
  have hu : CovariantSobolev.SmoothTensor ad u :=
    original_smooth_scalar_mul_tensor E J _ hinv 0 j hj
  have huo : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 u :=
    original_orbifold_scalar_mul_tensor E S.atlas _ hInv 0 j ho
  obtain ⟨b,hb⟩ := hQ.bddAbove_image (actualCompletedHeight_continuous disk).continuousOn
  let T := max b 0 + 1
  have hT : 0 ≤ T := (le_max_right b 0).trans (le_add_of_nonneg_right zero_le_one)
  have hQbody (q : P) (hq : q.val ∈ Q) : q.val ∈ originalCompletionCompactBody disk T := by
    have hq' : actualCompletedHeight disk q.val < T :=
      lt_of_le_of_lt (hb (mem_image_of_mem _ hq))
        ((le_max_left b 0).trans_lt (lt_add_of_pos_right _ zero_lt_one))
    by_contra h
    obtain ⟨side,z,hz,he⟩ :=
      original_completion_outside_compact_body_on_original_open_end G T hT q h
    rw [← he,actualCompletedHeight_openEnd disk side z] at hq'
    exact (not_lt_of_ge hz.le) hq'
  obtain ⟨C,_,hc⟩ :=
    OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
      S hGeom 0 u hu huo T 0
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro q hq
  let basis := ASDDomains.coefficientBasis
  let read := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g q basis
  let slot := CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) u 0
  have hread : slot q = read (u q) := by
    dsimp only [slot]
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref]
    apply PiLp.ext
    intro i
    simp [read,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value]
    rfl
  have hnorm : ‖slot q‖ = ‖u q 0‖ := by
    rw [hread]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let e := CFCMetricReadout.originalMetricONB g q
    have h := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E) ad g q basis e (u q)
    refine h.trans ?_
    let _ : Unique (Fin 0 → Fin 4) := ⟨⟨Fin.elim0⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan q => ‖u q v‖ ^ 2) (Subsingleton.elim _ _)
  have hsq : ‖slot q‖ ≤ C := (hc q (hQbody q hq)).1
  rw [hnorm] at hsq
  change ‖(φ q)⁻¹ • j q 0‖ ≤ C at hsq
  rw [norm_smul,hn,mul_one,Real.norm_of_nonneg (inv_nonneg.mpr (hW.1.2.1 q).1.le)] at hsq
  exact hsq.trans (le_max_right _ _)

/-- g는 실제 비가중 위상, f는 φ g의 0-슬롯이다. -/
private theorem compact_mask.{v, w, z} {P : Type v} [MeasurableSpace P] {μ : Measure P}
    {V : Type w} {H : Type z} [NormedAddCommGroup V] [NormedAddCommGroup H]
    (φ r : P → ℝ) (qB : Set P) (v : Lp V 2 μ) (f : Lp H 2 μ)
    {b c K : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hp : ∀ q, 0 < φ q) (hr : ∀ q, 0 ≤ r q)
    (hi : ∀ q ∈ qB, (φ q)⁻¹ ≤ c)
    (hv : ∀ᵐ q ∂μ, ‖v q‖ ≤ b ∧ (q ∉ qB → v q = 0))
    (hf : ∀ᵐ q ∂μ, ‖f q‖ = φ q * r q) :
    ∀ᵐ q ∂μ, K * r q * ‖v q‖ ≤ (K * b * c) * ‖f q‖ := by
  filter_upwards [hv,hf] with q hq hq'
  by_cases h : q ∈ qB
  · have he : r q = (φ q)⁻¹ * ‖f q‖ := by
      rw [hq',inv_mul_cancel_left₀ (hp q).ne']
    calc
      _ ≤ K * r q * b := mul_le_mul_of_nonneg_left hq.1 (mul_nonneg hK (hr q))
      _ = K * b * ((φ q)⁻¹ * ‖f q‖) := by rw [← he,mul_right_comm]
      _ ≤ K * b * (c * ‖f q‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hi q h) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  · rw [hq.2 h,norm_zero,mul_zero]
    positivity

private theorem one_fiber {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Type} [Fintype I] {d : ℕ}
    (F : H →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : H ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (br : H → H → H)
    (hbr : ∀ x y, U (br x y) = originalModelCommutatorBilinear (U x) (U y))
    (x : I → H) (a : H) (X Z : EuclideanSpace ℝ (I × Fin d))
    (hX : ∀ i k, X (i,k) = F (x i) k)
    (hZ : ∀ i k, Z (i,k) = F (br (x i) a) k) :
    ⟪X,Z⟫_ℝ = 0 ∧
    ‖Z‖ ≤ ‖originalModelCommutatorBilinear‖ * ‖a‖ * ‖X‖ := by
  let z := fun i => br (x i) a
  constructor
  · rw [inner_by_rows F x z X Z hX hZ]
    exact Finset.sum_eq_zero fun i _ => fiber_top_vanishes U br hbr (x i) a
  · have hxx := inner_by_rows F x x X X hX hX
    have hzz := inner_by_rows F z z Z Z hZ hZ
    simp only [real_inner_self_eq_norm_sq] at hxx hzz
    apply le_of_sq_le_sq _ (by positivity)
    rw [hzz,mul_pow,hxx,Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have he := fiber_bracket_bound U br hbr (norm_nonneg (x i)) (x i) a le_rfl le_rfl
    rw [mul_right_comm] at he
    exact he


theorem native_fiber :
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
  let _J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let _Dref := S.nativeAdjoint;
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let read := fun (p : ℕ) (x : Tensor p) => CovariantWeakSobolev.weightedTensor
    ad g ASDDomains.coefficientBasis (fun _ => 1) x;
  ∀ (p : ℕ) (x : Tensor p) (a : Tensor 0) (z : Tensor p) (q : P),
    (∀ v : Fin p → Tan q, z q v = originalAdjointCommutator (E.Fiber q) (x q v) (a q 0)) →
    ⟪read p x q,read p z q⟫_ℝ = 0 ∧
      ‖read p z q‖ ≤ ‖originalModelCommutatorBilinear‖ * ‖a q 0‖ * ‖read p x q‖ := by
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
  intro E J g Aref Dref μ ad Tan Tensor read p x a z q hz
  let d := ASDDomains.coefficientDimension
  let W := ASDAdjoint.Fiber E q
  let b := ASDDomains.coefficientBasis
  let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
  let br := originalAdjointCommutator (E.Fiber q)
  have hq := mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let U := J.unitaryFrame q q hq
  let T := AdjointUnitaryFrame.frameIsometry E J q q hq
  have hU (x : W) (v : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (T x) v =
        U (ASDAdjoint.AdjointFiber.toEnd _ x (U.symm v)) :=
    congrArg (fun A : SU2Model →L[ℂ] SU2Model => A v) (J.frame_conjugation q q hq x)
  have hb (x y : W) : T (br x y) = originalModelCommutatorBilinear (T x) (T y) := by
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (T (br x y)) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (originalModelCommutatorBilinear (T x) (T y))
    rw [originalModelCommutatorBilinear_full_value]
    apply ContinuousLinearMap.ext
    intro v
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (T (br x y)) v =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (T x) (ASDAdjoint.AdjointFiber.toEnd SU2Model (T y) v) -
      ASDAdjoint.AdjointFiber.toEnd SU2Model (T y) (ASDAdjoint.AdjointFiber.toEnd SU2Model (T x) v)
    simp only [hU, U.symm_apply_apply, br, original_adjoint_commutator_toEnd_apply, map_sub]
  let Dir := Fin p → Fin 4
  let frame (i : Dir) : Fin p → Tan q := fun j => CovariantSobolev.metricFrame g q (i j)
  have hread (u : Tensor p) (i : Dir) (k : Fin d) :
      read p u q (i,k) = F (u q (frame i)) k := by
    exact one_mul (F (u q (frame i)) k)
  refine one_fiber F T br hb (fun i : Dir => x q (frame i)) (a q 0)
    (read p x q) (read p z q) (hread x) ?_
  intro i k
  rw [hread,hz]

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
  let _J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let _Dref := S.nativeAdjoint;
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let read := fun (p : ℕ) (x : Tensor p) => CovariantWeakSobolev.weightedTensor
    ad g ASDDomains.coefficientBasis (fun _ => 1) x;
  ∀ (p : ℕ) (x : Tensor p) (a : Tensor 0) (z : Tensor p) (q : P),
    (∀ v : Fin p → Tan q, z q v = originalAdjointCommutator (E.Fiber q) (x q v) (a q 0)) →
    ⟪read p x q,read p z q⟫_ℝ = 0 ∧
      ‖read p z q‖ ≤ ‖originalModelCommutatorBilinear‖ * ‖a q 0‖ * ‖read p x q‖ := native_fiber.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactMaskBoundsTheNativeFiberEnergy
