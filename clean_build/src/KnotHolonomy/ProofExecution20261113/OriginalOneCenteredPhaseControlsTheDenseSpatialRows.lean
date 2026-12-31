import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace
import KnotHolonomy.ProofExecution20261113.OriginalOneNativeProductBoundControlsBothGaugeEnergies
import KnotHolonomy.ProofExecution20261113.OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting
import KnotHolonomy.ProofExecution20261113.OriginalEveryGoodScalarAndOffsetGivesTheSameGreenRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSameParallelBracketCommutesWithEveryScalarGradient
import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent
import KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open CovariantSobolev
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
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
open OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace
open OriginalOneNativeProductBoundControlsBothGaugeEnergies
open OriginalCompactScalarInputsAreDenseAndKeepTheSameBodyAfterReweighting
open OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces
open OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
open OriginalASDActualNativeReferenceGradientAndCodifferential
open private ambient_inverse compact_mask from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactMaskBoundsTheNativeFiberEnergy
open private dense_le from
  KnotHolonomy.ProofExecution20261113.OriginalEveryGoodScalarAndOffsetGivesTheSameGreenRows

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCenteredPhaseControlsTheDenseSpatialRows

universe u

theorem phase_product :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  let φ := S.weight;
  let Z := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let U := X 0 5;
  let Ah := X 1 4;
  let G₀ := {x : U | ∃ (a : Core 0 5) (R : ℝ), x.val = jet 0 5 a ∧
    ∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0};
  ∀ (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) → (∀ q : P, 0 < φ q) →
    ∀ (D : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah) (Y : (U × ℝ) →L[ℝ] X 1 3)
      (C : (U × ℝ) →L[ℝ] Lp Z 2 μ),
      (∀ (x : U), x ∈ G₀ → ∀ c : ℝ, ∃ (u : Tensor 0) (hu : SmoothTensor ad u),
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 u ∧
        (∀ᵐ q ∂μ, ‖C (x,c) q‖ = φ q * ‖u q 0‖) ∧
        Phys 1 3 (Y (x,c)) (First 0 u hu) ∧
        ∀ (v : Ah) (t : Tensor 1), Phys 1 4 v t →
          ∃ w : Tensor 1, Phys 1 4 (-D (x,c) v) w ∧
            ∀ (q : P) (r : Fin 1 → Tan q),
              w q r = originalAdjointCommutator (E.Fiber q) (t q r) (u q 0)) →
      ∃ (B : ℝ) (S₀ : Set Ah), 0 ≤ B ∧ Dense S₀ ∧
        (∀ (v : Ah) (z : U × ℝ), |⟪v,D z v⟫_ℝ| ≤ B * ‖Y z‖ * ‖v‖^2) ∧
        ∀ v ∈ S₀, ∃ A : ℝ, 0 ≤ A ∧
          ∀ z, ‖D z v‖ ≤ B * (A * ‖C z‖ + ‖Y z‖ * ‖v‖) := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc Phys First hReg TanMap AdjMap hTan hAdj φ Z U Ah G₀ j hj ho hu hp D Y C hSmooth
  let b := ASDDomains.coefficientBasis
  let row := fun (a : Core 1 4) (k : ℕ) =>
    weightedJet ad g Dref.val b (fun _ => 1) a.val.val k
  let S₀ := {x : Ah | ∃ (a : Core 1 4) (Q : Set (Completion.Ambient disk)) (M : ℝ),
    x.val = jet 1 4 a ∧ IsCompact Q ∧ 0 ≤ M ∧
    ∀ k ≤ 4, ∀ q : P, ‖row a k q‖ ≤ M ∧ (q.val ∉ Q → row a k q = 0)}
  have hdense : Dense S₀ :=
    the_same_original_compact_smooth_coefficients_are_dense_in_their_actual_native_space
      S hGeom hAdj hTan 4
  have hdens : Dense (G₀ ×ˢ (Set.univ : Set ℝ)) :=
    (((compact_scalar_inputs S hGeom hReg).1 hTan hAdj).1 5).prod dense_univ
  obtain ⟨B,hB,hproduct⟩ := native_product_bound S hGeom X
    (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S)
  have hcore (a : Core 1 4) (v : Ah) (hv : v.val = jet 1 4 a) :
      Phys 1 4 v a.val.val := by
    let raw := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) a.val.val
    have hr : (fun q => v.val 0 q) =ᵐ[μ] row a 0 := by
      rw [hv]
      exact (a.val.property.2 0).coeFn_toLp
    change raw =ᵐ[μ] (fun q => (1 : ℝ) • v.val 0 q)
    filter_upwards [hr] with q hq
    change v.val 0 q = row a 0 q at hq
    change raw q = (1 : ℝ) • v.val 0 q
    rw [one_smul,hq]
    have hzero (r : Fin 1 → Tan q) : jetAt ad g Dref.val a.val.val 0 q r = a.val.val q r := by
      change a.val.val q (fun i => FiberBundle.extend (Model 4) (r i) q) = a.val.val q r
      exact congrArg (a.val.val q) (funext fun i => FiberBundle.extend_apply_self _ _)
    apply PiLp.ext
    intro i
    simp only [raw,row,weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    change _ = metricFiberCoefficient ad b q
      (jetAt ad g Dref.val a.val.val 0 q (fun k => metricFrame g q (i.1 k))) i.2
    rw [hzero]
    rfl
  have h1 (v : Ah) (hv : v ∈ S₀) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ G₀ ×ˢ (Set.univ : Set ℝ),
        |⟪v,D z v⟫_ℝ| ≤ B * ‖Y z‖ * ‖v‖^2 ∧
        ‖D z v‖ ≤ B * (A * ‖C z‖ + ‖Y z‖ * ‖v‖) := by
    obtain ⟨a,Q,M,hv,hQ,hM,hrow⟩ := hv
    obtain ⟨N,hN,hinv⟩ := ambient_inverse S hGeom hReg j hj ho hu Q hQ
    let A := ‖originalModelCommutatorBilinear‖ * M * N
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine ⟨A,hA,?_⟩
    rintro ⟨x,c⟩ hx
    obtain ⟨u,hs,ho',hC,hY,hD⟩ := hSmooth x hx.1 c
    have hmask (k : Fin 5) : ∀ᵐ q ∂μ,
        ‖originalModelCommutatorBilinear‖ * ‖u q 0‖ * ‖v.val k q‖ ≤ A * ‖C (x,c) q‖ := by
      let qB := (Subtype.val : P → Completion.Ambient disk) ⁻¹' Q
      have hb : ∀ᵐ q ∂μ, ‖v.val k q‖ ≤ M ∧ (q ∉ qB → v.val k q = 0) := by
        have hr : (fun q => v.val k q) =ᵐ[μ] row a k.val := by
          rw [hv]
          exact (a.val.property.2 k).coeFn_toLp
        filter_upwards [hr] with q hq
        change v.val k q = row a k.val q at hq
        rw [hq]
        exact hrow k.val (Nat.le_of_lt_succ k.isLt) q
      exact compact_mask φ (fun q => ‖u q 0‖) qB (v.val k) (C (x,c))
        hM hN (norm_nonneg originalModelCommutatorBilinear) hp (fun _ => norm_nonneg _) hinv hb hC
    have hh := (hproduct a v (-(D (x,c) v)) u hs hv ho' (hD v _ (hcore a v hv))).2
      (Y (x,c)) hY A (C (x,c)) hA hmask
    simpa only [inner_neg_right,abs_neg,norm_neg] using hh
  refine ⟨B,S₀,hB,hdense,?_,?_⟩
  · intro v z
    refine dense_le S₀ hdense (fun t => |⟪t,D z t⟫_ℝ|) (fun t => B * ‖Y z‖ * ‖t‖^2)
      (continuous_id.inner (𝕜 := ℝ) (D z).continuous).abs
      (continuous_const.mul (continuous_id.norm.pow 2)) ?_ v
    intro t ht
    obtain ⟨_,_,h1⟩ := h1 t ht
    refine dense_le _ hdens (fun w => |⟪t,D w t⟫_ℝ|) (fun w => B * ‖Y w‖ * ‖t‖^2)
      (continuous_const.inner (𝕜 := ℝ) (D.flip t).continuous).abs
      ((continuous_const.mul Y.continuous.norm).mul continuous_const)
      (fun w hw => (h1 w hw).1) z
  intro v hv
  obtain ⟨A,hA,h⟩ := h1 v hv
  exact ⟨A,hA,dense_le _ hdens (fun z => ‖D z v‖)
    (fun z => B * (A * ‖C z‖ + ‖Y z‖ * ‖v‖)) (D.flip v).continuous.norm
    (continuous_const.mul ((continuous_const.mul C.continuous.norm).add
      (Y.continuous.norm.mul continuous_const))) (fun z hz => (h z hz).2)⟩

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
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  let φ := S.weight;
  let Z := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let U := X 0 5;
  let Ah := X 1 4;
  let G₀ := {x : U | ∃ (a : Core 0 5) (R : ℝ), x.val = jet 0 5 a ∧
    ∀ q : P, q.val ∉ originalCompletionCompactBody disk R → a.val.val q = 0};
  ∀ (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) → (∀ q : P, 0 < φ q) →
    ∀ (D : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah) (Y : (U × ℝ) →L[ℝ] X 1 3)
      (C : (U × ℝ) →L[ℝ] Lp Z 2 μ),
      (∀ (x : U), x ∈ G₀ → ∀ c : ℝ, ∃ (u : Tensor 0) (hu : SmoothTensor ad u),
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 u ∧
        (∀ᵐ q ∂μ, ‖C (x,c) q‖ = φ q * ‖u q 0‖) ∧
        Phys 1 3 (Y (x,c)) (First 0 u hu) ∧
        ∀ (v : Ah) (t : Tensor 1), Phys 1 4 v t →
          ∃ w : Tensor 1, Phys 1 4 (-D (x,c) v) w ∧
            ∀ (q : P) (r : Fin 1 → Tan q),
              w q r = originalAdjointCommutator (E.Fiber q) (t q r) (u q 0)) →
      ∃ (B : ℝ) (S₀ : Set Ah), 0 ≤ B ∧ Dense S₀ ∧
        (∀ (v : Ah) (z : U × ℝ), |⟪v,D z v⟫_ℝ| ≤ B * ‖Y z‖ * ‖v‖^2) ∧
        ∀ v ∈ S₀, ∃ A : ℝ, 0 ≤ A ∧
          ∀ z, ‖D z v‖ ≤ B * (A * ‖C z‖ + ‖Y z‖ * ‖v‖) := phase_product.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCenteredPhaseControlsTheDenseSpatialRows
