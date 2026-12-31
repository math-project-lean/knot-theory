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
open OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent
open CovariantSobolev
open private bracketSlot from
  KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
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
open private first_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private smooth_add smooth_smul first_add first_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalPhaseAndItsDerivativeUseOneCenteredSection

universe u

theorem physical_pair :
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
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let φ := S.weight;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  ∀ (j : Tensor 0) (χ : P → ℝ),
  let cR : Tensor 0 := fun p => χ p • j p;
  ∀ A : ∀ p k : ℕ, X p k →L[ℝ] X p k,
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) →
  ∀ m : ℕ,
  let Ah := X 1 m;
  let U := X 0 (m+1);
  ∀ L : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
    (∀ (z : U × ℝ) (x : Ah) (f : Tensor 0) (t : Tensor 1),
      WPhys 0 (m+1) z.1 (f - z.2 • cR) → WPhys 1 m x t →
      ∃ w : Tensor 1, WPhys 1 m (L z x) w ∧
        ∀ (q : P) (v : Tan q), w q ![v] = Br q (f q 0) (t q ![v])) →
  (∀ q : P, φ q ≠ 0) →
  ∀ (hj : SmoothTensor ad j) (β : Tensor 1) (aH : Ah)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref β)),
    WPhys 1 m aH β →
    (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) →
    ∀ (ι : Ah →L[ℝ] X 1 (m-1)), (∀ x, ∀ᵐ q ∂μ, (ι x).val 0 q = φ q • x.val 0 q) →
    ∀ (z : U × ℝ) (f : Tensor 0) (hf : SmoothTensor ad f) (y : Ah) (s : ℝ),
      WPhys 0 (m+1) z.1 (f - z.2 • cR) →
      WPhys 1 m y (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val f hf q) →
      let u := f + (-s) • j;
      (∀ (x : Ah) (t : Tensor 1), Phys 1 m x t →
         ∃ w : Tensor 1, Phys 1 m (-(L z x + s • A 1 m x)) w ∧
           ∀ (q : P) (v : Fin 1 → Tan q), w q v = Br q (t q v) (u q 0)) ∧
      (∀ hu : SmoothTensor ad u, Phys 1 (m-1) (ι (y + L z aH)) (First 0 u hu)) := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Tensor enc Phys WPhys First
    φ Br CF j χ cR A hA m Ah U L hL hφ hj β aH DA hβ hDj ι hι z f hf y s hfW hy u
  obtain ⟨a,ha,_,hPhys,_⟩ := physical_slot S hGeom j A hA
  let b := ASDDomains.coefficientBasis
  let row := fun q : P => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) (p := 1) ad g q b
  have hraw (t : Tensor 1) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) t = fun q => row q (t q) := by
    funext q
    apply PiLp.ext
    intro i
    simp [row,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value]
  have hread (x : Ah) (t : Tensor 1) : WPhys 1 m x t ↔
      (fun q => row q (t q)) =ᵐ[μ] (fun q => φ q • x.val 0 q) := by
    change (CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) t =ᵐ[μ]
      (fun q => φ q • x.val 0 q)) ↔ _
    rw [hraw]
  have hlow (k : ℕ) (x : X 1 k) (t : Tensor 1) : Phys 1 k x t ↔
      (fun q => row q (t q)) =ᵐ[μ] (fun q => x.val 0 q) := by
    change (CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) t =ᵐ[μ]
      (fun q => (1 : ℝ) • x.val 0 q)) ↔ _
    simp only [hraw,one_smul]
  have hswap (q : P) (x y : ASDAdjoint.Fiber E q) : Br q x y = -Br q y x := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ x).comp (ASDAdjoint.AdjointFiber.toEnd _ y) -
      (ASDAdjoint.AdjointFiber.toEnd _ y).comp (ASDAdjoint.AdjointFiber.toEnd _ x) = -(_ - _)
    rw [neg_sub]
  have hvec {q : P} (v : Fin 1 → Tan q) : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  constructor
  · intro x t ht
    let p : Tensor 1 := fun q => φ q • t q
    have hp : WPhys 1 m x p := by
      apply (hread _ _).2
      filter_upwards [(hlow _ _ _).1 ht] with q hq
      change row q (φ q • t q) = _
      change row q (t q) = x.val 0 q at hq
      rw [map_smul,hq]
    obtain ⟨w,hw,hw'⟩ := hL z x f p hfW hp
    let t' : Tensor 1 := fun q => (φ q)⁻¹ • w q
    have ht' : Phys 1 m (L z x) t' := by
      apply (hlow _ _ _).2
      filter_upwards [(hread _ _).1 hw] with q hq
      change row q ((φ q)⁻¹ • w q) = _
      change row q (w q) = φ q • (L z x).val 0 q at hq
      rw [map_smul,hq,inv_smul_smul₀ (hφ q)]
    have hval (q : P) (v : Fin 1 → Tan q) : t' q v = Br q (f q 0) (t q v) := by
      rw [hvec v]
      change (φ q)⁻¹ • w q ![v 0] = _
      rw [hw']
      let F := originalAdjointCommutatorLinear (E.Fiber q) (f q 0)
      change (φ q)⁻¹ • F (φ q • t q ![v 0]) = F _
      rw [map_smul,inv_smul_smul₀ (hφ q)]
    have ha' := hPhys (fun _ => 1) 1 m x t ht
    refine ⟨-(t' + s • a 1 t),?_,?_⟩
    · apply (hlow _ _ _).2
      filter_upwards [(hlow _ _ _).1 ht',(hlow _ _ _).1 ha',
        Lp.coeFn_smul s ((A 1 m x).val 0),
        Lp.coeFn_add ((L z x).val 0) (s • (A 1 m x).val 0),
        Lp.coeFn_neg ((L z x).val 0 + s • (A 1 m x).val 0)] with q h1 h2 h3 h4 h5
      change row q (-(t' q + s • a 1 t q)) = (-((L z x).val 0 + s • (A 1 m x).val 0)) q
      change row q (t' q) = (L z x).val 0 q at h1
      change row q (a 1 t q) = (A 1 m x).val 0 q at h2
      rw [map_neg,map_add,h1,map_smul (row q) s (a 1 t q),h2,h5]
      change _ = -(((L z x).val 0 + s • (A 1 m x).val 0) q)
      rw [h4]
      change _ = -((L z x).val 0 q + (s • (A 1 m x).val 0) q)
      rw [h3]
      rfl
    intro q v
    change -(t' q v + s • a 1 t q v) = Br q (t q v) (f q 0 + (-s) • j q 0)
    rw [hval,ha,hswap q (f q 0) (t q v)]
    let F := originalAdjointCommutatorLinear (E.Fiber q) (t q v)
    change -(-F (f q 0) + s • F (j q 0)) = F (f q 0 + (-s) • j q 0)
    rw [map_add,map_smul,neg_smul,neg_add,neg_neg]
  · intro hu
    let W : Tensor 1 := fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val f hf q
    obtain ⟨w,hw,hw'⟩ := hL z aH f β hfW hβ
    have hpair : First 0 f hf = W + w := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      rw [hvec v]
      have he := first_connection S β DA f hf q ![v 0]
      change W q ![v 0] = First 0 f hf q ![v 0] +
        Br q (β q (fun _ => v 0)) (f q (fun i : Fin 0 => ![v 0] i.succ)) at he
      rw [show (fun i : Fin 0 => ![v 0] i.succ) = (0 : Fin 0 → Tan q) from
        Subsingleton.elim _ _,
        show (fun _ : Fin 1 => v 0) = ![v 0] from hvec (fun _ => v 0)] at he
      change _ = W q ![v 0] + w q ![v 0]
      rw [he,hw',hswap q (f q 0) _,add_assoc,add_neg_cancel,add_zero]
    have hju : First 0 u hu = First 0 f hf := by
      have h := first_add E J g Aref Dref f ((-s) • j) hf (smooth_smul E J j hj (-s))
      have h' := first_smul E J g Aref Dref j hj (-s)
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      change First 0 u hu q v = First 0 f hf q v
      let ev : Tensor 1 → ASDAdjoint.Fiber E q := fun b => b q v
      have he := congrArg ev h
      change First 0 u hu q v =
        First 0 f hf q v + First 0 ((-s) • j) (smooth_smul E J j hj (-s)) q v at he
      have he' := congrArg ev h'
      change First 0 ((-s) • j) (smooth_smul E J j hj (-s)) q v = (-s) • First 0 j hj q v at he'
      rw [he,he',hDj,smul_zero,add_zero]
    rw [hju,hpair]
    apply (hlow _ _ _).2
    filter_upwards [(hread y W).1 hy,(hread _ _).1 hw,hι (y + L z aH),
      Lp.coeFn_add (y.val 0) ((L z aH).val 0)] with q h1 h2 h3 h4
    change row q (W q + w q) = _
    change row q (W q) = φ q • y.val 0 q at h1
    change row q (w q) = φ q • (L z aH).val 0 q at h2
    rw [map_add,h1,h2,h3]
    change _ = φ q • ((y.val 0 + (L z aH).val 0) q)
    rw [h4]
    exact (smul_add _ _ _).symm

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
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let φ := S.weight;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  ∀ (j : Tensor 0) (χ : P → ℝ),
  let cR : Tensor 0 := fun p => χ p • j p;
  ∀ A : ∀ p k : ℕ, X p k →L[ℝ] X p k,
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) →
  ∀ m : ℕ,
  let Ah := X 1 m;
  let U := X 0 (m+1);
  ∀ L : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
    (∀ (z : U × ℝ) (x : Ah) (f : Tensor 0) (t : Tensor 1),
      WPhys 0 (m+1) z.1 (f - z.2 • cR) → WPhys 1 m x t →
      ∃ w : Tensor 1, WPhys 1 m (L z x) w ∧
        ∀ (q : P) (v : Tan q), w q ![v] = Br q (f q 0) (t q ![v])) →
  (∀ q : P, φ q ≠ 0) →
  ∀ (hj : SmoothTensor ad j) (β : Tensor 1) (aH : Ah)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref β)),
    WPhys 1 m aH β →
    (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) →
    ∀ (ι : Ah →L[ℝ] X 1 (m-1)), (∀ x, ∀ᵐ q ∂μ, (ι x).val 0 q = φ q • x.val 0 q) →
    ∀ (z : U × ℝ) (f : Tensor 0) (hf : SmoothTensor ad f) (y : Ah) (s : ℝ),
      WPhys 0 (m+1) z.1 (f - z.2 • cR) →
      WPhys 1 m y (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val f hf q) →
      let u := f + (-s) • j;
      (∀ (x : Ah) (t : Tensor 1), Phys 1 m x t →
         ∃ w : Tensor 1, Phys 1 m (-(L z x + s • A 1 m x)) w ∧
           ∀ (q : P) (v : Fin 1 → Tan q), w q v = Br q (t q v) (u q 0)) ∧
      (∀ hu : SmoothTensor ad u, Phys 1 (m-1) (ι (y + L z aH)) (First 0 u hu)) := physical_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalPhaseAndItsDerivativeUseOneCenteredSection
