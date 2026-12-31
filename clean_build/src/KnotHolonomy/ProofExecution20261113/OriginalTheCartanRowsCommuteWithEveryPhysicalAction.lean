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
open private fiberEndCommuting from
  KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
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
namespace KnotHolonomy.ProofExecution20261113.OriginalTheCartanRowsCommuteWithEveryPhysicalAction

universe u

section Fiber
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
open ASDAdjoint (AdjointFiber)
open ASDAdjoint.AdjointFiber (toEnd)

omit [FiniteDimensional ℂ V] in
private theorem bracket_swap (x y : AdjointFiber V) :
    originalAdjointCommutator V x y = -originalAdjointCommutator V y x := by
  apply Subtype.ext
  change (toEnd V x).comp (toEnd V y) - (toEnd V y).comp (toEnd V x) = -(_ - _)
  rw [neg_sub]

private theorem bracket_self (x : AdjointFiber V) :
    originalAdjointCommutatorLinear V x x = 0 := by
  apply Subtype.ext
  change (toEnd V x).comp (toEnd V x) - (toEnd V x).comp (toEnd V x) = 0
  exact sub_self _

private theorem commuting_pair (j x y : AdjointFiber V)
    (hr : Module.finrank ℂ V = 2) (hu : ‖j‖ = 1)
    (hx : originalAdjointCommutator V x j = 0)
    (hy : originalAdjointCommutator V y j = 0) :
    originalAdjointCommutator V x y = 0 := by
  let M : AdjointFiber V → Module.End ℂ V := fun a => (toEnd V a).toLinearMap
  have hn : ¬ ∃ d : ℂ, ∀ w : V, M j w = d • w := by
    rintro ⟨d,hd⟩
    have ht : LinearMap.trace ℂ V (M j) = 0 := j.property.2
    have hM : M j = d • LinearMap.id := by
      apply LinearMap.ext
      intro w
      exact hd w
    rw [hM,map_smul,LinearMap.trace_id,hr] at ht
    have hd₀ : d = 0 := by
      simp only [smul_eq_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_right (by norm_num)
    have hz : j = 0 := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      change M j s = (0 : V)
      rw [hd s,hd₀,zero_smul]
    rw [hz,norm_zero] at hu
    exact zero_ne_one hu
  have hcomm (a b : AdjointFiber V) (h : originalAdjointCommutator V a b = 0) :
      M b * M a = M a * M b := by
    symm
    have hab : M a * M b - M b * M a = 0 := congrArg M h
    exact sub_eq_zero.mp hab
  have hh := fiberEndCommuting hr (M j) (M x) (M y) hn (hcomm x j hx) (hcomm y j hy)
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  change toEnd V x (toEnd V y s) - toEnd V y (toEnd V x s) = 0
  exact sub_eq_zero.mpr (LinearMap.congr_fun hh s)

omit [FiniteDimensional ℂ V] in
private theorem interchange (x y z : AdjointFiber V)
    (h : originalAdjointCommutator V x y = 0) :
    originalAdjointCommutator V x (originalAdjointCommutator V y z) =
      originalAdjointCommutator V y (originalAdjointCommutator V x z) := by
  let X := toEnd V x
  let Y := toEnd V y
  let Z := toEnd V z
  have hxy : X * Y - Y * X = 0 := congrArg (toEnd V) h
  apply Subtype.ext
  change X * (Y * Z - Z * Y) - (Y * Z - Z * Y) * X =
    Y * (X * Z - Z * X) - (X * Z - Z * X) * Y
  apply sub_eq_zero.mp
  calc
    _ = (X*Y-Y*X)*Z - Z*(X*Y-Y*X) := by noncomm_ring
    _ = _ := by rw [hxy,zero_mul,mul_zero,sub_self]

private theorem interchange_right (x y z : AdjointFiber V)
    (h : originalAdjointCommutator V x y = 0) :
    originalAdjointCommutator V (originalAdjointCommutator V x z) y =
      originalAdjointCommutator V x (originalAdjointCommutator V z y) := by
  rw [bracket_swap V (originalAdjointCommutator V x z) y,← interchange V x y z h,bracket_swap V z y]
  exact (map_neg (originalAdjointCommutatorLinear V x) _).symm
end Fiber

theorem physical_commutation :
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
    (∀ q, φ q ≠ 0) → (∀ q, ‖j q 0‖ = 1) → (∀ q, Module.finrank ℂ (E.Fiber q) = 2) →
    (∀ (β : Tensor 1) (aH : Ah), WPhys 1 m aH β →
      (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) → A 1 m aH = 0) ∧
    ∀ z : U × ℝ, A 0 (m+1) z.1 = 0 →
      (∀ x, A 1 m x = 0 → L z x = 0) ∧
      Commute (A 1 m) (L z) ∧
      ∀ w : U × ℝ, A 0 (m+1) w.1 = 0 → Commute (L z) (L w) := by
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
    φ Br CF j χ cR A hA m Ah U L hL hφ hu hr
  obtain ⟨a,ha,hex,hPhys,hInj,_⟩ := physical_slot S hGeom j A hA
  have hz (p k : ℕ) : WPhys p k 0 0 := by
    let Z := JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
    filter_upwards [Lp.coeFn_zero Z 2 μ] with q hq
    change CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
      (fun _ => 1) (0 : Tensor p) q = φ q • ((0 : Lp Z 2 μ) q)
    rw [hq]
    change _ = φ q • (0 : Z)
    rw [smul_zero]
    let C := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := p) ad g q ASDDomains.coefficientBasis
    have read_zero_slot (t : Tensor p) :
        CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
          (fun _ => 1) t q = C (t q) := by
      apply PiLp.ext
      intro i
      simp [C,CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value]
    exact (read_zero_slot 0).trans (map_zero C)
  have hcart {p k : ℕ} (x : X p k) (t : Tensor p) (hx : A p k x = 0)
      (ht : WPhys p k x t) : ∀ᵐ q ∂μ, ∀ v, Br q (t q v) (j q 0) = 0 := by
    have h := (hInj φ hφ p k _ _ _ _ (hPhys φ p k x t ht) (hz p k)).mpr hx
    filter_upwards [h] with q hq
    intro v
    exact (ha p t q v).symm.trans (congrArg (fun r => r v) hq)
  have hs (z : U × ℝ) (h : A 0 (m+1) z.1 = 0) :
      ∃ f : Tensor 0, WPhys 0 (m+1) z.1 (f - z.2 • cR) ∧
        ∀ᵐ q ∂μ, Br q (f q 0) (j q 0) = 0 := by
    obtain ⟨t,ht⟩ := hex φ 0 (m+1) z.1
    refine ⟨t + z.2 • cR,by rw [add_sub_cancel_right]; exact ht,?_⟩
    filter_upwards [hcart _ _ h ht] with q hq
    let R := originalAdjointCommutatorLinear (E.Fiber q) (j q 0)
    have htj : R (t q 0) = 0 := (bracket_swap (E.Fiber q) (j q 0) (t q 0)).trans (by rw [show
      originalAdjointCommutator (E.Fiber q) (t q 0) (j q 0) = 0 from hq 0,neg_zero])
    have hjj : R (j q 0) = 0 := bracket_self (E.Fiber q) (j q 0)
    refine (bracket_swap (E.Fiber q) _ _).trans ?_
    change -R (t q 0 + z.2 • χ q • j q 0) = 0
    rw [map_add,map_smul,map_smul,htj,hjj,smul_zero,smul_zero,add_zero,neg_zero]
  have hvec {q : P} (v : Fin 1 → Tan q) : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  constructor
  · intro β aH hβ hcol
    apply (hInj φ hφ 1 m _ _ _ _ (hPhys φ 1 m aH β hβ) (hz 1 m)).mp
    filter_upwards [] with q
    apply ContinuousMultilinearMap.ext
    intro v
    obtain ⟨r,hr⟩ := hcol q v
    rw [ha,hr]
    let F := originalAdjointCommutatorLinear (E.Fiber q) (j q 0)
    have hself : F (j q 0) = 0 := bracket_self (E.Fiber q) (j q 0)
    change originalAdjointCommutator (E.Fiber q) (r • j q 0) (j q 0) = 0
    rw [bracket_swap]
    change -F (r • j q 0) = 0
    rw [map_smul,hself,smul_zero,neg_zero]
  intro z hz0
  obtain ⟨f,hf,hfj⟩ := hs z hz0
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht⟩ := hex φ 1 m x
    obtain ⟨u,hu',hbu⟩ := hL z x f t hf ht
    apply (hInj φ hφ _ _ _ _ _ _ hu' (hz 1 m)).mp
    filter_upwards [hfj,hcart x t hx ht] with q hq hq'
    apply ContinuousMultilinearMap.ext
    intro v
    rw [hvec v,hbu]
    exact commuting_pair (E.Fiber q) (j q 0) _ _ (hr q) (hu q) hq (hq' _)
  · show (A 1 m) * L z = L z * (A 1 m)
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨t,ht⟩ := hex φ 1 m x
    obtain ⟨u,hu',hbu⟩ := hL z x f t hf ht
    obtain ⟨v,hv,hbv⟩ := hL z _ f _ hf (hPhys φ 1 m x t ht)
    apply (hInj φ hφ _ _ _ _ _ _ (hPhys φ 1 m _ _ hu') hv).mp
    filter_upwards [hfj] with q hq
    apply ContinuousMultilinearMap.ext
    intro w
    rw [hvec w,ha,hbu,hbv,ha]
    exact interchange_right (E.Fiber q) _ _ _ hq
  · intro w hw
    obtain ⟨g,hg,hgj⟩ := hs w hw
    show L z * L w = L w * L z
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨t,ht⟩ := hex φ 1 m x
    obtain ⟨u,hu',hbu⟩ := hL z x f t hf ht
    obtain ⟨v,hv,hbv⟩ := hL w x g t hg ht
    obtain ⟨u',hu'',hbu'⟩ := hL z _ f _ hf hv
    obtain ⟨v',hv',hbv'⟩ := hL w _ g _ hg hu'
    apply (hInj φ hφ _ _ _ _ _ _ hu'' hv').mp
    filter_upwards [hfj,hgj] with q hq hq'
    apply ContinuousMultilinearMap.ext
    intro y
    rw [hvec y,hbu',hbv',hbu,hbv]
    exact interchange (E.Fiber q) _ _ _
      (commuting_pair (E.Fiber q) (j q 0) _ _ (hr q) (hu q) hq hq')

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
    (∀ q, φ q ≠ 0) → (∀ q, ‖j q 0‖ = 1) → (∀ q, Module.finrank ℂ (E.Fiber q) = 2) →
    (∀ (β : Tensor 1) (aH : Ah), WPhys 1 m aH β →
      (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) → A 1 m aH = 0) ∧
    ∀ z : U × ℝ, A 0 (m+1) z.1 = 0 →
      (∀ x, A 1 m x = 0 → L z x = 0) ∧
      Commute (A 1 m) (L z) ∧
      ∀ w : U × ℝ, A 0 (m+1) w.1 = 0 → Commute (L z) (L w) := physical_commutation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCartanRowsCommuteWithEveryPhysicalAction
