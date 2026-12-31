import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSmoothCompactFunctionHasItsAllOrderNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward

universe u

section LocalityAndLinearity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem covariant_germ_zero
    (A : CovariantDerivative (𝓡 n) F V) (σ : (x : M) → V x) {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, σ y = 0) : A σ x = 0 := by
  have hd₀ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) (Bundle.zeroSection F V) x :=
    Bundle.mdifferentiableAt_zeroSection (IB := 𝓡 n) ℝ V
  have hsec : (fun y => (⟨y, σ y⟩ : TotalSpace F V)) =ᶠ[𝓝 x] Bundle.zeroSection F V := by
    filter_upwards [hσ] with y hy
    change (⟨y, σ y⟩ : TotalSpace F V) = ⟨y, 0⟩
    rw [hy]
  have hd := hd₀.congr_of_eventuallyEq hsec
  have ha := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hd₀
    (Filter.univ_mem : Set.univ ∈ 𝓝 x) hσ
  change A σ x = A (0 : (y : M) → V y) x at ha
  rw [ha, CovariantDerivative.zero, Pi.zero_apply]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem jet_sections_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    {O : Set M} (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) :
    ∀ (k : ℕ) (X : Fin (CovariantSobolev.tensorRank p k) →
        CovariantSobolev.VectorField (n := n) (M := M)) (x : M), x ∈ O →
      CovariantSobolev.iteratedCovariantJet F g A T k X x = 0 := by
  intro k
  induction k with
  | zero =>
    intro X x hx
    simp [CovariantSobolev.iteratedCovariantJet, hT x hx]
  | succ k ih =>
    intro X x hx
    let Y := fun i : Fin (CovariantSobolev.tensorRank p k) => X i.succ
    let σ := CovariantSobolev.iteratedCovariantJet F g A T k Y
    have hσ : ∀ᶠ y in 𝓝 x, σ y = 0 :=
      Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => ih Y y hy
    have ha := covariant_germ_zero A σ hσ
    let z₀ : Fin (CovariantSobolev.tensorRank p (k + 1)) := (0 : Fin (CovariantSobolev.tensorRank p k + 1))
    change A σ x (X z₀ x) - (∑ i,
      CovariantSobolev.iteratedCovariantJet F g A T k
        (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X z₀))) x) = 0
    rw [ha, zero_apply, Finset.sum_eq_zero (fun _ _ => ih _ x hx), sub_zero]

omit [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem weighted_jets_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p) {O : Set M}
    (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) (j : ℕ) (x : M) (hx : x ∈ O) :
    CovariantSobolev.weightedJet F g A b (fun _ => 1) T j x = 0 := by
  apply WithLp.ofLp_injective 2
  funext a
  have hz : CovariantSobolev.jetAt F g A T j x (fun i =>
      CovariantSobolev.metricFrame g x (a.1 i)) = 0 :=
    jet_sections_zero_on_open g A T hO hT j _ x hx
  simp [CovariantSobolev.weightedJet, hz]

end LocalityAndLinearity

section AdjointJetLinearity

set_option linter.style.haveILetI false in
private theorem smooth_add
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ}
      (T S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T + S) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T S hT hS q index
  apply ((hT q index).add (hS q index)).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).linear ℝ hz.2).1 _ _

set_option linter.style.haveILetI false in
private theorem smooth_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ c : ℝ, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (c • T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T hT c q index
  apply ((hT q index).const_smul c).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).linear ℝ hz.2).2 _ _

set_option linter.style.haveILetI false in
private theorem smooth_sub
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ}
      (T S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T - S) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T S hT hS
  have heq : T - S = T + (-1 : ℝ) • S := by
    funext q
    rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_eq_add_neg, neg_one_smul ℝ (S q)]
  rw [heq]
  exact smooth_add E J T ((-1 : ℝ) • S) hT (smooth_smul E J S hS (-1))

set_option linter.style.haveILetI false in
private theorem smooth_smul_fun
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ φ →
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => φ q • T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ p T hT
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro U hU Y hY q hq
  have hTloc := ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mp hT)
    U hU Y hY q hq
  have hAt := hTloc.contMDiffAt (hU.mem_nhds hq)
  exact ((hφ q).smul_section hAt).contMDiffWithinAt

set_option linter.style.haveILetI false in
private theorem first_add
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hS : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S),
      (fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val (T + S)
        (smooth_add E J T S hT hS) q) =
      (fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q +
        AdjointFirstCovariantTensor.firstTensor E J g D.val S hS q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T S hT hS
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [add_apply]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val (T + S)
      (smooth_add E J T S hT hS) q v =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (T + S) 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val
      (T + S) (smooth_add E J T S hT hS) q) v]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q v =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val T hT q) v]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val S hS q v =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val S 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val S hS q) v]
  let Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun i => FiberBundle.extend (Model 4) (v i.succ)
  have hY : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    fun i => FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
  have hTe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT q Y hY
  have hSe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J S hS q Y hY
  have hcov := D.val.isCovariantDerivativeOnUniv.add hTe hSe
  simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep, Pi.add_apply, add_apply] at *
  change D.val ((fun x => T x (fun i => Y i x)) +
      (fun x => S x (fun i => Y i x))) q _ - _ = _
  rw [hcov]
  simp only [add_apply, Finset.sum_add_distrib]
  abel

set_option linter.style.haveILetI false in
private theorem first_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ),
      (fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val (c • T)
        (smooth_smul E J T hT c) q) =
      c • (fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT c
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.smul_apply, smul_apply]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val (c • T)
      (smooth_smul E J T hT c) q v =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (c • T) 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val
      (c • T) (smooth_smul E J T hT c) q) v]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q v =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val T hT q) v]
  let Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun i => FiberBundle.extend (Model 4) (v i.succ)
  have hY : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    fun i => FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
  have hTe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT q Y hY
  have hcov := D.val.isCovariantDerivativeOnUniv.smul_const c hTe
  simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep, Pi.smul_apply, smul_apply] at *
  change D.val (c • (fun x => T x (fun i => Y i x))) q _ - _ = _
  rw [hcov]
  simp only [smul_apply, Finset.smul_sum, smul_sub]
  rfl

set_option linter.style.haveILetI false in
private theorem jet_add
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hS : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S) (j : ℕ),
      AdjointHigherCovariantJets.smoothJetTensor E J g A D (T + S)
        (smooth_add E J T S hT hS) j =
      AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j +
        AdjointHigherCovariantJets.smoothJetTensor E J g A D S hS j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T S hT hS j
  induction j with
  | zero => simp only [AdjointHigherCovariantJets.smoothJetTensor_zero]
  | succ j ih =>
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ,
      AdjointHigherCovariantJets.smoothJetTensor_succ,
      AdjointHigherCovariantJets.smoothJetTensor_succ]
    have heq : (⟨AdjointHigherCovariantJets.smoothJetTensor E J g A D (T + S)
        (smooth_add E J T S hT hS) j,
        AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D (T + S)
          (smooth_add E J T S hT hS) j⟩ :
        {x : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E)
            (CovariantSobolev.tensorRank p j) //
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel x}) =
        ⟨_, smooth_add E J _ _
          (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j)
          (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D S hS j)⟩ :=
      Subtype.ext ih
    have hc := congrArg (fun x => fun q =>
      AdjointFirstCovariantTensor.firstTensor E J g D.val x.val x.property q) heq
    exact hc.trans (first_add E J g A D _ _
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D S hS j))

set_option linter.style.haveILetI false in
private theorem jet_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ) (j : ℕ),
      AdjointHigherCovariantJets.smoothJetTensor E J g A D (c • T)
        (smooth_smul E J T hT c) j =
      c • AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT c j
  induction j with
  | zero => simp only [AdjointHigherCovariantJets.smoothJetTensor_zero]
  | succ j ih =>
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ,
      AdjointHigherCovariantJets.smoothJetTensor_succ]
    have heq : (⟨AdjointHigherCovariantJets.smoothJetTensor E J g A D (c • T)
        (smooth_smul E J T hT c) j,
        AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D (c • T)
          (smooth_smul E J T hT c) j⟩ :
        {x : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E)
            (CovariantSobolev.tensorRank p j) //
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel x}) =
        ⟨_, smooth_smul E J _
          (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j) c⟩ :=
      Subtype.ext ih
    have hc := congrArg (fun x => fun q =>
      AdjointFirstCovariantTensor.firstTensor E J g D.val x.val x.property q) heq
    exact hc.trans (first_smul E J g A D _
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j) c)

set_option linter.style.haveILetI false in
private theorem jetAt_add
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S →
      ∀ (j : ℕ) (q : ASDGeometry.Complement G)
      (v : Fin (CovariantSobolev.tensorRank p j) → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (T + S) j q v =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T j q v +
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val S j q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T S hT hS j q v
  have h := congrFun (jet_add E J g A D T S hT hS j) q
  have h' := congrArg (fun t => t v) h
  simpa only [Pi.add_apply, add_apply,
    AdjointHigherCovariantJets.smoothJetTensor_full_value] using h'

set_option linter.style.haveILetI false in
private theorem jetAt_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (c : ℝ) (j : ℕ) (q : ASDGeometry.Complement G)
      (v : Fin (CovariantSobolev.tensorRank p j) → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (c • T) j q v =
        c • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T j q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT c j q v
  have h := congrFun (jet_smul E J g A D T hT c j) q
  have h' := congrArg (fun t => t v) h
  simpa only [Pi.smul_apply, smul_apply,
    AdjointHigherCovariantJets.smoothJetTensor_full_value] using h'

set_option linter.style.haveILetI false in
private theorem weightedJet_add
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S → ∀ (j : ℕ),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) (T + S) j =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T j +
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) S j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T S hT hS j
  funext q
  apply WithLp.ofLp_injective 2
  funext index
  simp only [CovariantSobolev.weightedJet, Pi.add_apply, WithLp.ofLp_add, WithLp.ofLp_toLp,
    jetAt_add E J g A D T S hT hS j, CovariantSobolev.metricFiberCoefficient, map_add,
    Finsupp.add_apply, Finset.mul_sum, Finset.sum_add_distrib, mul_add]

set_option linter.style.haveILetI false in
private theorem weightedJet_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T → ∀ (c : ℝ) (j : ℕ),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) (c • T) j =
      c • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT c j
  funext q
  apply WithLp.ofLp_injective 2
  funext index
  simp only [CovariantSobolev.weightedJet, Pi.smul_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    jetAt_smul E J g A D T hT c j, CovariantSobolev.metricFiberCoefficient, map_smul,
    Finsupp.smul_apply, Finset.mul_sum, smul_eq_mul]
  congr 1
  funext i
  ring

set_option linter.style.haveILetI false in
private theorem weightedJet_sub
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S → ∀ (j : ℕ),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) (T - S) j =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T j -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) S j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T S hT hS j
  have heq : T - S = T + (-1 : ℝ) • S := by
    funext q
    rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_eq_add_neg, neg_one_smul ℝ (S q)]
  rw [heq, weightedJet_add E J g A D T ((-1 : ℝ) • S) hT (smooth_smul E J S hS (-1)) j,
    weightedJet_smul E J g A D S hS (-1) j]
  funext q
  simp [sub_eq_add_neg]

set_option linter.style.haveILetI false in
private theorem pullback_sub
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (f : ASDGeometry.Complement G → ASDGeometry.Complement G)
      {p : ℕ} (T₁ T₂ : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      originalActualAdjointTensorPullback E J side f (T₁ - T₂) =
        originalActualAdjointTensorPullback E J side f T₁ -
        originalActualAdjointTensorPullback E J side f T₂ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side f p T₁ T₂
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.sub_apply, sub_apply, original_actual_adjoint_tensor_pullback_full_value,
    ← original_actual_adjoint_end_coefficient_linear_full_value, map_sub]

end AdjointJetLinearity

section RegularChartCutoffBound

private def wordDerivative {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V → F) : List V → V → F
  | [] => f
  | d :: ds => fun x => fderiv ℝ (wordDerivative f ds) x d

private theorem wordDerivative_foldr {V F I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (dir : I → V) (word : List I) :
    wordDerivative f (word.map dir) =
      word.foldr (fun i g x => fderiv ℝ g x (dir i)) f := by
  induction word with
  | nil => rfl
  | cons i s ih => simp only [List.map_cons, wordDerivative, List.foldr_cons, ih]

private theorem wordDerivative_congr_on {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set V} (hU : IsOpen U)
    {f f' : V → F} (hf : EqOn f f' U) (word : List V) :
    EqOn (wordDerivative f word) (wordDerivative f' word) U := by
  induction word with
  | nil => exact hf
  | cons d s ih =>
    intro x hx
    have h : wordDerivative f s =ᶠ[𝓝 x] wordDerivative f' s :=
      (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono (fun _ hy => ih hy)
    exact DFunLike.congr_fun h.fderiv_eq d

private theorem fixedDirections_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : ℕ → Type*) [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
    (d d' : ℕ → V) (f : V → W 0) (n : ℕ) (h : ∀ j < n, d j = d' j) :
    originalFixedDirectionalIterate W V d f n = originalFixedDirectionalIterate W V d' f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [originalFixedDirectionalIterate, h n (Nat.lt_succ_self _),
      ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))]

private theorem exists_fixedDirections {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : ℕ → Type*) [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
    (word : List V) : ∃ dirs : ℕ → V, ∀ f : V → W 0,
      originalFixedDirectionalIterate W V dirs f word.length = wordDerivative f word := by
  induction word with
  | nil => exact ⟨fun _ => 0, fun _ => rfl⟩
  | cons d s ih =>
    obtain ⟨dirs, hDirs⟩ := ih
    let d' (n : ℕ) := if n = s.length then d else dirs n
    refine ⟨d', ?_⟩
    intro f
    have hBefore := fixedDirections_congr W d' dirs f s.length (fun j hj => by
      simp only [d', ite_eq_right (Nat.ne_of_lt hj)])
    have hLast : d' s.length = d := by simp [d']
    simp only [List.length_cons, originalFixedDirectionalIterate, hBefore, hDirs,
      hLast, wordDerivative]

private theorem nonnegPrefixSum_le {k m : ℕ} (h : m ≤ k) (v : ℕ → ℝ)
    (hv : ∀ n, 0 ≤ v n) :
    (∑ i : Fin (m + 1), v i.val) ≤ (m + 1 : ℝ) * ∑ i : Fin (k + 1), v i.val := by
  calc
    _ ≤ ∑ _ : Fin (m + 1), ∑ i : Fin (k + 1), v i.val := by
      apply Finset.sum_le_sum
      intro i _
      let j : Fin (k + 1) := ⟨i.val, i.isLt.trans_le (Nat.succ_le_succ h)⟩
      exact Finset.single_le_sum (f := fun j : Fin (k + 1) => v j.val)
        (fun l _ => hv l.val) (Finset.mem_univ j)
    _ = _ := by simp [Nat.cast_add]

set_option linter.style.haveILetI false in
private theorem regular_chart_cutoff_jet_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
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
    let Dref := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    S.GeometryConditions →
    ∀ (φ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ φ →
    ∀ (a : P),
      let U := AdjointTensorChartReadout.chartDomain E J a;
      let c := extChartAt (𝓡 4) a;
      ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ U → ∀ k : ℕ,
      ∃ B ≥ (0 : ℝ), ∀ (T : ASDAdjoint.CovariantTensor E 0),
        CovariantSobolev.SmoothTensor ad T →
        let Tφ : ASDAdjoint.CovariantTensor E 0 := fun q => φ q • T q;
        let JetNorm := fun (T : ASDAdjoint.CovariantTensor E 0) n q =>
          ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
            (fun _ => 1) T n q‖;
        ∀ (z : Model 4), z ∈ Q → ∀ j : Fin (k + 1),
          JetNorm Tφ j.val (c.symm z) ≤ B * ∑ l : Fin (k + 1), JetNorm T l.val (c.symm z) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Dref ad hGeom φ hφ a U c Q hQ hQU k
  classical
  let Aref := S.reference.val.val
  let ψ := φ ∘ c.symm
  have hψ : ContDiffOn ℝ ∞ ψ U :=
    ((hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn).mono (fun _ hz => hz.1)
  have hOpen := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  let d := EuclideanSpace.basisFun (Fin 4) ℝ
  let word (n : ℕ) (i : Fin n → Fin 4) := (List.ofFn i).map d
  let bF := stdOrthonormalBasis ℝ ad
  let W := OriginalTensorJetReadoutSpace ASDDomains.coefficientDimension 0
  let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
  have hWord (j : Fin (k + 1)) (i : Fin j.val → Fin 4) :
      ∃ dirs : ℕ → Model 4, ∀ f : Model 4 → W 0,
        originalFixedDirectionalIterate W (Model 4) dirs f j.val =
          wordDerivative f (word j.val i) := by
    simpa only [word, List.length_map, List.length_ofFn] using exists_fixedDirections W (word j.val i)
  choose dirs hDirs using hWord
  have hLower (j : Fin (k + 1)) (i : Fin j.val → Fin 4) :=
    original_actual_compact_chart_uniform_mixed_derivative_estimate E J g Aref Dref a bF
      0 (dirs j i) ψ hψ j.val Q hQ hQU
  choose B hB hLowerValue using hLower
  have hUpper (j : Fin (k + 1)) :=
    OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.the_same_original_regular_covariant_jets_are_finite_smooth_ordered_coordinate_jet_combinations
      S hGeom S.reference Dref a j.val
  choose coeff _hCoeffSmooth hCoeffValue hNative hCoeffBound using hUpper
  have hCompact (j : Fin (k + 1)) := hCoeffBound j Q hQ hQU
  choose D hD hUpperValue using hCompact
  let A : ℝ := ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, B j i
  have hA : 0 ≤ A :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg fun i _ => (hB j i).le)
  have hBA (j : Fin (k + 1)) (i : Fin j.val → Fin 4) : B j i ≤ A :=
    (Finset.single_le_sum (fun i _ => (hB j i).le) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l : Fin (k + 1) => ∑ i : Fin l.val → Fin 4, B l i)
        (fun l _ => Finset.sum_nonneg fun i _ => (hB l i).le) (Finset.mem_univ j))
  let count (m : ℕ) : ℝ := ∑ l : Fin (m + 1), (Fintype.card (Fin l.val → Fin 4) : ℝ)
  have hCount (m : ℕ) : 0 ≤ count m :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let E₀ : ℝ := ∑ j : Fin (k + 1), D j * count j.val
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg (fun j _ => mul_nonneg (hD j).le (hCount j.val))
  let C₀ : ℝ := A * (k + 1)
  have hC₀ : 0 ≤ C₀ := mul_nonneg hA (by positivity)
  refine ⟨E₀ * C₀, mul_nonneg hE₀ hC₀, ?_⟩
  intro T hT Tφ JetNorm z hz j
  have hSmooth : CovariantSobolev.SmoothTensor ad Tφ := smooth_smul_fun E J φ hφ T hT
  let q := c.symm z
  let R : ℝ := ∑ l : Fin (k + 1), JetNorm T l.val q
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hzU := hQU hz
  have hPhysical (T' : ASDAdjoint.CovariantTensor E 0)
      (hT' : CovariantSobolev.SmoothTensor ad T') (n : ℕ) :
      ‖originalActualTensorJetChartFamily E J g Aref Dref a bF 0 T' hT' n z‖ = JetNorm T' n q := by
    let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T' hT' n
    have hNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC
      E J g a bF ASDDomains.coefficientBasis Tj z hzU
    have hid := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T' n q (Tj q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T' hT' n q).symm
    simp only [one_smul] at hid
    rw [← hid] at hNorm
    exact hNorm
  have hOrdinary : EqOn (read0 Tφ) (fun y => ψ y • read0 T y) U := by
    intro y _hy
    apply WithLp.ofLp_injective 2
    funext i
    simp only [read0, AdjointTensorChartReadout.localReadout, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, ψ, c, Function.comp_apply, Tφ,
      smul_apply, map_smul, real_inner_smul_left, smul_eq_mul]
  have hOrd (l : Fin (k + 1)) (i : Fin l.val → Fin 4) :
      ‖wordDerivative (read0 Tφ) (word l.val i) z‖ ≤ C₀ * R := by
    have hReadBound := hLowerValue l i T hT z hz
    rw [wordDerivative_congr_on hOpen hOrdinary (word l.val i) hzU]
    have hFixed :
        originalFixedDirectionalIterate W (Model 4) (dirs l i) (fun y => ψ y • read0 T y) l.val z =
          wordDerivative (fun y => ψ y • read0 T y) (word l.val i) z :=
      congrFun (hDirs l i (fun y => ψ y • read0 T y)) z
    have hPhysicalBound :
        ‖originalFixedDirectionalIterate W (Model 4) (dirs l i)
            (fun y => ψ y • read0 T y) l.val z‖ ≤
          B l i * ∑ n : Fin (l.val + 1), JetNorm T n.val q := by
      refine hReadBound.trans_eq (congrArg (fun x : ℝ => B l i * x) ?_)
      exact Finset.sum_congr rfl (fun n _ => hPhysical T hT n.val)
    have hpref := nonnegPrefixSum_le (Nat.le_of_lt_succ l.isLt)
      (fun n => JetNorm T n q) (fun _ => norm_nonneg _)
    have hm : (l.val + 1 : ℝ) ≤ (k + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ l.isLt)
    calc
      _ = _ := congrArg norm hFixed.symm
      _ ≤ B l i * ∑ n : Fin (l.val + 1), JetNorm T n.val q := hPhysicalBound
      _ ≤ A * ((k + 1) * R) := mul_le_mul (hBA l i)
        (hpref.trans (mul_le_mul_of_nonneg_right hm hR)) (Finset.sum_nonneg fun _ _ => norm_nonneg _) hA
      _ = _ := by dsimp [C₀]; ring
  let cap (l : Fin (j.val + 1)) : Fin (k + 1) :=
    ⟨l.val, l.isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))⟩
  have hSum :
      (∑ l : Fin (j.val + 1), ∑ i : Fin l.val → Fin 4,
        ‖wordDerivative (read0 Tφ) (word l.val i) z‖) ≤ count j.val * (C₀ * R) := by
    dsimp only [count]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    calc
      _ ≤ ∑ _i : Fin l.val → Fin 4, C₀ * R := Finset.sum_le_sum fun i _ => hOrd (cap l) i
      _ = _ := by simp
  let J₀ (l : Fin (j.val + 1)) (i : Fin l.val → Fin 4) :=
    wordDerivative (read0 Tφ) (word l.val i) z
  have hsmooth := AdjointTensorChartReadout.localReadout_smooth E J g a bF Tφ hSmooth
  have hEval := hCoeffValue j (read0 Tφ) hsmooth z hzU
  have hNat := hNative j Tφ hSmooth z hzU
  have hRead :
      originalActualTensorJetChartFamily E J g Aref Dref a bF 0 Tφ hSmooth j.val z =
        ∑ l : Fin (j.val + 1), ∑ i : Fin l.val → Fin 4, coeff j l i z (J₀ l i) :=
    hNat.symm.trans (by simpa only [J₀, word, wordDerivative_foldr] using hEval)
  have hTotal : D j * count j.val ≤ E₀ :=
    Finset.single_le_sum (fun l _ => mul_nonneg (hD l).le (hCount l.val)) (Finset.mem_univ j)
  calc
    _ = ‖originalActualTensorJetChartFamily E J g Aref Dref a bF 0 Tφ hSmooth j.val z‖ :=
      (hPhysical Tφ hSmooth j.val).symm
    _ = _ := congrArg norm hRead
    _ ≤ D j * ∑ l : Fin (j.val + 1), ∑ i : Fin l.val → Fin 4, ‖J₀ l i‖ :=
      hUpperValue j J₀ z hz
    _ ≤ D j * (count j.val * (C₀ * R)) := mul_le_mul_of_nonneg_left hSum (hD j).le
    _ = (D j * count j.val) * C₀ * R := by ring
    _ ≤ E₀ * C₀ * R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTotal hC₀) hR

end RegularChartCutoffBound

section ForwardPushAndMeasureHelpers

set_option linter.style.haveILetI false in
private theorem actual_smooth_pullback_norms
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    let P := ASDGeometry.Complement S.completion;
    ∀ (side : Bool) (region : Set P), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P), f.source = region →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ region, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : UnitS3 × Completion.PositiveTime) (_ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side z hz) =
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement S.completion side z hz a ha)) →
      ∀ (T Tχ : ASDAdjoint.CovariantTensor S.bundle 0)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hTχ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tχ),
      ∀ q ∈ region,
        (∀ᶠ y in 𝓝 q, Tχ y = originalActualAdjointTensorPullback S.bundle S.adjoint side f T y) →
        originalActualAdjointEndCoefficient S.bundle side q (Tχ q 0) =
          originalActualAdjointEndCoefficient S.bundle side (f q) (T (f q) 0) ∧
        ∀ (k : ℕ) (v : Fin (CovariantSobolev.tensorRank 0 k) → TangentSpace (𝓡 4) q),
          originalActualAdjointEndCoefficient S.bundle side q
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint Tχ hTχ k q v) =
          originalActualAdjointEndCoefficient S.bundle side (f q)
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T hT k (f q)
              (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P side region hregion hread a ha f hsource hf hfi hmetric hforward T Tχ hT hTχ q hq hnear
  have hMetric' : ∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q, _ :=
    fun x hx v w => hmetric x (hsource ▸ hx) v w
  have hGerm := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
    S.bundle S.adjoint S.boundary S.reference hS.ends S.nativeAdjoint S.metricData.metric
    side region hregion hread a ha f hsource hf hfi hMetric' hforward Tχ T hTχ hT q hq hnear
  have hiq : (originalActualAdjointEndCoefficientLinear S.bundle side q).IsInvertible := by
    obtain ⟨z, hz, _, rfl⟩ := (hread q).mp hq
    exact original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle side z hz
  constructor
  · have h0 := original_actual_tensor_pullback_coefficient_at_vectors S.bundle S.adjoint side f
      Tχ T q hiq (Filter.Eventually.self_of_nhds (x := q) hnear) 0 0
      (fun i => Fin.elim0 i)
    exact h0.symm
  · intro k v
    exact (original_actual_tensor_pullback_coefficient_at_vectors
      S.bundle S.adjoint side f
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint Tχ hTχ k)
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT k) q hiq
      (Filter.Eventually.self_of_nhds (x := q) (hGerm k))
      v (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)) (fun _ => rfl)).symm

set_option linter.style.haveILetI false in
private theorem chi_far_smooth_and_values
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (region tail Kset : Set P),
      IsOpen tail → IsCompact Kset → Kset ⊆ region →
    ∀ (f : OpenPartialHomeomorph P P),
      f.source = region → f.target = tail →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ → tsupport χ ⊆ Kset →
      ∃ χFar : P → ℝ,
        IsCompact (f '' Kset) ∧ f '' Kset ⊆ tail ∧
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χFar ∧ tsupport χFar ⊆ f '' Kset ∧
        (∀ q ∈ region, χFar (f q) = χ q) ∧
        (∀ q, q ∉ f '' Kset → χFar q = 0) := by
  classical
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro region tail Kset htail hKcomp hKreg f hsource htarget hfi χ hχ hχSupp
  let χFar : P → ℝ := fun q => if q ∈ tail then χ (f.symm q) else 0
  have hFKcomp : IsCompact (f '' Kset) :=
    hKcomp.image_of_continuousOn (f.continuousOn.mono (hsource.symm ▸ hKreg))
  have hFKtail : f '' Kset ⊆ tail := by
    rintro _ ⟨q, hqK, rfl⟩
    exact htarget ▸ f.map_source (hsource.symm ▸ hKreg hqK)
  have hZeroOut (q : P) (hq : q ∉ f '' Kset) : χFar q = 0 := by
    change (if q ∈ tail then χ (f.symm q) else 0) = 0
    by_cases hqt : q ∈ tail
    · rw [ite_eq_left hqt]
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      apply hq
      refine ⟨f.symm q, hχSupp ht, ?_⟩
      exact f.right_inv (htarget.symm ▸ hqt)
    · exact ite_eq_right hqt
  have hSupp : tsupport χFar ⊆ f '' Kset := by
    apply closure_minimal _ hFKcomp.isClosed
    intro q hq
    by_contra hn
    exact hq (hZeroOut q hn)
  have hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χFar := by
    intro q
    by_cases hqt : q ∈ tail
    · have hqT : q ∈ f.target := htarget.symm ▸ hqt
      have hComp : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (fun y => χ (f.symm y)) q :=
        (hχ (f.symm q)).comp q ((hfi q hqT).contMDiffAt (f.open_target.mem_nhds hqT))
      apply hComp.congr_of_eventuallyEq
      filter_upwards [htail.mem_nhds hqt] with y hy
      change (if y ∈ tail then χ (f.symm y) else 0) = χ (f.symm y)
      exact ite_eq_left hy
    · have hNotFK : q ∉ f '' Kset := fun h => hqt (hFKtail h)
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hFKcomp.isClosed.isOpen_compl.mem_nhds hNotFK] with y hy
      exact hZeroOut y hy
  have hVal (q : P) (hq : q ∈ region) : χFar (f q) = χ q := by
    have hfq : f q ∈ tail := htarget ▸ f.map_source (hsource.symm ▸ hq)
    change (if f q ∈ tail then χ (f.symm (f q)) else 0) = χ q
    rw [ite_eq_left hfq, f.left_inv (hsource.symm ▸ hq)]
  exact ⟨χFar, hFKcomp, hFKtail, hSmooth, hSupp, hVal, hZeroOut⟩

set_option linter.style.haveILetI false in
private theorem push_cut_zero_tensor_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (region tail : Set (ASDGeometry.Complement G)),
      IsOpen region → tail ⊆ region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      f.source = region → f.target = tail →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
    ∀ (χFar : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χFar →
      tsupport χFar ⊆ tail →
    ∀ (U : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (fun q => χFar q • originalActualAdjointTensorPullback E J side f.symm U q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side region tail hregion htailSub hread f hsource htarget hfi χFar hχFar hsupp U hU
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro Uopen _hUopen Y _hY q _hq
  change ContMDiffWithinAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
    (fun y => (⟨y, χFar y • originalActualAdjointTensorPullback E J side f.symm U y (fun i => Y i y)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) Uopen q
  by_cases hqt : q ∈ tail
  · let Ssec : ASDAdjoint.Section E := fun y => U y 0
    have hSsec : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨y, Ssec y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) Set.univ := by
      have hEv := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J U hU Set.univ isOpen_univ
        (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
      refine hEv.congr (fun y _ => ?_)
      apply congrArg (fun v : ASDAdjoint.Fiber E y =>
        (⟨y, v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
      apply congrArg (U y)
      funext i
      exact Fin.elim0 i
    have hqTarget : q ∈ f.target := htarget.symm ▸ hqt
    have hfqReg : f.symm q ∈ region := hsource ▸ f.map_target hqTarget
    have hSAt : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨y, Ssec y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) (f.symm q) :=
      (hSsec (f.symm q) (Set.mem_univ _)).contMDiffAt Filter.univ_mem
    have hfqbase : (f.symm q).val ∈ (if side then E.outer else E.inner).baseSet := by
      obtain ⟨z, hz, _, hzq⟩ := (hread (f.symm q)).mp hfqReg
      rw [← hzq]
      let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
      cases side
      · exact E.inner_end ⟨ep, rfl⟩
      · exact E.outer_end ⟨ep, rfl⟩
    let F : ASDGeometry.Complement G → ASDAdjoint.AdjointModel :=
      fun y => originalActualAdjointEndCoefficient E side (f.symm y) (Ssec (f.symm y))
    have hF : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞ F q :=
      (original_actual_local_smooth_adjoint_end_coefficient E J side Ssec (f.symm q) hfqbase hSAt).comp q
        ((hfi q hqTarget).contMDiffAt (f.open_target.mem_nhds hqTarget))
    have hnear : ∀ᶠ y in 𝓝 q, (originalActualAdjointEndCoefficientLinear E side y).IsInvertible := by
      filter_upwards [hregion.mem_nhds (htailSub hqt)] with y hy
      obtain ⟨z, hz, _, hzy⟩ := (hread y).mp hy
      rw [← hzy]
      exact original_actual_adjoint_end_coefficient_linear_isInvertible E side z hz
    obtain ⟨z, hz, _, hzq⟩ := (hread q).mp (htailSub hqt)
    have hInv := original_actual_inverse_end_coefficient_applied_local_smooth E J side z hz
      (by simpa only [hzq] using hnear) F (by simpa only [hzq] using hF)
    rw [hzq] at hInv
    have hPullAt : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨y, originalActualAdjointTensorPullback E J side f.symm U y (fun i => Y i y)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
      apply hInv.congr_of_eventuallyEq
      refine Filter.Eventually.of_forall (fun y => ?_)
      apply congrArg (fun v : ASDAdjoint.Fiber E y =>
        (⟨y, v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
      rw [original_actual_adjoint_tensor_pullback_full_value]
      apply congrArg (originalActualAdjointEndCoefficientLinear E side y).inverse
      apply congrArg (originalActualAdjointEndCoefficient E side (f.symm y))
      apply congrArg (U (f.symm y))
      funext i
      exact Fin.elim0 i
    exact ((hχFar q).smul_section hPullAt).contMDiffWithinAt
  · have hqnt : q ∉ tsupport χFar := fun h => hqt (hsupp h)
    have heχ : χFar =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hqnt
    have hz : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨y, (0 : ASDAdjoint.Fiber E y)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
      (contMDiff_zeroSection ℝ (ASDAdjoint.Fiber E)).contMDiffAt
    apply ContMDiffAt.contMDiffWithinAt
    apply hz.congr_of_eventuallyEq
    filter_upwards [heχ] with y hy
    change χFar y = (0 : ℝ) at hy
    rw [hy, zero_smul]

set_option linter.style.haveILetI false in
private theorem chi_smul_eq_pullback_pushCut
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (region tail : Set (ASDGeometry.Complement G)),
      tail ⊆ region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement G) (ASDGeometry.Complement G)),
      f.source = region → f.target = tail →
    ∀ (χ χFar : ASDGeometry.Complement G → ℝ),
      (∀ q ∈ region, χFar (f q) = χ q) →
    ∀ (U : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 0)
      (q : ASDGeometry.Complement G), q ∈ region →
      (fun y => χ y • U y) q =
        originalActualAdjointTensorPullback E J side f
          (fun y => χFar y • originalActualAdjointTensorPullback E J side f.symm U y) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side region tail htailSub hread f hsource htarget χ χFar hχVal U q hq
  have hfqTail : f q ∈ tail := htarget ▸ f.map_source (hsource.symm ▸ hq)
  have hfqReg : f q ∈ region := htailSub hfqTail
  have hiq : (originalActualAdjointEndCoefficientLinear E side q).IsInvertible := by
    obtain ⟨z, hz, _, rfl⟩ := (hread q).mp hq
    exact original_actual_adjoint_end_coefficient_linear_isInvertible E side z hz
  have hifq : (originalActualAdjointEndCoefficientLinear E side (f q)).IsInvertible := by
    obtain ⟨z, hz, _, hzfq⟩ := (hread (f q)).mp hfqReg
    rw [← hzfq]
    exact original_actual_adjoint_end_coefficient_linear_isInvertible E side z hz
  apply ContinuousMultilinearMap.ext
  intro v
  rw [original_actual_adjoint_tensor_pullback_full_value]
  symm
  apply hiq.inverse_apply_eq.mpr
  rw [original_actual_adjoint_end_coefficient_linear_full_value]
  symm
  change originalActualAdjointEndCoefficient E side q (χ q • U q v) =
    originalActualAdjointEndCoefficient E side (f q)
      (χFar (f q) • originalActualAdjointTensorPullback E J side f.symm U (f q)
        (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)))
  rw [hχVal q hq, ← original_actual_adjoint_end_coefficient_linear_full_value E side q,
    ← original_actual_adjoint_end_coefficient_linear_full_value E side (f q),
    map_smul, map_smul]
  congr 1
  rw [original_actual_adjoint_tensor_pullback_full_value, hifq.self_apply_inverse,
    f.left_inv (hsource.symm ▸ hq), original_actual_adjoint_end_coefficient_linear_full_value]
  congr 2
  funext i
  exact Fin.elim0 i

private def restrictLp {M V : Type*} [MeasurableSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure M) (D : Set M) :
    Lp V 2 μ →L[ℝ] Lp V 2 (μ.restrict D) :=
  Lp.LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict D) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ))

private theorem restrictLp_read {M V : Type*} [MeasurableSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure M} (D : Set M) (x : Lp V 2 μ) :
    (fun q => restrictLp μ D x q) =ᵐ[μ.restrict D] fun q => x q :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (p := (2 : ℝ≥0∞)) (μ := μ.restrict D) (ν := μ) (c := 1)
    (by simp) (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict D ≤ μ)) x

private theorem restrictLp_zero_iff {M V : Type*} [MeasurableSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure M} (D : Set M) (f : Lp V 2 μ) :
    restrictLp μ D f = 0 ↔ ∀ᵐ x ∂μ.restrict D, f x = 0 := by
  constructor
  · intro h
    have hread := restrictLp_read D f
    rw [h] at hread
    filter_upwards [hread, Lp.coeFn_zero V (2 : ℝ≥0∞) (μ.restrict D)] with x hx hz
    exact hx.symm.trans hz
  · intro h
    apply Lp.ext
    filter_upwards [h, restrictLp_read D f, Lp.coeFn_zero V (2 : ℝ≥0∞) (μ.restrict D)] with x hx hr hz
    exact hr.trans (hx.trans hz.symm)

private theorem lp_ae_pair_limit {M N F H : Type*}
    [MeasurableSpace M] [MeasurableSpace N]
    [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure M} {ν : Measure N} {g : M → N} (hg : MeasurePreserving g μ ν)
    {w : ℕ → Lp F 2 ν} {a : ℕ → Lp H 2 μ} {wLim : Lp F 2 ν} {aLim : Lp H 2 μ}
    (hw : Tendsto w atTop (𝓝 wLim)) (ha : Tendsto a atTop (𝓝 aLim)) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ ∀ᵐ q ∂μ,
      Tendsto (fun n => w (seq n) (g q)) atTop (𝓝 (wLim (g q))) ∧
      Tendsto (fun n => a (seq n) q) atTop (𝓝 (aLim q)) := by
  obtain ⟨s, hs, hL⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  obtain ⟨t, ht, hR⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ha.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨s ∘ t, hs.comp ht, ?_⟩
  filter_upwards [hg.quasiMeasurePreserving.ae hL, hR] with q hq hr
  exact ⟨hq.comp ht.tendsto_atTop, hr⟩

private theorem eLpNorm_finset_sum_le_real {M ι : Type*} [MeasurableSpace M]
    {ν : Measure M} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) ν) :
    AEStronglyMeasurable (fun q => ∑ i ∈ s, f i q) ν ∧
      eLpNorm (fun q => ∑ i ∈ s, f i q) 2 ν ≤ ∑ i ∈ s, eLpNorm (f i) 2 ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : M => (0 : ℝ)) ν),
      by simp⟩
  | @insert a s ha ih =>
    have hfa : AEStronglyMeasurable (f a) ν := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEStronglyMeasurable (f i) ν :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hSumMeas, hSumLe⟩ := ih hfs
    have hEq : (fun q => ∑ i ∈ insert a s, f i q) = f a + (fun q => ∑ i ∈ s, f i q) := by
      funext q
      simp [Finset.sum_insert ha]
    refine ⟨hEq ▸ hfa.add hSumMeas, ?_⟩
    calc
      eLpNorm (fun q => ∑ i ∈ insert a s, f i q) 2 ν
          = eLpNorm (f a + (fun q => ∑ i ∈ s, f i q)) 2 ν := by rw [hEq]
      _ ≤ eLpNorm (f a) 2 ν + eLpNorm (fun q => ∑ i ∈ s, f i q) 2 ν :=
            eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ ≤ eLpNorm (f a) 2 ν + ∑ i ∈ s, eLpNorm (f i) 2 ν :=
            add_le_add le_rfl hSumLe
      _ = ∑ i ∈ insert a s, eLpNorm (f i) 2 ν :=
            (Finset.sum_insert (f := fun i => eLpNorm (f i) 2 ν) ha).symm

private theorem eLpNorm_eq_restrict_of_ae_zero_compl {M F : Type*} [MeasurableSpace M]
    [NormedAddCommGroup F] {ν : Measure M} {S : Set M} (hS : MeasurableSet S)
    {f : M → F} (hf : ∀ᵐ q ∂ν, q ∉ S → f q = 0) :
    eLpNorm f 2 ν = eLpNorm f 2 (ν.restrict S) := by
  have hind : f =ᵐ[ν] S.indicator f := by
    filter_upwards [hf] with q hq
    by_cases h : q ∈ S
    · simp [Set.indicator, h]
    · simp [Set.indicator, h, hq h]
  rw [eLpNorm_congr_ae hind, eLpNorm_indicator_eq_eLpNorm_restrict hS]

private theorem eLpNorm_comp_mp {M N F : Type*} [MeasurableSpace M] [MeasurableSpace N]
    [NormedAddCommGroup F] {μ : Measure M} {ν : Measure N} {g : M → N}
    (hg : MeasurePreserving g μ ν) {f : N → F} (hf : AEStronglyMeasurable f ν) :
    eLpNorm (f ∘ g) 2 μ = eLpNorm f 2 ν := by
  have hmap : Measure.map g μ = ν := hg.map_eq
  have hf' : AEStronglyMeasurable f (Measure.map g μ) := hmap.symm ▸ hf
  exact (hmap ▸ eLpNorm_map_measure hf' hg.measurable.aemeasurable).symm

private theorem slab_sq_norm_integral_eq {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    {μ : Measure P} {region src dst : Set P} {f push : P → P}
    (hSrcMeas : MeasurableSet src) (hSrcSub : src ⊆ region)
    (hPushEq : ∀ q ∈ region, push q = f q)
    (hPushSlab : MeasurePreserving push (μ.restrict src) (μ.restrict dst))
    (x y : Lp F 2 μ)
    (hNorm : (fun q : P => ‖x q‖) =ᵐ[μ.restrict region] (fun q : P => ‖y (f q)‖)) :
    (∫ q in dst, ‖y q‖ ^ 2 ∂μ) = ∫ q in src, ‖x q‖ ^ 2 ∂μ := by
  have hGmeas : AEStronglyMeasurable (fun q : P => ‖y q‖ ^ 2) (μ.restrict dst) :=
    ((Lp.aestronglyMeasurable y).norm.pow 2).mono_measure Measure.restrict_le_self
  have hMap : (∫ q in dst, ‖y q‖ ^ 2 ∂μ) = ∫ q in src, ‖y (push q)‖ ^ 2 ∂μ := by
    rw [← hPushSlab.map_eq]
    exact MeasureTheory.integral_map hPushSlab.measurable.aemeasurable
      (hPushSlab.map_eq.symm ▸ hGmeas)
  rw [hMap]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hSrcMeas,
    ae_mono (Measure.restrict_mono hSrcSub le_rfl) hNorm] with q hqSrc hqNorm
  rw [hPushEq q (hSrcSub hqSrc), ← hqNorm]

private theorem transfer_back_to_forward
    {P H : Type*} [MeasurableSpace P] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} {J : Fin (k + 1) → Type*} [∀ j, NormedAddCommGroup (J j)] [∀ j, NormedSpace ℝ (J j)]
    {μ : Measure P} {region tail : Set P} {f push : P → P} {readTime : P → ℝ} {a : ℝ}
    {X : Submodule ℝ (PiLp 2 (fun j : Fin (k + 1) => Lp (J j) 2 μ))}
    {Y XQ : Submodule ℝ X}
    (Read : P → J 0 →L[ℝ] H)
    (hPushEq : ∀ q ∈ region, push q = f q)
    (hSlabPush : ∀ A : Set ℝ, MeasurableSet A →
      MeasurableSet {q : P | q ∈ region ∧ readTime q ∈ A} ∧
      MeasurePreserving push
        (μ.restrict {q : P | q ∈ region ∧ readTime q ∈ A})
        (μ.restrict {q : P | q ∈ tail ∧ readTime q - a ∈ A}))
    (back : Y →L[ℝ] XQ)
    (yY : Y) (x : XQ) (hEq : back yY = x)
    (hBy :
      let bx : X := (back yY).val;
      ‖bx‖ = ‖(yY : X)‖ ∧
      ((fun q : P => Read q (bx.val.ofLp 0 q)) =ᵐ[μ.restrict region]
        fun q => Read (f q) ((yY : X).val.ofLp 0 (f q))) ∧
      ∀ j : Fin (k + 1),
        ((fun q : P => ‖bx.val.ofLp j q‖) =ᵐ[μ.restrict region]
          fun q => ‖(yY : X).val.ofLp j (f q)‖) ∧
        eLpNorm (fun q : P => bx.val.ofLp j q) 2 μ =
          eLpNorm (fun q : P => (yY : X).val.ofLp j q) 2 μ) :
    let y : X := yY.val;
    ‖y‖ = ‖(x : X)‖ ∧
    ((fun q : P => Read (f q) (y.val.ofLp 0 (f q))) =ᵐ[μ.restrict region]
      fun q => Read q ((x : X).val.ofLp 0 q)) ∧
    ∀ j : Fin (k + 1),
      ((fun q : P => ‖y.val.ofLp j (f q)‖) =ᵐ[μ.restrict region]
        fun q => ‖(x : X).val.ofLp j q‖) ∧
      eLpNorm (fun q : P => y.val.ofLp j q) 2 μ =
        eLpNorm (fun q : P => (x : X).val.ofLp j q) 2 μ ∧
      ∀ A : Set ℝ, MeasurableSet A →
        (∫ q in {q : P | q ∈ tail ∧ readTime q - a ∈ A},
          ‖y.val.ofLp j q‖ ^ 2 ∂μ) =
        ∫ q in {q : P | q ∈ region ∧ readTime q ∈ A},
          ‖(x : X).val.ofLp j q‖ ^ 2 ∂μ := by
  subst hEq
  intro y
  refine ⟨hBy.1.symm, hBy.2.1.symm, ?_⟩
  intro j
  refine ⟨(hBy.2.2 j).1.symm, (hBy.2.2 j).2.symm, ?_⟩
  intro A hA
  obtain ⟨hSrcMeas, hPushSlab⟩ := hSlabPush A hA
  exact slab_sq_norm_integral_eq hSrcMeas (fun _ h => h.1) hPushEq hPushSlab
    ((back yY : X).val.ofLp j) (y.val.ofLp j) (hBy.2.2 j).1

set_option linter.style.haveILetI false in
private theorem compact_support_is_orbifold_smooth
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (H : Set P), IsCompact H →
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      (∀ q, q ∉ H → T q = 0) →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro H hH T hSmooth hTZero
  let E := S.bundle
  let J := S.adjoint
  let Kamb : Set (Completion.Ambient disk) := Subtype.val '' H
  have hKamb : IsCompact Kamb := hH.image continuous_subtype_val
  have hAxis : ∀ x ∈ range (Completion.surfaceMap disk), x ∉ Kamb := by
    intro x hx hx'
    obtain ⟨q, _, rfl⟩ := hx'
    exact q.property hx
  intro s
  let C := S.atlas.charts s
  let cover := ASDGeometry.uniformizingMap G ν C.chart
  let Uc := ASDGeometry.uniformizingSource G ν C.chart
  let F := originalActualOffAxisCoverTensor E J C 0 T
  have hUc : IsOpen Uc := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hCover : ContinuousOn cover Uc :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hz => hz)
  have hReadF := original_actual_off_axis_cover_tensor_full_value E J C 0 T
  have hOff := original_actual_off_axis_cover_tensor_is_smooth E J (Nat.ne_of_gt C.positive_order)
    C 0 T hSmooth
  refine original_smooth_native_tensor_lift_is_orbifold E C 0 T F ?_ hReadF
  intro z hz
  by_cases ho : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
  · exact ((hOff z ho).contDiffAt (C.offAxis_open.mem_nhds ho)).contDiffWithinAt
  · have hzAxis : cover z ∈ range (Completion.surfaceMap disk) := by
      by_contra h
      exact ho ⟨hz, h⟩
    have hlocal : ∀ᶠ y in 𝓝 z, cover y ∉ Kamb :=
      (hCover.continuousAt (hUc.mem_nhds hz)).tendsto.eventually
        (hKamb.isClosed.isOpen_compl.mem_nhds (hAxis _ hzAxis))
    have hFzero : F =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hlocal] with y hy
      by_cases hyOff : y ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      · let y' : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨y, hyOff⟩
        let q := ASDAdjoint.coverPoint ν C.chart y'
        have hq : q ∉ H := fun h => hy ⟨q, h, rfl⟩
        apply ContinuousMultilinearMap.ext
        intro v
        calc
          F y v = C.fiberIsometry y' (T q (fun i => ASDAdjoint.coverTangent ν C.chart y' (v i))) :=
            hReadF y' v
          _ = (0 : OriginalCoverTensorSpace 0) v := by rw [hTZero q hq]; simp
      · change originalActualOffAxisCoverTensor E J C 0 T y = 0
        simp [originalActualOffAxisCoverTensor, hyOff]
    exact (contDiffAt_const.congr_of_eventuallyEq hFzero).contDiffWithinAt

set_option linter.style.haveILetI false in
private theorem exists_compact_plateau_in_open
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (Q U : Set P), IsCompact Q → IsOpen U → Q ⊆ U →
      ∃ (H : Set P) (χ : P → ℝ),
        IsCompact H ∧ H ⊆ U ∧ Q ⊆ interior H ∧
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ ∧ tsupport χ ⊆ H ∧
        ∀ q ∈ Q, ∀ᶠ y in 𝓝 q, χ y = 1 := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  intro Q U hQ hU hQU
  have hLoc (q : P) (hq : q ∈ Q) : ∃ V : Set P, IsCompact V ∧ q ∈ interior V ∧ V ⊆ U :=
    exists_compact_subset hU (hQU hq)
  choose V hVcomp hVint hVsub using hLoc
  have hCov' : Q ⊆ ⋃ q : Q, interior (V q.val q.property) := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hVint q hq⟩
  obtain ⟨F, hQF⟩ := hQ.elim_finite_subcover (fun q : Q => interior (V q.val q.property))
    (fun _ => isOpen_interior) hCov'
  let H : Set P := ⋃ q ∈ F, V q.val q.property
  have hHcomp : IsCompact H := F.isCompact_biUnion (fun q _ => hVcomp q.val q.property)
  have hHsub : H ⊆ U := iUnion₂_subset (fun q _ => hVsub q.val q.property)
  have hQint : Q ⊆ interior H := by
    intro q hq
    obtain ⟨a, haF, hqa⟩ := mem_iUnion₂.mp (hQF hq)
    exact interior_mono (subset_biUnion_of_mem (u := fun b : Q => V b.val b.property) haF) hqa
  obtain ⟨χMap, hOne, hZero, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓡 4) (n := (⊤ : ℕ∞)) hQ.isClosed hQint
  refine ⟨H, χMap, hHcomp, hHsub, hQint, χMap.contMDiff, ?_, ?_⟩
  · apply closure_minimal _ hHcomp.isClosed
    intro x hx
    by_contra hn
    exact hx (hZero x hn)
  · intro q hq
    exact hOne.filter_mono (nhds_le_nhdsSet hq)

private theorem cauchy_of_slot_diff_bound
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {k : ℕ} {J : Fin (k + 1) → Type*} [∀ j, NormedAddCommGroup (J j)] [∀ j, NormedSpace ℝ (J j)]
    {u v : ℕ → PiLp 2 (fun j : Fin (k + 1) => Lp (J j) 2 μ)}
    {BK : ℝ} (hBK : 0 ≤ BK) (hu : CauchySeq u)
    (hSlot : ∀ n m : ℕ, ∀ j : Fin (k + 1),
      ‖(v n).ofLp j - (v m).ofLp j‖ ≤ BK * ∑ l : Fin (k + 1), ‖(u n).ofLp l - (u m).ofLp l‖) :
    CauchySeq v := by
  have hDistBound (n m : ℕ) :
      dist (v n) (v m) ≤ ((k + 1 : ℝ) * (BK * (k + 1 : ℝ))) * dist (u n) (u m) := by
    have hStep (j : Fin (k + 1)) :
        ‖(v n).ofLp j - (v m).ofLp j‖ ≤ (BK * (k + 1 : ℝ)) * ‖u n - u m‖ := by
      have hSum : (∑ l : Fin (k + 1), ‖(u n).ofLp l - (u m).ofLp l‖) ≤
          (k + 1 : ℝ) * ‖u n - u m‖ := by
        calc
          _ ≤ ∑ _l : Fin (k + 1), ‖u n - u m‖ :=
            Finset.sum_le_sum (fun l _ => PiLp.norm_apply_le (u n - u m) l)
          _ = (k + 1 : ℝ) * ‖u n - u m‖ := by simp [Nat.cast_add]
      calc
        ‖(v n).ofLp j - (v m).ofLp j‖
            ≤ BK * ∑ l : Fin (k + 1), ‖(u n).ofLp l - (u m).ofLp l‖ := hSlot n m j
        _ ≤ BK * ((k + 1 : ℝ) * ‖u n - u m‖) := mul_le_mul_of_nonneg_left hSum hBK
        _ = (BK * (k + 1 : ℝ)) * ‖u n - u m‖ := by ring
    let M : ℝ := (BK * (k + 1 : ℝ)) * ‖u n - u m‖
    have hM : 0 ≤ M := mul_nonneg (mul_nonneg hBK (by positivity)) (norm_nonneg _)
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hSq : (∑ j : Fin (k + 1), ‖(v n - v m).ofLp j‖ ^ 2) ≤ ((k + 1 : ℝ) * M) ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin (k + 1), M ^ 2 :=
              Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hStep j) 2)
        _ = (k + 1 : ℝ) * M ^ 2 := by simp [Nat.cast_add]
        _ ≤ (k + 1 : ℝ) * ((k + 1 : ℝ) * M ^ 2) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg M) hk1) (by positivity)
        _ = ((k + 1 : ℝ) * M) ^ 2 := by ring
    rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2]
    exact (Real.sqrt_le_sqrt hSq).trans_eq
      ((Real.sqrt_sq (mul_nonneg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ)) hM)).trans
        (by dsimp only [M]; ring))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let C : ℝ := (k + 1 : ℝ) * (BK * (k + 1 : ℝ)) + 1
  have hCpos : 0 < C := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hCpos)
  refine ⟨N, fun n hn m hm => ?_⟩
  have hULt : dist (u n) (u m) < ε / C := hN n hn m hm
  have hCge : (k + 1 : ℝ) * (BK * (k + 1 : ℝ)) ≤ C := by linarith
  calc
    dist (v n) (v m)
        ≤ ((k + 1 : ℝ) * (BK * (k + 1 : ℝ))) * dist (u n) (u m) := hDistBound n m
    _ ≤ C * dist (u n) (u m) := mul_le_mul_of_nonneg_right hCge dist_nonneg
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hULt hCpos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hCpos)

set_option linter.style.haveILetI false in
private theorem pushCut_uniform_cutoff_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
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
    ∀ (k : ℕ) (Kset : Set P), IsCompact Kset →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ → tsupport χ ⊆ Kset →
      ∃ BK : ℝ, 0 ≤ BK ∧
        ∀ (U : ASDAdjoint.CovariantTensor S.bundle 0),
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
          ∀ (j : Fin (k + 1)) (q : P),
            ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
                (fun y => χ y • U y) j.val q‖ ≤
              BK * ∑ l : Fin (k + 1),
                ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
                    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) U l.val q‖ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro k Kset hKcomp χ hχSmooth hχSupp
  let J := S.adjoint
  let Adj := ASDAdjoint.Fiber S.bundle
  let ad := ASDAdjoint.AdjointModel
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let b := ASDDomains.coefficientBasis
  let Tensor := ASDAdjoint.CovariantTensor S.bundle 0
  let WJ (T : Tensor) (n : ℕ) := CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) T n
  have hChartData (p : P) (hp : p ∈ Kset) :
      ∃ r : ℝ, 0 < r ∧
        Metric.closedBall (extChartAt (𝓡 4) p p) r ⊆
          AdjointTensorChartReadout.chartDomain S.bundle J p := by
    let c := extChartAt (𝓡 4) p
    have hWdom : IsOpen (AdjointTensorChartReadout.chartDomain S.bundle J p) :=
      AdjointTensorLocalOperator.chartDomain_isOpen S.bundle J p
    have hpS : p ∈ c.source := mem_extChartAt_source (I := 𝓡 4) p
    have hpW : c p ∈ AdjointTensorChartReadout.chartDomain S.bundle J p := by
      refine ⟨c.map_source hpS, ?_⟩
      change c.symm (c p) ∈ (trivializationAt ad Adj p).baseSet
      rw [c.left_inv hpS]
      exact mem_baseSet_trivializationAt _ _ p
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hWdom (c p) hpW
    refine ⟨ε / 2, by positivity, ?_⟩
    intro z hz
    apply hBall
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith))
  choose rChart hrPos hBallSub using hChartData
  let openPatch (p : Kset) : Set P :=
    (extChartAt (𝓡 4) p.val).source ∩
      (extChartAt (𝓡 4) p.val) ⁻¹' Metric.ball (extChartAt (𝓡 4) p.val p.val) (rChart p.val p.property)
  have hOpenPatch (p : Kset) : IsOpen (openPatch p) :=
    (continuousOn_extChartAt p.val).isOpen_inter_preimage
      (isOpen_extChartAt_source p.val) Metric.isOpen_ball
  have hKcov : Kset ⊆ ⋃ p : Kset, openPatch p := by
    intro p hp
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, mem_extChartAt_source (I := 𝓡 4) p, ?_⟩
    exact Metric.mem_ball_self (hrPos p hp)
  obtain ⟨F, hKF⟩ := hKcomp.elim_finite_subcover openPatch hOpenPatch hKcov
  let ball1 (p : Kset) : Set (Model 4) :=
    Metric.closedBall (extChartAt (𝓡 4) p.val p.val) (rChart p.val p.property)
  let phys1 (p : Kset) : Set P := (extChartAt (𝓡 4) p.val).symm '' ball1 p
  have hBall1Comp (p : Kset) : IsCompact (ball1 p) := isCompact_closedBall _ _
  have hBall1SubDom (p : Kset) :
      ball1 p ⊆ AdjointTensorChartReadout.chartDomain S.bundle J p.val := hBallSub p.val p.property
  have hOpenSubPhys (p : Kset) : openPatch p ⊆ phys1 p := by
    intro q hq
    refine ⟨extChartAt (𝓡 4) p.val q, Metric.ball_subset_closedBall hq.2, ?_⟩
    exact (extChartAt (𝓡 4) p.val).left_inv hq.1
  have hKsubPhys : Kset ⊆ ⋃ p ∈ F, phys1 p :=
    hKF.trans (iUnion₂_mono (fun p _ => hOpenSubPhys p))
  have hPatchBound (p : Kset) :=
    regular_chart_cutoff_jet_bound S hGeom χ hχSmooth p.val (ball1 p)
      (hBall1Comp p) (hBall1SubDom p) k
  choose Bpatch hBpatchNonneg hBpatchEst using hPatchBound
  let BK : ℝ := ∑ p ∈ F, Bpatch p
  have hBKnonneg : 0 ≤ BK := Finset.sum_nonneg (fun p _ => hBpatchNonneg p)
  have hBpatchLe (p : Kset) (hp : p ∈ F) : Bpatch p ≤ BK :=
    Finset.single_le_sum (fun q _ => hBpatchNonneg q) hp
  refine ⟨BK, hBKnonneg, ?_⟩
  intro U hU j q
  by_cases hqK : q ∈ Kset
  · obtain ⟨p, hpF, hqPhys⟩ := mem_iUnion₂.mp (hKsubPhys hqK)
    obtain ⟨z, hzB1, rfl⟩ := hqPhys
    exact (hBpatchEst p U hU z hzB1 j).trans
      (mul_le_mul_of_nonneg_right (hBpatchLe p hpF)
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  · have hT0ZeroOut (y : P) (hy : y ∉ Kset) : (fun q => χ q • U q) y = 0 := by
      have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hχSupp ht))
      change χ y • U y = 0
      rw [hχ0]
      exact zero_smul ℝ (U y)
    have hZero : WJ (fun y => χ y • U y) j.val q = 0 :=
      weighted_jets_zero_on_open g D.val b (fun y => χ y • U y)
        hKcomp.isClosed.isOpen_compl hT0ZeroOut j.val q hqK
    exact (congrArg norm hZero).trans_le (by
      rw [norm_zero]
      exact mul_nonneg hBKnonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

set_option linter.style.haveILetI false in
private theorem pushCut_smooth_and_norm_eq
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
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
    ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a) (region tail : Set P),
      IsOpen region → tail ⊆ region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (f : OpenPartialHomeomorph P P),
      f.source = region → f.target = tail →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source → ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ region, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : UnitS3 × Completion.PositiveTime) (_ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint G e z hz) =
          ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
    ∀ (χ χFar : P → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ → ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χFar →
      tsupport χFar ⊆ tail → (∀ q ∈ region, χFar (f q) = χ q) →
    ∀ (U : ASDAdjoint.CovariantTensor S.bundle 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (fun q => χFar q • originalActualAdjointTensorPullback S.bundle S.adjoint e f.symm U q) ∧
      ∀ (j : ℕ) (q : P), q ∈ region →
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
            (fun y => χFar y • originalActualAdjointTensorPullback S.bundle S.adjoint e f.symm U y)
            j (f q)‖ =
          ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
              (fun y => χ y • U y) j q‖ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro e a ha region tail hOpen hTailSub hRegion f hSource hTarget hf hfi hMetric hForward
    χ χFar hχSmooth hχFarSmooth hχFarSuppTail hχFarVal U hU
  let J := S.adjoint
  let Adj := ASDAdjoint.Fiber S.bundle
  let ad := ASDAdjoint.AdjointModel
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let b := ASDDomains.coefficientBasis
  let Tensor := ASDAdjoint.CovariantTensor S.bundle 0
  let T0 : Tensor := fun y => χ y • U y
  let T1 : Tensor := fun y => χFar y • originalActualAdjointTensorPullback S.bundle J e f.symm U y
  have hT0Smooth : CovariantSobolev.SmoothTensor ad T0 :=
    smooth_smul_fun S.bundle J χ hχSmooth U hU
  have hT1Smooth : CovariantSobolev.SmoothTensor ad T1 :=
    push_cut_zero_tensor_smooth S.bundle J e region tail hOpen hTailSub hRegion
      f hSource hTarget hfi χFar hχFarSmooth hχFarSuppTail U hU
  refine ⟨hT1Smooth, ?_⟩
  have hmap : Set.MapsTo f region region := by
    intro q hq
    have hfq := f.map_source (hSource.symm ▸ hq)
    rw [hTarget] at hfq
    exact hTailSub hfq
  have hCoefNorm (q : P) (hq : q ∈ region) (v : Adj q) :
      ‖originalActualAdjointEndCoefficient S.bundle e q v‖ = ‖v‖ := by
    obtain ⟨z, hz, _, hzq⟩ := (hRegion q).mp hq
    subst q
    exact original_actual_adjoint_end_coefficient_norm S.bundle e z hz v
  intro j q hq
  have hNear : ∀ᶠ y in 𝓝 q, T0 y = originalActualAdjointTensorPullback S.bundle J e f T1 y := by
    filter_upwards [hOpen.mem_nhds hq] with y hy
    exact chi_smul_eq_pullback_pushCut S.bundle J e region tail hTailSub hRegion
      f hSource hTarget χ χFar hχFarVal U y hy
  have hPN := (actual_smooth_pullback_norms S hGeom e region hOpen hRegion
    a ha f hSource hf hfi hMetric hForward T1 T0 hT1Smooth hT0Smooth q hq hNear).2 j
  have hRead1 := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
    S.bundle J g Aref D T1 hT1Smooth j) (f q)
  have hRead0 := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
    S.bundle J g Aref D T0 hT0Smooth j) q
  rw [← hRead1, ← hRead0]
  apply original_actual_CFC_tensor_norm_invariant_under_native_isometry
    S.bundle J g q (f q) (mfderiv (𝓡 4) (𝓡 4) f q) (hMetric q hq) b
    (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref D T0 hT0Smooth j q)
    (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref D T1 hT1Smooth j (f q))
  intro v
  exact (hCoefNorm (f q) (hmap hq) _).symm.trans
    ((congrArg norm (hPN v).symm).trans (hCoefNorm q hq _))

private theorem push_eLpNorm_bound_of_pointwise
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    {k : ℕ} {G : Fin (k + 1) → Type*} [∀ l, NormedAddCommGroup (G l)]
    {μ : Measure P} {region tail : Set P}
    (hRegMeas : MeasurableSet region) (hTailMeas : MeasurableSet tail)
    {f push : P → P} (hPushEq : ∀ q ∈ region, push q = f q)
    (hPush : MeasurePreserving push (μ.restrict region) (μ.restrict tail))
    {BK : ℝ} (hBKnonneg : 0 ≤ BK)
    (u : ∀ l : Fin (k + 1), P → G l) (hUmem : ∀ l, MemLp (u l) 2 μ)
    (t0 t1 : P → F) (hT1Aes : AEStronglyMeasurable t1 μ)
    (hT1ZeroTail : ∀ q, q ∉ tail → t1 q = 0)
    (hT1NormEq : ∀ q ∈ region, ‖t1 (f q)‖ = ‖t0 q‖)
    (hT0PointBound : ∀ q, ‖t0 q‖ ≤ BK * ∑ l : Fin (k + 1), ‖u l q‖) :
    eLpNorm t1 2 μ ≤ ENNReal.ofReal BK * ∑ l : Fin (k + 1), eLpNorm (u l) 2 μ ∧
    MemLp t1 2 μ := by
  have hT1TailAes : AEStronglyMeasurable t1 (μ.restrict tail) :=
    hT1Aes.mono_measure Measure.restrict_le_self
  have hT1PushAes : AEStronglyMeasurable (t1 ∘ push) (μ.restrict region) :=
    (hPush.map_eq.symm ▸ hT1TailAes).comp_aemeasurable hPush.measurable.aemeasurable
  have hZeroTail : ∀ᵐ q ∂μ, q ∉ tail → t1 q = 0 := Filter.Eventually.of_forall hT1ZeroTail
  have hAeBound : ∀ᵐ q ∂μ.restrict region,
      ‖(t1 ∘ push) q‖ ≤ ‖BK * ∑ l : Fin (k + 1), ‖u l q‖‖ := by
    filter_upwards [ae_restrict_mem hRegMeas] with q hq
    have hnonneg : 0 ≤ BK * ∑ l : Fin (k + 1), ‖u l q‖ :=
      mul_nonneg hBKnonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    rw [Function.comp_apply, hPushEq q hq, hT1NormEq q hq, Real.norm_of_nonneg hnonneg]
    exact hT0PointBound q
  have hUmeas (l : Fin (k + 1)) :
      AEStronglyMeasurable (fun q : P => ‖u l q‖) (μ.restrict region) :=
    ((hUmem l).aestronglyMeasurable.mono_measure Measure.restrict_le_self).norm
  have hSumLe := (eLpNorm_finset_sum_le_real Finset.univ
    (fun (l : Fin (k + 1)) (q : P) => ‖u l q‖) (fun l _ => hUmeas l)).2
  have hBound :
      eLpNorm t1 2 μ ≤ ENNReal.ofReal BK * ∑ l : Fin (k + 1), eLpNorm (u l) 2 μ := by
    calc
      eLpNorm t1 2 μ
          = eLpNorm t1 2 (μ.restrict tail) :=
            eLpNorm_eq_restrict_of_ae_zero_compl hTailMeas hZeroTail
      _ = eLpNorm (t1 ∘ push) 2 (μ.restrict region) :=
            (eLpNorm_comp_mp hPush hT1TailAes).symm
      _ ≤ eLpNorm (fun q => BK * ∑ l : Fin (k + 1), ‖u l q‖) 2 (μ.restrict region) :=
            eLpNorm_mono_ae hT1PushAes hAeBound
      _ = ‖BK‖ₑ * eLpNorm (fun q => ∑ l : Fin (k + 1), ‖u l q‖) 2 (μ.restrict region) :=
            eLpNorm_const_smul BK _ 2 (μ.restrict region)
      _ = ENNReal.ofReal BK * eLpNorm (fun q => ∑ l : Fin (k + 1), ‖u l q‖) 2
            (μ.restrict region) := by
            rw [Real.enorm_eq_ofReal hBKnonneg]
      _ ≤ ENNReal.ofReal BK * ∑ l : Fin (k + 1),
            eLpNorm (fun q => ‖u l q‖) 2 (μ.restrict region) :=
            mul_le_mul' le_rfl hSumLe
      _ ≤ ENNReal.ofReal BK * ∑ l : Fin (k + 1), eLpNorm (u l) 2 μ :=
            mul_le_mul' le_rfl (Finset.sum_le_sum (fun l _ =>
              (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
                (eLpNorm_norm (u l) (hUmem l).aestronglyMeasurable)))
  have hRhsLtTop : ENNReal.ofReal BK * ∑ l : Fin (k + 1), eLpNorm (u l) 2 μ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr (fun l _ => (hUmem l).eLpNorm_lt_top))
  exact ⟨hBound, memLp_iff.mpr (lt_of_le_of_lt hBound hRhsLtTop)⟩

private theorem continuous_linear_inverse_of_isometric_surj
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (back : F →L[ℝ] E) (hIso : ∀ y : F, ‖back y‖ = ‖y‖) (hSurj : ∀ x : E, ∃ y : F, back y = x) :
    ∃ forward : E →L[ℝ] F, (∀ y : F, forward (back y) = y) ∧ (∀ x : E, back (forward x) = x) := by
  have hInj : Function.Injective back := by
    intro y₁ y₂ hEq
    have hDiff : back (y₁ - y₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hNorm0 : ‖y₁ - y₂‖ = 0 := by
      have hN := hIso (y₁ - y₂)
      rw [hDiff, norm_zero] at hN
      exact hN.symm
    exact sub_eq_zero.mp (norm_eq_zero.mp hNorm0)
  choose fwd hBackFwd using hSurj
  have hFwdBack (y : F) : fwd (back y) = y := hInj (hBackFwd (back y))
  let fwdLin : E →ₗ[ℝ] F :=
    { toFun := fwd
      map_add' := fun x₁ x₂ => hInj (by rw [hBackFwd, map_add, hBackFwd, hBackFwd])
      map_smul' := fun c x => hInj (by rw [hBackFwd, map_smul, hBackFwd]; rfl) }
  have hFwdNorm (x : E) : ‖fwd x‖ = ‖x‖ := by
    have hN := hIso (fwd x)
    rw [hBackFwd x] at hN
    exact hN.symm
  refine ⟨fwdLin.mkContinuous 1 (fun x => by rw [one_mul]; exact (hFwdNorm x).le), hFwdBack, hBackFwd⟩

private theorem lp_sub_norm_le_of_ae_eLpNorm
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    {k : ℕ} {G : Fin (k + 1) → Type*} [∀ l, NormedAddCommGroup (G l)]
    {μ : Measure P} {BK : ℝ} (hBK : 0 ≤ BK)
    (a b : Lp F 2 μ) (f₁ f₂ : P → F)
    (ha : (fun q => a q) =ᵐ[μ] f₁) (hb : (fun q => b q) =ᵐ[μ] f₂)
    (u v : ∀ l : Fin (k + 1), Lp (G l) 2 μ) (g₁ g₂ : ∀ l : Fin (k + 1), P → G l)
    (hu : ∀ l, (fun q => u l q) =ᵐ[μ] g₁ l) (hv : ∀ l, (fun q => v l q) =ᵐ[μ] g₂ l)
    (hEnn : eLpNorm (f₁ - f₂) 2 μ ≤
      ENNReal.ofReal BK * ∑ l : Fin (k + 1), eLpNorm (g₁ l - g₂ l) 2 μ) :
    ‖a - b‖ ≤ BK * ∑ l : Fin (k + 1), ‖u l - v l‖ := by
  have hDiffL : (fun q => (a - b) q) =ᵐ[μ] f₁ - f₂ := by
    filter_upwards [Lp.coeFn_sub a b, ha, hb] with q hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
    rfl
  have hDiffR (l : Fin (k + 1)) : (fun q => (u l - v l) q) =ᵐ[μ] g₁ l - g₂ l := by
    filter_upwards [Lp.coeFn_sub (u l) (v l), hu l, hv l] with q hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
    rfl
  have hEnn' : eLpNorm (fun q => (a - b) q) 2 μ ≤
      ENNReal.ofReal BK * ∑ l : Fin (k + 1), eLpNorm (fun q => (u l - v l) q) 2 μ := by
    rw [eLpNorm_congr_ae hDiffL]
    refine hEnn.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl (fun l _ => (eLpNorm_congr_ae (hDiffR l)).symm)
  have hFin (l : Fin (k + 1)) : eLpNorm (fun q => (u l - v l) q) 2 μ ≠ ⊤ :=
    (Lp.memLp (u l - v l)).eLpNorm_ne_top
  have hRhsNeTop :
      ENNReal.ofReal BK * ∑ l : Fin (k + 1), eLpNorm (fun q => (u l - v l) q) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr (fun l _ => hFin l))
  rw [Lp.norm_def]
  calc
    (eLpNorm (fun q => (a - b) q) 2 μ).toReal
        ≤ (ENNReal.ofReal BK * ∑ l : Fin (k + 1), eLpNorm (fun q => (u l - v l) q) 2 μ).toReal :=
          ENNReal.toReal_mono hRhsNeTop hEnn'
    _ = BK * ∑ l : Fin (k + 1), ‖u l - v l‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hBK,
            ENNReal.toReal_sum (fun l _ => hFin l)]
          simp_rw [Lp.norm_def]

private theorem lp_push_read_limit_eq_smul
    {P Z H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure P} {region tail : Set P} (hRegMeas : MeasurableSet region)
    {f push : P → P} (hPushEq : ∀ q ∈ region, push q = f q)
    (hPush : MeasurePreserving push (μ.restrict region) (μ.restrict tail))
    (Read : P → Z →L[ℝ] H) (χ : P → ℝ)
    {cp0 cx0 : ℕ → Lp Z 2 μ} {y0 x0 : Lp Z 2 μ}
    {w1 w0 : ℕ → P → Z}
    (hCpLim : Tendsto cp0 atTop (𝓝 y0)) (hCxLim : Tendsto cx0 atTop (𝓝 x0))
    (hCpAe : ∀ n, (fun q => cp0 n q) =ᵐ[μ] w1 n)
    (hCxAe : ∀ n, (fun q => cx0 n q) =ᵐ[μ] w0 n)
    (hPoint : ∀ n (q : P), q ∈ region → Read (f q) (w1 n (f q)) = χ q • Read q (w0 n q)) :
    ∀ᵐ q ∂μ.restrict region, Read (f q) (y0 (f q)) = χ q • Read q (x0 q) := by
  have hwLim : Tendsto (fun n => restrictLp μ tail (cp0 n)) atTop (𝓝 (restrictLp μ tail y0)) :=
    ((restrictLp μ tail).continuous.tendsto _).comp hCpLim
  have haLim : Tendsto (fun n => restrictLp μ region (cx0 n)) atTop (𝓝 (restrictLp μ region x0)) :=
    ((restrictLp μ region).continuous.tendsto _).comp hCxLim
  obtain ⟨seq, _hMono, hPair⟩ := lp_ae_pair_limit hPush hwLim haLim
  have hCpAll : ∀ᵐ q ∂μ.restrict region,
      ∀ n, restrictLp μ tail (cp0 n) (push q) = w1 n (push q) := by
    rw [ae_all_iff]
    intro n
    have hTailN : (fun p => restrictLp μ tail (cp0 n) p) =ᵐ[μ.restrict tail] w1 n := by
      filter_upwards [restrictLp_read tail (cp0 n), ae_restrict_of_ae (hCpAe n)] with p h1 h2
      exact h1.trans h2
    exact hPush.quasiMeasurePreserving.ae (p := fun p => restrictLp μ tail (cp0 n) p = w1 n p) hTailN
  have hCxAll : ∀ᵐ q ∂μ.restrict region,
      ∀ n, restrictLp μ region (cx0 n) q = w0 n q := by
    rw [ae_all_iff]
    intro n
    filter_upwards [restrictLp_read region (cx0 n), ae_restrict_of_ae (hCxAe n)] with q h1 h2
    exact h1.trans h2
  have hRyAll : ∀ᵐ q ∂μ.restrict region, restrictLp μ tail y0 (push q) = y0 (push q) :=
    hPush.quasiMeasurePreserving.ae (p := fun p => restrictLp μ tail y0 p = y0 p)
      (restrictLp_read tail y0)
  filter_upwards [hPair, ae_restrict_mem hRegMeas, hRyAll, restrictLp_read region x0,
    hCpAll, hCxAll] with q hPq hq hRy hRx hCpq hCxq
  have hpushq : push q = f q := hPushEq q hq
  have hLlim : Tendsto (fun n => Read (f q) (w1 (seq n) (f q))) atTop
      (𝓝 (Read (f q) (y0 (f q)))) := by
    have h1 := ((Read (f q)).continuous.tendsto _).comp hPq.1
    rw [hRy, hpushq] at h1
    exact h1.congr (fun n => congrArg (Read (f q)) (by simpa only [hpushq] using hCpq (seq n)))
  have hRlim : Tendsto (fun n => χ q • Read q (w0 (seq n) q)) atTop
      (𝓝 (χ q • Read q (x0 q))) := by
    have h1 := ((Read q).continuous.tendsto _).comp hPq.2
    rw [hRx] at h1
    have h2 := (continuous_const_smul (χ q)).continuousAt.tendsto.comp h1
    exact h2.congr (fun n => congrArg (fun v => χ q • Read q v) (hCxq (seq n)))
  exact tendsto_nhds_unique hLlim (hRlim.congr (fun n => (hPoint (seq n) q hq).symm))

private theorem lp_zero_on_compl_of_tendsto
    {P Z : Type*} [MeasurableSpace P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {μ : Measure P} {tail : Set P} (hTailMeas : MeasurableSet tail)
    {cp0 : ℕ → Lp Z 2 μ} {y0 : Lp Z 2 μ} {w1 : ℕ → P → Z}
    (hCpLim : Tendsto cp0 atTop (𝓝 y0))
    (hCpAe : ∀ n, (fun q => cp0 n q) =ᵐ[μ] w1 n)
    (hZero : ∀ n (p : P), p ∉ tail → w1 n p = 0) :
    ∀ᵐ p ∂μ.restrict tailᶜ, y0 p = 0 := by
  have hTermZero (n : ℕ) : restrictLp μ tailᶜ (cp0 n) = 0 := by
    rw [restrictLp_zero_iff]
    filter_upwards [ae_restrict_of_ae (hCpAe n), ae_restrict_mem hTailMeas.compl] with p hp hpn
    exact hp.trans (hZero n p hpn)
  have hLimZero : Tendsto (fun n => restrictLp μ tailᶜ (cp0 n)) atTop
      (𝓝 (restrictLp μ tailᶜ y0)) :=
    ((restrictLp μ tailᶜ).continuous.tendsto _).comp hCpLim
  have hLimConst : Tendsto (fun n => restrictLp μ tailᶜ (cp0 n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (hTermZero n).symm)
  exact (restrictLp_zero_iff tailᶜ y0).mp (tendsto_nhds_unique hLimZero hLimConst)

private theorem lp_support_and_back_ae_eq
    {P Z H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure P} {region tail Q : Set P}
    (hRegMeas : MeasurableSet region) (hTailMeas : MeasurableSet tail)
    (hQreg : Q ⊆ region)
    {f g : P → P} (hmap : Set.MapsTo f region region) (hRightInv : ∀ p ∈ tail, f (g p) = p)
    {pull : P → P} (hPullEq : ∀ p ∈ tail, pull p = g p)
    (hPull : MeasurePreserving pull (μ.restrict tail) (μ.restrict region))
    (Read : P → Z →L[ℝ] H) (hinj : ∀ q ∈ region, Function.Injective (Read q))
    {χ : P → ℝ} (hχOneQ : ∀ q ∈ Q, χ q = 1)
    {x0 y0 : Lp Z 2 μ}
    (hReadEqChi : ∀ᵐ q ∂μ.restrict region, Read (f q) (y0 (f q)) = χ q • Read q (x0 q))
    (hxZeroOffQ : ∀ᵐ q ∂μ, q ∉ Q → x0 q = 0)
    (hyZeroCompl : ∀ᵐ p ∂μ.restrict tailᶜ, y0 p = 0) :
    (∀ᵐ p ∂μ, p ∉ f '' Q → y0 p = 0) ∧
    ∀ (b0 : Lp Z 2 μ),
      ((fun q => Read q (b0 q)) =ᵐ[μ.restrict region] fun q => Read (f q) (y0 (f q))) →
      (∀ᵐ q ∂μ, q ∉ Q → b0 q = 0) →
      (fun q => b0 q) =ᵐ[μ.restrict Set.univ] fun q => x0 q := by
  have hReadAndZero : ∀ᵐ q ∂μ.restrict region,
      Read (f q) (y0 (f q)) = Read q (x0 q) ∧ (q ∉ Q → y0 (f q) = 0) := by
    filter_upwards [hReadEqChi, ae_restrict_of_ae hxZeroOffQ, ae_restrict_mem hRegMeas] with
      q hEqChi hxOff hq
    by_cases hqQ : q ∈ Q
    · exact ⟨by rw [hEqChi, hχOneQ q hqQ, one_smul], fun h => (h hqQ).elim⟩
    · have hx0 : x0 q = 0 := hxOff hqQ
      have hRy0 : Read (f q) (y0 (f q)) = 0 := by rw [hEqChi, hx0, map_zero, smul_zero]
      have hy0 : y0 (f q) = 0 := hinj (f q) (hmap hq) (hRy0.trans (map_zero _).symm)
      exact ⟨by rw [hRy0, hx0, map_zero], fun _ => hy0⟩
  have hyZeroTailOffFQ : ∀ᵐ p ∂μ.restrict tail, p ∉ f '' Q → y0 p = 0 := by
    have hVanReg : ∀ᵐ q ∂μ.restrict region, q ∉ Q → y0 (f q) = 0 :=
      hReadAndZero.mono (fun _ h => h.2)
    have hVanPull : ∀ᵐ p ∂μ.restrict tail, pull p ∉ Q → y0 (f (pull p)) = 0 :=
      hPull.quasiMeasurePreserving.ae (p := fun q => q ∉ Q → y0 (f q) = 0) hVanReg
    filter_upwards [ae_restrict_mem hTailMeas, hVanPull] with p hp hvan hpNotFQ
    rw [hPullEq p hp, hRightInv p hp] at hvan
    apply hvan
    intro hmem
    exact hpNotFQ ⟨g p, hmem, hRightInv p hp⟩
  have hyMem : ∀ᵐ p ∂μ, p ∉ f '' Q → y0 p = 0 := by
    have hTailPart : ∀ᵐ p ∂μ, p ∈ tail → p ∉ f '' Q → y0 p = 0 :=
      (ae_restrict_iff' hTailMeas).mp hyZeroTailOffFQ
    have hComplPart : ∀ᵐ p ∂μ, p ∉ tail → y0 p = 0 :=
      (ae_restrict_iff' hTailMeas.compl).mp hyZeroCompl
    filter_upwards [hTailPart, hComplPart] with p hT hC hpNotFQ
    by_cases hp : p ∈ tail
    · exact hT hp hpNotFQ
    · exact hC hp
  refine ⟨hyMem, ?_⟩
  intro b0 hBackYRead hBackYOffQ
  have hReg0 : ∀ᵐ q ∂μ, q ∈ region → b0 q = x0 q := by
    apply (ae_restrict_iff' hRegMeas).mp
    filter_upwards [hBackYRead, hReadAndZero.mono (fun _ h => h.1), ae_restrict_mem hRegMeas] with
      q h1 h2 hq
    exact hinj q hq (h1.trans h2)
  rw [Measure.restrict_univ]
  filter_upwards [hReg0, hBackYOffQ, hxZeroOffQ] with q hR h1 h2
  by_cases hq : q ∈ region
  · exact hR hq
  · have hqNotQ : q ∉ Q := fun hqQ => hq (hQreg hqQ)
    exact (h1 hqNotQ).trans (h2 hqNotQ).symm

set_option linter.style.haveILetI false in
private theorem back_surjective
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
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
    let Adj := ASDAdjoint.Fiber S.bundle;
    let ad := ASDAdjoint.AdjointModel;
    let b := ASDDomains.coefficientBasis;
    let I := AdjointModelIdentification.modelIdentification.val;
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
    let Zero := fun (q : P) (a : Tensor) =>
      CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad
        S.metricData.metric q b (a q);
    let J := S.adjoint;
    let Xs := fun k : ℕ => ASDDomains.SobolevJetSet S.bundle J S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 k;
    let Js := fun k : ℕ => ASDDomains.JetSpace S.measure 0 k;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let AdjMap := ad →L[ℝ] ad;
    let TanMap := Model 4 →L[ℝ] Model 4;
    let adjPreferred := fun a q : P =>
      ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q);
    let tanFixed := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    S.GeometryConditions →
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
    ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a) (region tail : Set P),
      IsOpen region → IsOpen tail → tail ⊆ region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (f : OpenPartialHomeomorph P P),
      f.source = region → f.target = tail →
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source → ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
      (∀ q ∈ region, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      (∀ (z : UnitS3 × Completion.PositiveTime) (_ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint G e z hz) =
          ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
    ∀ (push pull : P → P),
      (∀ q ∈ region, push q = f q) → (∀ q ∈ tail, pull q = f.symm q) →
      MeasurePreserving push (S.measure.restrict region) (S.measure.restrict tail) →
      MeasurePreserving pull (S.measure.restrict tail) (S.measure.restrict region) →
    ∀ (Read : P → Z →L[ℝ] SU2HilbertTrace.HilbertSU2),
      (∀ q ∈ region, Function.Injective (Read q)) →
      (∀ q ∈ region, ∀ (u : Tensor),
        Read q (Zero q u) = I (originalActualAdjointEndCoefficient S.bundle e q (u q 0))) →
    ∀ (k : ℕ) (X : Submodule ℝ (Js k)), (X : Set (Js k)) = Xs k →
    ∀ (Q : Set P), IsCompact Q → Q ⊆ region →
    ∀ (Y XQ : Submodule ℝ X),
      (Y : Set X) = {y | ∀ᵐ q ∂S.measure, q ∉ f '' Q → y.val.ofLp 0 q = 0} →
      (XQ : Set X) = {x | ∀ᵐ q ∂S.measure, q ∉ Q → x.val.ofLp 0 q = 0} →
    ∀ (back : Y →L[ℝ] XQ),
      (∀ y : Y,
        (fun q : P => Read q ((back y).val.val.ofLp 0 q)) =ᵐ[S.measure.restrict region]
          fun q => Read (f q) ((y : X).val.ofLp 0 (f q))) →
    ∀ x : XQ, ∃ y : Y, back y = x := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Adj ad b I Z Tensor Zero J Xs Js Tan AdjMap TanMap adjPreferred tanFixed
    hGeom hAdj hTan e a ha region tail hOpen hTailOpen hTailSub hRegion
    f hSource hTarget hf hfi hMetric hForward
    push pull hPushEq hPullEq hPush hPull
    Read hinj hRead k X hX Q hQ hQreg Y XQ hYset hXQset back hBackRead
  let μ : Measure P := S.measure
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  let WJ (T : Tensor) (n : ℕ) := CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) T n
  let Core := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure Aref D 0 k
  let jet := ASDDomains.jetMap S.bundle J S.atlas g S.measure Aref D 0 k
  let Pslot (j : Fin (k + 1)) := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 j.val
  have hRegMeas : MeasurableSet region := hOpen.measurableSet
  have hTailMeas : MeasurableSet tail := hTailOpen.measurableSet
  have hmap : Set.MapsTo f region region := by
    intro q hq
    have hfq := f.map_source (hSource.symm ▸ hq)
    rw [hTarget] at hfq
    exact hTailSub hfq
  have hAgreeOpen :=
    (OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree
      S hGeom k X hX).1
  have hZeroJet (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
      WJ T 0 q = Zero q T := by
    have hJet0 := (congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle J g Aref D T hT 0) q).symm
    refine hJet0.trans ?_
    change CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref D T hT 0 q) = _
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
    rfl
  refine Exists.elim (exists_compact_plateau_in_open G Q region hQ hOpen hQreg) fun Kset hPlat1 => ?_
  refine Exists.elim hPlat1 fun χ hPlat => ?_
  have hKcomp := hPlat.1
  have hKreg := hPlat.2.1
  have hχSmooth := hPlat.2.2.2.1
  have hχSupp := hPlat.2.2.2.2.1
  have hχOneNear := hPlat.2.2.2.2.2
  clear hPlat hPlat1
  have hχOneQ (q : P) (hq : q ∈ Q) : χ q = 1 := (hχOneNear q hq).self_of_nhds
  refine Exists.elim (chi_far_smooth_and_values G region tail Kset hTailOpen hKcomp hKreg f hSource hTarget hfi
      χ hχSmooth hχSupp) fun χFar hChiFar => ?_
  have hFKcomp := hChiFar.1
  have hFKtail := hChiFar.2.1
  have hχFarSmooth := hChiFar.2.2.1
  have hχFarSupp := hChiFar.2.2.2.1
  have hχFarVal := hChiFar.2.2.2.2.1
  have hχFarZeroOut := hChiFar.2.2.2.2.2
  clear hChiFar
  refine Exists.elim (pushCut_uniform_cutoff_bound S hGeom k Kset hKcomp χ hχSmooth hχSupp) fun BK hBKSpec => ?_
  have hBKnonneg := hBKSpec.1
  have hT0PointBound := hBKSpec.2
  clear hBKSpec
  let T0 (U : Tensor) : Tensor := fun q => χ q • U q
  let T1 (U : Tensor) : Tensor :=
    fun q => χFar q • originalActualAdjointTensorPullback S.bundle J e f.symm U q
  have hT1Pack (U : Tensor) (hU : CovariantSobolev.SmoothTensor ad U) :=
    pushCut_smooth_and_norm_eq S hGeom e a ha region tail hOpen hTailSub hRegion
      f hSource hTarget hf hfi hMetric hForward χ χFar hχSmooth hχFarSmooth
      (hχFarSupp.trans hFKtail) hχFarVal U hU
  have hT1Smooth (U : Tensor) (hU : CovariantSobolev.SmoothTensor ad U) :
      CovariantSobolev.SmoothTensor ad (T1 U) := (hT1Pack U hU).1
  have hT1NormEq (U : Tensor) (hU : CovariantSobolev.SmoothTensor ad U)
      (j : Fin (k + 1)) (q : P) (hq : q ∈ region) :
      ‖WJ (T1 U) j.val (f q)‖ = ‖WJ (T0 U) j.val q‖ := (hT1Pack U hU).2 j.val q hq
  have hT1ZeroOut (U : Tensor) (q : P) (hq : q ∉ f '' Kset) : T1 U q = 0 := by
    change χFar q • originalActualAdjointTensorPullback S.bundle J e f.symm U q = 0
    rw [hχFarZeroOut q hq]
    exact zero_smul ℝ _
  have hT1WJZeroOut (U : Tensor) (j : Fin (k + 1)) (q : P) (hq : q ∉ f '' Kset) :
      WJ (T1 U) j.val q = 0 :=
    weighted_jets_zero_on_open g D.val b (T1 U) hFKcomp.isClosed.isOpen_compl
      (hT1ZeroOut U) j.val q hq
  have hT1ELpBound (U : Tensor) (hU : CovariantSobolev.SmoothTensor ad U)
      (hUmem : ∀ l : Fin (k + 1), MemLp (WJ U l.val) 2 μ) (j : Fin (k + 1)) :
      eLpNorm (WJ (T1 U) j.val) 2 μ ≤
        ENNReal.ofReal BK * ∑ l : Fin (k + 1), eLpNorm (WJ U l.val) 2 μ ∧
      MemLp (WJ (T1 U) j.val) 2 μ := by
    let Jet := Pslot j
    letI : MeasurableSpace Jet := borel Jet
    letI : BorelSpace Jet := ⟨rfl⟩
    have hMeasT1 :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 (T1 U) (hT1Smooth U hU) (fun _ => 1)
        (measurable_const : Measurable (fun _ : P => (1 : ℝ)))
    exact push_eLpNorm_bound_of_pointwise hRegMeas hTailMeas hPushEq hPush hBKnonneg
      (fun l => WJ U l.val) hUmem (WJ (T0 U) j.val) (WJ (T1 U) j.val)
      (hMeasT1 j.val).aestronglyMeasurable
      (fun q hq => hT1WJZeroOut U j q (fun h => hq (hFKtail h)))
      (hT1NormEq U hU j) (hT0PointBound U hU j)
  have hPushCutCore (c : Core) : ∃ cp : Core, cp.val.val = T1 c.val.val := by
    have hSmooth : CovariantSobolev.SmoothTensor ad (T1 c.val.val) :=
      hT1Smooth c.val.val c.val.property.1
    have hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 (T1 c.val.val) :=
      compact_support_is_orbifold_smooth S (f '' Kset) hFKcomp (T1 c.val.val) hSmooth
        (hT1ZeroOut c.val.val)
    have hMem (j : Fin (k + 1)) : MemLp (WJ (T1 c.val.val) j.val) 2 μ :=
      (hT1ELpBound c.val.val c.val.property.1 c.val.property.2 j).2
    exact ⟨⟨⟨T1 c.val.val, hSmooth, hMem⟩, hOrb⟩, rfl⟩
  have hDense (p : X) : ∃ c : ℕ → Core, Tendsto (jet ∘ c) atTop (𝓝 p.val) := by
    have hp : p.val ∈ closure (Set.range jet) := by
      change p.val ∈ Xs k
      rw [← hX]
      exact p.property
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hp
    choose c hc using hseq
    have hE : jet ∘ c = seq := funext hc
    refine ⟨c, ?_⟩
    rw [hE]
    exact hlim
  intro x
  refine Exists.elim (hDense x.val) fun cx hcx => ?_
  let Tx (n : ℕ) : Tensor := (cx n).val.val
  have hTx (n : ℕ) : CovariantSobolev.SmoothTensor ad (Tx n) := (cx n).val.property.1
  have hCx (j : Fin (k + 1)) (n : ℕ) :
      (fun q : P => (jet (cx n)).ofLp j q) =ᵐ[μ] WJ (Tx n) j.val :=
    MemLp.coeFn_toLp ((cx n).val.property.2 j)
  have hCpEx : ∃ cp : ℕ → Core, ∀ n, (cp n).val.val = T1 (Tx n) :=
    ⟨fun n => Classical.choose (hPushCutCore (cx n)), fun n => Classical.choose_spec (hPushCutCore (cx n))⟩
  refine Exists.elim hCpEx fun cp hcp => ?_
  have hCp (j : Fin (k + 1)) (n : ℕ) :
      (fun q : P => (jet (cp n)).ofLp j q) =ᵐ[μ] WJ (T1 (Tx n)) j.val := by
    have h := MemLp.coeFn_toLp ((cp n).val.property.2 j)
    filter_upwards [h] with q hq
    exact hq.trans (congrFun (congrArg (fun T => WJ T j.val) (hcp n)) q)
  have hSlotDiff (n m : ℕ) (j : Fin (k + 1)) :
      ‖(jet (cp n)).ofLp j - (jet (cp m)).ofLp j‖ ≤
        BK * ∑ l : Fin (k + 1), ‖(jet (cx n)).ofLp l - (jet (cx m)).ofLp l‖ := by
    let U : Tensor := Tx n - Tx m
    have hU : CovariantSobolev.SmoothTensor ad U :=
      smooth_sub S.bundle J (Tx n) (Tx m) (hTx n) (hTx m)
    have hT1Sub : T1 U = T1 (Tx n) - T1 (Tx m) := by
      funext q
      change χFar q • originalActualAdjointTensorPullback S.bundle J e f.symm (Tx n - Tx m) q =
        χFar q • originalActualAdjointTensorPullback S.bundle J e f.symm (Tx n) q -
        χFar q • originalActualAdjointTensorPullback S.bundle J e f.symm (Tx m) q
      rw [pullback_sub S.bundle J e f.symm (Tx n) (Tx m), Pi.sub_apply, smul_sub]
    have hWJT1Sub : WJ (T1 U) j.val = WJ (T1 (Tx n)) j.val - WJ (T1 (Tx m)) j.val := by
      rw [hT1Sub]
      exact weightedJet_sub S.bundle J g Aref D (T1 (Tx n)) (T1 (Tx m))
        (hT1Smooth (Tx n) (hTx n)) (hT1Smooth (Tx m) (hTx m)) j.val
    have hWJUsub (l : Fin (k + 1)) : WJ U l.val = WJ (Tx n) l.val - WJ (Tx m) l.val :=
      weightedJet_sub S.bundle J g Aref D (Tx n) (Tx m) (hTx n) (hTx m) l.val
    have hUmem (l : Fin (k + 1)) : MemLp (WJ U l.val) 2 μ := by
      rw [hWJUsub l]
      exact ((cx n).val.property.2 l).sub ((cx m).val.property.2 l)
    exact lp_sub_norm_le_of_ae_eLpNorm hBKnonneg
      ((jet (cp n)).ofLp j) ((jet (cp m)).ofLp j)
      (WJ (T1 (Tx n)) j.val) (WJ (T1 (Tx m)) j.val)
      (hCp j n) (hCp j m)
      (fun l => (jet (cx n)).ofLp l) (fun l => (jet (cx m)).ofLp l)
      (fun l => WJ (Tx n) l.val) (fun l => WJ (Tx m) l.val)
      (fun l => hCx l n) (fun l => hCx l m)
      (by
        rw [← hWJT1Sub]
        refine (hT1ELpBound U hU hUmem j).1.trans_eq ?_
        congr 1
        exact Finset.sum_congr rfl (fun l _ => congrArg (fun fn => eLpNorm fn 2 μ) (hWJUsub l)))
  have hCauchyCp : CauchySeq (jet ∘ cp) :=
    cauchy_of_slot_diff_bound hBKnonneg hcx.cauchySeq hSlotDiff
  refine Exists.elim (cauchySeq_tendsto_of_complete hCauchyCp) fun yVal hyLim => ?_
  have hyMem : yVal ∈ X := by
    change yVal ∈ (X : Set (Js k))
    rw [hX]
    exact mem_closure_of_tendsto hyLim (Filter.Eventually.of_forall (fun n => ⟨cp n, rfl⟩))
  let y : X := ⟨yVal, hyMem⟩
  have hSlice0 : Continuous (fun z : Js k => z.ofLp 0) :=
    PiLp.continuous_apply (2 : ℝ≥0∞) (fun i : Fin (k + 1) => Lp (Pslot i) 2 μ) 0
  have hCx0Lim : Tendsto (fun n => (jet (cx n)).ofLp 0) atTop (𝓝 (x.val.val.ofLp 0)) :=
    (hSlice0.tendsto x.val.val).comp hcx
  have hCp0Lim : Tendsto (fun n => (jet (cp n)).ofLp 0) atTop (𝓝 (y.val.ofLp 0)) :=
    (hSlice0.tendsto y.val).comp hyLim
  have hReadPoint (n : ℕ) (q : P) (hq : q ∈ region) :
      Read (f q) (WJ (T1 (Tx n)) 0 (f q)) = χ q • Read q (WJ (Tx n) 0 q) := by
    have hifq : (originalActualAdjointEndCoefficientLinear S.bundle e (f q)).IsInvertible := by
      obtain ⟨z, hz, _, hzfq⟩ := (hRegion (f q)).mp (hmap hq)
      rw [← hzfq]
      exact original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle e z hz
    have hCoefSmul :
        originalActualAdjointEndCoefficient S.bundle e (f q) (T1 (Tx n) (f q) 0) =
          χ q • originalActualAdjointEndCoefficient S.bundle e q (Tx n q 0) := by
      change originalActualAdjointEndCoefficient S.bundle e (f q)
        (χFar (f q) • originalActualAdjointTensorPullback S.bundle J e f.symm (Tx n) (f q) 0) = _
      rw [hχFarVal q hq, ← original_actual_adjoint_end_coefficient_linear_full_value S.bundle e (f q),
        map_smul, original_actual_adjoint_tensor_pullback_full_value, hifq.self_apply_inverse,
        f.left_inv (hSource.symm ▸ hq)]
      congr 3
      funext i
      exact Fin.elim0 i
    rw [hZeroJet (T1 (Tx n)) (hT1Smooth (Tx n) (hTx n)) _, hZeroJet (Tx n) (hTx n) _,
      hRead _ (hmap hq) (T1 (Tx n)), hRead _ hq (Tx n), hCoefSmul, map_smul]
  have hReadEqChi : ∀ᵐ q ∂μ.restrict region,
      Read (f q) (y.val.ofLp 0 (f q)) = χ q • Read q (x.val.val.ofLp 0 q) :=
    lp_push_read_limit_eq_smul hRegMeas hPushEq hPush Read χ
      hCp0Lim hCx0Lim (hCp 0) (hCx 0) hReadPoint
  have hxZeroOffQ : ∀ᵐ q ∂μ, q ∉ Q → x.val.val.ofLp 0 q = 0 := by
    have hx := x.property
    change x.val ∈ (XQ : Set X) at hx
    rw [hXQset] at hx
    exact hx
  have hyZeroCompl : ∀ᵐ p ∂μ.restrict tailᶜ, y.val.ofLp 0 p = 0 :=
    lp_zero_on_compl_of_tendsto hTailMeas hCp0Lim (hCp 0)
      (fun n p hp => hT1WJZeroOut (Tx n) 0 p (fun hpFK => hp (hFKtail hpFK)))
  have hSupPack :=
    lp_support_and_back_ae_eq hRegMeas hTailMeas hQreg hmap
      (fun p hp => f.right_inv (hTarget.symm ▸ hp)) hPullEq hPull
      Read hinj hχOneQ hReadEqChi hxZeroOffQ hyZeroCompl
  have hyMemY : y ∈ Y := by
    change y ∈ (Y : Set X)
    rw [hYset]
    exact hSupPack.1
  let yY : Y := ⟨y, hyMemY⟩
  refine ⟨yY, ?_⟩
  have hBackYOffQ : ∀ᵐ q ∂μ, q ∉ Q → (back yY).val.val.ofLp 0 q = 0 := by
    have hby := (back yY).property
    change (back yY).val ∈ (XQ : Set X) at hby
    rw [hXQset] at hby
    exact hby
  have hAll0 : (fun q : P => (back yY).val.val.ofLp 0 q) =ᵐ[μ.restrict Set.univ]
      (fun q : P => x.val.val.ofLp 0 q) :=
    hSupPack.2 ((back yY).val.val.ofLp 0) (hBackRead yY) hBackYOffQ
  have hAllJ := hAgreeOpen Set.univ isOpen_univ (back yY).val x.val hAll0
  apply Subtype.ext
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext j
  apply Lp.ext
  simpa only [Measure.restrict_univ] using hAllJ j

end ForwardPushAndMeasureHelpers

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem the_actual_end_shift_transports_the_same_compact_regular_native_jet_in_both_directions :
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  ∀ reducible : Bool → Prop, S.EndWeightConditions reducible →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a)
          (p0 : UnitS3 × Completion.PositiveTime)
          (hp0 : endMap e p0 ∉ Set.range (Completion.surfaceMap disk)),
          let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
          let μ := (S.measure : Measure P);
          let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
          ∃ f : OpenPartialHomeomorph P P,
            f.source = region e ∧ f.target = tail ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
            (∀ q ∈ region e, ∀ (v w : TangentSpace (𝓡 4) q),
              S.metricData.metric.tensor q v w =
                S.metricData.metric.tensor (f q)
                  (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) ∧
            (∀ z : Cyl e, f (cyl e z).val =
              (cyl e (z.1,⟨z.2.val + a,lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)).val) ∧
            (∀ q ∈ region e, readTime e (f q) = readTime e q + a ∧
               0 < S.weight q ∧ S.weight (f q) = Real.exp (κ * a) * S.weight q ∧
                 (S.weight (f q))⁻¹ = Real.exp (-κ * a) * (S.weight q)⁻¹) ∧
            let push : P → P := by classical exact (region e).piecewise f id;
            let pull : P → P := by classical exact tail.piecewise f.symm id;
            MeasurePreserving push (μ.restrict (region e)) (μ.restrict tail) ∧
            MeasurePreserving pull (μ.restrict tail) (μ.restrict (region e)) ∧
            (∀ A : Set ℝ, MeasurableSet A →
              let src := {q : P | q ∈ region e ∧ readTime e q ∈ A};
              let dst := {q : P | q ∈ tail ∧ readTime e q - a ∈ A};
              MeasurableSet src ∧ MeasurableSet dst ∧
              MeasurePreserving push (μ.restrict src) (μ.restrict dst) ∧
              MeasurePreserving pull (μ.restrict dst) (μ.restrict src)) ∧
            let Adj := ASDAdjoint.Fiber S.bundle;
            let ad := ASDAdjoint.AdjointModel;
            let b := ASDDomains.coefficientBasis;
            let I := AdjointModelIdentification.modelIdentification.val;
            let Z := CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 0 0;
            let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
            let Zero := fun (q : P) (a : Tensor) =>
              CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad
                S.metricData.metric q b (a q);
            let J := S.adjoint;
            let Xs := fun k : ℕ => ASDDomains.SobolevJetSet S.bundle J S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 0 k;
            let Js := fun k : ℕ => ASDDomains.JetSpace S.measure 0 k;
            ∃ Read : P → Z →L[ℝ] SU2HilbertTrace.HilbertSU2,
              (∀ q ∈ region e, Function.Injective (Read q)) ∧
              (∀ q ∈ region e, ∀ (a : Tensor),
                Read q (Zero q a) = I (originalActualAdjointEndCoefficient S.bundle e q (a q 0))) ∧
              ∀ (k : ℕ) (X : Submodule ℝ (Js k)), (X : Set (Js k)) = Xs k →
                ∀ Q : Set P, IsCompact Q → Q ⊆ region e →
                  ∃ (Y XQ : Submodule ℝ X),
                    (Y : Set X) = {y | ∀ᵐ q ∂μ, q ∉ f '' Q → y.val.ofLp 0 q = 0} ∧
                    (XQ : Set X) = {x | ∀ᵐ q ∂μ, q ∉ Q → x.val.ofLp 0 q = 0} ∧
                    ∃ (back : Y →L[ℝ] XQ) (forward : XQ →L[ℝ] Y),
                      (∀ y : Y, forward (back y) = y) ∧
                      (∀ x : XQ, back (forward x) = x) ∧
                      (∀ x : XQ,
                        let y : X := (forward x).val;
                        ‖y‖ = ‖(x : X)‖ ∧
                        ((fun q : P => Read (f q) (y.val.ofLp 0 (f q))) =ᵐ[μ.restrict (region e)]
                          fun q => Read q ((x : X).val.ofLp 0 q)) ∧
                        ∀ j : Fin (k+1),
                          ((fun q : P => ‖y.val.ofLp j (f q)‖) =ᵐ[μ.restrict (region e)]
                            fun q => ‖(x : X).val.ofLp j q‖) ∧
                          eLpNorm (fun q : P => y.val.ofLp j q) 2 μ =
                            eLpNorm (fun q : P => (x : X).val.ofLp j q) 2 μ ∧
                          ∀ A : Set ℝ, MeasurableSet A →
                            (∫ q in {q : P | q ∈ tail ∧ readTime e q - a ∈ A},
                              ‖y.val.ofLp j q‖ ^ 2 ∂μ) =
                            ∫ q in {q : P | q ∈ region e ∧ readTime e q ∈ A},
                              ‖(x : X).val.ofLp j q‖ ^ 2 ∂μ) ∧
                      (∀ y : Y,
                        let x : X := (back y).val;
                        ‖x‖ = ‖(y : X)‖ ∧
                        ((fun q : P => Read q (x.val.ofLp 0 q)) =ᵐ[μ.restrict (region e)]
                          fun q => Read (f q) ((y : X).val.ofLp 0 (f q))) ∧
                        ∀ j : Fin (k+1),
                          ((fun q : P => ‖x.val.ofLp j q‖) =ᵐ[μ.restrict (region e)]
                            fun q => ‖(y : X).val.ofLp j (f q)‖) ∧
                          eLpNorm (fun q : P => x.val.ofLp j q) 2 μ =
                            eLpNorm (fun q : P => (y : X).val.ofLp j q) 2 μ) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Tan AdjMap TanMap adjPreferred tanFixed
    hGeom hAdj hTan reducible hWeight region readTime hOpen hRegion hTime
  have hAGY63 :=
    OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue.the_same_actual_end_shift_pulls_back_the_compact_regular_native_jet_isometrically
      S hGeom hAdj hTan reducible hWeight region readTime hOpen hRegion hTime
  refine Exists.elim hAGY63 fun cyl hCylSpec => ?_
  have hPoint := hCylSpec.1
  have hCylTime := hCylSpec.2.1
  have hMeasure := hCylSpec.2.2.1
  have hShiftSupply := hCylSpec.2.2.2
  clear hCylSpec hAGY63
  refine ⟨cyl, hPoint, hCylTime, hMeasure, ?_⟩
  intro e a ha p0 hp0 κ μ tail
  refine Exists.elim (hShiftSupply e a ha p0 hp0) fun f hFSpec => ?_
  have hSource := hFSpec.1
  have hTarget := hFSpec.2.1
  have hf := hFSpec.2.2.1
  have hfi := hFSpec.2.2.2.1
  have hMetric := hFSpec.2.2.2.2.1
  have hShift := hFSpec.2.2.2.2.2.1
  have hWeightShift := hFSpec.2.2.2.2.2.2.1
  have hF8 := hFSpec.2.2.2.2.2.2.2
  clear hFSpec
  refine ⟨f, hSource, hTarget, hf, hfi, hMetric, hShift, hWeightShift, ?_⟩
  intro push pull
  have hPush := hF8.1
  have hPull := hF8.2.1
  have hSlab := hF8.2.2.1
  have hReadEx := hF8.2.2.2
  clear hF8
  refine ⟨hPush, hPull, hSlab, ?_⟩
  intro Adj ad b I Z Tensor Zero J Xs Js
  refine Exists.elim hReadEx fun Read hReadSpec => ?_
  have hinj := hReadSpec.1
  have hRead := hReadSpec.2.1
  have hBackSupply := hReadSpec.2.2
  clear hReadSpec
  refine ⟨Read, hinj, hRead, ?_⟩
  have hTailSub : tail ⊆ region e := fun _ h => h.1
  have hTailOpen : IsOpen tail := by
    change IsOpen {q : P | q ∈ region e ∧ 1 + a < readTime e q}
    rw [← hTarget]
    exact f.open_target
  let native (z : Cyl e) : UnitS3 × Completion.PositiveTime :=
    (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
  let shift (z : Cyl e) : Cyl e :=
    (z.1, ⟨z.2.val + a, lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)
  have hEndInj : Function.Injective (endMap e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.injective
    · exact G.outerOpenEnd_openEmbedding.injective
  have hForward (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)) :
      f (ASDGeometry.endPoint G e z hz) =
        ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G e z hz a ha) := by
    have hq : ASDGeometry.endPoint G e z hz ∈ region e := (hRegion e _).mpr ⟨z, hz, ht, rfl⟩
    let cz := (cyl e).symm ⟨ASDGeometry.endPoint G e z hz, hq⟩
    have hc : (cyl e cz).val = ASDGeometry.endPoint G e z hz :=
      congrArg Subtype.val ((cyl e).apply_symm_apply ⟨_, hq⟩)
    have hn : native cz = z := hEndInj ((hPoint e cz).symm.trans (congrArg Subtype.val hc))
    calc
      f (ASDGeometry.endPoint G e z hz) = f (cyl e cz).val := congrArg (fun q => f q) hc.symm
      _ = (cyl e (shift cz)).val := hShift cz
      _ = _ := by
        apply Subtype.ext
        refine (hPoint e (shift cz)).trans ?_
        exact congrArg (fun w => endMap e (originalCylinderTimeShift a ha w)) hn
  have hPushEq : ∀ q ∈ region e, push q = f q := fun q hq => Set.piecewise_eq_of_mem _ _ _ hq
  have hPullEq : ∀ q ∈ tail, pull q = f.symm q := fun q hq => Set.piecewise_eq_of_mem _ _ _ hq
  intro k X hX Q hQ hQreg
  refine Exists.elim (hBackSupply k X hX Q hQ hQreg) fun Y hXQEx => ?_
  refine Exists.elim hXQEx fun XQ hYXQSpec => ?_
  have hYset := hYXQSpec.1
  have hXQset := hYXQSpec.2.1
  have hBackEx := hYXQSpec.2.2
  clear hYXQSpec
  refine Exists.elim hBackEx fun back hBack => ?_
  refine ⟨Y, XQ, hYset, hXQset, ?_⟩
  have hSurj : ∀ x : XQ, ∃ y : Y, back y = x :=
    back_surjective S hGeom hAdj hTan e a ha (region e) tail (hOpen e) hTailOpen hTailSub
      (hRegion e) f hSource hTarget hf hfi hMetric hForward push pull hPushEq hPullEq
      hPush hPull Read hinj hRead k X hX Q hQ hQreg Y XQ hYset hXQset back
      (fun y => (hBack y).2.1)
  refine Exists.elim (continuous_linear_inverse_of_isometric_surj back (fun y => (hBack y).1) hSurj)
    fun forward hFwdSpec => ?_
  have hForwardBack := hFwdSpec.1
  have hBackForward := hFwdSpec.2
  have hSlabPush (A : Set ℝ) (hA : MeasurableSet A) :
      MeasurableSet {q : P | q ∈ region e ∧ readTime e q ∈ A} ∧
      MeasurePreserving push
        (μ.restrict {q : P | q ∈ region e ∧ readTime e q ∈ A})
        (μ.restrict {q : P | q ∈ tail ∧ readTime e q - a ∈ A}) :=
    ⟨(hSlab A hA).1, (hSlab A hA).2.2.1⟩
  exact ⟨back, forward, hForwardBack, hBackForward,
    fun x => transfer_back_to_forward Read hPushEq hSlabPush back
      (forward x) x (hBackForward x) (hBack (forward x)),
    hBack⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward
