import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSmoothCompactFunctionHasItsAllOrderNativeCore

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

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
private theorem weightedJet_congr_of_eventuallyEq
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S →
      ∀ (j : ℕ) (q : ASDGeometry.Complement G),
      (∀ᶠ x in 𝓝 q, T x = S x) →
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T j q =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) S j q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T S hT hS j q hTS
  obtain ⟨O, hOsub, hO, hqO⟩ := mem_nhds_iff.mp hTS
  have hDiff : ∀ x ∈ O, (T - S) x = 0 := by
    intro x hx
    exact sub_eq_zero.mpr (hOsub hx)
  have hz := weighted_jets_zero_on_open g D.val ASDDomains.coefficientBasis (T - S) hO hDiff j q hqO
  have hsub := congrFun (weightedJet_sub E J g A D T S hT hS j) q
  exact sub_eq_zero.mp (hsub.symm.trans hz)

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

section PullbackAndMeasureHelpers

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
private theorem compact_chart_measure_lt_top
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (a : P) (L : Set (Model 4)), IsCompact L → L ⊆ (extChartAt (𝓡 4) a).target →
      (S.measure : Measure P) ((extChartAt (𝓡 4) a).symm '' L) < ⊤ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro a L hL hTarget
  let c := extChartAt (𝓡 4) a
  let H := c.symm '' L
  let μ : Measure P := S.measure
  have hPre : c ⁻¹' L ∩ c.source = H := by
    ext q
    constructor
    · rintro ⟨hqL, hqS⟩
      exact ⟨c q, hqL, c.left_inv hqS⟩
    · rintro ⟨z, hz, rfl⟩
      have hzT := hTarget hz
      exact ⟨by change c (c.symm z) ∈ L; rwa [c.right_inv hzT], c.map_target hzT⟩
  let ρ := AdjointCoordinateDensity.density G S.metricData.metric a
  have hmap : Measure.map c (μ.restrict c.source) L = μ H := by
    rw [Measure.map_apply_of_aemeasurable
      (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ) hL.measurableSet,
      Measure.restrict_apply' (isOpen_extChartAt_source a).measurableSet, hPre]
  have hVol := AdjointCoordinateDensity.metricVolume_map_density S.metricData.metric a μ hGeom.volume
  have hρ : ContinuousOn ρ L :=
    (AdjointCoordinateDensity.density_contDiffOn S.metricData.metric a).continuousOn.mono hTarget
  obtain ⟨B, hB⟩ := hL.bddAbove_image hρ
  have hV : (volume : Measure (Model 4)).restrict c.target L < ⊤ :=
    (Measure.restrict_le_self (s := c.target) (μ := (volume : Measure (Model 4))) L).trans_lt
      hL.measure_lt_top
  rw [← hmap, hVol, withDensity_apply _ hL.measurableSet]
  have hUpper : ENNReal.ofReal B * (volume : Measure (Model 4)).restrict c.target L < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV
  apply lt_of_le_of_lt _ hUpper
  calc
    _ ≤ ∫⁻ _ in L, ENNReal.ofReal B ∂(volume : Measure (Model 4)).restrict c.target := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hL.measurableSet] with z hz
      exact ENNReal.ofReal_le_ofReal (hB ⟨z, hz, rfl⟩)
    _ = ENNReal.ofReal B * (volume : Measure (Model 4)).restrict c.target L := by
      rw [lintegral_const, Measure.restrict_apply_univ]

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

private def zeroOutsideSubmodule {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {k : ℕ} {J : Fin (k + 1) → Type*} [∀ j, NormedAddCommGroup (J j)]
    [∀ j, NormedSpace ℝ (J j)]
    (X : Submodule ℝ (PiLp 2 (fun j : Fin (k + 1) => Lp (J j) 2 μ))) (A : Set P) :
    Submodule ℝ X where
  carrier := {x : X | ∀ᵐ q ∂μ, q ∉ A → x.val.ofLp 0 q = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (J 0) (2 : ℝ≥0∞) μ] with q hq _
    exact hq
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy, Lp.coeFn_add (x.val.ofLp 0) (y.val.ofLp 0)] with q hxq hyq hadd hq
    exact hadd.trans (by rw [Pi.add_apply, hxq hq, hyq hq, add_zero])
  smul_mem' := by
    intro c x hx
    filter_upwards [hx, Lp.coeFn_smul c (x.val.ofLp 0)] with q hxq hsmul hq
    exact hsmul.trans (by rw [Pi.smul_apply, hxq hq, smul_zero])

end PullbackAndMeasureHelpers

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem the_same_actual_end_shift_pulls_back_the_compact_regular_native_jet_isometrically :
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
                    ∃ shiftBack : Y →L[ℝ] XQ,
                      ∀ y : Y,
                        let x : X := (shiftBack y).val;
                        ‖x‖ = ‖(y : X)‖ ∧
                        (fun q : P => Read q (x.val.ofLp 0 q)) =ᵐ[μ.restrict (region e)]
                          (fun q : P => Read (f q) ((y : X).val.ofLp 0 (f q))) ∧
                        ∀ j : Fin (k+1),
                          ((fun q : P => ‖x.val.ofLp j q‖) =ᵐ[μ.restrict (region e)]
                            fun q : P => ‖(y : X).val.ofLp j (f q)‖) ∧
                          eLpNorm (fun q : P => x.val.ofLp j q) 2 μ =
                            eLpNorm (fun q : P => (y : X).val.ofLp j q) 2 μ := by
  classical
  intro K disk ν omega S G P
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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Tan AdjMap TanMap adjPreferred tanFixed
    hGeom hAdj hTan reducible hWeight region readTime hOpen hRegion hTime
  obtain ⟨cyl, hPoint, hCylTime, hMeasure, hShiftSupply⟩ :=
    OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.the_same_actual_end_shift_preserves_all_completed_native_covariant_jet_norms
      S hGeom reducible hWeight region readTime hOpen hRegion hTime
  refine ⟨cyl, hPoint, hCylTime, hMeasure, ?_⟩
  intro e a ha p0 hp0 κ μ tail
  obtain ⟨f, hSource, hTarget, hf, hfi, hMetric, hShift, hWeightShift, hPush, hPull, hSlab,
      Read, hinj, hRead, hNormEq⟩ :=
    hShiftSupply e a ha p0 hp0
  refine ⟨f, hSource, hTarget, hf, hfi, hMetric, hShift, hWeightShift, ?_⟩
  intro push pull
  refine ⟨hPush, hPull, hSlab, ?_⟩
  intro Adj ad b I Z Tensor Zero J Xs Js
  refine ⟨Read, hinj, hRead, ?_⟩
  have hmap : Set.MapsTo f (region e) (region e) := by
    intro q hq
    have hfq := f.map_source (hSource.symm ▸ hq)
    rw [hTarget] at hfq
    exact hfq.1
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
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let D := S.nativeAdjoint
  have hCoefNorm (q : P) (hq : q ∈ region e) (v : Adj q) :
      ‖originalActualAdjointEndCoefficient S.bundle e q v‖ = ‖v‖ := by
    obtain ⟨z, hz, _, hzq⟩ := (hRegion e q).mp hq
    subst q
    exact original_actual_adjoint_end_coefficient_norm S.bundle e z hz v
  intro k X hX Q hQ hQreg
  let Y : Submodule ℝ X := zeroOutsideSubmodule μ X (f '' Q)
  let XQ : Submodule ℝ X := zeroOutsideSubmodule μ X Q
  refine ⟨Y, XQ, rfl, rfl, ?_⟩
  let Core := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure Aref D 0 k
  let jet := ASDDomains.jetMap S.bundle J S.atlas g S.measure Aref D 0 k
  let Pslot (j : Fin (k + 1)) := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 j.val
  let WJ (T : Tensor) (j : Fin (k + 1)) :=
    CovariantSobolev.weightedJet ad g D.val b (fun _ => 1) T j.val
  have hJetRead (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (j : Fin (k + 1)) (q : P) :
      CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref D T hT j.val q) = WJ T j q :=
    congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
      S.bundle J g Aref D T hT j.val) q
  have hZeroJet (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
      WJ T 0 q = Zero q T := by
    rw [← hJetRead T hT 0 q]
    change CFCMetricReadout.originalTensorReadout (V := Adj) ad g q b
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref D T hT 0 q) = _
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
    rfl
  let Tnorm (j : Fin (k + 1)) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := Adj)
      (p := CovariantSobolev.tensorRank 0 j.val) ad g q b
  have hEndNorm (j : Fin (k + 1)) (q : P) (hq : q ∈ region e)
      (y₀ : ContinuousMultilinearMap ℝ
        (fun _ : Fin (CovariantSobolev.tensorRank 0 j.val) => TangentSpace (𝓡 4) q) (Adj q))
      (y₁ : ContinuousMultilinearMap ℝ
        (fun _ : Fin (CovariantSobolev.tensorRank 0 j.val) => TangentSpace (𝓡 4) (f q)) (Adj (f q)))
      (h : ∀ v, originalActualAdjointEndCoefficient S.bundle e q (y₀ v) =
        originalActualAdjointEndCoefficient S.bundle e (f q)
          (y₁ (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)))) :
      ‖Tnorm j q y₀‖ = ‖Tnorm j (f q) y₁‖ := by
    symm
    apply original_actual_CFC_tensor_norm_invariant_under_native_isometry
      S.bundle J g q (f q) (mfderiv (𝓡 4) (𝓡 4) f q) (hMetric q hq) b y₀ y₁
    intro v
    exact (hCoefNorm (f q) (hmap hq) _).symm.trans
      ((congrArg norm (h v).symm).trans (hCoefNorm q hq _))
  obtain ⟨hAgreeOpen, hClosedSupp⟩ :=
    OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree
      S hGeom k X hX
  have hfQ_compact : IsCompact (f '' Q) :=
    hQ.image_of_continuousOn (f.continuousOn.mono (hSource.symm ▸ hQreg))
  have hfQ_sub_tail : f '' Q ⊆ tail := by
    rintro _ ⟨q, hqQ, rfl⟩
    have hfq := f.map_source (hSource.symm ▸ hQreg hqQ)
    rwa [hTarget] at hfq
  have hTailOpen : IsOpen tail := by
    change IsOpen {q : P | q ∈ region e ∧ 1 + a < readTime e q}
    rw [← hTarget]
    exact f.open_target
  have hRegMeas : MeasurableSet (region e) := (hOpen e).measurableSet
  have hTailMeas : MeasurableSet tail := hTailOpen.measurableSet
  -- Step 1: Compact plateau χ supported in compact K ⊆ region e with χ = 1 on Q
  obtain ⟨Kset, χ, hKcomp, hKreg, _hQintK, hχSmooth, hχSupp, hχOneNear⟩ :=
    exists_compact_plateau_in_open G Q (region e) hQ (hOpen e) hQreg
  have hχOneQ (q : P) (hq : q ∈ Q) : χ q = 1 := (hχOneNear q hq).self_of_nhds
  -- Step 2: Finite compact chart cover of Kset inside region e with local bumps and jet bounds
  have hChartData (p : P) (hp : p ∈ Kset) :
      ∃ (r : ℝ) (η : P → ℝ),
        0 < r ∧
        Metric.closedBall (extChartAt (𝓡 4) p p) (2 * r) ⊆
          AdjointTensorChartReadout.chartDomain S.bundle J p ∩
            (extChartAt (𝓡 4) p).symm ⁻¹' (region e) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ η ∧
        tsupport η ⊆ region e ∧
        ∀ q ∈ (extChartAt (𝓡 4) p).symm '' Metric.closedBall (extChartAt (𝓡 4) p p) r,
          ∀ᶠ y in 𝓝 q, η y = 1 := by
    let c := extChartAt (𝓡 4) p
    let W := AdjointTensorChartReadout.chartDomain S.bundle J p ∩ c.symm ⁻¹' (region e)
    have hWdom : IsOpen (AdjointTensorChartReadout.chartDomain S.bundle J p) :=
      AdjointTensorLocalOperator.chartDomain_isOpen S.bundle J p
    have hWopen : IsOpen W :=
      ((continuousOn_extChartAt_symm p).mono (fun _ hz => hz.1)).isOpen_inter_preimage
        hWdom (hOpen e)
    have hpS : p ∈ c.source := mem_extChartAt_source (I := 𝓡 4) p
    have hpW : c p ∈ W := by
      refine ⟨⟨c.map_source hpS, ?_⟩, ?_⟩
      · change c.symm (c p) ∈ (trivializationAt ad Adj p).baseSet
        rw [c.left_inv hpS]
        exact mem_baseSet_trivializationAt _ _ p
      · change c.symm (c p) ∈ region e
        rw [c.left_inv hpS]
        exact hKreg hp
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hWopen (c p) hpW
    let r : ℝ := ε / 3
    have hr : 0 < r := by positivity
    have hBall2 : Metric.closedBall (c p) (2 * r) ⊆ W := by
      intro z hz
      apply hBall
      have hlt : dist z (c p) < ε :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by dsimp only [r]; linarith)
      exact Metric.mem_ball.mpr hlt
    let B1 : Set (Model 4) := Metric.closedBall (c p) r
    have hB1comp : IsCompact B1 := isCompact_closedBall (c p) r
    have hB1subW : B1 ⊆ W := (Metric.closedBall_subset_closedBall (by linarith)).trans hBall2
    have hB1subT : B1 ⊆ c.target := fun z hz => (hB1subW hz).1.1
    let Phys1 : Set P := c.symm '' B1
    have hPhys1comp : IsCompact Phys1 :=
      hB1comp.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hB1subT)
    have hPhys1sub : Phys1 ⊆ region e := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hB1subW hz).2
    obtain ⟨_Hη, η, _hHηcomp, hHηreg, _hP1int, hηSmooth, hηSupp, hηOne⟩ :=
      exists_compact_plateau_in_open G Phys1 (region e) hPhys1comp (hOpen e) hPhys1sub
    exact ⟨r, η, hr, hBall2, hηSmooth, hηSupp.trans hHηreg, hηOne⟩
  choose rChart ηChart hrPos hBall2Sub hηSmooth hηSupp hηOne using hChartData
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
      ball1 p ⊆ AdjointTensorChartReadout.chartDomain S.bundle J p.val := fun z hz =>
    (hBall2Sub p.val p.property
      (Metric.closedBall_subset_closedBall (by linarith [hrPos p.val p.property]) hz)).1
  have hBall1SubT (p : Kset) : ball1 p ⊆ (extChartAt (𝓡 4) p.val).target :=
    fun z hz => (hBall1SubDom p hz).1
  have hOpenSubPhys (p : Kset) : openPatch p ⊆ phys1 p := by
    intro q hq
    refine ⟨extChartAt (𝓡 4) p.val q, Metric.ball_subset_closedBall hq.2, ?_⟩
    exact (extChartAt (𝓡 4) p.val).left_inv hq.1
  have hKsubPhys : Kset ⊆ ⋃ p ∈ F, phys1 p :=
    hKF.trans (iUnion₂_mono (fun p _ => hOpenSubPhys p))
  -- Finite measure of Kset
  have hKfinite : μ Kset < ⊤ := by
    have hUnionLe : μ Kset ≤ ∑ p ∈ F, μ (phys1 p) :=
      (measure_mono hKsubPhys).trans (measure_biUnion_finset_le F phys1)
    exact lt_of_le_of_lt hUnionLe (ENNReal.sum_lt_top.mpr (fun p _ =>
      compact_chart_measure_lt_top S hGeom p.val (ball1 p) (hBall1Comp p) (hBall1SubT p)))
  letI : IsFiniteMeasure (μ.restrict Kset) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hKfinite⟩
  -- Uniform chart cutoff jet bounds on each patch in F
  have hPatchBound (p : Kset) :=
    regular_chart_cutoff_jet_bound S hGeom χ hχSmooth p.val (ball1 p)
      (hBall1Comp p) (hBall1SubDom p) k
  choose Bpatch hBpatchNonneg hBpatchEst using hPatchBound
  let BK : ℝ := ∑ p ∈ F, Bpatch p
  have hBKnonneg : 0 ≤ BK := Finset.sum_nonneg (fun p _ => hBpatchNonneg p)
  have hBpatchLe (p : Kset) (hp : p ∈ F) : Bpatch p ≤ BK :=
    Finset.single_le_sum (fun q _ => hBpatchNonneg q) hp
  -- Step 3: For any smooth 0-tensor U, Uχ := χ • pullback U is smooth, orbifold-smooth,
  -- has all jets in L²(μ) (hence is a Core element), and satisfies the uniform pointwise bound.
  let pullCut (U : Tensor) : Tensor :=
    fun q => χ q • originalActualAdjointTensorPullback S.bundle J e f U q
  have hPullCutSmooth (U : Tensor) (hU : CovariantSobolev.SmoothTensor ad U) :
      CovariantSobolev.SmoothTensor ad (pullCut U) :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth S.bundle J e (region e)
      (hOpen e) (hRegion e) f hSource hmap hf hfi χ hχSmooth (hχSupp.trans hKreg) U hU
  have hPullCutZeroOut (U : Tensor) (q : P) (hq : q ∉ Kset) : pullCut U q = 0 := by
    have hχ0 : χ q = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hq (hχSupp ht))
    simp [pullCut, hχ0]
  have hPullCutWJZeroOut (U : Tensor) (j : Fin (k + 1)) (q : P) (hq : q ∉ Kset) :
      WJ (pullCut U) j q = 0 :=
    weighted_jets_zero_on_open g D.val b (pullCut U) hKcomp.isClosed.isOpen_compl
      (hPullCutZeroOut U) j.val q hq
  have hPullCutPointBound (U : Tensor) (hU : CovariantSobolev.SmoothTensor ad U)
      (j : Fin (k + 1)) (q : P) (hq : q ∈ region e) :
      ‖WJ (pullCut U) j q‖ ≤ BK * ∑ l : Fin (k + 1), ‖WJ U l (f q)‖ := by
    by_cases hqK : q ∈ Kset
    · obtain ⟨p, hpF, hqPhys⟩ := mem_iUnion₂.mp (hKsubPhys hqK)
      obtain ⟨z, hzB1, rfl⟩ := hqPhys
      let Pa : Tensor :=
        fun y => ηChart p.val p.property y •
          originalActualAdjointTensorPullback S.bundle J e f U y
      have hPaSmooth : CovariantSobolev.SmoothTensor ad Pa :=
        original_actual_cutoff_tensor_pullback_is_globally_smooth S.bundle J e (region e)
          (hOpen e) (hRegion e) f hSource hmap hf hfi
          (ηChart p.val p.property) (hηSmooth p.val p.property) (hηSupp p.val p.property) U hU
      have hηNear : ∀ᶠ y in 𝓝 ((extChartAt (𝓡 4) p.val).symm z),
          ηChart p.val p.property y = 1 :=
        hηOne p.val p.property _ ⟨z, hzB1, rfl⟩
      have hEqChiPa : ∀ᶠ y in 𝓝 ((extChartAt (𝓡 4) p.val).symm z),
          pullCut U y = χ y • Pa y := by
        filter_upwards [hηNear] with y hy
        have hy' : ηChart p.val p.property y = 1 := hy
        simp [pullCut, Pa, hy']
      have hPaNear : ∀ᶠ y in 𝓝 ((extChartAt (𝓡 4) p.val).symm z),
          Pa y = originalActualAdjointTensorPullback S.bundle J e f U y := by
        filter_upwards [hηNear] with y hy
        have hy' : ηChart p.val p.property y = 1 := hy
        simp [Pa, hy']
      have hWJeq : WJ (pullCut U) j ((extChartAt (𝓡 4) p.val).symm z) =
          WJ (fun y => χ y • Pa y) j ((extChartAt (𝓡 4) p.val).symm z) :=
        weightedJet_congr_of_eventuallyEq S.bundle J g Aref D (pullCut U) (fun y => χ y • Pa y)
          (hPullCutSmooth U hU) (smooth_smul_fun S.bundle J χ hχSmooth Pa hPaSmooth) j.val _
          hEqChiPa
      have hEst := hBpatchEst p Pa hPaSmooth z hzB1 j
      have hPaNorm (l : Fin (k + 1)) :
          ‖WJ Pa l ((extChartAt (𝓡 4) p.val).symm z)‖ =
            ‖WJ U l (f ((extChartAt (𝓡 4) p.val).symm z))‖ := by
        have hPN := (actual_smooth_pullback_norms S hGeom e (region e) (hOpen e) (hRegion e)
          a ha f hSource hf hfi hMetric hForward U Pa hU hPaSmooth _ hq hPaNear).2 l.val
        rw [← hJetRead Pa hPaSmooth l, ← hJetRead U hU l]
        exact hEndNorm l _ hq _ _ hPN
      calc
        ‖WJ (pullCut U) j ((extChartAt (𝓡 4) p.val).symm z)‖
            = ‖WJ (fun y => χ y • Pa y) j ((extChartAt (𝓡 4) p.val).symm z)‖ :=
              congrArg norm hWJeq
        _ ≤ Bpatch p * ∑ l : Fin (k + 1), ‖WJ Pa l ((extChartAt (𝓡 4) p.val).symm z)‖ := hEst
        _ = Bpatch p * ∑ l : Fin (k + 1), ‖WJ U l (f ((extChartAt (𝓡 4) p.val).symm z))‖ := by
              congr 1
              exact Finset.sum_congr rfl (fun l _ => hPaNorm l)
        _ ≤ BK * ∑ l : Fin (k + 1), ‖WJ U l (f ((extChartAt (𝓡 4) p.val).symm z))‖ :=
              mul_le_mul_of_nonneg_right (hBpatchLe p hpF)
                (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    · rw [hPullCutWJZeroOut U j q hqK, norm_zero]
      exact mul_nonneg hBKnonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hPullCutCore (U : Tensor) (hU : CovariantSobolev.SmoothTensor ad U) :
      ∃ c : Core, c.val.val = pullCut U := by
    have hSmooth : CovariantSobolev.SmoothTensor ad (pullCut U) := hPullCutSmooth U hU
    have hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 (pullCut U) :=
      compact_support_is_orbifold_smooth S Kset hKcomp (pullCut U) hSmooth (hPullCutZeroOut U)
    have hMeas :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 (pullCut U) hSmooth (fun _ => 1) (measurable_const : Measurable (fun _ : P => (1 : ℝ)))
    have hMem (j : Fin (k + 1)) : MemLp (WJ (pullCut U) j) 2 μ := by
      let Jet := Pslot j
      letI : MeasurableSpace Jet := borel Jet
      letI : BorelSpace Jet := ⟨rfl⟩
      have hj : Measurable (WJ (pullCut U) j) := hMeas j.val
      have hSuppJet : support (WJ (pullCut U) j) ⊆ Kset := by
        intro q hq
        by_contra hqK
        exact hq (hPullCutWJZeroOut U j q hqK)
      let Tj := AdjointHigherCovariantJets.smoothJetTensor S.bundle J g Aref D (pullCut U) hSmooth j.val
      have hSmoothJ := AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle J g Aref D
        (pullCut U) hSmooth j.val
      let bF := stdOrthonormalBasis ℝ ad
      have hPatchSup (p : Kset) :
          ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ phys1 p, ‖WJ (pullCut U) j q‖ ≤ M := by
        let fJ := AdjointTensorChartReadout.localReadout S.bundle J g p.val bF Tj
        have hCJ : ContinuousOn (fun z => ‖fJ z‖) (ball1 p) :=
          ((AdjointTensorChartReadout.localReadout_smooth S.bundle J g p.val bF Tj
            hSmoothJ).continuousOn.mono (hBall1SubDom p)).norm
        obtain ⟨M, hM⟩ := (hBall1Comp p).bddAbove_image hCJ
        refine ⟨max M 0, le_max_right M 0, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hReadNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle J g p.val bF
          b Tj z (hBall1SubDom p hz)
        have hEq := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
          ad g D.val b (fun _ => 1) (pullCut U) j.val ((extChartAt (𝓡 4) p.val).symm z) (Tj _)
          (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle J g Aref D (pullCut U)
            hSmooth j.val _).symm
        change WJ (pullCut U) j _ = _ at hEq
        simp only [one_smul] at hEq
        rw [hEq, ← hReadNorm]
        exact (hM ⟨z, hz, rfl⟩).trans (le_max_left M 0)
      choose Mpatch hMnonneg hMbound using hPatchSup
      let Mtotal : ℝ := ∑ p ∈ F, Mpatch p
      have hKbound (q : P) (hq : q ∈ Kset) : ‖WJ (pullCut U) j q‖ ≤ Mtotal := by
        obtain ⟨p, hpF, hqPhys⟩ := mem_iUnion₂.mp (hKsubPhys hq)
        exact (hMbound p q hqPhys).trans
          (Finset.single_le_sum (fun r _ => hMnonneg r) hpF)
      have hJres : MemLp (WJ (pullCut U) j) 2 (μ.restrict Kset) :=
        MemLp.of_bound hj.aestronglyMeasurable Mtotal (by
          filter_upwards [ae_restrict_mem hKcomp.measurableSet] with q hq using hKbound q hq)
      rw [memLp_iff, ← eLpNorm_restrict_eq_of_support_subset hj.aestronglyMeasurable hSuppJet]
      exact memLp_iff.mp hJres
    exact ⟨⟨⟨pullCut U, hSmooth, hMem⟩, hOrb⟩, rfl⟩
  -- Step 4: Construct the pullback x : XQ for each y : Y and prove all properties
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
  have hExists (y : Y) :
      ∃ x : XQ,
        (fun q : P => Read q (x.val.val.ofLp 0 q)) =ᵐ[μ.restrict (region e)]
          (fun q : P => Read (f q) ((y : X).val.ofLp 0 (f q))) ∧
        ‖x.val‖ = ‖(y : X)‖ ∧
        ∀ j : Fin (k + 1),
          ((fun q : P => ‖x.val.val.ofLp j q‖) =ᵐ[μ.restrict (region e)]
            fun q : P => ‖(y : X).val.ofLp j (f q)‖) ∧
          eLpNorm (fun q : P => x.val.val.ofLp j q) 2 μ =
            eLpNorm (fun q : P => (y : X).val.ofLp j q) 2 μ := by
    obtain ⟨cy, hcy⟩ := hDense y.val
    let Ty (n : ℕ) : Tensor := (cy n).val.val
    have hTy (n : ℕ) : CovariantSobolev.SmoothTensor ad (Ty n) := (cy n).val.property.1
    have hCy (j : Fin (k + 1)) (n : ℕ) :
        (fun q : P => (jet (cy n)).ofLp j q) =ᵐ[μ] WJ (Ty n) j :=
      MemLp.coeFn_toLp ((cy n).val.property.2 j)
    choose cp hcp using fun n => hPullCutCore (Ty n) (hTy n)
    have hCp (j : Fin (k + 1)) (n : ℕ) :
        (fun q : P => (jet (cp n)).ofLp j q) =ᵐ[μ] WJ (pullCut (Ty n)) j := by
      have h := MemLp.coeFn_toLp ((cp n).val.property.2 j)
      filter_upwards [h] with q hq
      exact hq.trans (congrFun (congrArg (fun T => WJ T j) (hcp n)) q)
    -- Uniform Cauchy bound on (jet (cp n))
    have hSlotDiff (n m : ℕ) (j : Fin (k + 1)) :
        ‖(jet (cp n)).ofLp j - (jet (cp m)).ofLp j‖ ≤
          BK * ∑ l : Fin (k + 1), ‖(jet (cy n)).ofLp l - (jet (cy m)).ofLp l‖ := by
      let U : Tensor := Ty n - Ty m
      have hU : CovariantSobolev.SmoothTensor ad U := smooth_sub S.bundle J (Ty n) (Ty m) (hTy n) (hTy m)
      have hPullSub : pullCut U = pullCut (Ty n) - pullCut (Ty m) := by
        funext q
        change χ q • originalActualAdjointTensorPullback S.bundle J e f (Ty n - Ty m) q =
          χ q • originalActualAdjointTensorPullback S.bundle J e f (Ty n) q -
          χ q • originalActualAdjointTensorPullback S.bundle J e f (Ty m) q
        rw [pullback_sub S.bundle J e f (Ty n) (Ty m), Pi.sub_apply, smul_sub]
      have hWJpullSub : WJ (pullCut U) j = WJ (pullCut (Ty n)) j - WJ (pullCut (Ty m)) j := by
        rw [hPullSub]
        exact weightedJet_sub S.bundle J g Aref D (pullCut (Ty n)) (pullCut (Ty m))
          (hPullCutSmooth (Ty n) (hTy n)) (hPullCutSmooth (Ty m) (hTy m)) j.val
      have hWJUsub (l : Fin (k + 1)) : WJ U l = WJ (Ty n) l - WJ (Ty m) l :=
        weightedJet_sub S.bundle J g Aref D (Ty n) (Ty m) (hTy n) (hTy m) l.val
      have hCpDiffAe : (fun q => ((jet (cp n)).ofLp j - (jet (cp m)).ofLp j) q) =ᵐ[μ]
          WJ (pullCut U) j := by
        filter_upwards [Lp.coeFn_sub ((jet (cp n)).ofLp j) ((jet (cp m)).ofLp j),
          hCp j n, hCp j m] with q hsub hn hm
        rw [hsub, Pi.sub_apply, hn, hm, hWJpullSub]
        rfl
      have hCyDiffAe (l : Fin (k + 1)) :
          (fun q => ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l) q) =ᵐ[μ] WJ U l := by
        filter_upwards [Lp.coeFn_sub ((jet (cy n)).ofLp l) ((jet (cy m)).ofLp l),
          hCy l n, hCy l m] with q hsub hn hm
        rw [hsub, Pi.sub_apply, hn, hm, hWJUsub l]
        rfl
      have hUmeas (l : Fin (k + 1)) : AEStronglyMeasurable (WJ U l) μ :=
        (Lp.aestronglyMeasurable ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l)).congr (hCyDiffAe l)
      have hPushNormMeas (l : Fin (k + 1)) :
          AEStronglyMeasurable (fun q : P => ‖WJ U l (push q)‖) (μ.restrict (region e)) := by
        have hTailNorm : AEStronglyMeasurable (fun p : P => ‖WJ U l p‖) (μ.restrict tail) :=
          ((hUmeas l).mono_measure Measure.restrict_le_self).norm
        have hMapNorm : AEStronglyMeasurable (fun p : P => ‖WJ U l p‖)
            (Measure.map push (μ.restrict (region e))) :=
          hPush.map_eq.symm ▸ hTailNorm
        exact hMapNorm.comp_aemeasurable hPush.measurable.aemeasurable
      have hNormPushEq (l : Fin (k + 1)) :
          eLpNorm (fun q : P => ‖WJ U l (push q)‖) 2 (μ.restrict (region e)) ≤
            eLpNorm (fun q => ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l) q) 2 μ := by
        calc
          eLpNorm (fun q : P => ‖WJ U l (push q)‖) 2 (μ.restrict (region e))
              = eLpNorm (fun q : P => ‖WJ U l q‖) 2 (μ.restrict tail) :=
                eLpNorm_comp_mp hPush ((hUmeas l).mono_measure Measure.restrict_le_self).norm
          _ ≤ eLpNorm (fun q : P => ‖WJ U l q‖) 2 μ :=
                eLpNorm_mono_measure _ Measure.restrict_le_self
          _ = eLpNorm (WJ U l) 2 μ := eLpNorm_norm (WJ U l) (hUmeas l)
          _ = eLpNorm (fun q => ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l) q) 2 μ :=
                (eLpNorm_congr_ae (hCyDiffAe l)).symm
      have hAeBound : ∀ᵐ q ∂μ.restrict (region e),
          ‖WJ (pullCut U) j q‖ ≤ ‖BK * ∑ l : Fin (k + 1), ‖WJ U l (push q)‖‖ := by
        filter_upwards [ae_restrict_mem hRegMeas] with q hq
        have hpushq : push q = f q := Set.piecewise_eq_of_mem _ _ _ hq
        have hnonneg : 0 ≤ BK * ∑ l : Fin (k + 1), ‖WJ U l (push q)‖ :=
          mul_nonneg hBKnonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
        rw [Real.norm_of_nonneg hnonneg, hpushq]
        exact hPullCutPointBound U hU j q hq
      have hSumLe := (eLpNorm_finset_sum_le_real Finset.univ
        (fun (l : Fin (k + 1)) (q : P) => ‖WJ U l (push q)‖)
        (fun l _ => hPushNormMeas l)).2
      have hWJpullMeas : AEStronglyMeasurable (WJ (pullCut U) j) (μ.restrict (region e)) :=
        ((Lp.aestronglyMeasurable ((jet (cp n)).ofLp j - (jet (cp m)).ofLp j)).congr
          hCpDiffAe).mono_measure Measure.restrict_le_self
      have hEnn :
          eLpNorm (fun q => ((jet (cp n)).ofLp j - (jet (cp m)).ofLp j) q) 2 μ ≤
            ENNReal.ofReal BK *
              ∑ l : Fin (k + 1), eLpNorm (fun q => ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l) q) 2 μ := by
        calc
          eLpNorm (fun q => ((jet (cp n)).ofLp j - (jet (cp m)).ofLp j) q) 2 μ
              = eLpNorm (WJ (pullCut U) j) 2 μ := eLpNorm_congr_ae hCpDiffAe
          _ = eLpNorm (WJ (pullCut U) j) 2 (μ.restrict (region e)) :=
                eLpNorm_eq_restrict_of_ae_zero_compl hRegMeas (Filter.Eventually.of_forall
                  (fun q hq => hPullCutWJZeroOut U j q (fun hqK => hq (hKreg hqK))))
          _ ≤ eLpNorm (fun q => BK * ∑ l : Fin (k + 1), ‖WJ U l (push q)‖) 2 (μ.restrict (region e)) :=
                eLpNorm_mono_ae hWJpullMeas hAeBound
          _ = ‖BK‖ₑ * eLpNorm (fun q => ∑ l : Fin (k + 1), ‖WJ U l (push q)‖) 2
                (μ.restrict (region e)) :=
                eLpNorm_const_smul BK _ 2 (μ.restrict (region e))
          _ = ENNReal.ofReal BK * eLpNorm (fun q => ∑ l : Fin (k + 1), ‖WJ U l (push q)‖) 2
                (μ.restrict (region e)) := by
                rw [Real.enorm_eq_ofReal hBKnonneg]
          _ ≤ ENNReal.ofReal BK * ∑ l : Fin (k + 1),
                eLpNorm (fun q => ‖WJ U l (push q)‖) 2 (μ.restrict (region e)) :=
                mul_le_mul' le_rfl hSumLe
          _ ≤ ENNReal.ofReal BK * ∑ l : Fin (k + 1),
                eLpNorm (fun q => ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l) q) 2 μ :=
                mul_le_mul' le_rfl (Finset.sum_le_sum (fun l _ => hNormPushEq l))
      have hFin (l : Fin (k + 1)) :
          eLpNorm (fun q => ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l) q) 2 μ ≠ ⊤ :=
        (Lp.memLp ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l)).eLpNorm_ne_top
      have hRhsNeTop :
          ENNReal.ofReal BK *
            ∑ l : Fin (k + 1), eLpNorm (fun q => ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l) q) 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr (fun l _ => hFin l))
      rw [Lp.norm_def]
      calc
        (eLpNorm (fun q => ((jet (cp n)).ofLp j - (jet (cp m)).ofLp j) q) 2 μ).toReal
            ≤ (ENNReal.ofReal BK *
                ∑ l : Fin (k + 1),
                  eLpNorm (fun q => ((jet (cy n)).ofLp l - (jet (cy m)).ofLp l) q) 2 μ).toReal :=
              ENNReal.toReal_mono hRhsNeTop hEnn
        _ = BK * ∑ l : Fin (k + 1), ‖(jet (cy n)).ofLp l - (jet (cy m)).ofLp l‖ := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hBKnonneg,
                ENNReal.toReal_sum (fun l _ => hFin l)]
              congr 1
    -- Deduce CauchySeq (jet ∘ cp) in complete Js k
    have hDistBound (n m : ℕ) :
        dist (jet (cp n)) (jet (cp m)) ≤
          ((k + 1 : ℝ) * (BK * (k + 1 : ℝ))) * dist (jet (cy n)) (jet (cy m)) := by
      have hStep (j : Fin (k + 1)) :
          ‖(jet (cp n)).ofLp j - (jet (cp m)).ofLp j‖ ≤
            (BK * (k + 1 : ℝ)) * ‖jet (cy n) - jet (cy m)‖ := by
        have hSum : (∑ l : Fin (k + 1), ‖(jet (cy n)).ofLp l - (jet (cy m)).ofLp l‖) ≤
            (k + 1 : ℝ) * ‖jet (cy n) - jet (cy m)‖ := by
          calc
            _ ≤ ∑ _l : Fin (k + 1), ‖jet (cy n) - jet (cy m)‖ :=
              Finset.sum_le_sum (fun l _ =>
                PiLp.norm_apply_le (jet (cy n) - jet (cy m)) l)
            _ = (k + 1 : ℝ) * ‖jet (cy n) - jet (cy m)‖ := by simp [Nat.cast_add]
        calc
          ‖(jet (cp n)).ofLp j - (jet (cp m)).ofLp j‖
              ≤ BK * ∑ l : Fin (k + 1), ‖(jet (cy n)).ofLp l - (jet (cy m)).ofLp l‖ :=
                hSlotDiff n m j
          _ ≤ BK * ((k + 1 : ℝ) * ‖jet (cy n) - jet (cy m)‖) :=
                mul_le_mul_of_nonneg_left hSum hBKnonneg
          _ = (BK * (k + 1 : ℝ)) * ‖jet (cy n) - jet (cy m)‖ := by ring
      let M : ℝ := (BK * (k + 1 : ℝ)) * ‖jet (cy n) - jet (cy m)‖
      have hM : 0 ≤ M := mul_nonneg (mul_nonneg hBKnonneg (by positivity)) (norm_nonneg _)
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have hSq : (∑ j : Fin (k + 1), ‖(jet (cp n) - jet (cp m)).ofLp j‖ ^ 2) ≤
          ((k + 1 : ℝ) * M) ^ 2 := by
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
    have hCauchyCp : CauchySeq (jet ∘ cp) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let C : ℝ := (k + 1 : ℝ) * (BK * (k + 1 : ℝ)) + 1
      have hCpos : 0 < C := by positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcy.cauchySeq (ε / C) (div_pos hε hCpos)
      refine ⟨N, fun n hn m hm => ?_⟩
      have hCyLt : dist (jet (cy n)) (jet (cy m)) < ε / C := hN n hn m hm
      have hCge : (k + 1 : ℝ) * (BK * (k + 1 : ℝ)) ≤ C := by linarith
      calc
        dist ((jet ∘ cp) n) ((jet ∘ cp) m)
            ≤ ((k + 1 : ℝ) * (BK * (k + 1 : ℝ))) * dist (jet (cy n)) (jet (cy m)) :=
              hDistBound n m
        _ ≤ C * dist (jet (cy n)) (jet (cy m)) :=
              mul_le_mul_of_nonneg_right hCge dist_nonneg
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hCyLt hCpos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hCpos)
    obtain ⟨xVal, hxLim⟩ := cauchySeq_tendsto_of_complete hCauchyCp
    have hxMem : xVal ∈ X := by
      change xVal ∈ (X : Set (Js k))
      rw [hX]
      exact mem_closure_of_tendsto hxLim (Filter.Eventually.of_forall (fun n => ⟨cp n, rfl⟩))
    let x : X := ⟨xVal, hxMem⟩
    -- Identify Read ∘ x.ofLp 0 on region e via subsequence a.e. limit
    have hSlice0 : Continuous (fun z : Js k => z.ofLp 0) :=
      PiLp.continuous_apply (2 : ℝ≥0∞) (fun i : Fin (k + 1) => Lp (Pslot i) 2 μ) 0
    have hCy0Lim : Tendsto (fun n => (jet (cy n)).ofLp 0) atTop (𝓝 (y.val.val.ofLp 0)) :=
      (hSlice0.tendsto y.val.val).comp hcy
    have hCp0Lim : Tendsto (fun n => (jet (cp n)).ofLp 0) atTop (𝓝 (x.val.ofLp 0)) :=
      (hSlice0.tendsto x.val).comp hxLim
    have hwLim : Tendsto (fun n => restrictLp μ tail ((jet (cy n)).ofLp 0)) atTop
        (𝓝 (restrictLp μ tail (y.val.val.ofLp 0))) :=
      ((restrictLp μ tail).continuous.tendsto _).comp hCy0Lim
    have haLim : Tendsto (fun n => restrictLp μ (region e) ((jet (cp n)).ofLp 0)) atTop
        (𝓝 (restrictLp μ (region e) (x.val.ofLp 0))) :=
      ((restrictLp μ (region e)).continuous.tendsto _).comp hCp0Lim
    obtain ⟨seq, _hMono, hPair⟩ := lp_ae_pair_limit hPush hwLim haLim
    have hReadPoint (n : ℕ) (q : P) (hq : q ∈ region e) :
        Read q (WJ (pullCut (Ty n)) 0 q) = χ q • Read (f q) (WJ (Ty n) 0 (f q)) := by
      obtain ⟨z, hz, _, hzq⟩ := (hRegion e q).mp hq
      subst q
      have hPullCoef :
          originalActualAdjointEndCoefficient S.bundle e (ASDGeometry.endPoint G e z hz)
            (originalActualAdjointTensorPullback S.bundle J e f (Ty n)
              (ASDGeometry.endPoint G e z hz) 0) =
          originalActualAdjointEndCoefficient S.bundle e (f (ASDGeometry.endPoint G e z hz))
            (Ty n (f (ASDGeometry.endPoint G e z hz)) 0) := by
        have h0 := original_actual_adjoint_tensor_pullback_end_coefficient S.bundle J e f
          (Ty n) z hz 0
        have hVec : (fun i : Fin 0 =>
            mfderiv (𝓡 4) (𝓡 4) f (ASDGeometry.endPoint G e z hz) ((0 : Fin 0 → _) i)) = 0 := by
          funext i; exact Fin.elim0 i
        rwa [hVec] at h0
      have hCoefSmul :
          originalActualAdjointEndCoefficient S.bundle e (ASDGeometry.endPoint G e z hz)
            (pullCut (Ty n) (ASDGeometry.endPoint G e z hz) 0) =
            χ (ASDGeometry.endPoint G e z hz) •
              originalActualAdjointEndCoefficient S.bundle e (f (ASDGeometry.endPoint G e z hz))
                (Ty n (f (ASDGeometry.endPoint G e z hz)) 0) := by
        have hlin := original_actual_adjoint_end_coefficient_linear_full_value S.bundle e
          (ASDGeometry.endPoint G e z hz)
        change originalActualAdjointEndCoefficient S.bundle e (ASDGeometry.endPoint G e z hz)
          (χ (ASDGeometry.endPoint G e z hz) •
            originalActualAdjointTensorPullback S.bundle J e f (Ty n)
              (ASDGeometry.endPoint G e z hz) 0) = _
        rw [← hlin, map_smul, hlin, hPullCoef]
      rw [hZeroJet (pullCut (Ty n)) (hPullCutSmooth (Ty n) (hTy n)) _,
        hZeroJet (Ty n) (hTy n) _, hRead _ hq (pullCut (Ty n)),
        hRead _ (hmap hq) (Ty n), hCoefSmul, map_smul]
    have hReadEqChi : ∀ᵐ q ∂μ.restrict (region e),
        Read q (x.val.ofLp 0 q) = χ q • Read (f q) (y.val.val.ofLp 0 (f q)) := by
      have hCpAll : ∀ᵐ q ∂μ.restrict (region e),
          ∀ n, restrictLp μ (region e) ((jet (cp n)).ofLp 0) q = WJ (pullCut (Ty n)) 0 q := by
        rw [ae_all_iff]
        intro n
        filter_upwards [restrictLp_read (region e) ((jet (cp n)).ofLp 0),
          ae_restrict_of_ae (hCp 0 n)] with q h1 h2
        exact h1.trans h2
      have hCyAll : ∀ᵐ q ∂μ.restrict (region e),
          ∀ n, restrictLp μ tail ((jet (cy n)).ofLp 0) (push q) = WJ (Ty n) 0 (push q) := by
        rw [ae_all_iff]
        intro n
        have hTailN : (fun p => restrictLp μ tail ((jet (cy n)).ofLp 0) p) =ᵐ[μ.restrict tail]
            WJ (Ty n) 0 := by
          filter_upwards [restrictLp_read tail ((jet (cy n)).ofLp 0),
            ae_restrict_of_ae (hCy 0 n)] with p h1 h2
          exact h1.trans h2
        exact hPush.quasiMeasurePreserving.ae hTailN
      filter_upwards [hPair, ae_restrict_mem hRegMeas,
        restrictLp_read (region e) (x.val.ofLp 0),
        hPush.quasiMeasurePreserving.ae (restrictLp_read tail (y.val.val.ofLp 0)),
        hCpAll, hCyAll] with q hPq hq hRx hRy hCpq hCyq
      have hpw : (region e).piecewise f id q = f q := Set.piecewise_eq_of_mem _ _ _ hq
      have hpushq : push q = f q := hpw
      have hLlim : Tendsto (fun n => Read q (WJ (pullCut (Ty (seq n))) 0 q)) atTop
          (𝓝 (Read q (x.val.ofLp 0 q))) := by
        have h1 := ((Read q).continuous.tendsto _).comp hPq.2
        rw [hRx] at h1
        exact h1.congr (fun n => congrArg (Read q) (hCpq (seq n)))
      have hRlim : Tendsto (fun n => χ q • Read (f q) (WJ (Ty (seq n)) 0 (f q))) atTop
          (𝓝 (χ q • Read (f q) (y.val.val.ofLp 0 (f q)))) := by
        have h1 := ((Read (f q)).continuous.tendsto _).comp hPq.1
        rw [hRy, hpw] at h1
        have h2 := (continuous_const_smul (χ q)).continuousAt.tendsto.comp h1
        exact h2.congr (fun n => congrArg (fun v => χ q • Read (f q) v)
          (by simpa only [hpushq] using hCyq (seq n)))
      exact tendsto_nhds_unique hLlim (hRlim.congr (fun n => (hReadPoint (seq n) q hq).symm))
    -- Pull back y's vanishing outside f '' Q to vanishing outside Q on region e
    have hyZeroOffQ : ∀ᵐ q ∂μ.restrict (region e), q ∉ Q → y.val.val.ofLp 0 (f q) = 0 := by
      have hyTail : ∀ᵐ p ∂μ.restrict tail, p ∉ f '' Q → y.val.val.ofLp 0 p = 0 :=
        ae_restrict_of_ae y.property
      filter_upwards [ae_restrict_mem hRegMeas,
        hPush.quasiMeasurePreserving.ae hyTail] with q hq hpy hqNotQ
      have hpw : (region e).piecewise f id q = f q := Set.piecewise_eq_of_mem _ _ _ hq
      have hpy' : (region e).piecewise f id q ∉ f '' Q →
          y.val.val.ofLp 0 ((region e).piecewise f id q) = 0 := hpy
      rw [hpw] at hpy'
      apply hpy'
      rintro ⟨q', hq'Q, hfeq⟩
      have hqq' : q' = q := f.injOn (hSource.symm ▸ hQreg hq'Q) (hSource.symm ▸ hq) hfeq
      exact hqNotQ (hqq' ▸ hq'Q)
    -- Combine hReadEqChi and hyZeroOffQ to get exact Read agreement and vanishing outside Q on region e
    have hReadAndZero : ∀ᵐ q ∂μ.restrict (region e),
        Read q (x.val.ofLp 0 q) = Read (f q) (y.val.val.ofLp 0 (f q)) ∧
        (q ∉ Q → x.val.ofLp 0 q = 0) := by
      filter_upwards [hReadEqChi, hyZeroOffQ, ae_restrict_mem hRegMeas] with q hEqChi hyOff hq
      by_cases hqQ : q ∈ Q
      · exact ⟨by rw [hEqChi, hχOneQ q hqQ, one_smul], fun h => (h hqQ).elim⟩
      · have hy0 : y.val.val.ofLp 0 (f q) = 0 := hyOff hqQ
        have hRx0 : Read q (x.val.ofLp 0 q) = 0 := by
          rw [hEqChi, hy0, map_zero, smul_zero]
        have hx0 : x.val.ofLp 0 q = 0 := hinj q hq (hRx0.trans (map_zero (Read q)).symm)
        exact ⟨by rw [hRx0, hy0, map_zero], fun _ => hx0⟩
    have hReadEq : (fun q : P => Read q (x.val.ofLp 0 q)) =ᵐ[μ.restrict (region e)]
        (fun q : P => Read (f q) (y.val.val.ofLp 0 (f q))) :=
      hReadAndZero.mono (fun _ h => h.1)
    -- Show x.ofLp 0 vanishes outside region e
    have hxZeroCompl : ∀ᵐ q ∂μ.restrict (region e)ᶜ, x.val.ofLp 0 q = 0 := by
      have hTermZero (n : ℕ) : restrictLp μ (region e)ᶜ ((jet (cp n)).ofLp 0) = 0 := by
        rw [restrictLp_zero_iff]
        filter_upwards [ae_restrict_of_ae (hCp 0 n),
          ae_restrict_mem hRegMeas.compl] with q hq hqNotReg
        rw [hq]
        exact hPullCutWJZeroOut (Ty n) 0 q (fun hqK => hqNotReg (hKreg hqK))
      have hLimZero : Tendsto (fun n => restrictLp μ (region e)ᶜ ((jet (cp n)).ofLp 0)) atTop
          (𝓝 (restrictLp μ (region e)ᶜ (x.val.ofLp 0))) :=
        ((restrictLp μ (region e)ᶜ).continuous.tendsto _).comp hCp0Lim
      have hLimConst : Tendsto (fun n => restrictLp μ (region e)ᶜ ((jet (cp n)).ofLp 0)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr (fun n => (hTermZero n).symm)
      exact (restrictLp_zero_iff (region e)ᶜ _).mp (tendsto_nhds_unique hLimZero hLimConst)
    -- Therefore x ∈ XQ
    have hxMemXQ : x ∈ XQ := by
      have hRegPart : ∀ᵐ q ∂μ, q ∈ region e → q ∉ Q → x.val.ofLp 0 q = 0 :=
        (ae_restrict_iff' hRegMeas).mp (hReadAndZero.mono (fun _ h => h.2))
      have hComplPart : ∀ᵐ q ∂μ, q ∉ region e → x.val.ofLp 0 q = 0 :=
        (ae_restrict_iff' hRegMeas.compl).mp hxZeroCompl
      filter_upwards [hRegPart, hComplPart] with q hR hC hqNotQ
      by_cases hq : q ∈ region e
      · exact hR hq hqNotQ
      · exact hC hq
    -- Apply B1464 for pointwise a.e. slot norm equality on region e
    have hSlotNorm := hNormEq k X hX (region e) (hOpen e) subset_rfl x y.val hReadEq
    -- Apply B1319 to get vanishing of all higher slots outside region e and tail, hence exact eLpNorm equality
    have hxAllZero := hClosedSupp Q hQ.isClosed x hxMemXQ
    have hyAllZero := hClosedSupp (f '' Q) hfQ_compact.isClosed y.val y.property
    have hSlotELp (j : Fin (k + 1)) :
        eLpNorm (fun q : P => x.val.ofLp j q) 2 μ =
          eLpNorm (fun q : P => y.val.val.ofLp j q) 2 μ := by
      have hxRestr : eLpNorm (fun q : P => x.val.ofLp j q) 2 μ =
          eLpNorm (fun q : P => x.val.ofLp j q) 2 (μ.restrict (region e)) :=
        eLpNorm_eq_restrict_of_ae_zero_compl hRegMeas
          ((hxAllZero j).mono (fun q hq hNotReg => hq (fun hqQ => hNotReg (hQreg hqQ))))
      have hyRestr : eLpNorm (fun q : P => y.val.val.ofLp j q) 2 μ =
          eLpNorm (fun q : P => y.val.val.ofLp j q) 2 (μ.restrict tail) :=
        eLpNorm_eq_restrict_of_ae_zero_compl hTailMeas
          ((hyAllZero j).mono (fun q hq hNotTail => hq (fun hqFQ => hNotTail (hfQ_sub_tail hqFQ))))
      have hPushNormAe : (fun q : P => ‖x.val.ofLp j q‖) =ᵐ[μ.restrict (region e)]
          (fun q : P => ‖((fun p : P => y.val.val.ofLp j p) ∘ push) q‖) := by
        filter_upwards [hSlotNorm j, ae_restrict_mem hRegMeas] with q hqn hq
        have hpushq : push q = f q := Set.piecewise_eq_of_mem _ _ _ hq
        simpa only [Function.comp_apply, hpushq] using hqn
      have hXmeas : AEStronglyMeasurable (fun q : P => x.val.ofLp j q) (μ.restrict (region e)) :=
        (Lp.aestronglyMeasurable (x.val.ofLp j)).mono_measure Measure.restrict_le_self
      have hYtail : AEStronglyMeasurable (fun p : P => y.val.val.ofLp j p) (μ.restrict tail) :=
        (Lp.aestronglyMeasurable (y.val.val.ofLp j)).mono_measure Measure.restrict_le_self
      have hYpush : AEStronglyMeasurable ((fun p : P => y.val.val.ofLp j p) ∘ push)
          (μ.restrict (region e)) :=
        (hPush.map_eq.symm ▸ hYtail).comp_aemeasurable hPush.measurable.aemeasurable
      rw [hxRestr, hyRestr, ← eLpNorm_comp_mp hPush hYtail]
      exact eLpNorm_congr_norm_ae hXmeas hYpush hPushNormAe
    have hNormEqTotal : ‖x‖ = ‖(y : X)‖ := by
      change ‖x.val‖ = ‖y.val.val‖
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Lp.norm_def, Lp.norm_def, hSlotELp j]
    exact ⟨⟨x, hxMemXQ⟩, hReadEq, hNormEqTotal, fun j => ⟨hSlotNorm j, hSlotELp j⟩⟩
  -- Step 5: Uniqueness in XQ from Read on region e, hence continuous linear isometry shiftBack
  have hUnique (x₁ x₂ : XQ)
      (hEq : (fun q : P => Read q (x₁.val.val.ofLp 0 q)) =ᵐ[μ.restrict (region e)]
        (fun q : P => Read q (x₂.val.val.ofLp 0 q))) : x₁ = x₂ := by
    have hReg0 : ∀ᵐ q ∂μ, q ∈ region e → x₁.val.val.ofLp 0 q = x₂.val.val.ofLp 0 q := by
      apply (ae_restrict_iff' hRegMeas).mp
      filter_upwards [hEq, ae_restrict_mem hRegMeas] with q hqe hq
      exact hinj q hq hqe
    have hAll0 : (fun q : P => x₁.val.val.ofLp 0 q) =ᵐ[μ.restrict Set.univ]
        (fun q : P => x₂.val.val.ofLp 0 q) := by
      rw [Measure.restrict_univ]
      filter_upwards [hReg0, x₁.property, x₂.property] with q hR hx1 hx2
      by_cases hq : q ∈ region e
      · exact hR hq
      · have hqNotQ : q ∉ Q := fun hqQ => hq (hQreg hqQ)
        exact (hx1 hqNotQ).trans (hx2 hqNotQ).symm
    have hAllJ := hAgreeOpen Set.univ isOpen_univ x₁.val x₂.val hAll0
    apply Subtype.ext
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext j
    apply Lp.ext
    simpa only [Measure.restrict_univ] using hAllJ j
  choose sb hsbRead hsbNorm hsbSlots using hExists
  let sbLin : Y →ₗ[ℝ] XQ :=
    { toFun := sb
      map_add' := by
        intro y₁ y₂
        apply hUnique
        have hYadd : (fun q : P => ((y₁ + y₂ : Y) : X).val.ofLp 0 (f q)) =ᵐ[μ.restrict (region e)]
            (fun q : P => (y₁ : X).val.ofLp 0 (f q) + (y₂ : X).val.ofLp 0 (f q)) := by
          have hTailAdd : (fun p : P => ((y₁ + y₂ : Y) : X).val.ofLp 0 p) =ᵐ[μ.restrict tail]
              (fun p : P => (y₁ : X).val.ofLp 0 p + (y₂ : X).val.ofLp 0 p) :=
            ae_restrict_of_ae (Lp.coeFn_add ((y₁ : X).val.ofLp 0) ((y₂ : X).val.ofLp 0))
          filter_upwards [ae_restrict_mem hRegMeas,
            hPush.quasiMeasurePreserving.ae hTailAdd] with q hq hadd
          have hpw : (region e).piecewise f id q = f q := Set.piecewise_eq_of_mem _ _ _ hq
          simpa only [hpw] using hadd
        have hXadd : (fun q : P => ((sb y₁ + sb y₂ : XQ) : X).val.ofLp 0 q) =ᵐ[μ.restrict (region e)]
            (fun q : P => (sb y₁ : X).val.ofLp 0 q + (sb y₂ : X).val.ofLp 0 q) :=
          ae_restrict_of_ae (Lp.coeFn_add ((sb y₁ : X).val.ofLp 0) ((sb y₂ : X).val.ofLp 0))
        filter_upwards [hsbRead (y₁ + y₂), hsbRead y₁, hsbRead y₂, hYadd, hXadd] with q h12 h1 h2 hya hxa
        calc
          Read q ((sb (y₁ + y₂) : X).val.ofLp 0 q)
              = Read (f q) (((y₁ + y₂ : Y) : X).val.ofLp 0 (f q)) := h12
          _ = Read (f q) ((y₁ : X).val.ofLp 0 (f q) + (y₂ : X).val.ofLp 0 (f q)) :=
                congrArg (Read (f q)) hya
          _ = Read (f q) ((y₁ : X).val.ofLp 0 (f q)) + Read (f q) ((y₂ : X).val.ofLp 0 (f q)) :=
                map_add (Read (f q)) _ _
          _ = Read q ((sb y₁ : X).val.ofLp 0 q) + Read q ((sb y₂ : X).val.ofLp 0 q) := by
                rw [h1, h2]
          _ = Read q ((sb y₁ : X).val.ofLp 0 q + (sb y₂ : X).val.ofLp 0 q) :=
                (map_add (Read q) _ _).symm
          _ = Read q (((sb y₁ + sb y₂ : XQ) : X).val.ofLp 0 q) :=
                congrArg (Read q) hxa.symm
      map_smul' := by
        intro c y
        apply hUnique
        have hYsmul : (fun q : P => ((c • y : Y) : X).val.ofLp 0 (f q)) =ᵐ[μ.restrict (region e)]
            (fun q : P => c • (y : X).val.ofLp 0 (f q)) := by
          have hTailSmul : (fun p : P => ((c • y : Y) : X).val.ofLp 0 p) =ᵐ[μ.restrict tail]
              (fun p : P => c • (y : X).val.ofLp 0 p) :=
            ae_restrict_of_ae (Lp.coeFn_smul c ((y : X).val.ofLp 0))
          filter_upwards [ae_restrict_mem hRegMeas,
            hPush.quasiMeasurePreserving.ae hTailSmul] with q hq hsm
          have hpw : (region e).piecewise f id q = f q := Set.piecewise_eq_of_mem _ _ _ hq
          simpa only [hpw] using hsm
        have hXsmul : (fun q : P => ((c • sb y : XQ) : X).val.ofLp 0 q) =ᵐ[μ.restrict (region e)]
            (fun q : P => c • (sb y : X).val.ofLp 0 q) :=
          ae_restrict_of_ae (Lp.coeFn_smul c ((sb y : X).val.ofLp 0))
        filter_upwards [hsbRead (c • y), hsbRead y, hYsmul, hXsmul] with q hcy hy hys hxs
        calc
          Read q ((sb (c • y) : X).val.ofLp 0 q)
              = Read (f q) (((c • y : Y) : X).val.ofLp 0 (f q)) := hcy
          _ = Read (f q) (c • (y : X).val.ofLp 0 (f q)) := congrArg (Read (f q)) hys
          _ = c • Read (f q) ((y : X).val.ofLp 0 (f q)) := map_smul (Read (f q)) c _
          _ = c • Read q ((sb y : X).val.ofLp 0 q) := by rw [hy]
          _ = Read q (c • (sb y : X).val.ofLp 0 q) := (map_smul (Read q) c _).symm
          _ = Read q (((c • sb y : XQ) : X).val.ofLp 0 q) := congrArg (Read q) hxs.symm }
  let shiftBack : Y →L[ℝ] XQ :=
    sbLin.mkContinuous 1 (fun y => by
      rw [one_mul]
      exact (hsbNorm y).le)
  refine ⟨shiftBack, fun y => ⟨hsbNorm y, hsbRead y, hsbSlots y⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue
