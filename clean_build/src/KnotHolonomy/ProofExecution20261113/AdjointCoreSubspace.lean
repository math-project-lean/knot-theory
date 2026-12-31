import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
import KnotHolonomy.FullContracts20261013.ASDDomains
import KnotHolonomy.FullContracts20261013.CovariantSobolevZero
import Mathlib.Topology.Algebra.Module.Basic

noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
universe u
run_cmd do let err ← IO.getStderr; err.putStrLn "B56_BOUNDARY:BEGIN:NOT_PASS"; err.flush

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

private theorem orbifold_add {ν : ℕ} {omega : ℝ}
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (degree : ℕ)
    (T S : ASDAdjoint.CovariantTensor E degree)
    (hT : ASDAdjoint.OrbifoldSmoothTensor E atlas degree T)
    (hS : ASDAdjoint.OrbifoldSmoothTensor E atlas degree S) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas degree (T + S) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s
  obtain ⟨f, hf, hfp, hfe⟩ := hT s
  obtain ⟨g, hg, hgp, hge⟩ := hS s
  refine ⟨f + g, hf.add hg, ?_, ?_⟩
  · intro z v
    simp only [Pi.add_apply, ContinuousMultilinearMap.add_apply, map_add, hfp, hgp]
  · intro k z hz v
    simp only [Pi.add_apply, ContinuousMultilinearMap.add_apply, map_add,
      hfe k z hz v, hge k z hz v]

private theorem orbifold_smul {ν : ℕ} {omega : ℝ}
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (degree : ℕ)
    (T : ASDAdjoint.CovariantTensor E degree)
    (hT : ASDAdjoint.OrbifoldSmoothTensor E atlas degree T) (c : ℝ) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas degree (c • T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s
  obtain ⟨f, hf, hfp, hfe⟩ := hT s
  refine ⟨c • f, hf.const_smul c, ?_, ?_⟩
  · intro z v
    simp only [Pi.smul_apply, ContinuousMultilinearMap.smul_apply, map_smul, hfp]
  · intro k z hz v
    simp only [Pi.smul_apply, ContinuousMultilinearMap.smul_apply, map_smul,
      hfe k z hz v]

section SmoothLinear
variable (J : ASDAdjoint.Geometry E)

private theorem smooth_add :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ}
    (T S : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T)
    (hS : SmoothTensor ASDAdjoint.AdjointModel S), SmoothTensor ASDAdjoint.AdjointModel (T + S) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T S hT hS
  intro q index
  apply ((hT q index).add (hS q index)).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).linear ℝ hz.2).1 _ _

private theorem smooth_smul :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ}
    (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ), SmoothTensor ASDAdjoint.AdjointModel (c • T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T hT c
  intro q index
  apply ((hT q index).const_smul c).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).linear ℝ hz.2).2 _ _

private theorem first_add :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
    (T S : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T)
    (hS : SmoothTensor ASDAdjoint.AdjointModel S), (fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val (T + S)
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
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousMultilinearMap.add_apply,
    ContinuousMultilinearMap.smul_apply]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val (T + S)
      (smooth_add E J T S hT hS) q v =
      jetAt ASDAdjoint.AdjointModel g D.val (T + S) 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val
      (T + S) (smooth_add E J T S hT hS) q) v]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q v =
      jetAt ASDAdjoint.AdjointModel g D.val T 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val T hT q) v]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val S hS q v =
      jetAt ASDAdjoint.AdjointModel g D.val S 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val S hS q) v]
  let Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun i => FiberBundle.extend (Model 4) (v i.succ)
  have hY : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    intro i
    exact FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
  have hTe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT q Y hY
  have hSe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J S hS q Y hY
  have hcov := D.val.isCovariantDerivativeOnUniv.add hTe hSe
  simp only [jetAt, iteratedCovariantJet, covariantStep, Pi.add_apply,
    ContinuousMultilinearMap.add_apply] at *
  change D.val ((fun x => T x (fun i => Y i x)) +
      (fun x => S x (fun i => Y i x))) q _ - _ = _
  rw [hcov]
  simp only [ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
  abel


private theorem first_smul :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
    (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ), (fun q => AdjointFirstCovariantTensor.firstTensor E J g D.val (c • T)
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
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousMultilinearMap.add_apply,
    ContinuousMultilinearMap.smul_apply]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val (c • T)
      (smooth_smul E J T hT c) q v =
      jetAt ASDAdjoint.AdjointModel g D.val (c • T) 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val
      (c • T) (smooth_smul E J T hT c) q) v]
  rw [show AdjointFirstCovariantTensor.firstTensor E J g D.val T hT q v =
      jetAt ASDAdjoint.AdjointModel g D.val T 1 q v from
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val T hT q) v]
  let Y : Fin p → VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun i => FiberBundle.extend (Model 4) (v i.succ)
  have hY : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    intro i
    exact FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
  have hTe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT q Y hY
  have hcov := D.val.isCovariantDerivativeOnUniv.smul_const c hTe
  simp only [jetAt, iteratedCovariantJet, covariantStep, Pi.smul_apply,
    ContinuousMultilinearMap.smul_apply] at *
  change D.val (c • (fun x => T x (fun i => Y i x))) q _ - _ = _
  rw [hcov]
  simp only [ContinuousLinearMap.smul_apply, Finset.smul_sum, smul_sub]
  rfl


private theorem jet_add :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
    (T S : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T)
    (hS : SmoothTensor ASDAdjoint.AdjointModel S) (j : ℕ), AdjointHigherCovariantJets.smoothJetTensor E J g A D (T + S)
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
        {x : Tensor (n := 4) (V := ASDAdjoint.Fiber E) (tensorRank p j) //
          SmoothTensor ASDAdjoint.AdjointModel x}) =
        ⟨_, smooth_add E J _ _
          (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j)
          (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D S hS j)⟩ :=
      Subtype.ext ih
    have hc := congrArg (fun x => fun q =>
      AdjointFirstCovariantTensor.firstTensor E J g D.val x.val x.property q) heq
    exact hc.trans (first_add E J g A D _ _
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D S hS j))

private theorem jet_smul :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
    (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ) (j : ℕ), AdjointHigherCovariantJets.smoothJetTensor E J g A D (c • T)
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
        {x : Tensor (n := 4) (V := ASDAdjoint.Fiber E) (tensorRank p j) //
          SmoothTensor ASDAdjoint.AdjointModel x}) =
        ⟨_, smooth_smul E J _
          (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j) c⟩ :=
      Subtype.ext ih
    have hc := congrArg (fun x => fun q =>
      AdjointFirstCovariantTensor.firstTensor E J g D.val x.val x.property q) heq
    exact hc.trans (first_smul E J g A D _
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j) c)


private theorem jetAt_add :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
    (T S : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T)
    (hS : SmoothTensor ASDAdjoint.AdjointModel S) (j : ℕ)
    (q : ASDGeometry.Complement G) (v : Fin (tensorRank p j) → TangentSpace (𝓡 4) q), jetAt ASDAdjoint.AdjointModel g D.val (T + S) j q v =
      jetAt ASDAdjoint.AdjointModel g D.val T j q v +
      jetAt ASDAdjoint.AdjointModel g D.val S j q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T S hT hS j q v
  have h := congrFun (jet_add E J g A D T S hT hS j) q
  have h' := congrArg (fun t => t v) h
  simpa only [Pi.add_apply, ContinuousMultilinearMap.add_apply,
    AdjointHigherCovariantJets.smoothJetTensor_full_value] using h'

private theorem jetAt_smul :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
    (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ) (j : ℕ)
    (q : ASDGeometry.Complement G) (v : Fin (tensorRank p j) → TangentSpace (𝓡 4) q), jetAt ASDAdjoint.AdjointModel g D.val (c • T) j q v =
      c • jetAt ASDAdjoint.AdjointModel g D.val T j q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT c j q v
  have h := congrFun (jet_smul E J g A D T hT c j) q
  have h' := congrArg (fun t => t v) h
  simpa only [Pi.smul_apply, ContinuousMultilinearMap.smul_apply,
    AdjointHigherCovariantJets.smoothJetTensor_full_value] using h'

private theorem weightedJet_add :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
    (T S : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T)
    (hS : SmoothTensor ASDAdjoint.AdjointModel S) (j : ℕ), weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
      (fun _ => 1) (T + S) j =
    weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
      (fun _ => 1) T j +
    weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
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
  simp only [weightedJet, Pi.add_apply, WithLp.ofLp_add, WithLp.ofLp_toLp,
    jetAt_add E J g A D T S hT hS j, metricFiberCoefficient, map_add, Finsupp.add_apply,
    Finset.mul_sum, Finset.sum_add_distrib, mul_add]

private theorem weightedJet_smul :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
    (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
    (hT : SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ) (j : ℕ), weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
      (fun _ => 1) (c • T) j =
    c • weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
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
  simp only [weightedJet, Pi.smul_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    jetAt_smul E J g A D T hT c j, metricFiberCoefficient, map_smul, Finsupp.smul_apply,
    Finset.mul_sum, Finset.smul_sum, smul_eq_mul]
  congr 1
  funext i
  ring


local instance : MeasurableSpace (ASDGeometry.Complement G) := borel _
variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (degree k : ℕ)

private def core_add :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (a b : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a b
  exact ⟨⟨a.val.val + b.val.val,
    smooth_add E J a.val.val b.val.val a.val.property.1 b.val.property.1,
    fun j => by
      rw [weightedJet_add E J g Aref Dref a.val.val b.val.val
        a.val.property.1 b.val.property.1 j.val]
      exact (a.val.property.2 j).add (b.val.property.2 j)⟩,
    orbifold_add E atlas degree a.val.val b.val.val a.property b.property⟩

private def core_smul :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (c : ℝ)
    (a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro c a
  exact ⟨⟨c • a.val.val, smooth_smul E J a.val.val a.val.property.1 c,
    fun j => by
      rw [weightedJet_smul E J g Aref Dref a.val.val a.val.property.1 c j.val]
      exact (a.val.property.2 j).const_smul c⟩,
    orbifold_smul E atlas degree a.val.val a.property c⟩

private theorem jetMap_add :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (a b : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), ASDDomains.jetMap E J atlas g μ Aref Dref degree k
      (core_add E J atlas g μ Aref Dref degree k a b) =
    ASDDomains.jetMap E J atlas g μ Aref Dref degree k a +
    ASDDomains.jetMap E J atlas g μ Aref Dref degree k b := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a b
  apply WithLp.ofLp_injective 2
  funext j
  change ((core_add E J atlas g μ Aref Dref degree k a b).val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) (core_add E J atlas g μ Aref Dref degree k a b).val.val j.val) =
    (a.val.property.2 j).toLp _ + (b.val.property.2 j).toLp _
  apply MeasureTheory.Lp.ext
  filter_upwards [((core_add E J atlas g μ Aref Dref degree k a b).val.property.2 j).coeFn_toLp,
    (a.val.property.2 j).coeFn_toLp, (b.val.property.2 j).coeFn_toLp,
    MeasureTheory.Lp.coeFn_add ((a.val.property.2 j).toLp _) ((b.val.property.2 j).toLp _)]
      with q hleft ha hb hadd
  rw [hleft, hadd]
  simp only [Pi.add_apply]
  rw [ha, hb]
  simpa only [core_add, Pi.add_apply] using
    congrFun (weightedJet_add E J g Aref Dref a.val.val b.val.val
      a.val.property.1 b.val.property.1 j.val) q

private theorem jetMap_smul :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (c : ℝ)
    (a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), ASDDomains.jetMap E J atlas g μ Aref Dref degree k
      (core_smul E J atlas g μ Aref Dref degree k c a) =
    c • ASDDomains.jetMap E J atlas g μ Aref Dref degree k a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro c a
  apply WithLp.ofLp_injective 2
  funext j
  change ((core_smul E J atlas g μ Aref Dref degree k c a).val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) (core_smul E J atlas g μ Aref Dref degree k c a).val.val j.val) =
      c • (a.val.property.2 j).toLp _
  apply MeasureTheory.Lp.ext
  filter_upwards [((core_smul E J atlas g μ Aref Dref degree k c a).val.property.2 j).coeFn_toLp,
    (a.val.property.2 j).coeFn_toLp,
    MeasureTheory.Lp.coeFn_smul c ((a.val.property.2 j).toLp _)] with q hleft ha hsmul
  rw [hleft, hsmul]
  simp only [Pi.smul_apply]
  rw [ha]
  simpa only [core_smul, Pi.smul_apply] using
    congrFun (weightedJet_smul E J g Aref Dref a.val.val a.val.property.1 c j.val) q

 theorem jetRange_add :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (x : ASDDomains.JetSpace μ degree k)
    (hx : x ∈ Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k))
    (y : ASDDomains.JetSpace μ degree k)
    (hy : y ∈ Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k)), x + y ∈ Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro x hx y hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨core_add E J atlas g μ Aref Dref degree k a b,
    jetMap_add E J atlas g μ Aref Dref degree k a b⟩

theorem jetRange_smul :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (c : ℝ) (x : ASDDomains.JetSpace μ degree k)
    (hx : x ∈ Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k)), c • x ∈ Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro c x hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨core_smul E J atlas g μ Aref Dref degree k c a,
    jetMap_smul E J atlas g μ Aref Dref degree k c a⟩

end SmoothLinear

run_cmd do let err ← IO.getStderr; err.putStrLn "B56_BOUNDARY:orbifold_linear:NOT_PASS"; err.flush

theorem jetRange_zero :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle;
    letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k : ℕ), 0 ∈ Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k
  have hzero : ASDAdjoint.OrbifoldSmoothTensor E atlas degree 0 := by
    intro s
    refine ⟨0, contDiffOn_const, ?_, ?_⟩
    · intro z v
      simp only [Pi.zero_apply, zero_apply, map_zero]
    · intro m z hz v
      simp only [Pi.zero_apply, zero_apply, map_zero]
  refine ⟨⟨CovariantSobolev.zeroCore (n := 4) ASDAdjoint.AdjointModel g Dref.val
    ASDDomains.coefficientBasis μ (fun _ => 1) degree k, hzero⟩, ?_⟩
  exact CovariantSobolev.jetLpMap_zero (n := 4) ASDAdjoint.AdjointModel g Dref.val
    ASDDomains.coefficientBasis μ (fun _ => 1) degree k

run_cmd do let err ← IO.getStderr; err.putStrLn "B56_BOUNDARY:zero:NOT_PASS"; err.flush

def coreJetSubmodule :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle;
    letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k : ℕ), Submodule ℝ (ASDDomains.JetSpace μ degree k) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k
  exact { carrier := Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k)
          zero_mem' := jetRange_zero E J atlas g μ Aref Dref degree k
          add_mem' := fun {x y} hx hy => jetRange_add E J atlas g μ Aref Dref degree k x hx y hy
          smul_mem' := fun c x hx => jetRange_smul E J atlas g μ Aref Dref degree k c x hx }

theorem coreJetSubmodule_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle;
    letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k : ℕ), coreJetSubmodule E J atlas g μ Aref Dref degree k =
    ({ carrier := Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k)
       zero_mem' := jetRange_zero E J atlas g μ Aref Dref degree k
       add_mem' := fun {x y} hx hy => jetRange_add E J atlas g μ Aref Dref degree k x hx y hy
       smul_mem' := fun c x hx => jetRange_smul E J atlas g μ Aref Dref degree k c x hx } :
       Submodule ℝ (ASDDomains.JetSpace μ degree k)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k
  rfl

theorem coreJetSubmodule_carrier :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle;
    letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k : ℕ), (coreJetSubmodule E J atlas g μ Aref Dref degree k : Set (ASDDomains.JetSpace μ degree k)) =
      Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k
  rfl

def sobolevSubmodule :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle;
    letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k : ℕ), Submodule ℝ (ASDDomains.JetSpace μ degree k) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k
  exact (coreJetSubmodule E J atlas g μ Aref Dref degree k).topologicalClosure

theorem sobolevSubmodule_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle;
    letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k : ℕ), sobolevSubmodule E J atlas g μ Aref Dref degree k =
      (coreJetSubmodule E J atlas g μ Aref Dref degree k).topologicalClosure := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k
  rfl

theorem sobolevSubmodule_carrier :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle;
    letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k : ℕ), (sobolevSubmodule E J atlas g μ Aref Dref degree k : Set (ASDDomains.JetSpace μ degree k)) =
      ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree k := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k
  change (coreJetSubmodule E J atlas g μ Aref Dref degree k).topologicalClosure =
    closure (Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree k))
  rw [Submodule.topologicalClosure_coe, coreJetSubmodule_carrier]

run_cmd do let err ← IO.getStderr; err.putStrLn "B56_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
