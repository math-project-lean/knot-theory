import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.AdjointTensorBorelReadout

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Module MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
namespace KnotHolonomy.ProofExecution20261113.AdjointHigherJetReadout
universe u
run_cmd do let err ← IO.getStderr; err.putStrLn "B35_BOUNDARY:BEGIN:NOT_PASS"; err.flush

def jetReadout :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {r p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (k : ℕ), ASDGeometry.Complement G → CovariantSobolev.JetValue (n := 4) (r := r) p k := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D r p bF T hT k
  exact AdjointTensorBorelReadout.globalReadout E J (p := CovariantSobolev.tensorRank p k) g bF
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k)

theorem jetReadout_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {r p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (k : ℕ), jetReadout E J g A D bF T hT k = AdjointTensorBorelReadout.globalReadout E J (p := CovariantSobolev.tensorRank p k) g bF (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D r p bF T hT k
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B35_BOUNDARY:jetReadout_full_value:NOT_PASS"; err.flush

theorem jetReadout_stronglyMeasurable :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {r p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (k : ℕ), StronglyMeasurable (jetReadout E J g A D bF T hT k) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g A D r p bF T hT k
  exact AdjointTensorBorelReadout.globalReadout_stronglyMeasurable E J g bF
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k)
    (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT k)

run_cmd do let err ← IO.getStderr; err.putStrLn "B35_BOUNDARY:jetReadout_stronglyMeasurable:NOT_PASS"; err.flush

private theorem oldWeighted_eq_readout :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {r s p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (k : ℕ) (q : ASDGeometry.Complement G),
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T k q =
      originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k q) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D r s p bF b T hT k q
  have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T k q
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k q)
    (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT k q).symm
  simpa only [one_smul] using h

theorem jetReadout_norm_oldWeightedJet :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {r s p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (k : ℕ) (q : ASDGeometry.Complement G), ‖jetReadout E J g A D bF T hT k q‖ = ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T k q‖ := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D r s p bF b T hT k q
  rw [oldWeighted_eq_readout E J g A D bF b T hT k q]
  exact AdjointTensorBorelReadout.globalReadout_norm_oldCFC E J g bF b
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k) q

run_cmd do let err ← IO.getStderr; err.putStrLn "B35_BOUNDARY:jetReadout_norm_oldWeightedJet:NOT_PASS"; err.flush

theorem jetReadout_dist_oldWeightedJet :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {r s p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hS : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S) (k : ℕ) (q : ASDGeometry.Complement G), dist (jetReadout E J g A D bF T hT k q) (jetReadout E J g A D bF S hS k q) = dist (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T k q) (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b (fun _ => 1) S k q) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D r s p bF b T hT S hS k q
  rw [oldWeighted_eq_readout E J g A D bF b T hT k q,
    oldWeighted_eq_readout E J g A D bF b S hS k q]
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(AdjointTensorBorelReadout.globalReadout E J g bF
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k)) q -
    (AdjointTensorBorelReadout.globalReadout E J g bF
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D S hS k)) q‖ = _
  have hglobal := congrFun ((AdjointTensorBorelReadout.globalReadout E J g bF).map_sub
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k)
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D S hS k)) q
  simp only [Pi.sub_apply] at hglobal
  rw [← hglobal, ← LinearMap.map_sub]
  exact AdjointTensorBorelReadout.globalReadout_norm_oldCFC E J g bF b
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k -
     AdjointHigherCovariantJets.smoothJetTensor E J g A D S hS k) q

run_cmd do let err ← IO.getStderr; err.putStrLn "B35_BOUNDARY:jetReadout_dist_oldWeightedJet:NOT_PASS"; err.flush

theorem jetReadout_memLp_of_old :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) {r s p : ℕ} (μ : Measure (ASDGeometry.Complement G)) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (k : ℕ), MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T k) 2 μ → MemLp (jetReadout E J g A D bF T hT k) 2 μ := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g A D r s p μ bF b T hT k hold
  apply hold.congr_norm (jetReadout_stronglyMeasurable E J g A D bF T hT k).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => (jetReadout_norm_oldWeightedJet E J g A D bF b T hT k q).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B35_BOUNDARY:jetReadout_memLp_of_old:NOT_PASS"; err.flush

theorem orbifoldCore_jetReadout_memLp :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (v : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), ∀ (j : Fin (k + 1)), MemLp (jetReadout E J g Aref Dref bF v.val.val v.val.property.1 j.val) 2 μ := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ Aref Dref degree k r bF v j
  exact jetReadout_memLp_of_old E J g Aref Dref μ bF ASDDomains.coefficientBasis
    v.val.val v.val.property.1 j.val (v.val.property.2 j)

run_cmd do let err ← IO.getStderr; err.putStrLn "B35_BOUNDARY:orbifoldCore_jetReadout_memLp:NOT_PASS"; err.flush

run_cmd do let err ← IO.getStderr; err.putStrLn "B35_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointHigherJetReadout
