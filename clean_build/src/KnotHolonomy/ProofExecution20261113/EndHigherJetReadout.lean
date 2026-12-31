import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout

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
namespace KnotHolonomy.ProofExecution20261113.EndHigherJetReadout
universe u
run_cmd do let err ← IO.getStderr; err.putStrLn "B96_BOUNDARY:BEGIN:NOT_PASS"; err.flush

def jetReadout :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {r p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T) (k : ℕ), ASDGeometry.Complement G → CovariantSobolev.JetValue (n := 4) (r := r) p k := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D r p bF T hT k
  exact EndTensorBorelReadout.globalReadout E H (p := CovariantSobolev.tensorRank p k) g bF
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k)

theorem jetReadout_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {r p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T) (k : ℕ), jetReadout E H g A D bF T hT k = EndTensorBorelReadout.globalReadout E H (p := CovariantSobolev.tensorRank p k) g bF (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k) := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D r p bF T hT k
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B96_BOUNDARY:jetReadout_full_value:NOT_PASS"; err.flush

theorem jetReadout_stronglyMeasurable :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {r p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T) (k : ℕ), StronglyMeasurable (jetReadout E H g A D bF T hT k) := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g A D r p bF T hT k
  exact EndTensorBorelReadout.globalReadout_stronglyMeasurable E H g bF
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k)
    (EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D T hT k)

run_cmd do let err ← IO.getStderr; err.putStrLn "B96_BOUNDARY:jetReadout_stronglyMeasurable:NOT_PASS"; err.flush

private theorem oldWeighted_eq_readout :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {r s p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel) (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T) (k : ℕ) (q : ASDGeometry.Complement G),
    CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g D.val b (fun _ => 1) T k q =
      originalTensorReadout (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q b
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k q) := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D r s p bF b T hT k q
  have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDWeightedGauge.EndModel g D.val b (fun _ => 1) T k q
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k q)
    (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D T hT k q).symm
  simpa only [one_smul] using h

theorem jetReadout_norm_oldWeightedJet :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {r s p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel) (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T) (k : ℕ) (q : ASDGeometry.Complement G), ‖jetReadout E H g A D bF T hT k q‖ = ‖CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g D.val b (fun _ => 1) T k q‖ := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D r s p bF b T hT k q
  rw [oldWeighted_eq_readout E H g A D bF b T hT k q]
  exact EndTensorBorelReadout.globalReadout_norm_oldCFC E H g bF b
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k) q

run_cmd do let err ← IO.getStderr; err.putStrLn "B96_BOUNDARY:jetReadout_norm_oldWeightedJet:NOT_PASS"; err.flush

theorem jetReadout_dist_oldWeightedJet :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {r s p : ℕ} (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel) (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T) (S : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hS : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel S) (k : ℕ) (q : ASDGeometry.Complement G), dist (jetReadout E H g A D bF T hT k q) (jetReadout E H g A D bF S hS k q) = dist (CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g D.val b (fun _ => 1) T k q) (CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g D.val b (fun _ => 1) S k q) := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D r s p bF b T hT S hS k q
  rw [oldWeighted_eq_readout E H g A D bF b T hT k q,
    oldWeighted_eq_readout E H g A D bF b S hS k q]
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(EndTensorBorelReadout.globalReadout E H g bF
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k)) q -
    (EndTensorBorelReadout.globalReadout E H g bF
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D S hS k)) q‖ = _
  have hglobal := congrFun ((EndTensorBorelReadout.globalReadout E H g bF).map_sub
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k)
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D S hS k)) q
  simp only [Pi.sub_apply] at hglobal
  rw [← hglobal, ← LinearMap.map_sub]
  exact EndTensorBorelReadout.globalReadout_norm_oldCFC E H g bF b
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k -
     EndHigherCovariantJets.smoothEndJetTensor E H g A D S hS k) q

run_cmd do let err ← IO.getStderr; err.putStrLn "B96_BOUNDARY:jetReadout_dist_oldWeightedJet:NOT_PASS"; err.flush

theorem jetReadout_memLp_of_old :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A) {r s p : ℕ} (μ : Measure (ASDGeometry.Complement G)) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel) (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel) (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T) (k : ℕ), MemLp (CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g D.val b (fun _ => 1) T k) 2 μ → MemLp (jetReadout E H g A D bF T hT k) 2 μ := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g A D r s p μ bF b T hT k hold
  apply hold.congr_norm (jetReadout_stronglyMeasurable E H g A D bF T hT k).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => (jetReadout_norm_oldWeightedJet E H g A D bF b T hT k q).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B96_BOUNDARY:jetReadout_memLp_of_old:NOT_PASS"; err.flush

theorem smoothCore_jetReadout_memLp :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E),
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle;
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
  ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (Aref : E.NativeConnection) (DE : ASDWeightedGauge.NativeEndConnection E H Aref)
    (m r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
    (u : ASDWeightedGauge.SmoothCore E H atlas g μ Aref DE m),
    ∀ j : Fin m,
      MemLp (jetReadout E H g Aref DE bF
        (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val))
        u.property.2.1 (j.val + 1)) 2 μ := by
  intro K d G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ Aref DE m r bF u j
  exact jetReadout_memLp_of_old E H g Aref DE μ bF ASDWeightedGauge.endCoefficientBasis
    (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val))
    u.property.2.1 (j.val + 1) (u.property.2.2 j)

run_cmd do let err ← IO.getStderr; err.putStrLn "B96_BOUNDARY:smoothCore_jetReadout_memLp:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B96_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.EndHigherJetReadout
