import KnotHolonomy.ProofExecution20261113.OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds
import KnotHolonomy.ProofExecution20261021.SourceRegularCallerContracts

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261021.SourceRegularCallerContracts KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSourceRegularProfileHasNormalizedWeight
universe u

/-- The original SOURCE uses exactly the same regular weights and end regions. -/
theorem the_source_actual_weight_and_reciprocal_have_all_normalized_bounds :
∀ (x : SourcePoint) (d : x.WorkingDisk) (ν : ℕ)
    (raw : SourceRaw.{u} x d ν) (ε : ℝ),
  0 < ε →
  ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement raw.completion → ℝ),
    (∀ side, 0 < δ side ∧ δ side < ε) →
  let S := withWeight raw δ φ;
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
  S.GeometryConditions →
  AbelianBoundary raw →
  let reducible : Bool → Prop := fun _ => True;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ region : Bool → Set P,
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := d.disk) e z ∉ Set.range (Completion.surfaceMap d.disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    S.BoundaryIsFlat ∧
    S.EndWeightConditions reducible ∧
    (∀ q : P, 0 < S.weight q) ∧
    ∃ (hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
      (hwi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (S.weight q)⁻¹)),
      let g := S.metricData.metric;
      let J := originalRealScalarJet g S.weight hw;
      let Ji := originalRealScalarJet g (fun q : P => (S.weight q)⁻¹) hwi;
      ∀ j : ℕ, ∃ D > (0 : ℝ),
        ∀ q : P,
          ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
            (∀ i, g.tensor q (v i) (v i) ≤ 1) →
            ‖(S.weight q)⁻¹ * J j q v‖ ≤ D ∧
            ‖S.weight q * Ji j q v‖ ≤ D := by
  classical
  intro x d ν raw ε hε δ φ hδ S G P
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
  intro hGeom hAbelian reducible hRegular region hOpen hRegion
  have hFlat : S.BoundaryIsFlat := fun side => (hAbelian side).1
  exact ⟨hFlat, KnotHolonomy.ProofExecution20261113.OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds.the_actual_weight_and_reciprocal_have_all_global_normalized_physical_covariant_bounds
    S hGeom reducible hRegular region hOpen hRegion⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDSourceRegularProfileHasNormalizedWeight
