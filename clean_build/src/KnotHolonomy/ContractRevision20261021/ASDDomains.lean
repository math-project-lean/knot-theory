import KnotHolonomy.FullContracts20261013.ASDDomains
import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev

/-!
E21 CANDIDATE: actual Borel-coordinate carrier migration from KnotHolonomy.FullContracts20261013.ASDDomains.
All original files remain unchanged. Physical geometry, covariant derivative,
curvature, and scalar weight convention are retained. No analytic output is an
input field, and this declaration module proves no Fredholm or index theorem.
See DEFINITION_MIGRATION_E21.json for the original source hash and exact scope.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
export KnotHolonomy.FullContracts20261013.ASDDomains (coefficientBasis coefficientDimension
  EndRescalingCondition EndRescalingGoal OrbifoldScalar
  OriginalEndRescalingCondition OriginalEndRescalingGoal)

variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (degree k : ℕ)

/-- Genuine finite-norm smooth tensors whose cover pullbacks extend smoothly and
with the specified actual deck isotropy, across every singular chart. -/
def OrbifoldCore := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    { a : KnotHolonomy.ContractRevision20261021.CovariantSobolev.SmoothFiniteNormCore ASDAdjoint.AdjointModel
        g Dref.val coefficientBasis μ (fun _ => 1) degree k //
      ASDAdjoint.OrbifoldSmoothTensor E atlas degree a.val }

abbrev JetSpace := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.JetL2 (n := 4) (r := coefficientDimension) μ degree k

def jetMap (a : OrbifoldCore E J atlas g μ Aref Dref degree k) :
    JetSpace μ degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.jetLpMap ASDAdjoint.AdjointModel
      g Dref.val coefficientBasis μ (fun _ => 1) degree k a.val

/-- The induced pseudometric is the concrete covariant L2 jet norm. -/
instance corePseudoMetric :
    PseudoMetricSpace (OrbifoldCore E J atlas g μ Aref Dref degree k) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    PseudoMetricSpace.induced (jetMap E J atlas g μ Aref Dref degree k) inferInstance

/-- Literal separated Cauchy completion of the prescribed orbifold-smooth core. -/
abbrev SobolevCompletion := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    UniformSpace.Completion (OrbifoldCore E J atlas g μ Aref Dref degree k)

/-- Concrete realization of the same completion in the complete jet product.
This is the closure of the actual core image, not a supplied Hilbert space. -/
def SobolevJetSet : Set (JetSpace μ degree k) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    closure (range (jetMap E J atlas g μ Aref Dref degree k))

abbrev Sobolev := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ↥(SobolevJetSet E J atlas g μ Aref Dref degree k)

/-- Canonical inclusion of the actual orbifold-smooth core into its jet closure. -/
def ofCore (a : OrbifoldCore E J atlas g μ Aref Dref degree k) :
    Sobolev E J atlas g μ Aref Dref degree k :=
  ⟨jetMap E J atlas g μ Aref Dref degree k a, subset_closure (mem_range_self a)⟩

/-- Direct zero-jet realization, without selecting a representative of a Cauchy sequence. -/
def zeroJet (u : Sobolev E J atlas g μ Aref Dref degree k) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    u.val 0

/-- Exact multiplication before differentiation for the original phi L^2_k
convention. This is not the comparison norm phi^-1 times each separate jet. -/
def RescaledOrbifoldCore (phi : ASDGeometry.Complement G → ℝ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    {a : KnotHolonomy.ContractRevision20261021.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) degree //
      ∃ v : OrbifoldCore E J atlas g μ Aref Dref degree k,
        a = fun q => phi q • v.val.val q}

/-- Physical zeroth coefficient after exact end rescaling. No pointwise Sobolev
embedding or evaluation of an Lp class at a preferred point is asserted. -/
def PhysicalRealization (phi : ASDGeometry.Complement G → ℝ)
    (u : Sobolev E J atlas g μ Aref Dref degree k)
    (a : KnotHolonomy.ContractRevision20261021.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) degree) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    (fun q => KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        g coefficientBasis (fun _ => 1) a q) =ᵐ[μ]
      (fun q => phi q • (zeroJet E J atlas g μ Aref Dref degree k u) q)

/-- Identification with the actual maximal weak-jet domain is an output theorem,
never used as a premise to define the original orbifold completion. -/
def MaximalWeakIdentificationGoal : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    SobolevJetSet E J atlas g μ Aref Dref degree k =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.MaximalWeakJetSet ASDAdjoint.AdjointModel
        g Dref.val coefficientBasis μ (fun _ => 1) degree k

def ZeroJetFaithfulGoal : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    Function.Injective (zeroJet E J atlas g μ Aref Dref degree k)

/-- All sections in the completion must have an actual a.e. tensor representative. -/
def RealizationGoal (phi : ASDGeometry.Complement G → ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∀ u : Sobolev E J atlas g μ Aref Dref degree k,
      ∃ a : KnotHolonomy.ContractRevision20261021.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) degree,
        PhysicalRealization E J atlas g μ Aref Dref degree k phi u a


#print axioms jetMap
#print axioms PhysicalRealization
end KnotHolonomy.ContractRevision20261021.ASDDomains
