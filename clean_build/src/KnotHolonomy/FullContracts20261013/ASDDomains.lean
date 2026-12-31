import KnotHolonomy.FullContracts20261013.ASDAdjoint
import KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

/-!
The original four-dimensional orbifold-smooth core is fixed by the literal
uniformizing maps, genuine adjoint-bundle identifications and equivariant smooth
extensions in ASDAdjoint. Its jets use the same metric and the actual adjoint
of the specified model connection. The domain is the closure of that exact core
in the finite L2 jet product, without a compact-support-away-from-divisor rule.
No density with the maximal weak domain, Fredholm statement or solution existence
is hidden in its carrier. End rescaling is applied BEFORE differentiation.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.ASDDomains
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
/-- A computational basis of the fixed real trace-Hilbert adjoint model. -/
def coefficientBasis := Module.finBasis ℝ ASDAdjoint.AdjointModel
abbrev coefficientDimension := Module.finrank ℝ ASDAdjoint.AdjointModel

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
    { a : CovariantSobolev.SmoothFiniteNormCore ASDAdjoint.AdjointModel
        g Dref.val coefficientBasis μ (fun _ => 1) degree k //
      ASDAdjoint.OrbifoldSmoothTensor E atlas degree a.val }

abbrev JetSpace := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    CovariantSobolev.JetL2 (n := 4) (r := coefficientDimension) μ degree k

def jetMap (a : OrbifoldCore E J atlas g μ Aref Dref degree k) :
    JetSpace μ degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    CovariantSobolev.jetLpMap ASDAdjoint.AdjointModel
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
    {a : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) degree //
      ∃ v : OrbifoldCore E J atlas g μ Aref Dref degree k,
        a = fun q => phi q • v.val.val q}

/-- Physical zeroth coefficient after exact end rescaling. No pointwise Sobolev
embedding or evaluation of an Lp class at a preferred point is asserted. -/
def PhysicalRealization (phi : ASDGeometry.Complement G → ℝ)
    (u : Sobolev E J atlas g μ Aref Dref degree k)
    (a : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) degree) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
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
      CovariantWeakSobolev.MaximalWeakJetSet ASDAdjoint.AdjointModel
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
      ∃ a : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) degree,
        PhysicalRealization E J atlas g μ Aref Dref degree k phi u a

/-- Positive smooth end rescaling with the exact reducible/irreducible tails.
This is a scalar geometric definition, with existence still a separate goal. -/
def EndRescalingCondition (reducible : Bool → Prop) (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement G → ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  classical
  exact ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi ∧ (∀ q, 0 < phi q ∧ phi q ≤ 1) ∧
    (∀ side, reducible side → 0 < delta side) ∧
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      phi (ASDGeometry.endPoint G side p hp) =
        if reducible side then Real.exp (-(delta side) * p.2.val) else 1

def EndRescalingGoal (reducible : Bool → Prop) (delta : Bool → ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∃ phi : ASDGeometry.Complement G → ℝ, EndRescalingCondition (G := G) reducible delta phi

/-- Smooth scalar rescaling on the SAME orbifold, including its singular axis.
Ordinary smoothness only on the deleted complement does not supply this. -/
def OrbifoldScalar (phi : ASDGeometry.Complement G → ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∀ s : Completion.Surface d, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource G ν (atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (atlas.charts s).chart,
        f z.val = phi (ASDAdjoint.coverPoint ν (atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource G ν (atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z)

def OriginalEndRescalingCondition (reducible : Bool → Prop) (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement G → ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    EndRescalingCondition (G := G) reducible delta phi ∧ OrbifoldScalar E atlas phi

def OriginalEndRescalingGoal (reducible : Bool → Prop) (delta : Bool → ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∃ phi : ASDGeometry.Complement G → ℝ,
      OriginalEndRescalingCondition E atlas reducible delta phi

end KnotHolonomy.FullContracts20261013.ASDDomains
