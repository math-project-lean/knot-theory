import KnotHolonomy.ContractRevision20261021.ASDLinearization
import KnotHolonomy.ContractRevision20261021.CoreSubmodules
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeOperatorAlgebra
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeZero

/-!
The original physicalVariation map preserves sums and real scalar multiples
of the exact E21 orbifold core. Its actual smoothness follows from the
actual core and the same smooth scalar weight, before any differentiation.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.VariationAlgebra
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

theorem nativeCovariantAction_zero_input (a : ASDAdjoint.CovariantTensor E 1)
    (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
    KnotHolonomy.ContractRevision20261021.ASDLinearization.covariantAction E J g Aref Dref a 0 q X Y s = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  simp [KnotHolonomy.ContractRevision20261021.ASDLinearization.covariantAction, jetAt_zero, ASDAdjoint.AdjointFiber.toEnd]

theorem nativeNegativeCodifferentialAction_zero_input (a : ASDAdjoint.CovariantTensor E 1)
    (q : ASDGeometry.Complement G) (s : E.Fiber q) :
    KnotHolonomy.ContractRevision20261021.ASDLinearization.negativeCodifferentialAction E J g Aref Dref a 0 q s = 0 := by
  simp only [KnotHolonomy.ContractRevision20261021.ASDLinearization.negativeCodifferentialAction,
    nativeCovariantAction_zero_input, smul_zero, Finset.sum_const_zero]

theorem nativeSelfDualPart_zero :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart E g (0 : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  funext q
  have hz : ASDGeometry.hodgeAt G g q ((0 : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E) q) = 0 :=
    nativeHodgeAt_zero G g q
  change (1 / 2 : ℝ) • ((0 : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E) q +
    ASDGeometry.hodgeAt G g q ((0 : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E) q)) = 0
  rw [hz]
  apply ContinuousAlternatingMap.ext
  intro v
  change (1 / 2 : ℝ) • ((0 : ASDAdjoint.Fiber E q) + 0) = 0
  rw [zero_add]
  exact smul_zero (1 / 2 : ℝ)

variable {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (mu : ASDGeometry.VolumeMeasure G) (m : ℕ) (phi : ASDGeometry.Complement G → ℝ)

theorem revisedPhysicalVariation_zero :
    KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi
      (revisedOrbifoldCoreZero E atlas J g mu Aref.val.val Dref 1 m) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  funext q
  change phi q • (0 : ASDAdjoint.CovariantTensor E 1) q = 0
  apply ContinuousMultilinearMap.ext
  intro v
  change phi q • (0 : ASDAdjoint.Fiber E q) = 0
  exact smul_zero (phi q)

theorem revisedPhysicalVariation_add
    (b c : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore E J atlas g mu Aref Dref m) :
    KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi
      (revisedOrbifoldCoreAdd E atlas J g mu Aref.val.val Dref 1 m b c) =
    (fun q => KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi b q +
      KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi c q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  funext q
  change phi q • (b.val.val q + c.val.val q) = phi q • b.val.val q + phi q • c.val.val q
  apply ContinuousMultilinearMap.ext
  intro v
  change phi q • (b.val.val q v + c.val.val q v) =
    phi q • b.val.val q v + phi q • c.val.val q v
  exact smul_add (phi q) (b.val.val q v) (c.val.val q v)

theorem revisedPhysicalVariation_smul (c : ℝ)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore E J atlas g mu Aref Dref m) :
    KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi
      (revisedOrbifoldCoreSmul E atlas J g mu Aref.val.val Dref 1 m c b) =
    (fun q => c • KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi b q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  funext q
  change phi q • (c • b.val.val q) = c • (phi q • b.val.val q)
  apply ContinuousMultilinearMap.ext
  intro v
  change phi q • (c • b.val.val q v) = c • (phi q • b.val.val q v)
  exact smul_comm (phi q) c (b.val.val q v)

theorem revisedPhysicalVariation_smooth
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ phi)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore E J atlas g mu Aref Dref m) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi b) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact smoothTensor_smul ASDAdjoint.AdjointModel b.val.val b.val.property.1 phi hphi


#print axioms nativeCovariantAction_zero_input
#print axioms nativeNegativeCodifferentialAction_zero_input
#print axioms nativeSelfDualPart_zero
#print axioms revisedPhysicalVariation_zero
#print axioms revisedPhysicalVariation_add
#print axioms revisedPhysicalVariation_smul
#print axioms revisedPhysicalVariation_smooth

end KnotHolonomy.ContractRevision20261021.VariationAlgebra
