import KnotHolonomy.ContractRevision20261020.NativeSmoothBianchiTests
import KnotHolonomy.ContractRevision20261020.NativeBianchiLimits
import KnotHolonomy.ContractRevision20261020.NativeRestrictedAdjointLocalL2Limits
import KnotHolonomy.ContractRevision20261020.NativeOriginalASDCurvature

/-! The SAME canonical physical curvature of every ORIGINAL completed
solution satisfies genuine distributional Bianchi. Its approximants come
from the SAME original CoreGraph sequence with one fixed recovered Fref.
Actual local curvature L² convergence is transferred through the SAME
restricted chart measure without requiring measurable preferred arrays of
Fref or either individual curvature. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeSmoothBianchi
open NativeOriginalCoreGraphSequence NativeOriginalCanonicalJetConvergence
open NativeOriginalSolutionCurvature NativeCanonicalSolutionCurvature NativeOriginalLocalCurvature
open NativeOriginalASDCurvature NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeCurvatureLpConvergence

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)

local instance nativeOriginalBianchiMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeOriginalBianchiBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Genuine distributional Bianchi for exactly the canonical original
physical curvature already proved to represent u and be ASD. -/
theorem canonicalOriginalSolutionCurvature_weakBianchi
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    nativeWeakCurvatureBianchi E J Aref Dref ASDDomains.coefficientBasis
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let Fref := referenceCurvature E J atlas g μ Aref Dref m u
  have hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref :=
    referenceCurvature_represents E J atlas g μ Aref Dref m u
  obtain ⟨a,b,hcurv,htarget,hca,hcb⟩ := originalCoreGraph_sequence_same_reference
    E J atlas g μ Aref Dref m u Fref hFref
  let curvatures : ℕ → ASDClosedGraph.TwoForm E := fun N =>
    actualWeakCurvature E (a N).val.val
      (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (a N).val.val) Fref
  have hweak (N : ℕ) :
      nativeWeakCurvatureBianchi E J Aref Dref ASDDomains.coefficientBasis
        (a N).val.val (curvatures N) :=
    nativeSmoothCurvature_weakBianchi E J Aref Dref ASDDomains.coefficientBasis
      (a N).val.val (a N).val.property.1 Fref (curvatures N) hFref (hcurv N)
  have hzeroGlobal : Tendsto (fun N => eLpNorm
      (weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
        (a N).val.val - weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
          (fun _ => 1) (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val))
      2 μ) atTop (𝓝 0) := by
    change Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g (a N).val.val -
        ASDDomains.nativeTensorCoefficient E J g
          (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)) 2 μ) atTop (𝓝 0)
    rw [originalPhysicalRepresentative_coefficient_eq_zeroJet E J atlas g μ Aref Dref m u.val]
    have hc := originalCoreJet_coefficient_tendsto E J atlas g μ Aref Dref
      1 (m-1) a u.val.val hca 0
    apply hc.congr
    intro N
    let u0 : ASDGeometry.Complement G →
        JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0 :=
      (u.val.val 0 : Lp (JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0) 2 μ)
    exact congrArg
      (fun f : ASDGeometry.Complement G →
        JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0 => eLpNorm (f-u0) 2 μ)
      (nativeWeightedJet_order_zero E J g Aref Dref (a N).val.val)
  apply nativeWeakCurvatureBianchi_of_localL2_limits E J Aref Dref ASDDomains.coefficientBasis
    (fun N => (a N).val.val) curvatures
    (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)
    (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) hweak
  · intro q index out C hC hCU
    apply nativeRestrictedAdjointChartCoefficient_tendsto_of_weighted_difference
      G g μ E J hμ ASDDomains.coefficientBasis (fun N => (a N).val.val)
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)
      q index out C hC hCU
    · exact fun N => ((hweak N).1 q index out C hC hCU).aestronglyMeasurable
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzeroGlobal
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _
          (Measure.restrict_le_self.trans Measure.restrict_le_self))
  · intro q index out C hC hCU
    apply nativeRestrictedAdjointChartCoefficient_tendsto_of_weighted_difference
      G g μ E J hμ ASDDomains.coefficientBasis
      (fun N x => ((curvatures N) x).toContinuousMultilinearMap)
      (fun x => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u x).toContinuousMultilinearMap)
      q index out C hC hCU
    · exact fun N => ((hweak N).2.1 q index out C hC hCU).aestronglyMeasurable
    · exact originalCore_curvature_L2_restricted_tendsto E J atlas g μ Aref Dref m hμ hm
        a u.val hca Fref q C hC hCU

/-- Physical representation, global ASD and all genuine compact Bianchi
tests hold for one identical F and its fixed original physical a. -/
theorem canonicalOriginalSolutionCurvature_represents_asd_bianchi
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u.val
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) ∧
    (∀ᵐ x ∂μ, ASDClosedGraph.selfDualPart E g
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) x = 0) ∧
    nativeWeakCurvatureBianchi E J Aref Dref ASDDomains.coefficientBasis
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) :=
  ⟨canonicalOriginalSolutionCurvature_represents E J atlas g μ Aref Dref hμ m hm u,
    canonicalOriginalSolutionCurvature_asd E J atlas g μ Aref Dref m hμ hm u,
    canonicalOriginalSolutionCurvature_weakBianchi E J atlas g μ Aref Dref m hμ hm u⟩

end KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureBianchi
