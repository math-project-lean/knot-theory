import KnotHolonomy.ContractRevision20261020.NativeOriginalLocalL4
import KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientPolynomial
import KnotHolonomy.ContractRevision20261020.NativeASDCurvatureLimit

/-! The actual original core graph converges to its SAME canonical curvature
in local original L2. Its actual self-dual target tends to zero, forcing that
same curvature to be ASD on every compact original chart restriction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalLocalCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeOriginalLocalL4 NativeOriginalCanonicalJetConvergence NativeOriginalCoreGraphSequence
open NativeOriginalSolutionCurvature NativeCanonicalSolutionCurvature NativeFirstJetCurvature
open NativeWeakCurvatureConstruction NativeCurvatureLpConvergence NativeCurvatureCoefficientPolynomial
open NativeASDCurvatureLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)

local instance nativeOriginalLocalCurvatureMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

theorem originalCore_curvature_L2_restricted_tendsto
    (a : ℕ → ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m)
    (u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m)
    (hconv : Tendsto (fun N => ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 1 (m-1) (a N))
      atTop (𝓝 u.val)) (Fref : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      Tendsto (fun N => eLpNorm
        (curvatureCoefficients E J g (actualWeakCurvature E (a N).val.val
          (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
            (a N).val.val) Fref) -
          curvatureCoefficients E J g (actualWeakCurvature E
            (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)
            (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u) Fref)) 2
        ((μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)))
        atTop (𝓝 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q C hC hCU
  let μlocal : ASDGeometry.VolumeMeasure G :=
    (μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)
  have hle : μlocal ≤ μ := Measure.restrict_le_self.trans Measure.restrict_le_self
  obtain ⟨hzero, hzero_mem⟩ := originalCore_zero_L4_restricted_tendsto E J atlas g μ Aref Dref
    m hμ hm a u hconv q C hC hCU
  have ha (N : ℕ) : MemLp (ASDDomains.nativeTensorCoefficient E J g (a N).val.val) 4 μlocal :=
    originalCore_zero_L4_restricted_memLp E J atlas g μ Aref Dref m hμ hm (a N) q C hC hCU
  have hda (N : ℕ) : MemLp (ASDDomains.nativeTensorCoefficient E J g
      (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (a N).val.val)) 2 μlocal :=
    MemLp.mono_measure hle (originalCore_first_coefficient_memLp E J atlas g μ Aref Dref m hm (a N))
  have hdb : MemLp (ASDDomains.nativeTensorCoefficient E J g
      (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u)) 2 μlocal :=
    MemLp.mono_measure hle (canonicalOriginalFirst_coefficient_memLp E J atlas g μ Aref Dref m hμ hm u)
  have hglobal := originalCore_first_L2_canonical_tendsto E J atlas g μ Aref Dref m hμ hm a u hconv
  have hfirst : Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g
        (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
          (a N).val.val) -
        ASDDomains.nativeTensorCoefficient E J g
          (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u)) 2 μlocal)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglobal
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hle)
  exact actualWeakCurvature_L4_L2_tendsto E J g μlocal (fun N => (a N).val.val)
    (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)
    (fun N => actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
      (a N).val.val)
    (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u) Fref
    ha hzero_mem hda hdb hzero hfirst

theorem canonicalOriginalSolutionCurvature_asd_restricted
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∀ᵐ x ∂((μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)),
        ASDClosedGraph.selfDualPart E g
          (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) x = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q C hC hCU
  let Fref := referenceCurvature E J atlas g μ Aref Dref m u
  have hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref :=
    referenceCurvature_represents E J atlas g μ Aref Dref m u
  obtain ⟨a,b,hcurv,htarget,hca,hcb⟩ := originalCoreGraph_sequence_same_reference
    E J atlas g μ Aref Dref m u Fref hFref
  have hlimit := originalCore_curvature_L2_restricted_tendsto E J atlas g μ Aref Dref m hμ hm
    a u.val hca Fref q C hC hCU
  have htargetGlobal := originalCore_polynomial_target_tendsto E J atlas g μ Aref Dref m
    a b Fref htarget hcb
  let μlocal : ASDGeometry.VolumeMeasure G :=
    (μ.restrict (extChartAt (𝓡 4) q).source).restrict ((extChartAt (𝓡 4) q) ⁻¹' C)
  have hle : μlocal ≤ μ := Measure.restrict_le_self.trans Measure.restrict_le_self
  have htargetLocal : Tendsto (fun N => eLpNorm (curvatureCoefficients E J g
      (ASDClosedGraph.selfDualPart E g (actualWeakCurvature E (a N).val.val
        (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
          (a N).val.val) Fref))) 2 μlocal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htargetGlobal
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hle)
  exact originalASD_of_curvature_and_target_limits E J g μlocal
    (fun N => actualWeakCurvature E (a N).val.val
      (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (a N).val.val) Fref)
    (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) hlimit htargetLocal

end KnotHolonomy.ContractRevision20261020.NativeOriginalLocalCurvature
