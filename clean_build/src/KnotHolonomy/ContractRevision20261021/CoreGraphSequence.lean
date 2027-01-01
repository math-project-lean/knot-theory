import KnotHolonomy.ContractRevision20261021.ASDClosedGraph
import KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The defining original nonlinear graph closure supplies an actual sequence
of its original smooth core pairs. Its curvature witnesses represent the same
native connections, and each is identified with the polynomial using one fixed
genuine Fref. The target convergence is the literal original zero-jet L2
convergence, before any analytic estimate on the connection differences. -/

/-!
E21 UNVERIFIED SOURCE. This module migrates exactly the original zero-order
identity, component convergence, zero-target convergence, shared graph
sequence and same-reference-curvature identity. Every global vector norm is
on the NEW carrier. The one sequence retains the SAME actual curvature at
each stage. The later old polynomial-global-norm theorem is not reused here.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

local instance nativeOriginalCoreSequenceMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)


/-- The actual physical tensor expressed in the NEW metric Borel frames. -/
def nativeTensorCoefficient {p : ℕ} (a : ASDAdjoint.CovariantTensor E p) :
    ASDGeometry.Complement G → EuclideanSpace ℝ
      ((Fin p → Fin 4) × Fin coefficientDimension) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    AdjointModel g coefficientBasis (fun _ => 1) a

/-- Zeroth original jets evaluate the actual tensor itself. This is an
identity of the fixed coefficient functions, with no regularity hypothesis. -/
theorem nativeWeightedJet_order_zero {p : ℕ} (a : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet AdjointModel g Dref.val coefficientBasis (fun _ => 1) a 0 =
      nativeTensorCoefficient E J g a := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  funext q
  apply PiLp.ext
  intro index
  simp only [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet, jetAt, iteratedCovariantJet, FiberBundle.extend_apply_self]
  rfl

/-- Convergence in the original full-jet carrier implies L2 convergence of
each literal original jet coefficient, to the representative of that same
coordinate Lp class. -/
theorem originalCoreJet_coefficient_tendsto (p k : ℕ)
    (a : ℕ → OrbifoldCore E J atlas g μ Aref.val.val Dref p k)
    (v : JetSpace (G := G) μ p k)
    (h : Tendsto (fun N => jetMap E J atlas g μ Aref.val.val Dref p k (a N))
      atTop (𝓝 v)) (j : Fin (k+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    Tendsto (fun N => eLpNorm
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet AdjointModel g Dref.val coefficientBasis (fun _ => 1)
        (a N).val.val j.val - (v j : ASDGeometry.Complement G → _)) 2 μ)
      atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hj := ((PiLp.continuous_apply 2 _ j).tendsto v).comp h
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun N => jetMap E J atlas g μ Aref.val.val Dref p k (a N) j) (v j)).mp hj
  apply hl.congr
  intro N
  apply eLpNorm_congr_ae
  exact ((a N).val.property.2 j).coeFn_toLp.sub Filter.EventuallyEq.rfl

/-- The original target's convergence to the zero full-jet class forces
its exact physical coefficient to tend to zero in the original global L2. -/
theorem originalCore_zero_target_tendsto (p k : ℕ)
    (b : ℕ → OrbifoldCore E J atlas g μ Aref.val.val Dref p k)
    (h : Tendsto (fun N => jetMap E J atlas g μ Aref.val.val Dref p k (b N))
      atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm (nativeTensorCoefficient E J g (b N).val.val)
      2 μ) atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hc := originalCoreJet_coefficient_tendsto E J atlas g μ Aref Dref p k b 0 h 0
  apply hc.congr
  intro N
  have hcoeff := nativeWeightedJet_order_zero E J g Aref Dref (b N).val.val
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_zero (E := JetValue (n := 4) (r := coefficientDimension) p 0)
    (p := (2 : ℝ≥0∞)) (μ := μ)] with q hq
  change KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet AdjointModel g Dref.val coefficientBasis (fun _ => 1) (b N).val.val 0 q -
    (0 : Lp (JetValue (n := 4) (r := coefficientDimension) p 0) 2 μ) q = _
  exact (congrArg₂ (fun x y => x-y) (congrFun hcoeff q) hq).trans (sub_zero _)

variable (m : ℕ)

/-- No separate nonempty-core assumption is used. The sequence and every
genuine native curvature witness come directly from this original solution. -/
theorem originalCoreGraph_sequence
    (u : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ∃ (a : ℕ → KnotHolonomy.ContractRevision20261021.ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m)
      (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDClosedGraph.EquationCore E J atlas g μ Aref Dref m)
      (F : ℕ → KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E),
      (∀ N, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.CurvatureRepresents E
        (addToConnection E Aref.val.val (a N).val.val) (F N)) ∧
      (∀ N q, (b N).val.val q = (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart E g (F N) q).toContinuousMultilinearMap) ∧
      Tendsto (fun N => jetMap E J atlas g μ Aref.val.val Dref 1 (m-1) (a N))
        atTop (𝓝 u.val.val) ∧
      Tendsto (fun N => jetMap E J atlas g μ Aref.val.val Dref 2 (m-2) (b N))
        atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  rcases u.property with ⟨v,hv,hu⟩
  obtain ⟨s,hs,hconv⟩ := mem_closure_iff_seq_limit.mp hu
  have hcore : ∀ N, ∃ (a : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m)
      (b : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.EquationCore E J atlas g μ Aref Dref m)
      (F : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E),
      (s N).1.val = jetMap E J atlas g μ Aref.val.val Dref 1 (m-1) a ∧
      (s N).2.val = jetMap E J atlas g μ Aref.val.val Dref 2 (m-2) b ∧
      KnotHolonomy.ContractRevision20261021.ASDClosedGraph.CurvatureRepresents E
        (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.coreConnection E J atlas g μ Aref Dref m (fun _ => 1) a) F ∧
      ∀ q, b.val.val q = (1 : ℝ)⁻¹ •
        (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap := hs
  choose a b F ha hb hF htarget using hcore
  refine ⟨a,b,F,?_,?_,?_,?_⟩
  · intro N
    have hn := hF N
    change KnotHolonomy.ContractRevision20261021.ASDClosedGraph.CurvatureRepresents E
      (addToConnection E Aref.val.val (fun q => (1 : ℝ) • (a N).val.val q)) (F N) at hn
    have hone : (fun q => (1 : ℝ) • (a N).val.val q) = (a N).val.val := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      change (1 : ℝ) • (a N).val.val q v = (a N).val.val q v
      exact one_smul ℝ _
    rw [hone] at hn
    exact hn
  · intro N q
    refine (htarget N q).trans ?_
    apply ContinuousMultilinearMap.ext
    intro v
    change (1 : ℝ)⁻¹ • (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart E g (F N) q) v =
      (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart E g (F N) q) v
    rw [inv_one]
    exact one_smul ℝ _
  · have hc := (continuous_subtype_val.tendsto u.val).comp
      ((continuous_fst.tendsto (u.val,v)).comp hconv)
    exact hc.congr ha
  · have hc := (continuous_subtype_val.tendsto v).comp
      ((continuous_snd.tendsto (u.val,v)).comp hconv)
    rw [hv] at hc
    exact hc.congr hb

/-- The curvature witnesses from the actual original graph all use one
fixed genuine reference curvature. No independent choices of physical F are
introduced by its linear and nonlinear terms. -/
theorem originalCoreGraph_sequence_same_reference
    (u : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (Fref : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E)
    (hFref : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∃ (a : ℕ → KnotHolonomy.ContractRevision20261021.ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m)
      (b : ℕ → KnotHolonomy.ContractRevision20261021.ASDClosedGraph.EquationCore E J atlas g μ Aref Dref m),
      (∀ N, KnotHolonomy.ContractRevision20261021.ASDClosedGraph.CurvatureRepresents E
        (addToConnection E Aref.val.val (a N).val.val)
        (actualWeakCurvature E (a N).val.val
          (actualFirstJetTensor AdjointModel g Dref.val coefficientBasis (a N).val.val) Fref)) ∧
      (∀ N q, (b N).val.val q = (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.selfDualPart E g
        (actualWeakCurvature E (a N).val.val
          (actualFirstJetTensor AdjointModel g Dref.val coefficientBasis (a N).val.val) Fref)
          q).toContinuousMultilinearMap) ∧
      Tendsto (fun N => jetMap E J atlas g μ Aref.val.val Dref 1 (m-1) (a N))
        atTop (𝓝 u.val.val) ∧
      Tendsto (fun N => jetMap E J atlas g μ Aref.val.val Dref 2 (m-2) (b N))
        atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  obtain ⟨a,b,F,hF,htarget,hca,hcb⟩ :=
    originalCoreGraph_sequence E J atlas g μ Aref Dref m u
  have heq : ∀ N, F N = actualWeakCurvature E (a N).val.val
      (actualFirstJetTensor AdjointModel g Dref.val coefficientBasis (a N).val.val) Fref :=
    fun N => smoothCurvature_eq_actualWeakCurvature E J Aref Dref g (a N).val.val
      (a N).val.property.1 Fref (F N) hFref (hF N)
  refine ⟨a,b,?_,?_,hca,hcb⟩
  · intro N
    rw [← heq N]
    exact hF N
  · intro N q
    rw [← heq N]
    exact htarget N q


#print axioms nativeWeightedJet_order_zero
#print axioms originalCoreJet_coefficient_tendsto
#print axioms originalCore_zero_target_tendsto
#print axioms originalCoreGraph_sequence
#print axioms originalCoreGraph_sequence_same_reference
end KnotHolonomy.ContractRevision20261021.CoreGraphSequence
