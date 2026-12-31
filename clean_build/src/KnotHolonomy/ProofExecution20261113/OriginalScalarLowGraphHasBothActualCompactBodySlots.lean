import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactsHaveTheirActualFiniteVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegionsReadTheSameLowerScalarJetsCompactly
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products
import KnotHolonomy.ProofExecution20261113.OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualBodyBorel100Main
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)
namespace KnotHolonomy.ProofExecution20261113.OriginalScalarLowGraphHasBothActualCompactBodySlots
universe u

open OriginalASDCompletedCompactsHaveTheirActualFiniteVolume
open OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph
open OriginalASDCompactRegionsReadTheSameLowerScalarJetsCompactly
open OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets

def ExpectedBothCompactScalarSlotsOnEveryAmbientCompact : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  S.GeometryConditions →
  let μ := S.measure;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let JC := fun j : ℕ =>
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j;
  ∀ X : Submodule ℝ (Jet 2), (X : Set (Jet 2)) = Native 2 →
  ∀ A : Set (Completion.Ambient disk), IsCompact A →
  let V := (fun p : P => p.val) ⁻¹' A;
  ∃ Jc : (j : Fin 2) → X →L[ℝ] Lp (JC j.val) 2 μ,
    (∀ j, IsCompactOperator (Jc j)) ∧
    ∀ (j : Fin 2) (x : X), (fun p => Jc j x p) =ᵐ[μ]
      V.indicator (fun p => x.val.ofLp ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ p)

theorem both_lower_scalar_slots_restrict_compactly_to_every_actual_ambient_compact :
    ExpectedBothCompactScalarSlotsOnEveryAmbientCompact.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref hS μ Native Jet JC X hX A hA V
  letI : BorelSpace P := ⟨rfl⟩
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  letI : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hclosedV : @IsClosed P _ V := hA.isClosed.preimage continuous_subtype_val
  have hV : MeasurableSet V := hclosedV.measurableSet
  have hfin : μ V < ⊤ :=
    (the_original_asd_completed_compacts_have_their_actual_finite_volume S hS).2 A hA
  have hm : MemLp (V.indicator (fun _ => (1 : ℝ))) 4 μ :=
    memLp_indicator_const 4 hV 1 (Or.inr hfin.ne)
  let a := hm.toLp (V.indicator (fun _ => (1 : ℝ)))
  let W := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 2
  let enc : X ≃ₜ W := Homeomorph.setCongr hX
  -- Read the unscaled coefficient in the *same* jet carrier.  No geometry for S₁ is used.
  let S₁ : ASDSetup.Raw.{u} disk ν omega := {S with weight := fun _ => 1}
  obtain ⟨_,Phys,_,hlin,_,hPhys⟩ :=
    the_actual_weighted_scalar_completions_have_one_linear_physical_representative_choice S₁
  obtain ⟨reads,hread,hloc⟩ :=
    original_local_compact_sets_give_compact_reads_of_the_same_two_lower_scalar_jets
      S hS (fun _ => 1) (fun _ => one_ne_zero) X enc (fun x => Phys (x.val.ofLp 0))
      (fun x => hPhys 2 (enc x)) (fun x y r => hlin (x.val.ofLp 0) (y.val.ofLp 0) r)
  let D := CompactExhaustion.choice P
  have hD (n : ℕ) : MeasurableSet (D n) := (D.isCompact n).isClosed.measurableSet
  have slot (j : Fin 2) :
      ∃ T : X →L[ℝ] Lp (JC j.val) 2 μ, IsCompactOperator T ∧
        ∀ x : X, (fun p => T x p) =ᵐ[μ]
          V.indicator (fun p => x.val.ofLp ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ p) := by
    obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS 0 j.val
    have hb (x : X) : eLpNorm (reads j x) 4 μ ≤ C * ENNReal.ofReal ‖x‖ := by
      rw [hread]
      exact hCb 2 (by omega) (enc x)
    obtain ⟨J₄,h₄,_⟩ :=
      original_L2_clm_with_global_L4_bound_has_same_value_L4_clm μ (reads j) C hC hb
    have hl (n : ℕ) : ∃ L : X →L[ℝ] Lp (JC j.val) 2 μ,
        IsCompactOperator L ∧ ∀ x : X, (fun p => L x p) =ᵐ[μ]
          (D n).indicator (fun p => reads j x p) := by
      obtain ⟨L,hL,hval⟩ := hloc (D n) (D.isCompact n) (D n) (hD n) Subset.rfl
      exact ⟨L j,hL j,hval j⟩
    have h := the_original_fixed_L4_coefficient_compacts_the_same_localized_L2_and_L4_jet
      P μ X ℝ (JC j.val) (JC j.val) (fun n => D n) hD
      (fun _ _ hmn => D.subset hmn) D.exists_mem (reads j) J₄ (fun x => (h₄ x).symm) hl
      (ContinuousLinearMap.lsmul ℝ ℝ) a
    refine ⟨_,h.1,?_⟩
    intro x
    filter_upwards [h.2.1 x, hm.coeFn_toLp] with p hp ha
    refine hp.trans ?_
    change a p • reads j x p = _
    change a p = V.indicator (fun _ => (1 : ℝ)) p at ha
    rw [ha,hread]
    by_cases hmem : p ∈ V
    · rw [Set.indicator_of_mem hmem,Set.indicator_of_mem hmem,one_smul] <;> rfl
    · rw [Set.indicator_of_notMem hmem,Set.indicator_of_notMem hmem,zero_smul]
  choose T hT hvalue using slot
  exact ⟨T,hT,hvalue⟩

open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``both_lower_scalar_slots_restrict_compactly_to_every_actual_ambient_compact, [(``KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactsHaveTheirActualFiniteVolume.the_original_asd_completed_compacts_have_their_actual_finite_volume, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph.the_actual_weighted_scalar_completions_have_one_linear_physical_representative_choice, 5),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegionsReadTheSameLowerScalarJetsCompactly.original_local_compact_sets_give_compact_reads_of_the_same_two_lower_scalar_jets, 15),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.same_original_raw_actual_Sobolev_higher_jet_L4_bound, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_L2_clm_with_global_L4_bound_has_same_value_L4_clm, 13),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDLowerOrderTermsAreCompactOnTheSameLocalizedJets.the_original_fixed_L4_coefficient_compacts_the_same_localized_L2_and_L4_jet, 26)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3100 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3100 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3100_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3100 unexpected axioms {decl} {axs}"
    logInfo m!"B3100_STD3 {decl} {axs}"

#print axioms both_lower_scalar_slots_restrict_compactly_to_every_actual_ambient_compact
end KnotHolonomy.ProofExecution20261113.OriginalScalarLowGraphHasBothActualCompactBodySlots
