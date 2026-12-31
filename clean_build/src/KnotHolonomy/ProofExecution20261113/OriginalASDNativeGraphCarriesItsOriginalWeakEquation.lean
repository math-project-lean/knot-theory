import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators ENNReal Pointwise
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeGraphCarriesItsOriginalWeakEquation

universe u

open private curvature_unique from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private hodgeProjectionAt hodgeProjectionAt_value alternateForm alternateTensorCLM
  alternateTensor_value swap_pair_value pair_vector multilinear_finite from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open private alternating_swap from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private def alternatingPair {U W : Type*}
    [AddCommMonoid U] [Module ℝ U] [TopologicalSpace U]
    [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W]
    (c : U [×2]→L[ℝ] W) (h : ∀ v : U, c ![v,v] = 0) : U [⋀^Fin 2]→L[ℝ] W := by
  refine ⟨c, ?_⟩
  intro v i j he hij
  have h01 : v 0 = v 1 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact he
    · exact he.symm
    · exact (hij rfl).elim
  rw [← pair_vector v, ← h01]
  exact h _

private theorem alternateForm_of_alternating {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : U [⋀^Fin 2]→L[ℝ] W) :
    alternateForm F.toContinuousMultilinearMap = F := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [← pair_vector v]
  change alternateTensorCLM F.toContinuousMultilinearMap ![v 0,v 1] = _
  rw [alternateTensor_value, swap_pair_value]
  change (1/2 : ℝ) • (F ![v 0,v 1] - F ![v 1,v 0]) = F ![v 0,v 1]
  rw [alternating_swap F (v 0) (v 1), sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- The actual closed native graph gives the weak ASD equation on the same configuration. -/
theorem the_same_original_native_graph_solution_satisfies_its_weak_equation :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → ∀ a : S.Solution,
      ASDClosedGraph.WeakASD S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order (fun _ => 1) a.val := by
  classical
  intro K disk ν omega S hGeom solution
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let m := S.order
  let k := m-2
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let T := TangentSpace (𝓡 4) (M := P)
  let Tensor := ASDAdjoint.CovariantTensor E
  let Form := ASDClosedGraph.TwoForm E
  let Core1 := ASDClosedGraph.ConnectionCore E J S.atlas g μ S.reference Dref m
  let Core2 := ASDClosedGraph.EquationCore E J S.atlas g μ S.reference Dref m
  let Eqn := ASDClosedGraph.EquationSpace E J S.atlas g μ S.reference Dref m
  let coreGraph := ASDClosedGraph.CoreGraph E J S.atlas g μ S.reference Dref m (fun _ => 1)
  let jet2 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 k
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref
  let Y := ↥(X 2 k)
  have hX (p j : ℕ) : (X p j : Set (ASDDomains.JetSpace μ p j)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p j :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref p j
  let intoX (x : S.Configuration) : X 1 (m-1) := ⟨x.val, by
    rw [show x.val ∈ X 1 (m-1) ↔ x.val ∈ (X 1 (m-1) : Set _) from Iff.rfl, hX]
    exact x.property⟩
  have hIntoX : Continuous intoX := continuous_subtype_val.subtype_mk _
  obtain ⟨D, Alt, B, _, _, _, _, _, hInc, _, _, hIncCore, hIncWeak⟩ :=
    OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures.the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment
      S hGeom X hX
  let inc (x : X 1 (m-1)) : Y := Alt (D x) + B x x
  obtain ⟨Fref, hFref, _, hCartan⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  let full (Q : Form) : Form := fun q => Fref q + Q q
  let asTensor (Q : Form) : Tensor 2 := fun q => (Q q).toContinuousMultilinearMap
  let selfDualTensor (F : Form) : Tensor 2 := asTensor (ASDClosedGraph.selfDualPart E g F)
  let coef (c : Tensor 2) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) c
  let readAt (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ad g q b
  have hCoef (c : Tensor 2) (q : P) : coef c q = readAt q (c q) :=
    unweighted_tensor_readout b g c q
  have hAction (a : Tensor 1) (c : Tensor 2) (Q : Form) (hQ : asTensor Q = c)
      (q : P) (v w : T q) (s : E.Fiber q) (d : ASDAdjoint.Fiber E q)
      (h : c q ![v,w] = d + originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w])) :
      ASDAdjoint.AdjointFiber.toEnd _ (full Q q ![v,w]) s =
        ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
        ASDAdjoint.AdjointFiber.toEnd _ d s +
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![w]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![w])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) := by
    have hEndAdd (r t : ASDAdjoint.Fiber E q) :
        ASDAdjoint.AdjointFiber.toEnd _ (r+t) s =
          ASDAdjoint.AdjointFiber.toEnd _ r s + ASDAdjoint.AdjointFiber.toEnd _ t s := rfl
    change ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w] + asTensor Q q ![v,w]) s = _
    rw [hQ, h, hEndAdd, hEndAdd, original_adjoint_commutator_toEnd_apply]
    abel

  obtain ⟨a, da, c, ha, _, hWeak, hc, hDiag, hIncRead⟩ := hIncWeak (intoX solution.val)
  let Q : Form := fun q => alternatingPair (c q) (hDiag q)
  have hWeakId : ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref (full Q) := by
    change ∀ᵐ q ∂μ, ∀ (v w : T q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (full Q q ![v,w]) s =
        ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (da q ![v,w] - da q ![w,v]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![w]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![w])
          (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s)
    filter_upwards [hIncRead] with q hq
    intro v w s
    exact hAction a c Q rfl q v w s _ (hq v w)
  refine ⟨a, da, Fref, full Q, ?_, hWeak, hFref, hWeakId, ?_⟩
  · have hLiteral : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1)
        (fun _ => 1) solution.val a := by
      convert ha using 1
    exact hLiteral

  obtain ⟨y, hy, hGraph⟩ := solution.property
  have hClosure : (solution.val, y) ∈ closure coreGraph := hGraph
  obtain ⟨z, hCoreGraph, hz⟩ := mem_closure_iff_seq_limit.mp hClosure
  have hRows (n : ℕ) : ∃ (aₙ : Core1) (bₙ : Core2) (Fₙ : Form),
      (z n).1.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (m-1) aₙ ∧
      (z n).2.val = jet2 bₙ ∧
      ASDClosedGraph.CurvatureRepresents E
        (ASDClosedGraph.coreConnection E J S.atlas g μ S.reference Dref m (fun _ => 1) aₙ) Fₙ ∧
      ∀ q : P, bₙ.val.val q = (ASDClosedGraph.selfDualPart E g Fₙ q).toContinuousMultilinearMap := by
    obtain ⟨aₙ, bₙ, Fₙ, h1, h2, hF, hB⟩ := hCoreGraph n
    exact ⟨aₙ, bₙ, Fₙ, h1, h2, hF, fun q => by simpa only [inv_one, one_smul] using hB q⟩
  choose aₙ bₙ Fₙ hxₙ hyₙ hRepₙ hbₙ using hRows
  have hIncRows (n : ℕ) := hIncCore (aₙ n) (intoX (z n).1) (hxₙ n)
  choose cₙ hcₙ hIncₙ using hIncRows
  have hDiagₙ (n : ℕ) (q : P) (v : T q) : (cₙ n).val.val q ![v,v] = 0 := by
    rw [hIncₙ n q v v]
    simp only [sub_self, zero_add]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    change ASDAdjoint.AdjointFiber.toEnd _
      (originalAdjointCommutator (E.Fiber q) ((aₙ n).val.val q ![v]) ((aₙ n).val.val q ![v])) s = 0
    rw [original_adjoint_commutator_toEnd_apply, sub_self]
  let Qₙ (n : ℕ) : Form := fun q => alternatingPair ((cₙ n).val.val q) (hDiagₙ n q)
  have hFull (n : ℕ) : Fₙ n = full (Qₙ n) := by
    let Aₙ := ASDClosedGraph.coreConnection E J S.atlas g μ S.reference Dref m (fun _ => 1) (aₙ n)
    apply curvature_unique E Aₙ _ _ (hRepₙ n)
    intro V W s hV hW hs q
    have hConn : Aₙ = ASDAdjoint.addToConnection E Aref (aₙ n).val.val := by
      change ASDAdjoint.addToConnection E Aref (fun q => (1 : ℝ) • (aₙ n).val.val q) = _
      simp only [one_smul]
    rw [hConn, hCartan (aₙ n).val.val (aₙ n).val.property.1 V W s hV hW hs q]
    exact (hAction (aₙ n).val.val (cₙ n).val.val (Qₙ n) rfl q (V q) (W q) (s q) _
      (hIncₙ n q (V q) (W q))).symm

  let Array := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
  let proj : ASDDomains.JetSpace μ 2 k →L[ℝ] Lp Array 2 μ := PiLp.proj 2 _ (0 : Fin (k+1))
  let readY (x : Y) : Lp Array 2 μ := x.val.ofLp 0
  let readEq (x : Eqn) : Lp Array 2 μ := x.val.ofLp 0
  have hReadY : Continuous readY := proj.continuous.comp continuous_subtype_val
  have hReadEq : Continuous readEq := proj.continuous.comp continuous_subtype_val
  have hyZero : readEq y = 0 := by
    change proj y.val = 0
    rw [hy, map_zero]
  let f (n : ℕ) := readY (inc (intoX (z n).1))
  let fLimit := readY (inc (intoX solution.val))
  let e (n : ℕ) := readEq (z n).2
  have hf : Tendsto f atTop (𝓝 fLimit) :=
    ((hReadY.comp (hInc.comp (hIntoX.comp continuous_fst))).tendsto (solution.val,y)).comp hz
  have he : Tendsto e atTop (𝓝 (0 : Lp Array 2 μ)) := by
    rw [← hyZero]
    exact ((hReadEq.comp continuous_snd).tendsto (solution.val,y)).comp hz
  have hCoreRead (d : Core2) : (fun q => (jet2 d).ofLp 0 q) =ᵐ[μ] coef d.val.val := by
    filter_upwards [(d.val.property.2 (0 : Fin (k+1))).coeFn_toLp] with q hq
    refine hq.trans ?_
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) d.val.val 0 q = coef d.val.val q
    simp only [coef, CovariantSobolev.weightedJet, CovariantWeakSobolev.weightedTensor,
      CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet, FiberBundle.extend_apply_self]
    rfl
  have hfCore (n : ℕ) : (fun q => f n q) =ᵐ[μ] coef (asTensor (Qₙ n)) := by
    change (fun q => (inc (intoX (z n).1)).val.ofLp 0 q) =ᵐ[μ] coef (cₙ n).val.val
    rw [hcₙ n]
    exact hCoreRead (cₙ n)
  have heCore (n : ℕ) : (fun q => e n q) =ᵐ[μ] coef (selfDualTensor (full (Qₙ n))) := by
    change (fun q => (z n).2.val.ofLp 0 q) =ᵐ[μ] _
    rw [hyₙ n]
    refine (hCoreRead (bₙ n)).trans (Filter.Eventually.of_forall ?_)
    have hTensor : (bₙ n).val.val = selfDualTensor (full (Qₙ n)) := by
      funext q
      rw [hbₙ n q, hFull n]
    intro q
    rw [hTensor]
  have hfLimit : coef (asTensor Q) =ᵐ[μ] (fun q => fLimit q) := by
    change coef c =ᵐ[μ] (fun q => (1 : ℝ) • fLimit q) at hc
    change coef c =ᵐ[μ] (fun q => fLimit q)
    simpa only [one_smul] using hc
  obtain ⟨s, hs, hfPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨t, ht, hePoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (he.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hfPoint, hePoint, ae_all_iff.mpr hfCore, ae_all_iff.mpr heCore, hfLimit,
    Lp.coeFn_zero (E := Array) (p := 2) (μ := μ)]
    with q hfq heq hfqCore heqCore hfqLimit hzero
  let _ : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  let _ : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (FiniteDimensional ℝ (Model 4))
  let _ := multilinear_finite (TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) 2
  let recover := pointTensorOfReadout E J g q 2
  let project := hodgeProjectionAt (V := ASDAdjoint.Fiber E q) g q
  let out (v : Array) := readAt q (project ((Fref q).toContinuousMultilinearMap + recover v))
  have hCont : Continuous out :=
    (readAt q).continuous_of_finiteDimensional.comp
      (project.continuous.comp (continuous_const.add recover.toLinearMap.continuous_of_finiteDimensional))
  have hOut (R : Form) : out (coef (asTensor R) q) = coef (selfDualTensor (full R)) q := by
    have hRecover : recover (readAt q ((R q).toContinuousMultilinearMap)) =
        (R q).toContinuousMultilinearMap :=
      pointTensor_readout E J g q 2 _
    change readAt q (hodgeProjectionAt g q ((Fref q).toContinuousMultilinearMap +
        recover (coef (asTensor R) q))) = _
    rw [hCoef]
    change readAt q (hodgeProjectionAt g q ((Fref q).toContinuousMultilinearMap +
        recover (readAt q ((R q).toContinuousMultilinearMap)))) = _
    rw [hRecover, ← ContinuousAlternatingMap.toContinuousMultilinearMap_add, hodgeProjectionAt_value,
      alternateForm_of_alternating, hCoef]
    rfl
  have hIncLimit : Tendsto (fun n => coef (asTensor (Qₙ (s (t n)))) q) atTop
      (𝓝 (coef (asTensor Q) q)) := by
    rw [hfqLimit]
    exact (hfq.comp ht.tendsto_atTop).congr (fun n => hfqCore (s (t n)))
  have hSDLimit : Tendsto (fun n => coef (selfDualTensor (full (Qₙ (s (t n))))) q) atTop
      (𝓝 (coef (selfDualTensor (full Q)) q)) := by
    have hApplied : Tendsto (fun n => out (coef (asTensor (Qₙ (s (t n)))) q)) atTop
        (𝓝 (out (coef (asTensor Q) q))) := (hCont.tendsto _).comp hIncLimit
    simpa only [hOut] using hApplied
  have hSDZero : Tendsto (fun n => coef (selfDualTensor (full (Qₙ (s (t n))))) q) atTop
      (𝓝 0) := by
    have hzero' : (0 : Lp Array 2 μ) q = (0 : Array) := hzero
    have h := heq.congr (fun n => heqCore (s (t n)))
    exact hzero' ▸ h
  have hZeroRead := tendsto_nhds_unique hSDLimit hSDZero
  have hTensorZero := congrArg recover hZeroRead
  rw [hCoef, map_zero] at hTensorZero
  change pointTensorOfReadout E J g q 2 (readAt q (selfDualTensor (full Q) q)) = 0 at hTensorZero
  rw [pointTensor_readout] at hTensorZero
  apply ContinuousAlternatingMap.ext
  intro v
  exact DFunLike.congr_fun hTensorZero v

#print axioms the_same_original_native_graph_solution_satisfies_its_weak_equation

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeGraphCarriesItsOriginalWeakEquation

