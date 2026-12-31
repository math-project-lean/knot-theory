import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalDifferenceRowsTransportTheirActualHighCoreGraph
universe u

def ExpectedWholeB2268 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let m := S.order;
  let φ := S.weight;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Tan := TangentSpace (𝓡 4) (M := M);
  let X := ASDLinearization.SourceSpace μ m;
  let Y := ASDLinearization.TargetSpace μ m;
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 m;
  let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D m φ;
  let var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ;
  let cod := ASDLinearization.negativeCodifferentialAction E J g S.reference D;
  let dv := ASDLinearization.covariantAction E J g S.reference D;
  let Sob := fun p => ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D p (m-1);
  let Phys := fun (p : ℕ) (u : Sob p) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D p (m-1) φ u a;
  ∀ (a b : Tensor 1) (P : Submodule ℝ X) (Q : Submodule ℝ Y) (C : P →L[ℝ] Q),
    (P : Set X) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (Q : Set Y) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    (∀ (v : Core) (x : P), x.val = jet v →
      ∃ (u₀ : Sob 0) (u₂ : Sob 2) (r₀ : Tensor 0) (F : ASDClosedGraph.TwoForm E),
        ((C x : Q) : Y) = WithLp.toLp 2 (u₀.val,u₂.val) ∧
        Phys 0 u₀ r₀ ∧ Phys 2 u₂ (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
        (∀ᵐ q ∂μ, ∀ s : E.Fiber q,
          ASDAdjoint.AdjointFiber.toEnd _ (r₀ q (fun i => Fin.elim0 i)) s =
            cod b (var v) q s - cod a (var v) q s) ∧
        (∀ᵐ q ∂μ, ∀ (e f : Tan q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (F q ![e,f]) s =
            (dv b (var v) q e f s - dv b (var v) q f e s) -
            (dv a (var v) q e f s - dv a (var v) q f e s))) →
    ∀ z : X × Y, z ∈ CG b ↔
      ∃ (x : P) (y : Q), ((x : X), (y : Y)) ∈ CG a ∧
        z = ((x : X), ((y + C x : Q) : Y))


open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open private nativeSelfDualLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

set_option linter.style.haveILetI false in
/-- A signed linear combination in the same completed Sobolev carrier and physical zero slot. -/
private theorem physicalRows_add_smul
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p : ℕ) (t : ℝ) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let Sob := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (S.order - 1)
    let Phys := ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p (S.order - 1) S.weight
    ∀ (u w : Sob) (r s : ASDAdjoint.CovariantTensor S.bundle p),
      Phys u r → Phys w s →
      ∃ U : Sob, U.val = u.val + t • w.val ∧ Phys U (r + t • s) := by
  intro G
  let E := S.bundle
  let g := S.metricData.metric
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro Sob Phys u w r s hu hw
  let N := originalNativeSobolevSubmodule S p (S.order - 1)
  have hN := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p (S.order - 1)
  have huN : u.val ∈ (N : Set _) := by
    rw [hN]
    exact u.property
  have hwN : w.val ∈ (N : Set _) := by
    rw [hN]
    exact w.property
  let U : Sob := ⟨u.val + t • w.val, by
    exact Eq.mp (congrArg (fun T : Set (ASDDomains.JetSpace S.measure p (S.order - 1)) =>
      u.val + t • w.val ∈ T) hN) (N.add_mem huN (N.smul_mem t hwN))⟩
  refine ⟨U, rfl, ?_⟩
  let W := CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    (V := ASDAdjoint.Fiber E) ASDDomains.coefficientBasis (p := p) (fun _ => 1)
  have hRead (v : ASDAdjoint.CovariantTensor E p) (q : ASDGeometry.Complement G) :
      W v q =
        originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q
          ASDDomains.coefficientBasis (v q) := by
    simp only [W, CovariantWeakSobolev.weightedTensor, originalTensorReadout_full_value, one_mul]
  change (fun q => W r q) =ᵐ[μ] (fun q => S.weight q • (u.val 0) q) at hu
  change (fun q => W s q) =ᵐ[μ] (fun q => S.weight q • (w.val 0) q) at hw
  change (fun q => W (r + t • s) q) =ᵐ[μ] (fun q => S.weight q • (U.val 0) q)
  filter_upwards [hu, hw, Lp.coeFn_add (u.val 0) (t • w.val 0), Lp.coeFn_smul t (w.val 0)]
    with q huq hwq hadd hsmul
  change W r q = S.weight q • (u.val 0) q at huq
  change W s q = S.weight q • (w.val 0) q at hwq
  change (u.val 0 + t • w.val 0) q = (u.val 0) q + (t • w.val 0) q at hadd
  change (t • w.val 0) q = t • (w.val 0) q at hsmul
  change W (r + t • s) q = S.weight q • ((u.val 0 + t • w.val 0) q)
  calc
    W (r + t • s) q = W r q + t • W s q := by
      simp only [hRead, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    _ = S.weight q • ((u.val 0 + t • w.val 0) q) := by
      rw [huq, hwq, hadd, hsmul, smul_add, smul_comm t (S.weight q)]

/-- Evaluate the real-linear inclusion of the actual adjoint fiber. -/
private theorem adjointEvaluation_add_smul
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (t : ℝ) (R T : ASDAdjoint.AdjointFiber V) (s : V) :
    ASDAdjoint.AdjointFiber.toEnd V (R + t • T) s =
      ASDAdjoint.AdjointFiber.toEnd V R s + (t : ℂ) • ASDAdjoint.AdjointFiber.toEnd V T s := by
  change ASDAdjoint.AdjointFiber.endInclusion V (R + t • T) s =
    ASDAdjoint.AdjointFiber.endInclusion V R s + (t : ℂ) • ASDAdjoint.AdjointFiber.endInclusion V T s
  rw [map_add, map_smul]
  rfl

set_option linter.style.haveILetI false in
/-- The same physical difference acts by addition and subtraction on the literal high core graph. -/
theorem the_original_asd_physical_difference_rows_transport_their_actual_high_core_graph :
    ExpectedWholeB2268.{u} := by
  intro K disk ν omega S
  dsimp only
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let μ := S.measure
  let m := S.order
  let φ := S.weight
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace M := borel M
  let Tensor := ASDAdjoint.CovariantTensor E
  let Tan := TangentSpace (𝓡 4) (M := M)
  let X := ASDLinearization.SourceSpace μ m
  let Y := ASDLinearization.TargetSpace μ m
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D m
  let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D m φ
  let var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D m φ
  let cod := ASDLinearization.negativeCodifferentialAction E J g S.reference D
  let dv := ASDLinearization.covariantAction E J g S.reference D
  let sd := ASDClosedGraph.selfDualPart E g
  intro a b P Q C hP hQ hDifference
  have move (f h : Tensor 1) (t : ℝ) (x : P) (y : Y)
      (hy : ((x : X), y) ∈ CG f)
      (hCod : ∀ (v : Core) (q : M) (s : E.Fiber q),
        t • (cod b (var v) q s - cod a (var v) q s) =
          cod h (var v) q s - cod f (var v) q s)
      (hDeriv : ∀ (v : Core) (q : M) (e w : Tan q) (s : E.Fiber q),
        t • ((dv b (var v) q e w s - dv b (var v) q w e s) -
          (dv a (var v) q e w s - dv a (var v) q w e s)) =
          (dv h (var v) q e w s - dv h (var v) q w e s) -
            (dv f (var v) q e w s - dv f (var v) q w e s)) :
      ((x : X), y + t • (((C x : Q) : Y))) ∈ CG h := by
    obtain ⟨v, u0, u2, r0, r2, F, hx, hyValue, hyTarget, hp0, hp2, hExterior, hTrace, hSD⟩ := hy
    obtain ⟨d0, d2, dr0, dF, hValue, hd0, hd2, hdTrace, hdExterior⟩ := hDifference v x hx
    obtain ⟨w0, hw0, hw0Phys⟩ := physicalRows_add_smul S 0 t u0 d0 r0 dr0 hp0 hd0
    let dr2 : Tensor 2 := fun q => (sd dF q).toContinuousMultilinearMap
    obtain ⟨w2, hw2, hw2Phys⟩ := physicalRows_add_smul S 2 t u2 d2 r2 dr2 hp2 hd2
    refine ⟨v, w0, w2, r0 + t • dr0, r2 + t • dr2, F + t • dF, hx, ?_, ?_,
      hw0Phys, hw2Phys, ?_, ?_, ?_⟩
    · change y = WithLp.toLp 2 (u0.val, u2.val) at hyValue
      change y + t • (((C x : Q) : Y)) = WithLp.toLp 2 (w0.val, w2.val)
      rw [hyValue, hValue, hw0, hw2, ← WithLp.toLp_smul, ← WithLp.toLp_add]
      rfl
    · have hyQ : y ∈ (Q : Set Y) := by rwa [hQ]
      have hzQ : y + t • (((C x : Q) : Y)) ∈ (Q : Set Y) :=
        Q.add_mem hyQ (Q.smul_mem t (C x).property)
      simpa only [hQ] using hzQ
    · unfold ASDLinearization.ExteriorDerivativeRepresents at hExterior ⊢
      filter_upwards [hExterior, hdExterior] with q hFq hdFq
      intro e w s
      change ASDAdjoint.AdjointFiber.toEnd _ (F q ![e,w] + t • dF q ![e,w]) s =
        dv h (var v) q e w s - dv h (var v) q w e s
      calc
        _ = ASDAdjoint.AdjointFiber.toEnd _ (F q ![e,w]) s +
            t • ASDAdjoint.AdjointFiber.toEnd _ (dF q ![e,w]) s := by
          refine (adjointEvaluation_add_smul t (F q ![e,w]) (dF q ![e,w]) s).trans ?_
          exact congrArg (fun z => ASDAdjoint.AdjointFiber.toEnd _ (F q ![e,w]) s + z)
            (IsScalarTower.algebraMap_smul ℂ t _)
        _ = (dv f (var v) q e w s - dv f (var v) q w e s) +
            t • ((dv b (var v) q e w s - dv b (var v) q w e s) -
              (dv a (var v) q e w s - dv a (var v) q w e s)) := by
          rw [hFq e w s, hdFq e w s]
        _ = _ := by rw [hDeriv v q e w s]; abel
    · filter_upwards [hTrace, hdTrace] with q hrq hdq
      intro s
      change ASDAdjoint.AdjointFiber.toEnd _
          (r0 q (fun i => Fin.elim0 i) + t • dr0 q (fun i => Fin.elim0 i)) s =
        cod h (var v) q s
      calc
        _ = ASDAdjoint.AdjointFiber.toEnd _ (r0 q (fun i => Fin.elim0 i)) s +
            t • ASDAdjoint.AdjointFiber.toEnd _ (dr0 q (fun i => Fin.elim0 i)) s := by
          refine (adjointEvaluation_add_smul t (r0 q (fun i => Fin.elim0 i))
            (dr0 q (fun i => Fin.elim0 i)) s).trans ?_
          exact congrArg (fun z => ASDAdjoint.AdjointFiber.toEnd _ (r0 q (fun i => Fin.elim0 i)) s + z)
            (IsScalarTower.algebraMap_smul ℂ t _)
        _ = cod f (var v) q s + t • (cod b (var v) q s - cod a (var v) q s) := by
          rw [hrq s, hdq s]
        _ = _ := by rw [hCod v q s]; abel
    · filter_upwards [hSD] with q hq
      let L := nativeSelfDualLinear G g q (ASDAdjoint.Fiber E q)
      change r2 q + t • (L (dF q)).toContinuousMultilinearMap =
        (L (F q + t • dF q)).toContinuousMultilinearMap
      rw [map_add, map_smul, ContinuousAlternatingMap.toContinuousMultilinearMap_add,
        ContinuousAlternatingMap.toContinuousMultilinearMap_smul]
      exact congrArg (fun r => r + t • (L (dF q)).toContinuousMultilinearMap) hq
  intro z
  constructor
  · intro hz
    have rows := hz
    obtain ⟨v, _, _, _, _, _, hx, _, hy, _, _, _, _, _⟩ := rows
    have hxP : z.1 ∈ (P : Set X) := by
      rw [hP, hx]
      exact subset_closure (mem_range_self v)
    have hyQ : z.2 ∈ (Q : Set Y) := by rwa [hQ]
    let x : P := ⟨z.1, hxP⟩
    let y : Q := ⟨z.2, hyQ⟩
    have hBack := move b a (-1) x z.2 hz
      (fun _ _ _ => by rw [neg_one_smul, neg_sub])
      (fun _ _ _ _ _ => by rw [neg_one_smul, neg_sub])
    refine ⟨x, y - C x, ?_, ?_⟩
    · rw [neg_one_smul, ← sub_eq_add_neg] at hBack
      simpa only [x, y, Submodule.coe_sub] using hBack
    · rw [sub_add_cancel]
  · rintro ⟨x, y, hy, rfl⟩
    have hForward := move a b 1 x (y : Y) hy
      (fun _ _ _ => one_smul ℝ _) (fun _ _ _ _ _ => one_smul ℝ _)
    simpa only [one_smul, Submodule.coe_add] using hForward

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalDifferenceRowsTransportTheirActualHighCoreGraph
