import KnotHolonomy.ProofExecution20261113.OriginalSplitCartanStabilizersKillTheWholeInteriorBody
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open Module
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private two_by_two_centralizer from KnotHolonomy.ProofExecution20261113.OriginalSplitCartanStabilizersKillTheWholeInteriorBody
open private smooth_test_through from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private originalFiberSmooth smoothOriginalSection_surjective_at from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private coefficient_readout zero_jet_is_coefficient from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private originalTensorReadout_bijective pointTensorOfReadout pointTensor_readout from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private smooth_smul_fun first_weight from KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace

namespace KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
universe u


private theorem closedRowOfThreeReads
    {P X Y Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    {μ : Measure P} {f : ℕ → Lp X 2 μ} {g : ℕ → Lp Y 2 μ} {h : ℕ → Lp Z 2 μ}
    {x : Lp X 2 μ} {y : Lp Y 2 μ} {z : Lp Z 2 μ}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) (hh : Tendsto h atTop (𝓝 z))
    (G : P → Submodule ℝ ((X × Y) × Z))
    (hrow : ∀ n, ∀ᵐ q ∂μ, ((f n q,g n q),h n q) ∈ G q) :
    ∀ᵐ q ∂μ, ((x q,y q),z q) ∈ G q := by
  obtain ⟨i, hi, hfi⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hgi : Tendsto (g ∘ i) atTop (𝓝 y) := hg.comp hi.tendsto_atTop
  obtain ⟨j, hj, hgj⟩ := (tendstoInMeasure_of_tendsto_Lp hgi).exists_seq_tendsto_ae
  have hhj : Tendsto ((h ∘ i) ∘ j) atTop (𝓝 z) := (hh.comp hi.tendsto_atTop).comp hj.tendsto_atTop
  obtain ⟨k, hk, hhk⟩ := (tendstoInMeasure_of_tendsto_Lp hhj).exists_seq_tendsto_ae
  filter_upwards [hfi,hgj,hhk,ae_all_iff.mpr hrow] with q hx hy hz hq
  have ht := ((hx.comp hj.tendsto_atTop).comp hk.tendsto_atTop).prodMk_nhds
    (hy.comp hk.tendsto_atTop)
  exact (G q).closed_of_finiteDimensional.mem_of_tendsto (ht.prodMk_nhds hz)
    (Eventually.of_forall fun n => hq (i (j (k n))))

private theorem fiberEndCommuting {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : Module.finrank ℂ V = 2) (J X Y : Module.End ℂ V)
    (hn : ¬ ∃ z : ℂ, ∀ u, J u = z • u)
    (hx : J * X = X * J) (hy : J * Y = Y * J) : X * Y = Y * X := by
  let b := Module.finBasisOfFinrankEq ℂ V d
  let M := LinearMap.toMatrixAlgEquiv b
  have hn' : ¬ ∃ c : ℂ, M J = c • 1 := by
    rintro ⟨c,h⟩
    have he : J = c • 1 := M.injective (by rw [map_smul,map_one,h])
    exact hn ⟨c, by intro w; rw [he]; rfl⟩
  obtain ⟨α,β,he⟩ := two_by_two_centralizer (M J) (M X) hn' (by rw [← map_mul,← map_mul,hx])
  apply M.injective
  have hm : M Y * M J = M J * M Y := by rw [← map_mul,← map_mul,hy]
  rw [map_mul,map_mul,he,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,one_mul,mul_one,hm]

theorem the_actual_cartan_curvature_increment_reads_the_closed_second_row :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (b : ASDAdjoint.CovariantTensor E 1),
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
       ¬ ∃ z : ℂ, ∀ w : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w = z • w) →
    ∀ (Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m))
      (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (L₀ : Ah →L[ℝ] Y),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
    let Core := ASDDomains.OrbifoldCore E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
    let jt := ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
    let phys := fun (t : Core) => (fun q => φ q • t.val.val q : ASDAdjoint.CovariantTensor E 1)
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ (t : Core) (y : Ah), y.val = jt t → (∀ q, Comm (phys t) q) →
    ∀ (r : ℝ) (C₀ Cᵣ : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E U.val.val C₀ →
      ASDClosedGraph.CurvatureRepresents E
        (CobordismPerturbations.nativeAffineFamily S b (phys t) r) Cᵣ →
      ∀ᵐ q ∂μ, φ q • (((WithLp.ofLp (L₀ (r • y)).val).2.ofLp 0) q) =
        readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E g Cᵣ) q -
        readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E g C₀) q := by
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad basis Adj Tan hWeight a U b
    hrep hA jAxis hJ Ah Y L₀ hr Core jt phys Comm t y hy hc r C₀ Cᵣ hC₀ hCᵣ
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
  letI := originalFiberSmooth E
  let J := S.adjoint
  let Tensor := ASDAdjoint.CovariantTensor E
  let V := ASDAdjoint.Fiber E
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref.val.val Dref
  let Val (p : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
  have hm : 4 ≤ m := hGeom.order_admissible
  have hφsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  let firstRef (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
  let readLin (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q basis
  let coeff {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) T
  have coeff_eq {p : ℕ} (T : Tensor p) (q : P) : coeff T q = readLin p q (T q) :=
    coefficient_readout E J g T q
  have jet_zero {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q = coeff T q :=
    zero_jet_is_coefficient E J g Dref.val T q
  let XT := ASDLinearization.SourceSpace μ m
  let YT := ASDLinearization.TargetSpace μ m
  let body : YT →L[ℝ] ASDDomains.JetSpace μ 2 (m-1) := WithLp.sndL 2 ℝ _ _
  let j₁ : Fin (m+1) := ⟨1, by omega⟩
  let in₀ : XT →L[ℝ] Lp (Val 1) 2 μ := PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (m+1))
  let in₁ : XT →L[ℝ] Lp (Val 2) 2 μ := PiLp.proj (𝕜 := ℝ) 2 _ j₁
  let out₀ : YT →L[ℝ] Lp (Val 2) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (m-1+1))).comp body
  let out (y : Y) := out₀ y.val
  have j1_read (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 1 q =
        coeff (firstRef p T hT) q := by
    apply PiLp.ext
    intro a
    simp only [coeff,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    let v := fun i : Fin (p+1) => CovariantSobolev.metricFrame g q (a.1 i)
    have he := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) v
    change CovariantSobolev.metricFiberCoefficient ad basis q
      (CovariantSobolev.jetAt ad g Dref.val T 1 q v) a.2 =
      CovariantSobolev.metricFiberCoefficient ad basis q (firstRef p T hT q v) a.2
    rw [← he] <;> rfl

  let row (q : P) (X Z : Tan q) : (Val 1 × Val 2) →ₗ[ℝ] V q := by
    let A := originalAdjointCommutatorLinear (E.Fiber q) (b q ![X])
    let B : V q →ₗ[ℝ] V q :=
      { toFun := fun x => A x
        map_add' := fun x y => map_add A x y
        map_smul' := fun r x => map_smul A r x }
    let f : (Val 1 × Val 2) →ₗ[ℝ] V q :=
      { toFun := fun z => pointTensorOfReadout E J g q 1 z.1 ![Z]
        map_add' := fun x y => congrArg
          (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Tan q) (V q) => z ![Z])
          (map_add (pointTensorOfReadout E J g q 1) x.1 y.1)
        map_smul' := fun c x => congrArg
          (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Tan q) (V q) => z ![Z])
          (map_smul (pointTensorOfReadout E J g q 1) c x.1) }
    let d : (Val 1 × Val 2) →ₗ[ℝ] V q :=
      { toFun := fun z => pointTensorOfReadout E J g q 2 z.2 ![X,Z]
        map_add' := fun x y => congrArg
          (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (V q) => z ![X,Z])
          (map_add (pointTensorOfReadout E J g q 2) x.2 y.2)
        map_smul' := fun c x => congrArg
          (fun z : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (V q) => z ![X,Z])
          (map_smul (pointTensorOfReadout E J g q 2) c x.2) }
    exact mvfderiv (𝓡 4) φ q X • f + φ q • d + B.comp (φ q • f)
  have row_smooth (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (q : P) (X Z : Tan q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _
        (row q X Z (coeff T q,coeff (firstRef 1 T hT) q)) s =
      ASDLinearization.covariantAction E J g Aref Dref b (fun p => φ p • T p) q X Z s := by
    let xy : Fin 2 → Tan q := ![X,Z]
    have ht : (fun l : Fin 1 => xy l.succ) = ![Z] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hwgt := first_weight S φ hφsm T hT q xy
    have hval := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g
      Dref.val (fun p => φ p • T p) (smooth_smul_fun E J φ hφsm T hT) q) xy
    rw [ht] at hwgt
    have hread {p : ℕ} (z : Tensor p) :
        pointTensorOfReadout E J g q p (coeff z q) = z q :=
      (congrArg (pointTensorOfReadout E J g q p) (coeff_eq z q)).trans (pointTensor_readout E J g q p _)
    let ev := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    change ev (mvfderiv (𝓡 4) φ q X • pointTensorOfReadout E J g q 1 (coeff T q) ![Z] +
        φ q • pointTensorOfReadout E J g q 2 (coeff (firstRef 1 T hT) q) xy +
        originalAdjointCommutator (E.Fiber q) (b q ![X])
          (φ q • pointTensorOfReadout E J g q 1 (coeff T q) ![Z])) s =
      ev (CovariantSobolev.jetAt ad g Dref.val (fun p => φ p • T p) 1 q xy) s +
        ev (b q ![X]) (ev (φ q • T q ![Z]) s) - ev (φ q • T q ![Z]) (ev (b q ![X]) s)
    rw [hread T,hread (firstRef 1 T hT),← hval,hwgt,map_add,ContinuousLinearMap.add_apply]
    exact (add_sub_assoc _ _ _).symm
  let Two := ASDClosedGraph.TwoForm E
  let plus (q : P) : Two →ₗ[ℝ] Val 2 := by
    have hadd (F H : Two) :
        ASDGeometry.hodgeAt G g q (F q + H q) =
          ASDGeometry.hodgeAt G g q (F q) + ASDGeometry.hodgeAt G g q (H q) := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.add_apply, smul_add,
        Finset.sum_add_distrib]
    have hsmul (c : ℝ) (F : Two) :
        ASDGeometry.hodgeAt G g q (c • F q) = c • ASDGeometry.hodgeAt G g q (F q) := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum,
        smul_smul, mul_assoc, mul_comm]
    refine { toFun := fun F => readLin 2 q ((ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap)
             map_add' := ?_
             map_smul' := ?_ }
    · intro F H
      have eq : ASDClosedGraph.selfDualPart E g (F+H) q =
          ASDClosedGraph.selfDualPart E g F q + ASDClosedGraph.selfDualPart E g H q := by
        change (1/2 : ℝ) • ((F q + H q) + ASDGeometry.hodgeAt G g q (F q + H q)) = _
        rw [hadd,add_add_add_comm,smul_add] <;> rfl
      exact (congrArg (fun z => readLin 2 q (ContinuousAlternatingMap.toContinuousMultilinearMap z)) eq).trans
        (map_add (readLin 2 q) (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap
          (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap)
    · intro c F
      rw [RingHom.id_apply]
      have eq : ASDClosedGraph.selfDualPart E g (c • F) q =
          c • ASDClosedGraph.selfDualPart E g F q := by
        change (1/2 : ℝ) • (c • F q + ASDGeometry.hodgeAt G g q (c • F q)) = _
        rw [hsmul]
        have he := smul_add c (F q) (ASDGeometry.hodgeAt G g q (F q))
        exact (congrArg (fun z => (1/2 : ℝ) • z) he.symm).trans
          (smul_comm (1/2 : ℝ) c (F q + ASDGeometry.hodgeAt G g q (F q)))
      exact (congrArg (fun z => readLin 2 q (ContinuousAlternatingMap.toContinuousMultilinearMap z)) eq).trans
        (map_smul (readLin 2 q) c (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap)
  have hPlus (q : P) (F : Two) :
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E g F) q = plus q F :=
    coeff_eq (fun p => (ASDClosedGraph.selfDualPart E g F p).toContinuousMultilinearMap) q
  let Gq (q : P) : Submodule ℝ ((Val 1 × Val 2) × Val 2) := by
    let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    refine { carrier := {z | ∃ B : Two, (∀ (X Z : Tan q) (s : E.Fiber q),
                 R (B q ![X,Z]) s = R (row q X Z z.1) s - R (row q Z X z.1) s) ∧
                 φ q • z.2 = plus q B}
             add_mem' := ?_
             zero_mem' := ?_
             smul_mem' := ?_ }
    · rintro z w ⟨F,hF,eF⟩ ⟨H,hH,eH⟩
      refine ⟨F+H,?_,?_⟩
      · intro X Z s
        change R (F q ![X,Z] + H q ![X,Z]) s =
          R (row q X Z (z.1 + w.1)) s - R (row q Z X (z.1 + w.1)) s
        simp only [map_add,ContinuousLinearMap.add_apply,hF,hH]
        abel
      · change φ q • (z.2 + w.2) = plus q (F + H)
        rw [smul_add,eF,eH,map_add]
    · refine ⟨0,?_,?_⟩
      · intro X Z s
        change R 0 s = R (row q X Z 0) s - R (row q Z X 0) s
        simp
      · change φ q • (0 : Val 2) = plus q 0
        rw [smul_zero,map_zero]
    · rintro c z ⟨F,hF,eF⟩
      refine ⟨c • F,?_,?_⟩
      · intro X Z s
        change R (c • F q ![X,Z]) s =
          R (row q X Z (c • z.1)) s - R (row q Z X (c • z.1)) s
        simp only [map_smul,ContinuousLinearMap.smul_apply,hF,smul_sub]
      · change φ q • (c • z.2) = plus q (c • F)
        rw [smul_comm,eF,map_smul]
  have core_row (p : XT × YT)
      (hp : p ∈ ASDLinearization.CoreGraph E J S.atlas g μ Aref Dref m φ b) :
      ∀ᵐ q ∂μ, ((in₀ p.1 q,in₁ p.1 q),out₀ p.2 q) ∈ Gq q := by
    obtain ⟨v,u₀,u₂,r₀,r₂,F,hv,hu,_,_,h₂,extD,_,hpp⟩ := hp
    rw [hv,hu]
    let T := v.val.val
    have ht : CovariantSobolev.SmoothTensor ad T := v.val.property.1
    have hj₀ : ∀ᵐ q ∂μ, in₀ (coreJet 1 m v) q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q :=
      (v.val.property.2 (0 : Fin (m+1))).coeFn_toLp
    have hj₁ : ∀ᵐ q ∂μ, in₁ (coreJet 1 m v) q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 1 q :=
      (v.val.property.2 j₁).coeFn_toLp
    change coeff r₂ =ᵐ[μ] (fun q => φ q • u₂.val.ofLp 0 q) at h₂
    change ∀ᵐ q ∂μ, ((in₀ (coreJet 1 m v) q,in₁ (coreJet 1 m v) q),u₂.val.ofLp 0 q) ∈ Gq q
    filter_upwards [hj₀,hj₁,h₂,extD,hpp] with q hq₀ hq₁ hrow hex he
    rw [hq₀,hq₁,jet_zero,j1_read 1 T ht]
    refine ⟨F,?_,?_⟩
    · intro X Z s
      exact (hex X Z s).trans (congrArg₂ (· - ·) (row_smooth T ht q X Z s).symm
        (row_smooth T ht q Z X s).symm)
    · exact (show coeff r₂ q = φ q • u₂.val.ofLp 0 q from hrow).symm.trans
        ((coeff_eq r₂ q).trans (congrArg (readLin 2 q) he))
  have graph_row (x : Ah) :
      ∀ᵐ q ∂μ, ((in₀ x.val q,in₁ x.val q),out (L₀ x) q) ∈ Gq q := by
    have hmem : (x.val, (L₀ x).val) ∈
        ASDLinearization.ClosedGraph E J S.atlas g μ Aref Dref m φ b := by
      rw [← hr.2.2.2.2]
      exact ⟨x,rfl⟩
    obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hmem
    have hx₀ : Tendsto (fun n => in₀ (u n).1) atTop (𝓝 (in₀ x.val)) :=
      (in₀.continuous.tendsto _).comp ((continuous_fst.tendsto (x.val,(L₀ x).val)).comp hlim)
    have hx₁ : Tendsto (fun n => in₁ (u n).1) atTop (𝓝 (in₁ x.val)) :=
      (in₁.continuous.tendsto _).comp ((continuous_fst.tendsto (x.val,(L₀ x).val)).comp hlim)
    have hy : Tendsto (fun n => out₀ (u n).2) atTop (𝓝 (out (L₀ x))) :=
      (out₀.continuous.tendsto _).comp ((continuous_snd.tendsto (x.val,(L₀ x).val)).comp hlim)
    exact closedRowOfThreeReads hx₀ hx₁ hy Gq (fun n => core_row _ (hu n))
  let T := t.val.val
  have ht : CovariantSobolev.SmoothTensor ad T := t.val.property.1
  have hj₀ : ∀ᵐ q ∂μ, in₀ y.val q =
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q := by
    rw [hy]
    exact (t.val.property.2 (0 : Fin (m+1))).coeFn_toLp
  have hj₁ : ∀ᵐ q ∂μ, in₁ y.val q =
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 1 q := by
    rw [hy]
    exact (t.val.property.2 j₁).coeFn_toLp
  let v := phys t
  have hv : CovariantSobolev.SmoothTensor ad v := smooth_smul_fun E J φ hφsm T ht
  let V' := r • v
  have hv' : CovariantSobolev.SmoothTensor ad V' :=
    smooth_smul_fun E J (fun _ => r) contMDiff_const v hv
  have hbr (q : P) (X Z : Tan q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (v q ![X])
          (ASDAdjoint.AdjointFiber.toEnd _ (v q ![Z]) s) =
      ASDAdjoint.AdjointFiber.toEnd _ (v q ![Z])
          (ASDAdjoint.AdjointFiber.toEnd _ (v q ![X]) s) := by
    let toE := fun u : V q => (ASDAdjoint.AdjointFiber.toEnd _ u).toLinearMap
    have he := fiberEndCommuting (hJ q).1 (toE (jAxis q 0)) (toE (v q ![X]))
      (toE (v q ![Z])) (hJ q).2 (LinearMap.ext (hc q X)) (LinearMap.ext (hc q Z))
    exact DFunLike.congr_fun he s
  have hAff : ASDAdjoint.addToConnection E U.val.val V' =
      CobordismPerturbations.nativeAffineFamily S b v r := by
    rw [hA,CobordismPerturbations.nativeAffineFamily]
    apply CovariantDerivative.ext
    funext σ q
    apply ContinuousLinearMap.ext
    intro u
    change ASDAdjoint.addToConnection E (ASDAdjoint.addToConnection E Aref.val.val b)
        (r • v) σ q u =
      ASDAdjoint.addToConnection E Aref.val.val (b + r • v) σ q u
    rw [ASDAdjoint.addToConnection_apply,ASDAdjoint.addToConnection_apply,
      ASDAdjoint.addToConnection_apply]
    simp only [Pi.add_apply,Pi.smul_apply,ContinuousMultilinearMap.add_apply,
      ContinuousMultilinearMap.smul_apply]
    let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    change Aref.val.val σ q u + R (b q (fun _ => u)) (σ q) +
        R (r • v q (fun _ => u)) (σ q) =
      _ + R (b q (fun _ => u) + r • v q (fun _ => u)) (σ q)
    rw [map_add,ContinuousLinearMap.add_apply,add_assoc]
  rw [← hAff] at hCᵣ
  obtain ⟨Fref,hR,_,hCartan⟩ :=
    the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  have hstep (X Z : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
      (hX : ASDConfiguration.SmoothVectorField X) (hZ : ASDConfiguration.SmoothVectorField Z)
      (hs : ASDAdjoint.SmoothOriginalSection E s) (q : P) :
      let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
      R (Cᵣ q ![X q,Z q]) (s q) - R (C₀ q ![X q,Z q]) (s q) =
        r • (ASDLinearization.covariantAction E J g Aref Dref b v q (X q) (Z q) (s q) -
          ASDLinearization.covariantAction E J g Aref Dref b v q (Z q) (X q) (s q)) := by
    intro R
    let VF := ASDConfiguration.VectorField (G := G)
    let W (D : VF) : ASDAdjoint.OriginalSection E :=
      fun p => ASDAdjoint.AdjointFiber.toEnd _ (V' p (fun _ => D p)) (s p)
    let H (A : ASDConfiguration.SmoothSU2Connection E) (D : VF) : ASDAdjoint.OriginalSection E :=
      fun p => A.val.val s p (D p)
    have hW (D : VF) (hD : ASDConfiguration.SmoothVectorField D) :
        ASDAdjoint.SmoothOriginalSection E (W D) := by
      have hf := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J V' hv' univ isOpen_univ
        (fun _ => D) (fun _ => hD.contMDiffOn)
      rw [contMDiffOn_univ] at hf
      have hT : ASDAdjoint.SmoothSection E J (fun p => V' p (fun _ => D p)) := fun p => hf p
      have h := J.inclusion_smooth.comp hT
      intro p
      exact (h p).clm_bundle_apply (hs p)
    have hH (A : ASDConfiguration.SmoothSU2Connection E) (D : VF)
        (hD : ASDConfiguration.SmoothVectorField D) : ASDAdjoint.SmoothOriginalSection E (H A D) := by
      have h := A.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
      intro p
      exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hD p)
    let T' (D : VF) := V' q (fun _ => D q)
    let M (D : VF) := b q (fun _ => D q)
    let inc (A : ASDConfiguration.SmoothSU2Connection E) (D Q : VF) :=
      A.val.val (W D) q (Q q) + R (T' Q) (H A D q) + R (T' Q) (W D q)
    have hOuter (A : ASDConfiguration.SmoothSU2Connection E) (D Q : VF)
        (hD : ASDConfiguration.SmoothVectorField D) :
        ASDAdjoint.addToConnection E A.val.val V'
          (fun p => ASDAdjoint.addToConnection E A.val.val V' s p (D p)) q (Q q) =
        A.val.val (H A D) q (Q q) + inc A D Q := by
      have hIn : (fun p => ASDAdjoint.addToConnection E A.val.val V' s p (D p)) =
          H A D + W D := funext fun p => ASDAdjoint.addToConnection_apply E A.val.val V' s p (D p)
      rw [hIn,ASDAdjoint.addToConnection_apply,
        A.val.val.isCovariantDerivativeOnUniv.add (((hH A D hD) q).mdifferentiableAt (by simp))
          (((hW D hD) q).mdifferentiableAt (by simp)) (mem_univ q)]
      change A.val.val (H A D) q (Q q) + A.val.val (W D) q (Q q) +
        R (T' Q) (H A D q + W D q) = _
      unfold inc
      rw [map_add]
      abel
    have hInc (A : ASDConfiguration.SmoothSU2Connection E) :
        ASDClosedGraph.nativeCurvatureAction E (ASDAdjoint.addToConnection E A.val.val V') X Z s q -
          ASDClosedGraph.nativeCurvatureAction E A.val.val X Z s q =
        inc A Z X - inc A X Z - R (V' q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Z q)) (s q) := by
      unfold ASDClosedGraph.nativeCurvatureAction
      rw [hOuter A Z X hZ,hOuter A X Z hX,ASDAdjoint.addToConnection_apply]
      change (A.val.val (H A Z) q (X q) + inc A Z X) -
        (A.val.val (H A X) q (Z q) + inc A X Z) -
        (A.val.val s q (_root_.VectorField.mlieBracket (𝓡 4) X Z q) +
          R (V' q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Z q)) (s q)) -
        (A.val.val (H A Z) q (X q) - A.val.val (H A X) q (Z q) -
          A.val.val s q (_root_.VectorField.mlieBracket (𝓡 4) X Z q)) = _
      abel
    have hdiff (D Q : VF) : inc U D Q = inc Aref D Q +
        R (M Q) (R (T' D) (s q)) + R (T' Q) (R (M D) (s q)) := by
      have e : H U D q = H Aref D q + R (M D) (s q) := by
        unfold H
        rw [hA,ASDAdjoint.addToConnection_apply]
        rfl
      unfold inc
      rw [e,map_add,hA,ASDAdjoint.addToConnection_apply]
      change Aref.val.val (W D) q (Q q) + R (M Q) (R (T' D) (s q)) +
        (R (T' Q) (H Aref D q) + R (T' Q) (R (M D) (s q))) +
        R (T' Q) (W D q) = _
      abel
    have hinc := hInc U
    rw [hCᵣ X Z s hX hZ hs,hC₀ X Z s hX hZ hs,hdiff,hdiff] at hinc
    have hinc' := hInc Aref
    rw [hCartan V' hv' X Z s hX hZ hs,hR X Z s hX hZ hs] at hinc'
    let Dv (i j : Tan q) := CovariantSobolev.jetAt ad g Dref.val v 1 q ![i,j]
    have hscale (i j : Tan q) :
        CovariantSobolev.jetAt ad g Dref.val V' 1 q ![i,j] = r • Dv i j := by
      have hD := first_weight S (fun _ => r) contMDiff_const v hv q ![i,j]
      rw [mvfderiv_const,ContinuousLinearMap.zero_apply,zero_smul,zero_add] at hD
      exact (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val V' hv' q) ![i,j]).symm.trans
        (hD.trans (congrArg (fun z => r • z)
          (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val v hv q) ![i,j])))
    have he (l : Tan q) : (![l] : Fin 1 → Tan q) = fun _ => l := by
      funext i; fin_cases i; rfl
    let A := v q ![X q]
    let B := v q ![Z q]
    have hTX : T' X = r • A := by change (r • v q) (fun _ => X q) = _; rw [← he]; rfl
    have hTZ : T' Z = r • B := by change (r • v q) (fun _ => Z q) = _; rw [← he]; rfl
    have cross : R A (R B (s q)) = R B (R A (s q)) := hbr q _ _ _
    let JF := R (Fref q ![X q,Z q]) (s q)
    let last := R (V' q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Z q)) (s q)
    change JF + R (CovariantSobolev.jetAt ad g Dref.val V' 1 q ![X q,Z q] -
        CovariantSobolev.jetAt ad g Dref.val V' 1 q ![Z q,X q]) (s q) +
        R (V' q ![X q]) (R (V' q ![Z q]) (s q)) -
        R (V' q ![Z q]) (R (V' q ![X q]) (s q)) - JF =
        inc Aref Z X - inc Aref X Z - last at hinc'
    rw [hscale,hscale,he (X q),he (Z q)] at hinc'
    change JF + R (r • Dv (X q) (Z q) - r • Dv (Z q) (X q)) (s q) +
        R (T' X) (R (T' Z) (s q)) - R (T' Z) (R (T' X) (s q)) - JF =
        inc Aref Z X - inc Aref X Z - last at hinc'
    have hc0 : R (Cᵣ q ![X q,Z q]) (s q) - R (C₀ q ![X q,Z q]) (s q) =
        (inc Aref Z X + R (M X) (R (T' Z) (s q)) + R (T' X) (R (M Z) (s q))) -
        (inc Aref X Z + R (M Z) (R (T' X) (s q)) + R (T' Z) (R (M X) (s q))) - last := hinc
    have hmX : b q ![X q] = M X := by rw [he]
    have hmZ : b q ![Z q] = M Z := by rw [he]
    change _ = r • ((R (Dv (X q) (Z q)) (s q) + R (b q ![X q]) (R B (s q)) -
        R B (R (b q ![X q]) (s q))) - (R (Dv (Z q) (X q)) (s q) +
        R (b q ![Z q]) (R A (s q)) - R A (R (b q ![Z q]) (s q))))
    rw [hmX,hmZ,hc0]
    simp only [hTX,hTZ,map_smul,map_sub,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,cross,smul_add,smul_sub] at hinc' ⊢
    calc
      _ = (inc Aref Z X - inc Aref X Z - last) +
          (r • R (M X) (R B (s q)) - r • R B (R (M X) (s q))) -
          (r • R (M Z) (R A (s q)) - r • R A (R (M Z) (s q))) := by abel
      _ = _ := by rw [← hinc']; abel
  have hsm : ∀ᵐ q ∂μ, out (L₀ (r • y)) q = r • out (L₀ y) q := by
    have hh : out (L₀ (r • y)) = r • out (L₀ y) := by
      unfold out
      rw [map_smul]
      exact map_smul out₀ r (L₀ y).val
    rw [hh]
    exact Lp.coeFn_smul r _
  filter_upwards [graph_row y,hj₀,hj₁,hsm] with q hg hq₀ hq₁ hsc
  change ((in₀ y.val q,in₁ y.val q),out (L₀ y) q) ∈ Gq q at hg
  rw [hq₀,hq₁,jet_zero,j1_read 1 T ht] at hg
  obtain ⟨B,hB,hout⟩ := hg
  have hcurl (X Z : Tan q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (B q ![X,Z]) s =
        ASDLinearization.covariantAction E J g Aref Dref b v q X Z s -
          ASDLinearization.covariantAction E J g Aref Dref b v q Z X s :=
    (hB X Z s).trans (congrArg₂ (· - ·) (row_smooth T ht q X Z s) (row_smooth T ht q Z X s))
  have hdiff : (Cᵣ - C₀) q = (r • B) q := by
    apply ContinuousAlternatingMap.ext
    intro w
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    obtain ⟨X,hX,hXq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q (w 0)
    obtain ⟨Z,hZ,hZq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q (w 1)
    obtain ⟨σ,hσ,hσq⟩ := smoothOriginalSection_surjective_at E q s
    have hh := hstep X Z σ hX hZ hσ q
    have hw : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
    let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    change R (Cᵣ q ![X q,Z q]) (σ q) - R (C₀ q ![X q,Z q]) (σ q) =
      r • (ASDLinearization.covariantAction E J g Aref Dref b v q (X q) (Z q) (σ q) -
          ASDLinearization.covariantAction E J g Aref Dref b v q (Z q) (X q) (σ q)) at hh
    rw [hXq,hZq,hσq,← hcurl,hw] at hh
    change R (((Cᵣ-C₀) q) w) s = R (((r • B) q) w) s
    change R (Cᵣ q w - C₀ q w) s = R (r • B q w) s
    rw [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
    exact hh
  change φ q • out (L₀ (r • y)) q = _
  have he : φ q • out (L₀ y) q = plus q B := hout
  have hsame : plus q (Cᵣ-C₀) = plus q (r • B) := by
    change readLin 2 q ((ASDClosedGraph.selfDualPart E g (Cᵣ-C₀) q).toContinuousMultilinearMap) =
      readLin 2 q ((ASDClosedGraph.selfDualPart E g (r • B) q).toContinuousMultilinearMap)
    unfold ASDClosedGraph.selfDualPart
    rw [hdiff]
  have hx : φ q • out (L₀ (r • y)) q = plus q (Cᵣ-C₀) := by
    rw [hsc,smul_comm,he,hsame]
    exact (map_smul (plus q) r B).symm
  exact hx.trans ((map_sub (plus q) Cᵣ C₀).trans
    (congrArg₂ (· - ·) (hPlus q Cᵣ).symm (hPlus q C₀).symm))

end KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
