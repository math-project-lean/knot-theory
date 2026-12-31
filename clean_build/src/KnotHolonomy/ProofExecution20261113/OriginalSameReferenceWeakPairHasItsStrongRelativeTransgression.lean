import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure
import KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
import KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
universe u

open private StrongLp strongLp_sub strongLp_add strongLp_bilinear strongLp_mem strongLp_pairing from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure
open private unitRead zeroJet_ofCore_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointCoreRecodingPreservesPhysicalRealization
open private selectCFCSlot selectCFCSlot_apply nativeBracketHasFixedCFCValue from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts

local instance factFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance holderTwoTwoOne : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by
  have h := congrArg (fun x : NNReal => (x : ℝ≥0∞))
    (show (2 : NNReal)⁻¹ + (2 : NNReal)⁻¹ = (1 : NNReal)⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv_two, ENNReal.coe_ofNat, inv_one,
    ENNReal.coe_one] using h⟩
local instance holderFourFourTwo : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
  have h := congrArg (fun x : NNReal => (x : ℝ≥0∞))
    (show (4 : NNReal)⁻¹ + (4 : NNReal)⁻¹ = (2 : NNReal)⁻¹ by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
    ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩

section StrongUnchangedMeasure
variable {X H Z : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {μ : Measure X}

private theorem strongLp_same_values {p : ℝ≥0∞} [Fact (1 ≤ p)] 
    {f g : ℕ → X → H} {v w : X → H} (hf : StrongLp p μ f v)
    (hfg : ∀ n, f n =ᵐ[μ] g n) (hvw : v =ᵐ[μ] w) : StrongLp p μ g w := by
  obtain ⟨Lₙ,L,hL,hn,h⟩ := hf
  exact ⟨Lₙ,L,hL,fun n => (hn n).trans (hfg n),h.trans hvw⟩

private theorem strongLp_from_eLpNorm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → X → H} {g : X → H} (hf : ∀ n, MemLp (f n) p μ) (hg : MemLp g p μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0)) :
    StrongLp p μ f g :=
  ⟨fun n => (hf n).toLp (f n), hg.toLp g,
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr h,
    fun n => (hf n).coeFn_toLp, hg.coeFn_toLp⟩

private theorem eLpNorm_of_strongLp {p : ℝ≥0∞} [Fact (1 ≤ p)] 
    {f : ℕ → X → H} {g : X → H} (h : StrongLp p μ f g) :
    (∀ n, MemLp (f n) p μ) ∧ MemLp g p μ ∧
      Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  obtain ⟨fn,b,ht,hfn,hb⟩ := h
  have hn (n : ℕ) : MemLp (f n) p μ := (Lp.memLp (fn n)).ae_eq (hfn n)
  have h : MemLp g p μ := (Lp.memLp b).ae_eq hb
  have he n : (hn n).toLp (f n) = fn n := by
    apply Lp.ext
    exact (hn n).coeFn_toLp.trans (hfn n).symm
  have h₀ : h.toLp g = b := by
    apply Lp.ext
    exact h.coeFn_toLp.trans hb.symm
  refine ⟨hn,h,(Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hn g h).mp ?_⟩
  rw [h₀]
  exact ht.congr (fun n => (he n).symm)

private theorem strongLp_fixedCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] 
    {f : ℕ → X → H} {g : X → H} (B : H →L[ℝ] Z) (h : StrongLp p μ f g) :
    StrongLp p μ (fun n q => B (f n q)) (fun q => B (g q)) := by
  obtain ⟨fn,b,ht,hfn,hb⟩ := h
  let C := B.compLpL p μ
  refine ⟨fun n => C (fn n), C b,(C.continuous.tendsto b).comp ht, ?_, ?_⟩
  · intro n
    exact (B.coeFn_compLpL (fn n)).trans ((hfn n).mono fun q hq => congrArg B hq)
  · exact (B.coeFn_compLpL b).trans (hb.mono fun q hq => congrArg B hq)

private theorem strongLp_fixedSmul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → X → H} {g : X → H} (c : ℝ) (h : StrongLp p μ f g) :
    StrongLp p μ (fun n q => c • f n q) (fun q => c • g q) := by
  obtain ⟨fn,b,ht,hfn,hb⟩ := h
  exact ⟨fun n => c • fn n, c • b, ht.const_smul c,
    fun n => (Lp.coeFn_smul c (fn n)).trans ((hfn n).mono fun q hq => congrArg (c • ·) hq),
    (Lp.coeFn_smul c b).trans (hb.mono fun q hq => congrArg (c • ·) hq)⟩

end StrongUnchangedMeasure

abbrev RealFiberCoeff := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)

private def fSlot (p : ℕ) (j : Fin p → Fin 4) :
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
      →L[ℝ] RealFiberCoeff :=
  selectCFCSlot ASDDomains.coefficientDimension p 0 j

private def fixedBracket : RealFiberCoeff →L[ℝ] RealFiberCoeff →L[ℝ] RealFiberCoeff :=
  originalModelCFCCommutator ASDDomains.coefficientDimension ASDDomains.coefficientBasis

/-- The same Hilbert coefficient polynomial: the -2 comes from the original
negative half-trace norm on skew-adjoint endomorphisms, not from an arbitrary
choice of Euclidean fiber coordinate. -/
def originalRelativeCoeffSlot
    (a : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0)
    (f g : ActualReadVector) (i j k : Fin 4) : ℝ :=
  let α := fun i => fSlot 1 ![i] a
  let β := fun j k => fSlot 2 ![j,k] f + fSlot 2 ![j,k] g -
    (1/3 : ℝ) • fixedBracket (α j) (α k)
  (-2 / (8 * Real.pi ^ 2)) *
    (inner ℝ (α i) (β j k) + inner ℝ (α j) (β k i) + inner ℝ (α k) (β i j))

private theorem strong_native_relative_coefficients {X : Type u} [MeasurableSpace X]
    {μ : Measure X}
    {a : ℕ → X → CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0}
    {d : X → CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0}
    {F H : ℕ → X → ActualReadVector} {f g : X → ActualReadVector}
    (h₂ : StrongLp 2 μ a d) (h₄ : StrongLp 4 μ a d)
    (hF : StrongLp 2 μ F f) (hH : StrongLp 2 μ H g) (i j k : Fin 4) :
    StrongLp 1 μ (fun n q => originalRelativeCoeffSlot (a n q) (F n q) (H n q) i j k)
      (fun q => originalRelativeCoeffSlot (d q) (f q) (g q) i j k) := by
  let aN (i : Fin 4) (n : ℕ) (q : X) := fSlot 1 ![i] (a n q)
  let aL (i : Fin 4) (q : X) := fSlot 1 ![i] (d q)
  have ha₂ (i : Fin 4) : StrongLp 2 μ (aN i) (aL i) := strongLp_fixedCLM (fSlot 1 ![i]) h₂
  have ha₄ (i : Fin 4) : StrongLp 4 μ (aN i) (aL i) := strongLp_fixedCLM (fSlot 1 ![i]) h₄
  let bN (i j : Fin 4) (n : ℕ) (q : X) := fSlot 2 ![i,j] (F n q) + fSlot 2 ![i,j] (H n q) -
    (1/3 : ℝ) • fixedBracket (aN i n q) (aN j n q)
  let bL (i j : Fin 4) (q : X) := fSlot 2 ![i,j] (f q) + fSlot 2 ![i,j] (g q) -
    (1/3 : ℝ) • fixedBracket (aL i q) (aL j q)
  have hb (i j : Fin 4) : StrongLp 2 μ (bN i j) (bL i j) :=
    strongLp_sub
      (strongLp_add (strongLp_fixedCLM (fSlot 2 ![i,j]) hF)
        (strongLp_fixedCLM (fSlot 2 ![i,j]) hH))
      (strongLp_fixedSmul (1/3 : ℝ) (strongLp_bilinear fixedBracket (ha₄ i) (ha₄ j)))
  have ht (i j k : Fin 4) :
      StrongLp 1 μ (fun n q => inner ℝ (aN i n q) (bN j k n q))
        (fun q => inner ℝ (aL i q) (bL j k q)) :=
    strongLp_bilinear (innerSL ℝ) (ha₂ i) (hb j k)
  simpa only [originalRelativeCoeffSlot, smul_eq_mul, aN, aL, bN, bL] using
    strongLp_fixedSmul (-2 / (8 * Real.pi ^ 2) : ℝ)
      (strongLp_add (strongLp_add (ht i j k) (ht j k i)) (ht k i j))

section NativeOriginalPair
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)
local notation "P" => ASDGeometry.Complement S.completion
local notation "Tan" => TangentSpace (𝓡 4) (M := P)

def originalPairOneRealization
    (x : S.Configuration) (a : ASDAdjoint.CovariantTensor S.bundle 1) : Prop :=
  ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x a

private theorem actual_same_core_one_form_two_and_four
    (hS : S.GeometryConditions) (x : S.Configuration) (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (hxa : originalPairOneRealization S x a) (an : ℕ → ActualCore S)
    (hx : Tendsto (fun n => actualCoreOf S (an n)) atTop (𝓝 x)) :
    letI : MeasurableSpace P := borel _
    StrongLp 2 S.measure (fun n => unitRead S (an n).val.val) (unitRead S a) ∧
      StrongLp 4 S.measure (fun n => unitRead S (an n).val.val) (unitRead S a) := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  let μ := S.measure
  let k := S.order - 1
  let X := AdjointCoreSubspace.sobolevSubmodule S.bundle S.adjoint S.atlas
    S.metricData.metric μ S.reference.val.val S.nativeAdjoint
  have hX (p l : ℕ) : (X p l : Set (ASDDomains.JetSpace μ p l)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference.val.val S.nativeAdjoint p l :=
    AdjointCoreSubspace.sobolevSubmodule_carrier S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint p l
  let enc : S.Configuration → X 1 k := fun y => ⟨y.val, by
    change y.val ∈ (X 1 k : Set _)
    rw [hX 1 k]
    exact y.property⟩
  let dec : X 1 k → S.Configuration := fun y => ⟨y.val, by
    change y.val ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      S.metricData.metric μ S.reference.val.val S.nativeAdjoint 1 k
    rw [← hX 1 k]
    exact y.property⟩
  have henc : Continuous enc := continuous_subtype_val.subtype_mk _
  have hb : Tendsto (fun n => enc (actualCoreOf S (an n))) atTop (𝓝 (enc x)) :=
    (henc.tendsto x).comp hx
  let proj : X 1 k →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0) 2 μ :=
    (PiLp.proj 2 (fun i : Fin (k+1) =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i.val) 2 μ)
      (0 : Fin (k+1))).domRestrict (X 1 k)
  have hread (n : ℕ) : (fun q => proj (enc (actualCoreOf S (an n))) q) =ᵐ[μ]
      unitRead S (an n).val.val := by
    exact zeroJet_ofCore_ae S 1 k (an n)
  have hlim : (fun q => proj (enc x) q) =ᵐ[μ] unitRead S a := by
    have hPa := hxa
    change unitRead S a =ᵐ[μ] (fun q => (1 : ℝ) • proj (enc x) q) at hPa
    simpa only [one_smul] using hPa.symm
  obtain ⟨C,hC,hBound⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS 1 0
  have hk : 0 + 1 ≤ k := by
    have ho := hS.order_admissible
    dsimp only [k]
    omega
  have hproj (y : X 1 k) : eLpNorm (proj y) 4 μ ≤ C * ENNReal.ofReal ‖y‖ :=
    hBound k hk (dec y)
  obtain ⟨L,hL,_⟩ := original_L2_clm_with_global_L4_bound_has_same_value_L4_clm μ proj C hC hproj
  exact ⟨⟨fun n => proj (enc (actualCoreOf S (an n))), proj (enc x),
      (proj.continuous.tendsto _).comp hb, hread, hlim⟩,
    ⟨fun n => L (enc (actualCoreOf S (an n))), L (enc x), (L.continuous.tendsto _).comp hb,
      fun n => (hL _).trans (hread n), (hL _).trans hlim⟩⟩

/-- Rank-two relative read on the original physical tangent, and the actual two
original full-curvature witnesses. The cubic term uses the native commutator
in these very fibers rather than an independent matrix tensor. -/
def originalWeakNativeRankTransgression
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (q : P) (v : Fin 3 → Tan q) : ℝ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let E := S.bundle
  letI := E.bundle.normedFiber
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let δ : Fin 3 → ASDAdjoint.Fiber E q := fun i => a q ![v i] - b q ![v i]
  let W (j k : Fin 3) := Fa q ![v j,v k] + Fb q ![v j,v k] -
    (1/3 : ℝ) • originalAdjointCommutator (E.Fiber q) (δ j) (δ k)
  exact (-2 / (8 * Real.pi ^ 2)) *
    (inner ℝ (δ 0) (W 1 2) + inner ℝ (δ 1) (W 2 0) + inner ℝ (δ 2) (W 0 1))

def originalWeakNativeMetricTripleRead
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (i j k : Fin 4) (q : P) : ℝ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let U := CovariantSobolev.metricFrame S.metricData.metric q
  exact originalWeakNativeRankTransgression S a b Fa Fb q ![U i,U j,U k]

def originalSmoothNativeMetricTripleRead
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (i j k : Fin 4) (q : P) : ℝ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let U := CovariantSobolev.metricFrame S.metricData.metric q
  exact originalGlobalNativeRelativeThreeForm S.bundle A B q ![U i,U j,U k]

private theorem original_relative_metric_triples_are_the_exact_fixed_coefficients
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (i j k : Fin 4) (q : P) :
    originalWeakNativeMetricTripleRead S a b Fa Fb i j k q =
      originalRelativeCoeffSlot (unitRead S a q - unitRead S b q)
        (readOriginalFullCurvature S Fa q) (readOriginalFullCurvature S Fb q) i j k := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let E := S.bundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => E.normedFiber q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => E.realNormedFiber q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => E.scalarTower q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  let U := CovariantSobolev.metricFrame S.metricData.metric q
  let C := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  have hOne (T : ASDAdjoint.CovariantTensor E 1) (l : Fin 4) :
      fSlot 1 ![l] (unitRead S T q) = C (T q ![U l]) := by
    apply PiLp.ext
    intro m
    simp only [fSlot, selectCFCSlot_apply, unitRead, CovariantWeakSobolev.weightedTensor, one_mul]
    have ht : (fun j : Fin 1 => U (![l] j)) = ![U l] := by
      funext j
      fin_cases j
      rfl
    change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis q (T q (fun j : Fin 1 => U (![l] j))) m =
      (C (T q ![U l])).ofLp m
    rw [ht]
    exact (congrArg (fun x : RealFiberCoeff => x.ofLp m)
      (congrFun (CFCMetricReadout.originalFiberIsometry_full_value (n := 4) (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis) (T q ![U l]))).symm
  have hTwo (F : ASDClosedGraph.TwoForm E) (l m : Fin 4) :
      fSlot 2 ![l,m] (readOriginalFullCurvature S F q) = C (F q ![U l,U m]) := by
    apply PiLp.ext
    intro n
    simp only [fSlot, selectCFCSlot_apply, readOriginalFullCurvature,
      CovariantWeakSobolev.weightedTensor, one_mul]
    have ht : (fun j : Fin 2 => U (![l,m] j)) = ![U l,U m] := by
      funext j
      fin_cases j <;> rfl
    change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis q (F q (fun j : Fin 2 => U (![l,m] j))) n =
      (C (F q ![U l,U m])).ofLp n
    rw [ht]
    exact (congrArg (fun x : RealFiberCoeff => x.ofLp n)
      (congrFun (CFCMetricReadout.originalFiberIsometry_full_value (n := 4) (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis) (F q ![U l,U m]))).symm
  let δ (l : Fin 4) := a q ![U l] - b q ![U l]
  have hδ (l : Fin 4) : fSlot 1 ![l] (unitRead S a q - unitRead S b q) = C (δ l) := by
    rw [map_sub, hOne, hOne, show C (δ l) = C (a q ![U l]) - C (b q ![U l]) by simp [δ]]
  let W (l m : Fin 4) := Fa q ![U l,U m] + Fb q ![U l,U m] -
    (1/3 : ℝ) • originalAdjointCommutator (E.Fiber q) (δ l) (δ m)
  have hW (l m : Fin 4) :
      fSlot 2 ![l,m] (readOriginalFullCurvature S Fa q) +
        fSlot 2 ![l,m] (readOriginalFullCurvature S Fb q) -
        (1/3 : ℝ) • fixedBracket (C (δ l)) (C (δ m)) = C (W l m) := by
    let X := Fa q ![U l,U m]
    let Y := Fb q ![U l,U m]
    let Z := originalAdjointCommutator (E.Fiber q) (δ l) (δ m)
    have hl : C (W l m) = C X + C Y - (1/3 : ℝ) • C Z :=
      (map_sub C (X + Y) ((1/3 : ℝ) • Z)).trans
        (congrArg₂ (· - ·) (map_add C X Y) (map_smul C (1/3 : ℝ) Z))
    have hb : C Z = fixedBracket (C (δ l)) (C (δ m)) :=
      nativeBracketHasFixedCFCValue E S.adjoint ASDDomains.coefficientDimension
        ASDDomains.coefficientBasis q (δ l) (δ m)
    rw [hTwo, hTwo, hl, hb]
  change (-2 / (8 * Real.pi ^ 2)) * (inner ℝ (δ i) (W j k) + inner ℝ (δ j) (W k i) +
    inner ℝ (δ k) (W i j)) = _
  unfold originalRelativeCoeffSlot
  simp only [hδ, hW, C.inner_map_map]

end NativeOriginalPair

open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private originalInverseChart from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private readIntrinsicRelativePolynomial native_full_chart_relative_form_has_its_intrinsic_polynomial
  actual_unweighted_core_connection_is_native_addition from
  KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate

section ActualExistingRelativePolynomial
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

private theorem original_native_skew_trace_pair_uses_minus_two_inner
    (x y : ASDAdjoint.AdjointFiber V) :
    (LinearMap.trace ℂ V
      ((ASDAdjoint.AdjointFiber.toEnd V x).comp (ASDAdjoint.AdjointFiber.toEnd V y)).toLinearMap).re =
      -2 * inner ℝ x y := by
  let X := ASDAdjoint.AdjointFiber.toEnd V x
  let Y := ASDAdjoint.AdjointFiber.toEnd V y
  have hx : X.adjoint = -X := x.property.1
  change (LinearMap.trace ℂ V (X.comp Y).toLinearMap).re = -2 * inner ℝ x.val y.val
  rw [real_inner_eq_re_inner ℂ, ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  change _ = -2 * (((1 / 2 : ℂ) * LinearMap.trace ℂ V (X.adjoint.comp Y).toLinearMap).re)
  rw [hx, ContinuousLinearMap.neg_comp,ContinuousLinearMap.toLinearMap_neg,map_neg]
  have hHalf : (1 / 2 : ℂ) = (↑(1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hHalf]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,zero_mul,sub_zero]
  ring

private theorem original_intrinsic_native_polynomial_is_the_three_signed_inner_pairs
    (a : Fin 4 → ASDAdjoint.AdjointFiber V)
    (F H : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber V) (i j k : Fin 4) :
    let W (a₀ b₀ : Fin 4) := F a₀ b₀ + H a₀ b₀ -
      (1/3 : ℝ) • originalAdjointCommutator V (a a₀) (a b₀)
    nativeRelativeRealNormalization (readIntrinsicRelativePolynomial a F H i j k) =
      (-2 / (8 * Real.pi ^ 2)) *
        (inner ℝ (a i) (W j k) + inner ℝ (a j) (W k i) + inner ℝ (a k) (W i j)) := by
  intro W
  let E (x : ASDAdjoint.AdjointFiber V) := ASDAdjoint.AdjointFiber.toEnd V x
  have Hq (j k : Fin 4) : (E (W j k)).toLinearMap =
      (E (F j k)).toLinearMap + (E (H j k)).toLinearMap -
        (1/3 : ℂ) • ((E (a j)).toLinearMap * (E (a k)).toLinearMap -
          (E (a k)).toLinearMap * (E (a j)).toLinearMap) := by
    ext v
    change E (W j k) v = E (F j k) v + E (H j k) v -
      (1/3 : ℂ) • (E (a j) (E (a k) v) - E (a k) (E (a j) v))
    have hA : ∀ x y : ASDAdjoint.AdjointFiber V, E (x+y) = E x + E y := by intro x y; rfl
    have hS : ∀ x y : ASDAdjoint.AdjointFiber V, E (x-y) = E x - E y := by intro x y; rfl
    have hM : ∀ (c : ℝ) (x : ASDAdjoint.AdjointFiber V), E (c • x) = (c : ℂ) • E x := by intro c x; rfl
    unfold W
    rw [hS,hA,hM]
    change E (F j k) v + E (H j k) v - ((↑(1/3 : ℝ) : ℂ) •
      E (originalAdjointCommutator V (a j) (a k)) v) = _
    change _ - ((↑(1/3 : ℝ) : ℂ) • ASDAdjoint.AdjointFiber.toEnd V
      (originalAdjointCommutator V (a j) (a k)) v) = _
    rw [original_adjoint_commutator_toEnd_apply]
    norm_num <;> rfl
  have model (x y : ASDAdjoint.AdjointFiber V) :
      (LinearMap.trace ℂ V ((E x).toLinearMap*(E y).toLinearMap)).re = -2 * inner ℝ x y :=
    original_native_skew_trace_pair_uses_minus_two_inner x y
  rw [native_relative_real_normalization_value]
  let D (j k : Fin 4) : V →ₗ[ℂ] V :=
    (E (F j k)).toLinearMap + (E (H j k)).toLinearMap -
      (1/3 : ℂ) • ((E (a j)).toLinearMap * (E (a k)).toLinearMap -
        (E (a k)).toLinearMap * (E (a j)).toLinearMap)
  have hD (j k : Fin 4) : D j k = (E (W j k)).toLinearMap := (Hq j k).symm
  change (LinearMap.trace ℂ V ((E (a i)).toLinearMap * D j k +
    (E (a j)).toLinearMap * D k i + (E (a k)).toLinearMap * D i j)).re /
      (8 * Real.pi ^ 2) = _
  rw [hD j k,hD k i,hD i j]
  simp only [map_add,Complex.add_re,model]
  ring

end ActualExistingRelativePolynomial

section SameOriginalChartAffinePair
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)
local notation "P" => ASDGeometry.Complement S.completion

private theorem actual_same_native_smooth_rank_form_is_its_affine_pair_polynomial
    (a b : ActualCore S) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle)
    (hA : sameNativeSmoothPrototype S a A Fa) (hB : sameNativeSmoothPrototype S b B Fb)
    (q : P) (w : Fin 3 → TangentSpace (𝓡 4) q) :
    originalGlobalNativeRelativeThreeForm S.bundle A B q w =
      originalWeakNativeRankTransgression S a.val.val b.val.val Fa Fb q w := by
  classical
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let E := S.bundle
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := ASDAdjoint.fiberFiniteDimensional E
  letI := ASDAdjoint.fiberCompleteSpace E
  have hAffine (c : ActualCore S) (C : ASDConfiguration.SmoothSU2Connection E)
      (FC : ASDClosedGraph.TwoForm E) (hC : sameNativeSmoothPrototype S c C FC) :
      C.val.val = ASDAdjoint.addToConnection E S.reference.val.val c.val.val := by
    exact hC.1.trans (actual_unweighted_core_connection_is_native_addition S c)
  let z := originalRelativeNativeChartCenter q
  let L := originalRelativeActualCenterTangentEquiv E q
  let v : Fin 3 → Model 4 := fun i => L.symm (w i)
  have hz : z ∈ originalNativeFrameOpen E q := original_relative_native_actual_center_lies_in_its_own_frame E q
  have hq : originalInverseChart q z = q := original_relative_native_actual_center_chart_reads_its_own_point q
  have hL (x : Model 4) : originalRelativeNativeChartTangent q z (L.symm x) = x := by
    rw [← original_relative_actual_center_tangent_equiv_reads_the_true_mfderiv E q]
    exact L.apply_symm_apply x
  have hh := native_full_chart_relative_form_has_its_intrinsic_polynomial S A B a.val.val b.val.val
    (hAffine a A Fa hA) (hAffine b B Fb hB) Fa Fb hA.2.1 hB.2.1 q z hz v
  let vv (i : Fin 4) := w (if i = 0 then 0 else if i = 1 then 1 else 2)
  have hs (x : Model 4) : (fun _ : Fin 1 => x) = ![x] := by
    funext i
    fin_cases i
    rfl
  let Dp (i : Fin 4) : Model 4 := originalRelativeNativeChartTangent q z
    (v (if i = 0 then 0 else if i = 1 then 1 else 2))
  have hDp : Dp = vv := funext fun i => hL (vv i)
  let value (r : P) (d : Fin 4 → Model 4) : ℝ :=
    nativeRelativeRealNormalization
      (readIntrinsicRelativePolynomial
        (fun i => a.val.val r (fun _ : Fin 1 => d i) - b.val.val r (fun _ : Fin 1 => d i))
        (fun i j => Fa r ![d i,d j]) (fun i j => Fb r ![d i,d j]) 0 1 2)
  change originalRelativeNativeChartForm (originalNativeMatrixColumn E A q)
    (originalNativeMatrixColumn E B q) z v = value (originalInverseChart q z) Dp at hh
  rw [hq,hDp] at hh
  change originalRelativeNativeChartForm (originalNativeMatrixColumn E A q)
    (originalNativeMatrixColumn E B q) z v = _
  rw [hh]
  dsimp only [value]
  simp_rw [hs]
  rw [original_intrinsic_native_polynomial_is_the_three_signed_inner_pairs]
  simp only [vv, originalWeakNativeRankTransgression]
  norm_num

end SameOriginalChartAffinePair

open private literal_signed_integral_tendsto_on_its_fixed_restriction from
  KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

/-- Exact two native completed configurations on one original bundle/reference.
The measure and the actual signed original rank-two form remain unchanged. -/
def ExpectedB2836SameReferenceWeakPairStrongTransgression : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hS : S.GeometryConditions)
      (x y : S.Configuration) (Fref Fa Fb : ASDClosedGraph.TwoForm S.bundle),
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref →
    MemLp (readOriginalFullCurvature S Fref) 2 S.measure →
    sameNativeWeakCurvature S x Fa → sameNativeWeakCurvature S y Fb →
    ∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1),
    originalPairOneRealization S x a → originalPairOneRealization S y b →
    ∃ (an bn : ℕ → ActualCore S)
      (A B : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
      (F H : ℕ → ASDClosedGraph.TwoForm S.bundle),
      Tendsto (fun n => actualCoreOf S (an n)) atTop (𝓝 x) ∧
      Tendsto (fun n => actualCoreOf S (bn n)) atTop (𝓝 y) ∧
      (∀ n, sameNativeSmoothPrototype S (an n) (A n) (F n) ∧
        sameNativeSmoothPrototype S (bn n) (B n) (H n)) ∧
      (∀ d : ℝ≥0∞, d = 2 ∨ d = 4 →
        (∀ n, MemLp (fun q => unitRead S (an n).val.val q - unitRead S (bn n).val.val q) d S.measure) ∧
        MemLp (fun q => unitRead S a q - unitRead S b q) d S.measure ∧
        Tendsto (fun n => eLpNorm (fun q => unitRead S (an n).val.val q - unitRead S (bn n).val.val q -
          (unitRead S a q - unitRead S b q)) d S.measure) atTop (𝓝 0)) ∧
      (∀ n, MemLp (readOriginalFullCurvature S (F n)) 2 S.measure ∧
        MemLp (readOriginalFullCurvature S (H n)) 2 S.measure) ∧
      MemLp (readOriginalFullCurvature S Fa) 2 S.measure ∧
      MemLp (readOriginalFullCurvature S Fb) 2 S.measure ∧
      Tendsto (fun n => eLpNorm (fun q =>
        readOriginalFullCurvature S (F n) q - readOriginalFullCurvature S Fa q)
        2 S.measure) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun q =>
        readOriginalFullCurvature S (H n) q - readOriginalFullCurvature S Fb q)
        2 S.measure) atTop (𝓝 0) ∧
      (∀ n (q : P) (v : Fin 3 → TangentSpace (𝓡 4) q),
        originalGlobalNativeRelativeThreeForm S.bundle (A n) (B n) q v =
          originalWeakNativeRankTransgression S (an n).val.val (bn n).val.val (F n) (H n) q v) ∧
      ∀ i j k : Fin 4,
        let Tn := fun n => originalSmoothNativeMetricTripleRead S (A n) (B n) i j k
        let T := originalWeakNativeMetricTripleRead S a b Fa Fb i j k
        (∀ n, Integrable (Tn n) S.measure) ∧ Integrable T S.measure ∧
        Tendsto (fun n => eLpNorm (Tn n - T) 1 S.measure) atTop (𝓝 0) ∧
        ∀ (D : Set P) (ψ : P → ℝ), Measurable ψ → (∀ q, ‖ψ q‖ ≤ 1) →
          Tendsto (fun n => ∫ q in D, ψ q * Tn n q ∂S.measure) atTop
            (𝓝 (∫ q in D, ψ q * T q ∂S.measure))


theorem the_same_original_reference_pair_has_its_strong_native_rank_two_transgression :
    ExpectedB2836SameReferenceWeakPairStrongTransgression.{u} := by
  classical
  intro K disk ν omega S hν hS x y R Fa Fb P
  letI : MeasurableSpace P := borel P
  intro hR hRfin hFa hFb a b hxa hyb
  obtain ⟨an,A,F,hx,hA,hF,hfa,hFlim⟩ :=
    the_actual_unweighted_core_supplies_its_full_native_curvature_limit S x R Fa hν hS hR hRfin hFa
  obtain ⟨bn,B,H,hy,hB,hH,hfb,hHlim⟩ :=
    the_actual_unweighted_core_supplies_its_full_native_curvature_limit S y R Fb hν hS hR hRfin hFb
  obtain ⟨ha₂,ha₄⟩ := actual_same_core_one_form_two_and_four S hS x a hxa an hx
  obtain ⟨hb₂,hb₄⟩ := actual_same_core_one_form_two_and_four S hS y b hyb bn hy
  have h₂ := strongLp_sub ha₂ hb₂
  have h₄ := strongLp_sub ha₄ hb₄
  have hF₂ := strongLp_from_eLpNorm hF hfa hFlim
  have hH₂ := strongLp_from_eLpNorm hH hfb hHlim
  have hSmooth (n : ℕ) (q : P) (v : Fin 3 → TangentSpace (𝓡 4) q) :
      originalGlobalNativeRelativeThreeForm S.bundle (A n) (B n) q v =
        originalWeakNativeRankTransgression S (an n).val.val (bn n).val.val (F n) (H n) q v :=
    actual_same_native_smooth_rank_form_is_its_affine_pair_polynomial S
      (an n) (bn n) (A n) (B n) (F n) (H n) (hA n) (hB n) q v
  refine ⟨an,bn,A,B,F,H,hx,hy,fun n => ⟨hA n,hB n⟩,?_,
    fun n => ⟨hF n,hH n⟩,hfa,hfb,hFlim,hHlim,hSmooth,?_⟩
  · rintro _ (rfl | rfl)
    · exact eLpNorm_of_strongLp h₂
    · exact eLpNorm_of_strongLp h₄
  · intro i j k Tn T
    have hs := strong_native_relative_coefficients h₂ h₄ hF₂ hH₂ i j k
    have hT : StrongLp 1 S.measure Tn T := by
      apply strongLp_same_values hs
      · intro n
        exact Eventually.of_forall fun q => by
          change originalRelativeCoeffSlot (unitRead S (an n).val.val q - unitRead S (bn n).val.val q)
            (readOriginalFullCurvature S (F n) q) (readOriginalFullCurvature S (H n) q) i j k = Tn n q
          exact (original_relative_metric_triples_are_the_exact_fixed_coefficients
            S (an n).val.val (bn n).val.val (F n) (H n) i j k q).symm.trans
            (hSmooth n q _).symm
      · exact Eventually.of_forall fun q =>
          (original_relative_metric_triples_are_the_exact_fixed_coefficients S a b Fa Fb i j k q).symm
    obtain ⟨hn,h,hlim⟩ := eLpNorm_of_strongLp hT
    have hin (n : ℕ) : Integrable (Tn n) S.measure := memLp_one_iff_integrable.mp (hn n)
    have hi : Integrable T S.measure := memLp_one_iff_integrable.mp h
    refine ⟨hin,hi,hlim,?_⟩
    intro D ψ hψ hb
    exact literal_signed_integral_tendsto_on_its_fixed_restriction D ψ hψ hb Tn T hin hi hlim

end KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
