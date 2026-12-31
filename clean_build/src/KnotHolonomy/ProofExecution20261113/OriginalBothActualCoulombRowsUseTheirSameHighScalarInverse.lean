import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisSuppliesEveryActualDualTimeProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombCoreChartAndOperators
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualCoulombBorel147
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
universe u


section
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open private OrderedSplit OrderedSplit.left OrderedSplit.right pack pack_zero splits
  leftDirections rightDirections parts from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private noDirections scalarWord list_split_sum directionMap pack_directionMap
  derivativeDirections originalDirections pack_eta split_rank
  insertLpSlot insertLpSlot_same mask assembled_read lp_read_list_coord from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

private theorem both_weight_oneform
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    let μ := S.measure
    let ad := ASDAdjoint.AdjointModel
    let r := ASDDomains.coefficientDimension
    let b := ASDDomains.coefficientBasis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Tensor := ASDAdjoint.CovariantTensor E
    let Core (k : ℕ) := ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k
    let Jt (k : ℕ) := ASDDomains.jetMap E J S.atlas g μ A D 1 k
    ∀ (k l : ℕ), l ≤ k →
      (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
      (∀ a : P, @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
        (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
      ∀ (region : Bool → Set P),
        (∀ e, IsOpen (region e)) →
        (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
          (fun _ => True) →
        ∃ W : ASDDomains.JetSpace μ 1 k →L[ℝ] ASDDomains.JetSpace μ 1 l,
          (∀ a : Core k, ∃ v : Core l, W (Jt k a) = Jt l v ∧
            v.val.val = fun q => S.weight q • a.val.val q) ∧
          ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 k)),
            (X : Set (ASDDomains.JetSpace μ 1 k)) = ASDDomains.SobolevJetSet E J S.atlas g μ A D 1 k →
            ∀ x : X, (fun q => (W x.val).ofLp 0 q) =ᵐ[μ]
              fun q => S.weight q • x.val.ofLp 0 q := by
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let g := S.metricData.metric
  let A := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Tensor := ASDAdjoint.CovariantTensor E
  let Smooth {p : ℕ} (T : Tensor p) := CovariantSobolev.SmoothTensor ad T
  let Core (k : ℕ) := ASDDomains.OrbifoldCore E J S.atlas g μ A Dref 1 k
  let Jt (k : ℕ) := ASDDomains.jetMap E J S.atlas g μ A Dref 1 k
  let Jet {p : ℕ} (T : Tensor p) (j : ℕ) (q : P) := CovariantSobolev.jetAt ad g Dref.val T j q
  let Z (j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) 1 j
  let I (j : ℕ) := CovariantSobolev.JetIndex (n := 4) (r := r) 1 j
  let read (T : Tensor 1) (j : ℕ) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j
  let r0 (T : Tensor 1) (q : P) := originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b (T q)
  intro k l hkl hPos hTan region hOpen hRegion hRegular
  classical
  have hLift := (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular).2.2.2
  have hOrb : ASDDomains.OrbifoldScalar E S.atlas S.weight := by
    intro s
    obtain ⟨w,hw,hRead,hDeck,_⟩ := hLift s
    exact ⟨w,hw,hRead,hDeck⟩
  have hNw := OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S hGeom hTan (fun _ => True) hRegular region hOpen hRegion
  have hw := hNw.1
  have hMeasured := hNw.2.2
  have hJetZero {p : ℕ} (T : Tensor p) (q : P) (v : Fin p → Tan q) :
      Jet T 0 q v = T q v := by
    change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
    exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have weighted_product_1 (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
      (T : Tensor 1) (hT : Smooth T) (j : ℕ) (q : P)
      (d : Fin j → Tan q) (v : Fin 1 → Tan q) :
      Jet (fun x => a x • T x) j q (pack 1 j d v) =
        ((splits j).map (fun z =>
          originalRealScalarJet g a ha (OrderedSplit.left z) q
            (scalarWord (leftDirections z d)) •
          Jet T (OrderedSplit.right z) q
            (pack 1 (OrderedSplit.right z) (rightDirections z d) v))).sum := by
    let Ta := originalRealScalarTensor a
    let hTa := original_real_scalar_tensor_smooth a ha
    let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let realEval (q : P) (m : ℕ) := CovariantSobolev.jetAt ℝ g Dr Ta m q
    have realJetEq (m : ℕ) (v : Fin (CovariantSobolev.tensorRank 0 m) → Tan q) :
        realEval q m v = originalRealScalarJet g a ha m q v :=
      (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr Ta hTa
        original_real_trivial_covariant_derivative_smooth_on m q) v).symm
    refine Exists.elim (OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
        S hGeom 0 1 Ta T hTa hT) ?_
    intro C hCspec
    have hC := hCspec.2.2
    have append_empty (q : P) (v : Fin 1 → Tan q) :
        Fin.append (noDirections : Fin 0 → Tan q) v = v := by
      funext i
      fin_cases i
      rfl
    have hCval : C = fun q => a q • T q := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      have hh := hC q 0 noDirections noDirections v
      change Jet C 0 q (pack 1 0 noDirections (Fin.append noDirections v)) =
        (realEval q 0 (pack 0 0 noDirections noDirections)) • Jet T 0 q (pack 1 0 noDirections v) + 0 at hh
      simp only [add_zero, append_empty, pack_zero, hJetZero] at hh
      change C q v = (Ta q noDirections) • T q v at hh
      exact hh
    have hh := hC q j d noDirections v
    change Jet C j q (pack 1 j d (Fin.append noDirections v)) =
      ((parts (List.ofFn d)).map (fun ab =>
        (realEval q ab.1.length (pack 0 ab.1.length ab.1.get noDirections)) •
          Jet T ab.2.length q (pack 1 ab.2.length ab.2.get v))).sum at hh
    rw [hCval] at hh
    simp only [append_empty] at hh
    refine hh.trans ((list_split_sum d (fun n m da du =>
      realEval q n (scalarWord da) • Jet T m q (pack 1 m du v))).trans ?_)
    simp only [realJetEq]
  let Frame (q : P) {n : ℕ} (d : Fin n → Fin 4) :=
    directionMap (CovariantSobolev.metricFrame g q) d
  let source {j : ℕ} (a : I j) (o : OrderedSplit j) : I (OrderedSplit.right o) :=
    (pack 1 (OrderedSplit.right o) (rightDirections o (derivativeDirections 1 j a.1))
      (originalDirections 1 j a.1), a.2)
  let coeff {j : ℕ} (a : I j) (o : OrderedSplit j) (q : P) :=
    originalRealScalarJet g S.weight hw (OrderedSplit.left o) q
      (Frame q (scalarWord (leftDirections o (derivativeDirections 1 j a.1))))
  let CF (q : P) := originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
  have read_entry (T : Tensor 1) (j : ℕ) (q : P) (a : I j) :
      read T j q a = CF q (Jet T j q (Frame q a.1)) a.2 := by
    simp only [read,CovariantSobolev.weightedJet,PiLp.toLp_apply,one_mul,CF]
    rfl
  have product_coeff (T : Tensor 1) (hT : Smooth T) (j : ℕ) (q : P) (a : I j) :
      read (fun x => S.weight x • T x) j q a =
        ((splits j).map fun o => coeff a o q * read T (OrderedSplit.right o) q (source a o)).sum := by
    let d := derivativeDirections 1 j a.1
    let v := originalDirections 1 j a.1
    let Proj : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ := PiLp.proj 2 _ a.2
    have hFrame : Frame q a.1 = pack 1 j (Frame q d) (Frame q v) :=
      (congrArg (Frame q) (pack_eta 1 j a.1)).symm.trans
        (pack_directionMap (CovariantSobolev.metricFrame g q) 1 j d v)
    rw [read_entry]
    change Proj (CF q (Jet (fun x => S.weight x • T x) j q (Frame q a.1))) = _
    rw [hFrame, weighted_product_1 S.weight hw T hT, map_list_sum, map_list_sum]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro o _
    have hLeft : Frame q (scalarWord (leftDirections o d)) =
        scalarWord (leftDirections o (Frame q d)) := by
      calc
        _ = pack 0 (OrderedSplit.left o) (Frame q (leftDirections o d))
            (Frame q (noDirections : Fin 0 → Fin 4)) :=
          pack_directionMap (CovariantSobolev.metricFrame g q) 0 _ _ _
        _ = _ := congrArg (pack 0 (OrderedSplit.left o) (leftDirections o (Frame q d)))
          (Subsingleton.elim _ _)
    have hRight : Frame q (source a o).1 =
        pack 1 (OrderedSplit.right o) (rightDirections o (Frame q d)) (Frame q v) :=
      pack_directionMap (CovariantSobolev.metricFrame g q) 1 (OrderedSplit.right o) _ _
    rw [read_entry]
    change Proj (CF q (_ • Jet T (OrderedSplit.right o) q _)) =
      coeff a o q * Proj (CF q (Jet T (OrderedSplit.right o) q (Frame q (source a o).1)))
    rw [map_smul,map_smul,smul_eq_mul,hRight]
    have hh : coeff a o q = originalRealScalarJet g S.weight hw (OrderedSplit.left o) q
        (scalarWord (leftDirections o (Frame q d))) :=
      congrArg (originalRealScalarJet g S.weight hw (OrderedSplit.left o) q) hLeft
    rw [hh]
  let High := ASDDomains.JetSpace μ 1 k
  let sourceOrder (j : Fin (l+1)) (o : OrderedSplit j.val) : Fin (k+1) :=
    ⟨OrderedSplit.right o, Nat.lt_succ_of_le (calc
      OrderedSplit.right o ≤ OrderedSplit.left o + OrderedSplit.right o := Nat.le_add_left _ _
      _ = j.val := split_rank o
      _ ≤ l := Nat.le_of_lt_succ j.isLt
      _ ≤ k := hkl)⟩
  have term (j : Fin (l+1)) (a : I j.val) (o : OrderedSplit j.val) :
      ∃ M : High →L[ℝ] Lp (Z j.val) 2 μ, ∀ x : High,
        (fun q => M x q a) =ᵐ[μ]
          fun q => coeff a o q * (x.ofLp (sourceOrder j o) q) (source a o) := by
    let n := OrderedSplit.left o
    let m := OrderedSplit.right o
    let d := scalarWord (leftDirections o (derivativeDirections 1 j.val a.1))
    obtain ⟨C, hC, hBound⟩ := hMeasured n
    have hMeas : Measurable (coeff a o) := by
      have hh := hw.continuous.measurable.mul (hBound d).1
      convert hh using 1
      funext q
      change _ = S.weight q * ((S.weight q)⁻¹ * _)
      rw [← mul_assoc,mul_inv_cancel₀ (hPos q).1.ne',one_mul]
      rfl
    have hB (q : P) : ‖coeff a o q‖ ≤ C := by
      have hb := ((hBound d).2.2.1 q).1
      have h := mul_le_of_le_one_left (norm_nonneg ((S.weight q)⁻¹ * coeff a o q)) (hPos q).2
      change ‖(S.weight q)⁻¹ * coeff a o q‖ ≤ C at hb
      have hc : S.weight q * ((S.weight q)⁻¹ * coeff a o q) = coeff a o q := by
        rw [← mul_assoc,mul_inv_cancel₀ (hPos q).1.ne',one_mul]
      have hq : S.weight q * ‖(S.weight q)⁻¹ * coeff a o q‖ = ‖coeff a o q‖ := by
        calc
          _ = ‖S.weight q * ((S.weight q)⁻¹ * coeff a o q)‖ := by
            rw [norm_mul (S.weight q) ((S.weight q)⁻¹ * coeff a o q),
              Real.norm_of_nonneg (hPos q).1.le]
          _ = _ := congrArg norm hc
      exact hq ▸ h.trans hb
    obtain ⟨M, _, hM⟩ := bounded_real_scalar_L2_multiplier μ (F := Z j.val)
      (coeff a o) hMeas C hC.le hB
    let pos := sourceOrder j o
    let sel : Z m →L[ℝ] Z j.val :=
      (insertLpSlot (F := fun _ : I j.val => ℝ) a).comp (PiLp.proj 2 _ (source a o))
    let input : High →L[ℝ] Lp (Z j.val) 2 μ := (sel.compLpL 2 μ).comp (PiLp.proj 2 _ pos)
    refine ⟨M.comp input, fun x => ?_⟩
    filter_upwards [hM (input x),sel.coeFn_compLpL (x.ofLp pos)] with q hq hsel
    change M (input x) q a = _
    rw [hq, PiLp.smul_apply, smul_eq_mul]
    congr 1
    have hins : (sel (x.ofLp pos q)).ofLp a = (x.ofLp pos q) (source a o) := by
      exact insertLpSlot_same (F := fun _ : I j.val => ℝ) a
        ((x.ofLp pos q) (source a o))
    exact (congrArg (fun z : Z j.val => z a) hsel).trans hins
  choose M hM using term
  let entries (j : Fin (l+1)) (a : I j.val) : High →L[ℝ] Lp (Z j.val) 2 μ :=
    ((splits j.val).map (M j a)).sum
  let slot (j : Fin (l+1)) : High →L[ℝ] Lp (Z j.val) 2 μ :=
    ∑ a : I j.val, ((mask a).compLpL 2 μ).comp (entries j a)
  let Low := ASDDomains.JetSpace μ 1 l
  let W : High →L[ℝ] Low :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin (l+1) => Lp (Z j.val) 2 μ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi slot)
  have hReadCore (a : Core k) (j : Fin (l+1)) :
      (fun q => (W (Jt k a)).ofLp j q) =ᵐ[μ]
        read (fun q => S.weight q • a.val.val q) j.val := by
    have hCoe : ∀ i : Fin (k+1), (fun q => (Jt k a).ofLp i q) =ᵐ[μ] read a.val.val i.val :=
      fun i => (a.val.property.2 i).coeFn_toLp
    have hEntry (i : I j.val) :
        (fun q => entries j i (Jt k a) q i) =ᵐ[μ]
          fun q => read (fun q => S.weight q • a.val.val q) j.val q i := by
      let x := Jt k a
      let f (o : OrderedSplit j.val) (q : P) : Z j.val :=
        WithLp.toLp 2 (fun _ => coeff i o q * read a.val.val (OrderedSplit.right o) q (source i o))
      have hTerm (o : OrderedSplit j.val) :
          (fun q => M j i o x q i) =ᵐ[μ] fun q => f o q i := by
        filter_upwards [hM j i o x,ae_all_iff.mpr hCoe] with q hq hall
        rw [hq,hall]
      have hSum := lp_read_list_coord (splits j.val) (fun o => M j i o x) i
        (fun o q => f o q i) (fun o _ => hTerm o)
      filter_upwards [hSum] with q hq
      rw [show entries j i x = ((splits j.val).map (fun o => M j i o x)).sum by
        change ((splits j.val).map (M j i)).sum x = _
        exact map_list_sum (ContinuousLinearMap.apply ℝ _ x) _ |>.trans (congrArg List.sum List.map_map)]
      exact hq.trans (product_coeff a.val.val a.val.property.1 j.val q i).symm
    change (fun q => slot j (Jt k a) q) =ᵐ[μ] _
    have hSum : slot j (Jt k a) =
        ∑ i : I j.val, (mask i).compLpL 2 μ (entries j i (Jt k a)) := by
      simp only [slot,sum_apply]
      exact Finset.sum_congr rfl (fun _ _ => rfl)
    rw [hSum]
    exact assembled_read (fun i => entries j i (Jt k a)) _ hEntry
  have hCore (a : Core k) : ∃ v : Core l, W (Jt k a) = Jt l v ∧
      v.val.val = fun q => S.weight q • a.val.val q := by
    let v : Tensor 1 := fun q => S.weight q • a.val.val q
    have hMem (j : Fin (l+1)) : MemLp (read v j.val) 2 μ :=
      (Lp.memLp ((W (Jt k a)).ofLp j)).ae_eq (hReadCore a j)
    let c : Core l := ⟨⟨v,original_smooth_scalar_mul_tensor E J _ hw 1 _ a.val.property.1,hMem⟩,
      original_orbifold_scalar_mul_tensor E S.atlas _ hOrb 1 _ a.property⟩
    refine ⟨c, ?_, rfl⟩
    apply WithLp.ofLp_injective 2
    funext j
    apply Lp.ext
    exact (hReadCore a j).trans (hMem j).coeFn_toLp.symm
  refine ⟨W,hCore,?_⟩
  intro X hX x
  obtain ⟨mul, _, hMul⟩ := bounded_real_scalar_L2_multiplier μ (F := Z 0)
    S.weight hw.continuous.measurable 1 zero_le_one
    (fun q => by rw [Real.norm_of_nonneg (hPos q).1.le]; exact (hPos q).2)
  let hi : High →L[ℝ] Lp (Z 0) 2 μ := PiLp.proj 2 _ 0
  let lo : Low →L[ℝ] Lp (Z 0) 2 μ := PiLp.proj 2 _ 0
  have heq (a : Core k) : lo (W (Jt k a)) = mul (hi (Jt k a)) := by
    apply Lp.ext
    filter_upwards [hReadCore a 0,hMul (hi (Jt k a)),
      (a.val.property.2 (0 : Fin (k+1))).coeFn_toLp] with q hq hm ha
    change (W (Jt k a)).ofLp 0 q = mul (hi (Jt k a)) q
    rw [hq,hm,show hi (Jt k a) q = read a.val.val 0 q from ha]
    have hRead0 (T : Tensor 1) : read T 0 q = r0 T q := by
      apply PiLp.ext
      intro i
      simp only [read,r0,CovariantSobolev.weightedJet,CovariantSobolev.jetAt,
        CovariantSobolev.iteratedCovariantJet,one_mul,originalTensorReadout_full_value]
      congr 2
      funext v
      exact FiberBundle.extend_apply_self _ _
    change read (fun q => S.weight q • a.val.val q) 0 q =
      S.weight q • read a.val.val 0 q
    rw [hRead0,hRead0]
    change originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b
      (S.weight q • a.val.val q) = _
    rw [map_smul]
  have hClosed : IsClosed {z : High | lo (W z) = mul (hi z)} :=
    isClosed_eq (lo.continuous.comp W.continuous) (mul.continuous.comp hi.continuous)
  have hx : x.val ∈ closure (range (Jt k)) := by
    have h : x.val ∈ (X : Set High) := x.property
    rw [hX] at h
    exact h
  have hTo : x.val ∈ {z : High | lo (W z) = mul (hi z)} :=
    closure_minimal (by rintro z ⟨a, rfl⟩; exact heq a) hClosed hx
  change lo (W x.val) = mul (hi x.val) at hTo
  change (fun q => lo (W x.val) q) =ᵐ[μ] _
  rw [hTo]
  exact hMul (hi x.val)
end

section
open CovariantSobolev (tensorRank)
open private OrderedSplit OrderedSplit.left OrderedSplit.right OrderedSplit.order
  pack pack_zero rank_normal splitNil splits leftDirections rightDirections parts list_splits list_get_eval
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private tensorProduct tensorProduct_apply left_append right_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule
open private CoeffIndex Coeff maps_core_closure
  BoundedDriftCoefficient BoundedDriftCoefficient.mul BoundedDriftCoefficient.fn BoundedDriftCoefficient.mk
  MeasuredDriftTerm MeasuredDriftTerm.coefficient MeasuredDriftTerm.index MeasuredDriftTerm.order MeasuredDriftTerm.mk
  measured_drift_rows split_orders derivativeSlots tensorSlots pack_eta pack_map
  append_scalar prepend_actual ordered_real_adjoint_product firstRealRank real_first_tower
  real_first_read real_first_cover drift_cast_jet list_sum_flatmap linear_list_smul from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace
set_option linter.style.haveILetI false in
private theorem both_native_drift_maps :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun _ => True) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →

  ∀ region : Bool → Set P,
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
      (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
      let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val,by
          change x.val ∈ Native p k
          rw [← hX p k]
          exact x.property⟩;
      let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
      let drift := fun (q : P) (v : Tan q) =>
        (S.weight q)⁻¹ * mvfderiv (𝓡 4) S.weight q v;
      ∃ M : ∀ p k : ℕ, X p k →L[ℝ] X (p+1) k,
        (∀ (p k : ℕ) (a : Core p k) (x : X p k), x.val = coreJet p k a →
          ∃ v : Core (p+1) k, (M p k x).val = coreJet (p+1) k v ∧
            ∀ (q : P) (t : Tan q) (z : Fin p → Tan q),
              v.val.val q (Fin.cons t z) = drift q t • a.val.val q z) ∧
        (∀ (p k : ℕ) (x : X p k) (a : Tensor p), Phys p k x a →
          ∃ v : Tensor (p+1), Phys (p+1) k (M p k x) v ∧
            ∀ᵐ q ∂μ, ∀ (t : Tan q) (z : Fin p → Tan q),
              v q (Fin.cons t z) = drift q t • a q z) := by
  classical
  intro K disk ν omega S G P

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

  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off hGeom hRegular hPos hTan _hAdj
    region hOpen hRegion Tensor Jet Native Core coreJet X hX enc Phys drift
  let r := ASDDomains.coefficientDimension
  let φ := S.weight
  let φi : P → ℝ := fun q => (φ q)⁻¹
  let frame (q : P) := CovariantSobolev.metricFrame g q
  let V := ASDAdjoint.Fiber E
  let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
  let read {p : ℕ} (T : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T j
  let coeff (q : P) (i : Fin r) : V q →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i).comp
      (CFCMetricReadout.originalFiberIsometry (V := V) ad q ASDDomains.coefficientBasis).toContinuousLinearMap
  have coeffRead {p : ℕ} (T : Tensor p) (j : ℕ) (q : P) (a : CoeffIndex r p j) :
      read T j q a = coeff q a.2
        (CovariantSobolev.jetAt ad g Dref.val T j q (fun i => frame q (a.1 i))) := by
    simp only [read, CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
    rfl
  have coreRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q => (coreJet p k a).ofLp j q) =ᵐ[μ] read a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp
  have hNW := OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S hGeom hTan (fun _ => True) hRegular region hOpen hRegion
  have hw := hNW.1
  have hwi := hNW.2.1
  have hNormalized := hNW.2.2
  let W := originalRealScalarJet g φ hw
  let Wi := originalRealScalarJet g φi hwi
  let weightOne := W 1
  let invScalar := originalRealScalarTensor φi
  let plus (n : ℕ) (w : Fin (tensorRank 0 n) → Fin 4) : BoundedDriftCoefficient P :=
    BoundedDriftCoefficient.mk (fun q => (φ q)⁻¹ * W n q (fun i => frame q (w i)))
      (by
        obtain ⟨C, hC, h⟩ := hNormalized n
        exact (h w).1)
      (by
        obtain ⟨C, hC, h⟩ := hNormalized n
        exact ⟨C,hC.le,fun q => ((h w).2.2.1 q).1⟩)
  let minus (n : ℕ) (w : Fin (tensorRank 0 n) → Fin 4) : BoundedDriftCoefficient P :=
    BoundedDriftCoefficient.mk (fun q => φ q * Wi n q (fun i => frame q (w i)))
      (by
        obtain ⟨C, hC, h⟩ := hNormalized n
        exact (h w).2.1)
      (by
        obtain ⟨C, hC, h⟩ := hNormalized n
        exact ⟨C,hC.le,fun q => ((h w).2.2.1 q).2⟩)
  let headWord {l : ℕ} (d : Fin l → Fin 4) (t : Fin 4) :
      Fin (tensorRank 0 (l+1)) → Fin 4 :=
    fun i => pack 1 l d (fun _ => t) (Fin.cast (firstRealRank l) i)
  let term (p k : ℕ) (j : Fin (k+1)) (a : CoeffIndex r (p+1) j.val)
      (s : OrderedSplit j.val) (o : OrderedSplit (OrderedSplit.right s)) :
      MeasuredDriftTerm P r p k :=
    let d := derivativeSlots (p+1) j.val a.1
    let v := tensorSlots (p+1) j.val a.1
    let dl := leftDirections s d
    let dr := rightDirections s d
    let n := OrderedSplit.right o
    MeasuredDriftTerm.mk ⟨n, by
        have hs := split_orders s
        have ho := split_orders o
        have hj := j.isLt
        dsimp [n]
        omega⟩
      (pack p n (rightDirections o dr) (Fin.tail v), a.2)
      (BoundedDriftCoefficient.mul (minus (OrderedSplit.left s) (pack 0 _ dl Fin.elim0))
        (plus (OrderedSplit.left o+1) (headWord (leftDirections o dr) (v 0))))
  let rows (p k : ℕ) (j : Fin (k+1)) (a : CoeffIndex r (p+1) j.val) :=
    (splits j.val).flatMap (fun s => (splits (OrderedSplit.right s)).map (term p k j a s))
  have measured (p k : ℕ) := measured_drift_rows μ r p k (rows p k)
  choose M0 hRows using measured
  have hCover := (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular).2.2.2
  let LiftReal := fun (p : ℕ)
      (a : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) p) =>
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ,
        ContDiffOn ℝ ∞ F U ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
          F z.val v = a (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))
  have hLiftOne : LiftReal 1 weightOne := by
    intro s
    obtain ⟨w, hws, hwRead, _⟩ := hCover s
    exact real_first_cover S hGeom hw s w hws hwRead
  have hLiftInv : LiftReal 0 invScalar := by
    intro s
    obtain ⟨w, hws, hwRead, _, hwPos, _, _⟩ := hCover s
    let pack0 := (continuousMultilinearCurryFin0 ℝ (Model 4) ℝ).symm
    refine ⟨fun x => pack0 ((w x)⁻¹), ?_, ?_⟩
    · exact pack0.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (hws.inv (fun x hx => (hwPos x hx).ne'))
    · intro z v
      exact congrArg Inv.inv (hwRead z)
  have realZero (n : ℕ) (q : P) (v : Fin (tensorRank 0 n) → Tan q) :
      CovariantSobolev.jetAt ℝ g Dr invScalar n q v = Wi n q v :=
    (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr invScalar
      (original_real_scalar_tensor_smooth φi hwi)
      original_real_trivial_covariant_derivative_smooth_on n q) v).symm
  have cancel (q : P) (b a : ℝ) :
      (φ q * b) * ((φ q)⁻¹ * a) = b * a := by
    calc
      _ = (φ q * (φ q)⁻¹) * (b * a) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hPos q).1.ne', one_mul]
  have hCastEval {m n : ℕ} (e : m = n) (A : Tensor m) (q : P) (v : Fin n → Tan q) :
      (cast (congrArg Tensor e) A) q v = A q (fun i => v (Fin.cast e i)) := by
    cases e
    rfl
  have coreBridge (p k : ℕ) (a : Core p k) : ∃ v : Core (p+1) k,
      M0 p k (coreJet p k a) = coreJet (p+1) k v ∧
      ∀ (q : P) (t : Tan q) (z : Fin p → Tan q),
        v.val.val q (Fin.cons t z) = drift q t • a.val.val q z := by
    let T := a.val.val
    obtain ⟨b, hb, hbOrb, hbZero, hbJet⟩ := ordered_real_adjoint_product S hGeom 1 p weightOne T
      (original_real_scalar_jet_smooth g φ hw 1) a.val.property.1
    obtain ⟨c, hc, hcOrb, hcZero, hcJet⟩ := ordered_real_adjoint_product S hGeom 0 (1+p)
      invScalar b (original_real_scalar_tensor_smooth φi hwi) hb
    let h : 0+(1+p) = p+1 := (Nat.zero_add _).trans (Nat.add_comm 1 p)
    let w : Tensor (p+1) := cast (congrArg Tensor h) c
    have castSmooth {m n : ℕ} (e : m = n) (A : Tensor m)
        (ha : CovariantSobolev.SmoothTensor ad A) :
        CovariantSobolev.SmoothTensor ad (cast (congrArg Tensor e) A) := by
      subst n
      exact ha
    have castOrb {m n : ℕ} (e : m = n) (A : Tensor m)
        (ha : ASDAdjoint.OrbifoldSmoothTensor E S.atlas m A) :
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas n (cast (congrArg Tensor e) A) := by
      subst n
      exact ha
    have hSmooth : CovariantSobolev.SmoothTensor ad w := castSmooth h c hc
    have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+1) w :=
      castOrb h c (hcOrb hLiftInv (hbOrb hLiftOne a.property))
    have hTail (q : P) (v : Fin (p+1) → Tan q) :
        (fun i => v (Fin.cast h i)) =
          Fin.append (Fin.elim0 : Fin 0 → Tan q)
            (Fin.append (fun _ : Fin 1 => v 0) (Fin.tail v)) := by
      have hv : (fun i => (Fin.append (fun _ : Fin 1 => v 0) (Fin.tail v))
          (Fin.cast (Nat.add_comm p 1) i)) = v :=
        (prepend_actual (v 0) (Fin.tail v)).trans (Fin.cons_self_tail v)
      rw [append_scalar]
      funext i
      have he := (congrFun hv (Fin.cast h i)).symm
      exact he.trans (congrArg _ (Fin.ext rfl))
    have point (q : P) (t : Tan q) (z : Fin p → Tan q) :
        w q (Fin.cons t z) = drift q t • T q z := by
      rw [hCastEval h c q, hTail, hcZero, hbZero]
      simp only [Fin.cons_zero, Fin.tail_cons, smul_smul]
      change ((φ q)⁻¹ * originalRealScalarJet g φ hw 1 q (fun _ => t)) • T q z = _
      rw [real_first_read]
    have pointJet (j : Fin (k+1)) (q : P) (i : CoeffIndex r (p+1) j.val) :
        read w j.val q i =
          ((rows p k j i).map fun t => BoundedDriftCoefficient.fn (MeasuredDriftTerm.coefficient t) q *
            read T (MeasuredDriftTerm.order t).val q (MeasuredDriftTerm.index t)).sum := by
      let d := derivativeSlots (p+1) j.val i.1
      let v := tensorSlots (p+1) j.val i.1
      let ds := fun l => frame q (d l)
      let vs := fun l => frame q (v l)
      rw [coeffRead]
      have hPack : (fun l => frame q (i.1 l)) = pack (p+1) j.val ds vs := by
        change frame q ∘ i.1 = pack (p+1) j.val (frame q ∘ d) (frame q ∘ v)
        rw [pack_map, pack_eta]
      rw [hPack, drift_cast_jet h, hTail, hcJet, map_list_sum, List.map_map]
      simp only [rows, list_sum_flatmap, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro s _
      simp only [Function.comp_apply]
      rw [hbJet, realZero, linear_list_smul, map_list_sum, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro o _
      simp only [Function.comp_apply]
      rw [smul_smul, map_smul, coeffRead, real_first_tower]
      have hEmpty : (Fin.elim0 : Fin 0 → Tan q) = frame q ∘ Fin.elim0 := by
        funext x
        exact Fin.elim0 x
      have hLeft : pack 0 (OrderedSplit.left s) (leftDirections s ds) Fin.elim0 =
          frame q ∘ pack 0 (OrderedSplit.left s) (leftDirections s d) Fin.elim0 := by
        refine (congrArg (pack 0 (OrderedSplit.left s) (leftDirections s ds)) hEmpty).trans ?_
        exact pack_map (frame q) 0 (OrderedSplit.left s) (leftDirections s d) Fin.elim0
      have hOne :
          (fun l => pack 1 (OrderedSplit.left o) (leftDirections o (rightDirections s ds))
            (fun _ => vs 0) (Fin.cast (firstRealRank (OrderedSplit.left o)) l)) =
          frame q ∘ headWord (leftDirections o (rightDirections s d)) (v 0) := by
        exact congrArg (fun f l => f (Fin.cast (firstRealRank (OrderedSplit.left o)) l))
          (pack_map (frame q) 1 (OrderedSplit.left o) (leftDirections o (rightDirections s d))
            (fun _ => v 0))
      have hInput : pack p (OrderedSplit.right o) (rightDirections o (rightDirections s ds))
          (Fin.tail vs) = frame q ∘ pack p (OrderedSplit.right o)
          (rightDirections o (rightDirections s d)) (Fin.tail v) :=
        pack_map (frame q) p (OrderedSplit.right o) (rightDirections o (rightDirections s d))
          (Fin.tail v)
      change _ = BoundedDriftCoefficient.fn (minus _ _) q * BoundedDriftCoefficient.fn (plus _ _) q * _
      simp only [minus, plus, BoundedDriftCoefficient.mul, term]
      change _ = ((φ q * _) * ((φ q)⁻¹ * _)) * _
      rw [cancel, hLeft, hOne, hInput] <;> rfl
    have hMeasured (j : Fin (k+1)) :
        (fun q => (M0 p k (coreJet p k a)).ofLp j q) =ᵐ[μ] read w j.val := by
      filter_upwards [hRows p k (coreJet p k a) j,
        ae_all_iff.mpr (fun l : Fin (k+1) => coreRead p k a l)] with q hAt hRead
      apply PiLp.ext
      intro i
      rw [hAt i, pointJet j q i]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      exact congrArg (fun x => BoundedDriftCoefficient.fn (MeasuredDriftTerm.coefficient t) q * x (MeasuredDriftTerm.index t)) (hRead (MeasuredDriftTerm.order t))
    let v : Core (p+1) k := ⟨⟨w,hSmooth,fun j =>
      (memLp_congr_ae (hMeasured j)).mp (Lp.memLp _)⟩, hOrb⟩
    refine ⟨v, ?_, point⟩
    apply PiLp.ext
    intro j
    exact Lp.ext ((hMeasured j).trans (coreRead (p+1) k v j).symm)
  let restrict (p k : ℕ) : X p k →L[ℝ] X (p+1) k :=
    ((M0 p k).domRestrict (X p k)).codRestrict (X (p+1) k)
      (maps_core_closure (M0 p k) (coreJet p k) (coreJet (p+1) k)
        (hX p k) (hX (p+1) k)
        (fun a => ⟨(coreBridge p k a).choose, (coreBridge p k a).choose_spec.1⟩))
  refine ⟨restrict, ?_, ?_⟩
  · intro p k a x hx
    obtain ⟨v, hv, h⟩ := coreBridge p k a
    have he : (restrict p k x).val = M0 p k x.val := rfl
    exact ⟨v, (he.trans (congrArg (M0 p k) hx)).trans hv, h⟩
  intro p k x a ha
  let dform (q : P) : Tan q →L[ℝ] ℝ := (φ q)⁻¹ • mvfderiv (𝓡 4) φ q
  let one (q : P) := (continuousMultilinearCurryFin1 ℝ (Model 4) ℝ).symm (dform q)
  let prod : Tensor (1+p) := fun q =>
    tensorProduct (W := Model 4) (V := V q) (one q) (a q)
  let hRank := Nat.add_comm 1 p
  let v : Tensor (p+1) := cast (congrArg Tensor hRank) prod
  have hValue (q : P) (t : Tan q) (z : Fin p → Tan q) :
      v q (Fin.cons t z) = drift q t • a q z := by
    have hRead : (fun i : Fin (1+p) =>
        Fin.cons (α := fun _ : Fin (p+1) => Tan q) t z (Fin.cast hRank i)) =
        Fin.append (fun _ : Fin 1 => t) z := by
      funext i
      have he := (congrFun (prepend_actual t z) (Fin.cast hRank i)).symm
      exact he.trans (congrArg (Fin.append (fun _ : Fin 1 => t) z) (Fin.ext rfl))
    rw [hCastEval hRank prod q, hRead]
    change tensorProduct (one q) (a q) (Fin.append (fun _ : Fin 1 => t) z) = _
    rw [tensorProduct_apply, left_append, right_append] <;> rfl
  have hZero (u : Jet p k) : ∀ᵐ q ∂μ, ∀ i : CoeffIndex r (p+1) 0,
      (M0 p k u).ofLp 0 q i = drift q (frame q (i.1 (0 : Fin (p+1)))) *
        u.ofLp 0 q (Fin.tail i.1,i.2) := by
    filter_upwards [hRows p k u (0 : Fin (k+1))] with q hAt i
    rw [hAt i]
    have hTensor : tensorSlots (p+1) 0 i.1 = i.1 := by
      simpa only [pack_zero] using pack_eta (p+1) 0 i.1
    change ((BoundedDriftCoefficient.fn (minus 0 _) q * BoundedDriftCoefficient.fn (plus 1 _) q) * u.ofLp 0 q
      (pack p 0 _ (Fin.tail (tensorSlots (p+1) 0 i.1)), i.2) + 0) = _
    simp only [pack_zero, add_zero, hTensor, minus, plus]
    change ((φ q * (φ q)⁻¹) * ((φ q)⁻¹ * W 1 q _)) * _ = _
    rw [mul_inv_cancel₀ (hPos q).1.ne', one_mul, real_first_read] <;> rfl
  refine ⟨v, ?_, Filter.Eventually.of_forall hValue⟩
  change (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
      (fun _ => 1) v q) =ᵐ[μ] (fun q => φ q • (M0 p k x.val).ofLp 0 q)
  change (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
      (fun _ => 1) a q) =ᵐ[μ] (fun q => φ q • x.val.ofLp 0 q) at ha
  filter_upwards [ha,hZero x.val] with q hA hZ
  apply PiLp.ext
  intro i
  have hin := congrArg (fun z : Coeff r p 0 => z (Fin.tail i.1,i.2)) hA
  change 1 * coeff q i.2 (v q (fun l => frame q (i.1 l))) =
      φ q * (M0 p k x.val).ofLp 0 q i
  change 1 * coeff q i.2 (a q (fun l => frame q ((Fin.tail i.1) l))) =
      φ q * x.val.ofLp 0 q (Fin.tail i.1,i.2) at hin
  have harg : (fun l : Fin (p+1) => frame q (i.1 l)) =
      Fin.cons (α := fun _ : Fin (p+1) => Tan q) (frame q (i.1 (0 : Fin (p+1)))) (fun l => frame q ((Fin.tail i.1) l)) :=
    (Fin.cons_self_tail (fun l => frame q (i.1 l))).symm
  rw [harg,hValue,hZ i,map_smul,one_mul]
  rw [one_mul] at hin
  rw [hin]
  exact mul_left_comm (drift q (frame q (i.1 (0 : Fin (p+1))))) (φ q)
    (x.val.ofLp 0 q (Fin.tail i.1,i.2))
end

section
open private smooth_smul first_add first_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private smooth_smul_fun first_weight first_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private initialSlots from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighCoulombCoreChartAndOperators
open private maps_core_closure measuredTrace measuredTrace_read traceCoeff traceCoeff_apply traceIndex smooth_native_raw_trace from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace

private theorem actual_both_derivatives :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun _ => True) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →

  ∀ region : Bool → Set P,
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
      (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
      let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val,by
          change x.val ∈ Native p k
          rw [← hX p k]
          exact x.property⟩;
      let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Ah := X 1 s;
        let Xh := X 0 (s+1) × ℝ;
        let Yh := X 0 (s-1);
        ∀ (q₀ : P) (aRef : Tensor 1) (aH : Ah),
          Phys 1 s aH aRef → CovariantSobolev.SmoothTensor ad aRef →
          let Ac := ASDAdjoint.addToConnection E Aref aRef;
          ∀ DA : ASDAdjoint.NativeAdjointConnection E J Ac,
            let ΔA := scalarNativeDeltaCore E J g Ac DA;
            let firstA := fun (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) =>
              fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q;
            let scalar := fun (T : Tensor 0) (q : P) => S.weight q • T q;
            let invScale := fun (T : Tensor 0) (q : P) => (S.weight q)⁻¹ • T q;
            let coeff := fun (T : Tensor 0) =>
              CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T 0;

            ∀ (cR : Tensor 0) (hcR : CovariantSobolev.SmoothTensor ad cR) (tau : Ah),
              Phys 1 s tau (firstA 0 cR hcR) →
              ∃ (dA : Xh →L[ℝ] Ah) (gauge : Ah →L[ℝ] Yh),
                dA (0,1) = tau ∧
                (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = coreJet 0 (s+1) u →
                  ∀ c : ℝ,
                    let f := scalar u.val.val + c • cR;
                    ∀ hf : CovariantSobolev.SmoothTensor ad f,
                      Phys 1 s (dA (x,c)) (firstA 0 f hf)) ∧
                ∀ (b : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T),
                  Phys 1 s b T →
                  (fun q : P => (gauge b).val.ofLp 0 q) =ᵐ[μ]
                    coeff (invScale (originalScalarMetricTrace E g (firstA 1 T hT))) := by
  classical
  intro K disk ν omega S G P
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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off hGeom hReg hWeight hTan hAdj
    region hOpen hRegion Tensor Jet Native Core coreJet X hX enc Phys s Ah Xh Yh q₀ aRef aH
    haH haRef Ac DA ΔA firstA scale invScale coeff cR hcR tau htau
  refine Exists.elim (OriginalASDActualNativeReferenceGradientAndCodifferential.the_same_original_reference_first_derivatives_extend_and_compose_on_the_high_native_domain
      S hGeom X hX) ?_
  intro D hDEx
  refine Exists.elim hDEx ?_
  intro dStar hDall
  have hDCore := hDall.2.2.1
  have hStarSlots := hDall.2.2.2.2.2.1
  refine Exists.elim (both_native_drift_maps S hGeom hReg hWeight hTan hAdj region hOpen hRegion X hX) ?_
  intro M hMall
  have hMPhys := hMall.2
  let r := ASDDomains.coefficientDimension
  let rawTrace (k : ℕ) : Jet 2 k →L[ℝ] Jet 0 k := measuredTrace μ r k
  let value (p : ℕ) (a : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a j
  have coreRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q : P => (coreJet p k a).ofLp j q) =ᵐ[μ] value p a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp
  have traceCore (k : ℕ) (a : Core 2 k) : ∃ v : Core 0 k,
      rawTrace k (coreJet 2 k a) = coreJet 0 k v ∧
      v.val.val = originalScalarMetricTrace E g a.val.val := by
    let t := originalScalarMetricTrace E g a.val.val
    obtain ⟨hs, ho, hp⟩ := smooth_native_raw_trace S hGeom a.val.val a.val.property.1
    have hRead (j : Fin (k+1)) :
        (fun q : P => (rawTrace k (coreJet 2 k a)).ofLp j q) =ᵐ[μ] value 0 t j.val := by
      filter_upwards [measuredTrace_read μ r k (coreJet 2 k a) j,
        coreRead 2 k a j] with q hOut hIn
      apply PiLp.ext
      intro i
      change (rawTrace k (coreJet 2 k a)).ofLp j q =
        traceCoeff r j.val ((coreJet 2 k a).ofLp j q) at hOut
      rw [hOut,hIn,traceCoeff_apply]
      exact (hp j.val q i).symm
    let v : Core 0 k := ⟨⟨t, hs, fun j => (memLp_congr_ae (hRead j)).mp (Lp.memLp _)⟩,
      ho a.property⟩
    refine ⟨v, ?_, rfl⟩
    apply PiLp.ext
    intro j
    exact Lp.ext ((hRead j).trans (coreRead 0 k v j).symm)
  let trc (k : ℕ) : X 2 k →L[ℝ] X 0 k :=
    ((rawTrace k).domRestrict (X 2 k)).codRestrict (X 0 k)
      (maps_core_closure (rawTrace k) (coreJet 2 k) (coreJet 0 k)
        (hX 2 k) (hX 0 k) (fun a => ⟨(traceCore k a).choose,(traceCore k a).choose_spec.1⟩))
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let jv (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j
  let jread {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have hjRead (p k : ℕ) (u : Core p k) (j : Fin (k+1)) :
      (fun q => (coreJet p k u).ofLp j q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) u.val.val j.val :=
    (u.val.property.2 j).coeFn_toLp
  have hs : 4 ≤ s := hGeom.order_admissible
  have hk : s-1+1 = s := by omega
  let lowCore (p m n : ℕ) (h : m ≤ n) (u : Core p n) : Core p m :=
    ⟨⟨u.val.val,u.val.property.1,
      fun j => u.val.property.2 (Fin.castLE (Nat.succ_le_succ h) j)⟩,u.property⟩
  let downRaw (p m n : ℕ) (h : m ≤ n) : Jet p n →L[ℝ] Jet p m :=
    initialSlots h (fun j => Lp (jv p j) 2 μ)
  have downVal (p m n : ℕ) (h : m ≤ n) (x : Jet p n) (j : Fin (m+1)) :
      (downRaw p m n h x).ofLp j = x.ofLp (Fin.castLE (Nat.succ_le_succ h) j) := rfl
  have downCore (p m n : ℕ) (h : m ≤ n) (u : Core p n) :
      downRaw p m n h (coreJet p n u) = coreJet p m (lowCore p m n h u) := by
    apply PiLp.ext
    intro j
    exact Lp.ext ((hjRead p n u (Fin.castLE (Nat.succ_le_succ h) j)).trans
      (hjRead p m (lowCore p m n h u) j).symm)
  let down (p m n : ℕ) (h : m ≤ n) : X p n →L[ℝ] X p m :=
    ((downRaw p m n h).domRestrict (X p n)).codRestrict (X p m)
      (maps_core_closure (downRaw p m n h) (coreJet p n) (coreJet p m)
        (hX p n) (hX p m) (fun u => ⟨lowCore p m n h u,downCore p m n h u⟩))
  have downZero (p m n : ℕ) (h : m ≤ n) (x : X p n) :
      (down p m n h x).val.ofLp 0 = x.val.ofLp 0 := by
    change (downRaw p m n h x.val).ofLp 0 = x.val.ofLp 0
    rw [downVal]
    rfl
  let downScalar : X 0 (s+1) →L[ℝ] X 0 s := down 0 s (s+1) (Nat.le_succ s)
  let downForm : Ah →L[ℝ] X 1 (s-1) := down 1 (s-1) s (Nat.sub_le s 1)
  have hw := (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hReg).2.1
  have hw0 (q : P) : S.weight q ≠ 0 := (hWeight q).1.ne'
  have hwInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (S.weight q)⁻¹) := hw.inv₀ hw0
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := W) (p := p) ad g q b
  have cfc_read {p : ℕ} (T : Tensor p) (q : P) :
      jread T q = reads p q (T q) := by
    apply PiLp.ext
    intro a
    simp [jread,reads,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value] <;> rfl
  have j0_read {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 q = jread T q := by
    apply PiLp.ext
    intro a
    simp only [jread,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    change CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (a.1 j)) q)) a.2 =
      CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => CovariantSobolev.metricFrame g q (a.1 j))) a.2
    simp only [FiberBundle.extend_apply_self] <;> rfl
  have physical_congr {p k : ℕ} {x : X p k} {U V : Tensor p}
      (h : ∀ᵐ q ∂μ, U q = V q) (hU : Phys p k x U) : Phys p k x V := by
    change jread U =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hU
    change jread V =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q)
    filter_upwards [h,hU] with q hq hr
    simp only [cfc_read] at hr ⊢
    rwa [← hq]
  have physical_from_core (p k : ℕ) (u : Core p k) (x : X p k)
      (hx : x.val = coreJet p k u) : Phys p k x (fun q => S.weight q • u.val.val q) := by
    change jread (fun q => S.weight q • u.val.val q) =ᵐ[μ]
      (fun q => S.weight q • x.val.ofLp 0 q)
    rw [hx]
    filter_upwards [hjRead p k u 0] with q hq
    change (coreJet p k u).ofLp 0 q = CovariantSobolev.weightedJet ad g Dref.val b
      (fun _ => 1) u.val.val 0 q at hq
    have hq' : (coreJet p k u).ofLp 0 q = jread u.val.val q :=
      hq.trans (j0_read u.val.val q)
    simp only [cfc_read] at hq' ⊢
    rw [hq']
    exact map_smul (reads p q) _ _
  have physical_add (p k : ℕ) (x y : X p k) (U V : Tensor p)
      (hU : Phys p k x U) (hV : Phys p k y V) : Phys p k (x+y) (U+V) := by
    change jread U =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hU
    change jread V =ᵐ[μ] (fun q => S.weight q • y.val.ofLp 0 q) at hV
    change jread (U+V) =ᵐ[μ] (fun q => S.weight q • (x.val.ofLp 0 + y.val.ofLp 0) q)
    filter_upwards [hU,hV,Lp.coeFn_add (x.val.ofLp 0) (y.val.ofLp 0)] with q hUq hVq hxy
    simp only [cfc_read] at hUq hVq ⊢
    change (reads p q) (U q + V q) = _
    rw [map_add,hUq,hVq,hxy]
    change _ = S.weight q • (x.val.ofLp 0 q + y.val.ofLp 0 q)
    exact (smul_add _ _ _).symm
  have physical_smul (p k : ℕ) (x : X p k) (U : Tensor p) (c : ℝ)
      (hU : Phys p k x U) : Phys p k (c • x) (c • U) := by
    change jread U =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hU
    change jread (c • U) =ᵐ[μ] (fun q => S.weight q • (c • x.val.ofLp 0) q)
    filter_upwards [hU,Lp.coeFn_smul c (x.val.ofLp 0)] with q hUq hc
    simp only [cfc_read] at hUq ⊢
    change (reads p q) (c • U q) = _
    rw [map_smul,hUq,hc,Pi.smul_apply,smul_comm c (S.weight q)]
  have physical_down (p m n : ℕ) (h : m ≤ n) (x : X p n) (T : Tensor p)
      (hT : Phys p n x T) : Phys p m (down p m n h x) T := by
    change jread T =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hT
    change jread T =ᵐ[μ] (fun q => S.weight q • (down p m n h x).val.ofLp 0 q)
    rw [downZero]
    exact hT
  have physical_normalized (p k : ℕ) (x : X p k) (T : Tensor p) (hT : Phys p k x T) :
      (fun q => x.val.ofLp 0 q) =ᵐ[μ] jread (fun q => (S.weight q)⁻¹ • T q) := by
    change jread T =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hT
    filter_upwards [hT] with q hq
    simp only [cfc_read] at hq ⊢
    change _ = (reads p q) ((S.weight q)⁻¹ • T q)
    rw [map_smul,hq,inv_smul_smul₀ (hw0 q)]
  let firstRef (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
  let drift (q : P) (v : Tan q) := (S.weight q)⁻¹ * mvfderiv (𝓡 4) S.weight q v
  have weightCancel (q : P) (v : Tan q) (z : W q) :
      drift q v • (S.weight q • z) = mvfderiv (𝓡 4) S.weight q v • z := by
    rw [smul_smul]
    have hh : drift q v * S.weight q = mvfderiv (𝓡 4) S.weight q v := by
      dsimp [drift]
      field_simp [hw0 q]
    rw [hh]
  refine Exists.elim (both_weight_oneform S hGeom s s le_rfl hWeight hTan region hOpen hRegion hReg) ?_
  intro Wphi hW
  have hWcore := hW.1
  have hWslot := hW.2
  let bNative : Ah := ⟨Wphi aH.val,
    maps_core_closure Wphi (coreJet 1 s) (coreJet 1 s) (hX 1 s) (hX 1 s)
      (fun a => ⟨(hWcore a).choose,(hWcore a).choose_spec.1⟩) aH⟩
  let UPhys (p k : ℕ) (x : X p k) (T : Tensor p) :=
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) T
  have hNative : UPhys 1 s bNative aRef := by
    change jread aRef =ᵐ[μ] (fun q => S.weight q • aH.val.ofLp 0 q) at haH
    change jread aRef =ᵐ[μ] (fun q => (1 : ℝ) • (Wphi aH.val).ofLp 0 q)
    simpa only [one_smul] using haH.trans (hWslot (X 1 s) (hX 1 s) aH).symm
  have hBracket (p m n : ℕ) (hl : n ≤ s) (hm : n < m) (hj : 4 ≤ m) :
      ∃ B : X p m →L[ℝ] X (1+p) n, ∀ (x : X p m) (T : Tensor p), Phys p m x T →
        ∃ TB : Tensor (1+p), Phys (1+p) n (B x) TB ∧
          ∀ᵐ q ∂μ, ∀ v : Fin 1 → Tan q, ∀ w : Fin p → Tan q, TB q (Fin.append v w) =
            originalAdjointCommutator (E.Fiber q) (aRef q v) (T q w) := by
    refine Exists.elim (OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet.the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
        S hGeom q₀ X hX 1 p s m n hl hm hj) ?_
    intro B hBex
    refine Exists.elim hBex ?_
    intro block hBall
    have hblock := hBall.1
    have hPhys := hBall.2.2
    refine ⟨B bNative,?_⟩
    intro x T hx
    let U : Tensor p := fun q => (S.weight q)⁻¹ • T q
    have hx' : UPhys p m x U := by
      change jread U =ᵐ[μ] fun q => (1 : ℝ) • x.val.ofLp 0 q
      simpa only [one_smul] using (physical_normalized p m x T hx).symm
    have hb := hPhys bNative x aRef U hNative hx'
    change jread (block aRef U) =ᵐ[μ] fun q => (1 : ℝ) • (B bNative x).val.ofLp 0 q at hb
    refine ⟨fun q => S.weight q • block aRef U q,?_,?_⟩
    · change jread (fun q => S.weight q • block aRef U q) =ᵐ[μ]
        fun q => S.weight q • (B bNative x).val.ofLp 0 q
      filter_upwards [hb] with q hq
      simp only [cfc_read,one_smul] at hq ⊢
      change reads (1+p) q (S.weight q • block aRef U q) = _
      rw [map_smul,hq]
    · filter_upwards with q v w
      change S.weight q • block aRef U q (Fin.append v w) = _
      rw [hblock]
      let L := originalAdjointCommutatorLinear (E.Fiber q) (aRef q v)
      change S.weight q • L ((S.weight q)⁻¹ • T q w) = L (T q w)
      rw [map_smul,smul_inv_smul₀ (hw0 q)]
  refine Exists.elim (hBracket 0 (s+1) s le_rfl (Nat.lt_succ_self _) (by omega)) ?_
  intro B10 h10Phys
  refine Exists.elim (hBracket 1 s (s-1) (Nat.sub_le s 1) (by omega) hs) ?_
  intro B11 h11Phys
  let dA : Xh →L[ℝ] Ah :=
    (D 0 s + (M 0 s).comp downScalar + B10).comp (ContinuousLinearMap.fst ℝ (X 0 (s+1)) ℝ) +
      (ContinuousLinearMap.snd ℝ (X 0 (s+1)) ℝ).smulRight tau
  let starIn : Ah →L[ℝ] X 1 (s-1+1) := down 1 (s-1+1) s hk.le
  let star : Ah →L[ℝ] Yh := (dStar (s-1)).comp starIn
  let gauge : Ah →L[ℝ] Yh :=
    star + (trc (s-1)).comp ((M 1 (s-1)).comp downForm + B11)
  have gradient_core (u : Core 0 (s+1)) (x : X 0 (s+1))
      (hx : x.val = coreJet 0 (s+1) u) (c : ℝ)
      (hf : CovariantSobolev.SmoothTensor ad (scale u.val.val + c • cR)) :
      Phys 1 s (dA (x,c)) (firstA 0 (scale u.val.val + c • cR) hf) := by
    let U := u.val.val
    let PU := scale U
    have hu : CovariantSobolev.SmoothTensor ad U := u.val.property.1
    have hpu : CovariantSobolev.SmoothTensor ad PU := smooth_smul_fun E J S.weight hw U hu
    have hcu : CovariantSobolev.SmoothTensor ad (c • cR) := smooth_smul E J cR hcR c
    have hU : Phys 0 (s+1) x PU := physical_from_core 0 (s+1) u x hx
    obtain ⟨v,hv,hD⟩ := hDCore 0 s u x hx
    have hD' : Phys 1 s (D 0 s x) (fun q => S.weight q • firstRef 0 U hu q) := by
      have ht := physical_from_core 1 s v (D 0 s x) hD
      have he : v.val.val = firstRef 0 U hu := hv
      rwa [he] at ht
    obtain ⟨TD,hTD,hDrift⟩ := hMPhys 0 s (downScalar x) PU
      (physical_down 0 s (s+1) (Nat.le_succ s) x PU hU)
    obtain ⟨TB,hTB,hBracket⟩ := h10Phys x PU hU
    have h := physical_add 1 s _ _ _ _
      (physical_add 1 s _ _ _ _ (physical_add 1 s _ _ _ _ hD' hTD) hTB)
      (physical_smul 1 s _ _ c htau)
    change Phys 1 s (D 0 s x + M 0 s (downScalar x) + B10 x + c • tau) _
    apply physical_congr _ h
    filter_upwards [hDrift,hBracket] with q hDr hBr
    apply ContinuousMultilinearMap.ext
    intro v
    let t := v 0
    have hv1 : v = ![t] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have hv2 : v = Fin.cons t (0 : Fin 0 → Tan q) := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    have hAppend : Fin.append (![t] : Fin 1 → Tan q) (0 : Fin 0 → Tan q) = ![t] := by
      funext i
      change Fin 1 at i
      rw [Subsingleton.elim i 0]
      rfl
    have hDA := first_connection S aRef DA PU hpu q v
    have hAdd := congrArg (fun Z : Tensor 1 => Z q v)
      (first_add E J g Ac DA PU (c • cR) hpu hcu)
    have hSm := congrArg (fun Z : Tensor 1 => Z q v)
      (first_smul E J g Ac DA cR hcR c)
    have hW := first_weight S S.weight hw U hu q v
    have hV : (fun i : Fin 0 => v i.succ) = 0 := Subsingleton.elim _ _
    have hA : (fun _ : Fin 1 => v 0) = ![t] := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    have hDr' : TD q v = mvfderiv (𝓡 4) S.weight q t • U q 0 := by
      rw [hv2,hDr]
      exact weightCancel q t (U q 0)
    have hBr' : TB q v = originalAdjointCommutator (E.Fiber q) (aRef q ![t]) (PU q 0) :=
      (congrArg (TB q) (hv1.trans hAppend.symm)).trans (hBr ![t] 0)
    change ((S.weight q • firstRef 0 U hu q v + TD q v) + TB q v) +
      c • firstA 0 cR hcR q v = firstA 0 (PU + c • cR) hf q v
    change firstA 0 PU hpu q v = _ at hDA
    change firstA 0 (PU + c • cR) hf q v = firstA 0 PU hpu q v +
      firstA 0 (c • cR) hcu q v at hAdd
    change firstA 0 (c • cR) hcu q v = c • firstA 0 cR hcR q v at hSm
    change firstRef 0 PU hpu q v = _ at hW
    rw [hAdd,hSm,hDA,hA,hV,hW,hV,hDr',hBr']
    have hflip := add_comm (S.weight q • firstRef 0 U hu q v)
      ((mvfderiv (𝓡 4) S.weight q t : ℝ) • U q 0)
    exact congrArg (fun z : ASDAdjoint.Fiber E q =>
      z + originalAdjointCommutator (E.Fiber q) (aRef q ![t]) (PU q 0) +
        c • firstA 0 cR hcR q v) hflip
  have j1_read (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 1 q =
        jread (firstRef p T hT) q := by
    apply PiLp.ext
    intro a
    simp only [jread,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    let v := fun i : Fin (p+1) => CovariantSobolev.metricFrame g q (a.1 i)
    have he := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) v
    change CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val T 1 q v) a.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (firstRef p T hT q v) a.2
    rw [← he] <;> rfl
  have diagIndex (a : Fin 0 → Fin 4) (i : Fin 4) (e : 2 = 0+2) :
      (fun z : Fin 2 => Fin.addCases (m := 0) (n := 2) a
        (fun _ : Fin 2 => i) (Fin.cast e z)) = fun _ : Fin 2 => i := by
    funext z
    fin_cases z <;> rfl
  have gauge_physical (x : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (hx : Phys 1 s x T) :
      (fun q : P => (gauge x).val.ofLp 0 q) =ᵐ[μ]
        coeff (invScale (originalScalarMetricTrace E g (firstA 1 T hT))) := by
    let k := s-1
    let U : Tensor 1 := fun q => (S.weight q)⁻¹ • T q
    have hU : CovariantSobolev.SmoothTensor ad U :=
      smooth_smul_fun E J (fun q => (S.weight q)⁻¹) hwInv T hT
    let j : Fin (k+1+1) := ⟨1,by omega⟩
    have hsP : Phys 1 (k+1) (starIn x) T := physical_down 1 (k+1) s hk.le x T hx
    have hFirst :
        (fun q : P => (starIn x).val.ofLp j q) =ᵐ[μ] jread (firstRef 1 U hU) := by
      have h := (OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets.same_smooth_normalized_physical_value_has_all_its_actual_closure_jets
        S hGeom 1 (k+1) S.weight hw (fun q => (hWeight q).1) (enc 1 (k+1) (starIn x))
        T hT hsP j).1
      filter_upwards [h] with q hq
      exact hq.trans (j1_read 1 U hU q)
    obtain ⟨TD,hTD,hDR⟩ := hMPhys 1 k (downForm x) T
      (physical_down 1 k s (Nat.sub_le s 1) x T hx)
    obtain ⟨TB,hTB,hBR⟩ := h11Phys x T hx
    let mix : X 2 k := M 1 k (downForm x) + B11 x
    have hPhysMix := physical_add 2 k _ _ TD TB hTD hTB
    have hMix :
        (fun q : P => mix.val.ofLp 0 q) =ᵐ[μ] jread (fun q => (S.weight q)⁻¹ • (TD+TB) q) :=
      physical_normalized 2 k mix (TD+TB) hPhysMix
    have hStar := hStarSlots k (starIn x) 0
    have hTr := measuredTrace_read μ r k mix.val 0
    have hAdd := Lp.coeFn_add ((star x).val.ofLp 0) ((trc k mix).val.ofLp 0)
    have hDriftDiag : ∀ᵐ q ∂μ, ∀ v : Tan q, TD q ![v,v] = drift q v • T q ![v] := by
      filter_upwards [hDR] with q hq v
      change TD q (Fin.cons v ![v]) = _
      exact hq v ![v]
    have hBracketDiag : ∀ᵐ q ∂μ, ∀ v : Tan q, TB q ![v,v] =
        originalAdjointCommutator (E.Fiber q) (aRef q ![v]) (T q ![v]) := by
      filter_upwards [hBR] with q hq v
      have hAppend : Fin.append (![v] : Fin 1 → Tan q) (![v] : Fin 1 → Tan q) = ![v,v] := by
        funext i
        fin_cases i <;> rfl
      rw [← hAppend]
      exact hq ![v] ![v]
    let diag (i : Fin 4) (l : (Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension) :
        (Fin 2 → Fin 4) × Fin ASDDomains.coefficientDimension := (fun _ => i,l.2)
    have hStarRead : ∀ᵐ q ∂μ, ∀ l, (star x).val.ofLp 0 q l =
        -(∑ i : Fin 4, jread (firstRef 1 U hU) q (diag i l)) := by
      filter_upwards [hFirst,hStar] with q hF hs l
      change (starIn x).val.ofLp j q = jread (firstRef 1 U hU) q at hF
      have h := hs l
      simp only [Fin.val_zero,CovariantSobolev.tensorRank,diagIndex] at h
      change (star x).val.ofLp 0 q l =
        -(∑ i : Fin 4, (starIn x).val.ofLp j q (diag i l)) at h
      rw [hF] at h
      exact h
    have hTraceRead : ∀ᵐ q ∂μ, ∀ l, (trc k mix).val.ofLp 0 q l =
        -(∑ i : Fin 4, jread (fun q => (S.weight q)⁻¹ • (TD+TB) q) q (diag i l)) := by
      filter_upwards [hMix,hTr] with q hM ht l
      change mix.val.ofLp 0 q = jread (fun q => (S.weight q)⁻¹ • (TD+TB) q) q at hM
      change (measuredTrace μ r k mix.val).ofLp 0 q l = _
      rw [ht,traceCoeff_apply]
      have hidx (i : Fin 4) : traceIndex r 0 i l = diag i l := by
        refine Prod.ext ?_ rfl
        funext z
        fin_cases z <;> rfl
      refine congrArg Neg.neg (Finset.sum_congr rfl ?_)
      intro i _
      exact (congrArg (fun z => mix.val.ofLp 0 q z) (hidx i)).trans
        (congrArg (fun y : jv 2 0 => y (diag i l)) hM)
    have hGaugeRead : (fun q : P => (gauge x).val.ofLp 0 q) =ᵐ[μ]
        (fun q => (star x).val.ofLp 0 q + (trc k mix).val.ofLp 0 q) := by
      filter_upwards [hAdd] with q hq
      exact hq
    exact OriginalASDHighGaugePhysicalDiagonalTrace.the_same_original_high_gauge_diagonal_reads_give_its_literal_physical_trace
      S hw0 hw aRef haRef DA T hT hU TD TB hDriftDiag hBracketDiag
      (fun q => (star x).val.ofLp 0 q) (fun q => (trc k mix).val.ofLp 0 q)
      (fun q => (gauge x).val.ofLp 0 q) hStarRead hTraceRead hGaugeRead
  have hcol : dA (0,1) = tau := by
    change (D 0 s + (M 0 s).comp downScalar + B10) 0 + (1:ℝ) • tau = tau
    rw [map_zero]
    exact (zero_add ((1:ℝ) • tau)).trans (one_smul ℝ tau)
  exact ⟨dA,gauge,hcol,gradient_core,gauge_physical⟩
end

section
open private profile_smoothOn_cover from KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
open private zero_iterated_step from
  KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
open private Coeff real_first_read real_first_cover ordered_real_adjoint_product from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace
private theorem actual_true_column :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun _ => True) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
      (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
      let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val,by
          change x.val ∈ Native p k
          rw [← hX p k]
          exact x.property⟩;
      let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let s := S.order;
        let Ah := X 1 s;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
          (∀ p : P, DA.val (fun q => j q 0) p = 0) →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => χ true q • j q;
  Nonempty P ∧ (∀ e, IsOpen (R e)) ∧
    (∀ e q, q ∈ R e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) ∧
    ∃ (hcR : SmoothTensor ad cR) (tau : Ah), Phys 1 s tau
      (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val cR hcR q) := by
  classical
  intro K disk ν omega S G P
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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off hGeom hRegular hWeight hTan hAdj
    Tensor Jet Native Core coreJet X hX enc Phys s Ah β DA j hj hOrb hpar
    endMap height domain R χ cR
  letI := G.ambientSecondCountable
  let A := ASDAdjoint.addToConnection E Aref β
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom) ?_
  intro U hEndsU
  refine Exists.elim hEndsU ?_
  intro readTime hEndsTime
  refine Exists.elim hEndsTime ?_
  intro p₀ hEnds
  have hUR : U = R := funext hEnds.1
  rw [hUR] at hEnds
  have hd := hEnds.2.1
  have ho := hEnds.2.2.1
  have hreg := hEnds.2.2.2.1
  have ht := hEnds.2.2.2.2.1
  have hr := hEnds.2.2.2.2.2.2.1
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column S hGeom R readTime ho hd hreg hr) ?_
  intro Λ hCutAll
  have hΛ := hCutAll.2.1
  have hcut := hCutAll.2.2.1
  have hχ (e : Bool) : χ e = fun p => Λ e 2 p.val := by
    funext p
    by_cases h : p ∈ R e
    · obtain ⟨z,hz,ha,rfl⟩ := (hreg e p).1 h
      have ez := (ht e _).symm.trans (hr e z hz ha)
      simp only [χ,if_pos h]
      rw [show height (ASDGeometry.endPoint G e z hz).val = z.2.val from ez]
      exact ((hΛ e 2 (by norm_num)).2.1 z).symm
    · simp only [χ, if_neg h]
      exact (image_eq_zero_of_notMem_tsupport (fun ht' => h ((hcut e 2 (by norm_num)).2.1 ht'))).symm
  have hχsmooth (e : Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ e) := by
    rw [hχ e]
    exact (hcut e 2 (by norm_num)).1
  let band (e : Bool) : Set P := {q | q ∈ R e ∧ height q.val ∈ Set.Icc (2 : ℝ) 3}
  have hm := hEnds.2.2.2.2.2.1
  have qinh : Nonempty P := by
    obtain ⟨p,hp⟩ := hCutAll.1
    exact ⟨ASDGeometry.endPoint G false (p,⟨2,by change (0 : ℝ) < 2; norm_num⟩) (hp _)⟩
  have hcSmooth : SmoothTensor ad cR := original_smooth_scalar_mul_tensor E J _ (hχsmooth true) 0 j hj
  refine ⟨qinh,ho,hreg,hcSmooth,?_⟩
  have hReg :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular
  let e := true
  let w := Λ e 2
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition (t - 2)
  have hdψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hwr : ∀ z : cyl, w (endMap e z) = ψ z.2.val := (hΛ e 2 (by norm_num)).2.1
  have hsw : tsupport w ⊆ endMap e '' domain := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := (hΛ e 2 (by norm_num)).2.2 hx
    exact ⟨z,lt_of_lt_of_le (by norm_num : (1:ℝ)<2) hz,hx'⟩
  have hLift : ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C
      ContDiffOn ℝ ∞ lift U ∧
        ∀ k : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν k) lift U := by
    intro s C U lift
    let F := ASDGeometry.uniformizingMap G ν C
    let O := U ∩ F ⁻¹' (endMap e '' domain)
    let time := actualCompletedHeight disk ∘ F
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
    have hF : ContinuousOn F U :=
      C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hx => hx)
    obtain ⟨_,_,_,_,_,_,he⟩ := hReg.2.2.2 s
    have ho : IsOpen O := (he e).1
    have ht : ContDiffOn ℝ ∞ time O := (he e).2.1
    constructor
    · apply profile_smoothOn_cover hU hF ho ht hdψ
      · intro x hx
        obtain ⟨p,_,hp⟩ := hx.2
        change w (F x) = ψ (actualCompletedHeight disk (F x))
        rw [← hp,hwr,actualCompletedHeight_openEnd]
      · exact fun _ hx hw' => ⟨hx,hsw hw'⟩
    · intro k x hx
      exact congrArg w ((S.atlas.charts s).deck_base k x hx)
  let first := AdjointFirstCovariantTensor.firstTensor E J g DA.val cR hcSmooth
  have hFirst : SmoothTensor ad first :=
    AdjointFirstTensorSmooth.firstTensor_smooth E J g DA.val cR hcSmooth
      (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J A DA)
  have hJsect := original_smooth_scalar_tensor_has_smooth_native_section E J j hj
  have hFirstRead (q : P) (v : Fin 1 → Tan q) :
      first q v = (mvfderiv (𝓡 4) (χ e) q (v 0) : ℝ) • j q 0 := by
    have hDer : DA.val (fun p => cR p 0) q =
        χ e q • DA.val (fun p => j p 0) q + (mvfderiv (𝓡 4) (χ e) q).smulRight (j q 0) :=
      DA.val.isCovariantDerivativeOnUniv.leibniz (σ := fun p => j p 0) (g := χ e)
        ((hJsect q).mdifferentiableAt (by simp)) ((hχsmooth e).mdifferentiableAt (by simp))
    rw [hpar,smul_zero,zero_add] at hDer
    refine (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g DA.val cR hcSmooth q) v).trans ?_
    rw [actual_scalar_first_jet_is_native_derivative E J g A DA cR q v,hDer]
    rfl
  have hFirstOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 first := by
    obtain ⟨c,hc,hco,hread,_⟩ := ordered_real_adjoint_product S hGeom 1 0
      (originalRealScalarJet g (χ e) (hχsmooth e) 1) j
      (original_real_scalar_jet_smooth g (χ e) (hχsmooth e) 1) hj
    have hEq : c = first := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      have hv : (Fin.append v (0 : Fin 0 → Tan q) : Fin (1 + 0) → Tan q) = v := by
        funext i
        have hi : i = 0 := Fin.eq_zero i
        rw [hi]
        rfl
      have hr' := hread q v 0
      rw [hv] at hr'
      have hχread := real_first_read g (χ e) (hχsmooth e) q v
      exact hr'.trans ((congrArg (fun x : ℝ => x • j q 0) hχread).trans
        (hFirstRead q v).symm)
    rw [← hEq]
    apply hco _ hOrb
    intro r
    let Aux : ASDSetup.Raw.{u} disk ν omega := {S with weight := χ e}
    have hAux : Aux.GeometryConditions :=
      ⟨hGeom.order_admissible,hGeom.metric,hGeom.volume,hGeom.ambient_smooth,hGeom.ambient_su2,
       hGeom.parallelReduction,hGeom.angular,hGeom.normalReference,hGeom.ends,hGeom.atlasReduction,
       hGeom.coverConnection⟩
    exact real_first_cover Aux hAux (hχsmooth e) r
      (w ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts r).chart)
      (hLift r).1 (fun z => (congrFun (hχ e) (ASDAdjoint.coverPoint ν (S.atlas.charts r).chart z)).symm)
  have hflat (e : Bool) (q : P) (hq : q ∉ band e) : ∃ c : ℝ, χ e =ᶠ[𝓝 q] fun _ => c := by
    rw [hχ e]
    have hc := hcut e 2 (by norm_num)
    by_cases hu : q ∈ R e
    · have htq : readTime e q ∉ Set.Icc (2 : ℝ) 3 := by
        rw [ht e q]
        exact fun h => hq ⟨hu,h⟩
      rcases lt_or_ge (readTime e q) 2 with hl|hl
      · refine ⟨0,?_⟩
        filter_upwards [(ho e).mem_nhds hu, (hm e).1.continuousAt.eventually (gt_mem_nhds hl)] with p hp hp'
        exact hc.2.2.2.1 p hp (le_of_lt hp')
      · have ht' : 2 + 1 < readTime e q := by
          rw [show (2 : ℝ) + 1 = 3 by norm_num]
          exact lt_of_not_ge fun h => htq ⟨hl,h⟩
        refine ⟨1,?_⟩
        filter_upwards [(ho e).mem_nhds hu, (hm e).1.continuousAt.eventually (lt_mem_nhds ht')] with p hp hp'
        exact hc.2.2.2.2.1 p hp (le_of_lt hp')
    · refine ⟨0,?_⟩
      have hn : q ∉ tsupport (fun p : P => Λ e 2 p.val) := fun h => hu (hc.2.1 h)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with p hp
      exact image_eq_zero_of_notMem_tsupport (f := fun x : P => Λ e 2 x.val) hp
  have hw := hReg.2.1
  have hwPos := hReg.2.2.1
  have hWeightCover := hReg.2.2.2
  let invW : P → ℝ := fun q => (S.weight q)⁻¹
  have hInvW : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ invW := hw.inv₀ (fun q => (hwPos q).1.ne')
  let a := originalRealScalarTensor invW
  let column : ASDAdjoint.CovariantTensor E 1 := fun q => invW q • first q
  obtain ⟨c, hc, hOrb, hValue, _⟩ :=
    OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule.the_actual_real_adjoint_tensor_product_has_native_smoothness_and_exact_first_leibniz_rule
      S hGeom 0 1 a first (original_real_scalar_tensor_smooth invW hInvW) hFirst
  have hEq : c = column := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    let z : Fin 0 → Tan q := 0
    have hzv : (Fin.append z v : Fin (0 + 1) → Tan q) = v := by
      funext i
      have he : i = Fin.natAdd 0 i := Fin.ext (by simp)
      nth_rw 1 [he]
      exact Fin.append_right z v i
    have h := hValue q z v
    change c q (Fin.append z v) = invW q • first q v at h
    rw [hzv] at h
    exact h
  have hColumnSmooth : CovariantSobolev.SmoothTensor ad column := hEq ▸ hc
  have hColumnOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 column := by
    rw [← hEq]
    apply hOrb _ hFirstOrb
    intro s
    obtain ⟨w, hws, hwr, _, hwPos, _, _⟩ := hWeightCover s
    let pack := (continuousMultilinearCurryFin0 ℝ (Model 4) ℝ).symm
    refine ⟨fun x => pack ((w x)⁻¹), ?_, ?_⟩
    · exact pack.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (hws.inv (fun x hx => (hwPos x hx).ne'))
    · intro z v
      exact congrArg Inv.inv (hwr z)

  let B : Set P := {q | q.val ∈ originalCompletionCompactBody disk 3}
  have hBClosed : IsClosed B :=
    (original_completion_compact_body_isCompact disk 3).isClosed.preimage
      (continuous_subtype_val : Continuous (Subtype.val : P → Completion.Ambient disk))
  have hB : MeasurableSet B := hBClosed.measurableSet
  have hFinite : μ B < ⊤ :=
    OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume.the_actual_original_measure_is_finite_on_each_completed_compact_body
      S hGeom 3
  have hOutside (q : P) (hq : q ∉ B) : column q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    have htq : 3 < height q.val := by
      obtain ⟨e',z,ht',hz⟩ :=
        original_completion_outside_compact_body_on_original_open_end G 3 (by norm_num) q hq
      change 3 < actualCompletedHeight disk q.val
      rw [← hz,actualCompletedHeight_openEnd]
      exact ht'
    obtain ⟨c,hc⟩ := hflat e q (fun h => htq.not_ge h.2.2)
    have d0 : mvfderiv (𝓡 4) (χ e) q = 0 := by
      have he := hc.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
      ext v
      simpa [mvfderiv] using DFunLike.congr_fun he v
    have hFirstZero : first q v = 0 := by
      rw [hFirstRead,d0]
      change (0:ℝ) • j q 0 = 0
      exact zero_smul ℝ _
    change invW q • first q v = 0
    rw [hFirstZero, smul_zero]
  have hAllOutside (j : ℕ) :
      ∀ (V : Fin (CovariantSobolev.tensorRank 1 j) → CovariantSobolev.VectorField (n := 4) (M := P))
        (q : P), q ∈ Bᶜ → CovariantSobolev.iteratedCovariantJet ad g Dref.val column j V q = 0 := by
    induction j with
    | zero =>
      intro V q hq
      simp [CovariantSobolev.iteratedCovariantJet, hOutside q hq]
    | succ j ih =>
      exact zero_iterated_step g Dref.val column hBClosed.isOpen_compl j ih
  let coeff (j : ℕ) := CovariantSobolev.weightedJet ad g Dref.val
    ASDDomains.coefficientBasis (fun _ => 1) column j
  have hMem (j : ℕ) : MemLp (coeff j) 2 μ := by
    let Value := Coeff ASDDomains.coefficientDimension 1 j
    letI : MeasurableSpace Value := borel Value
    letI : BorelSpace Value := ⟨rfl⟩
    have hMeas : AEStronglyMeasurable (coeff j) μ :=
      (OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 1 column hColumnSmooth (fun _ => 1) measurable_const j).aestronglyMeasurable
    obtain ⟨A, _, hBound⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hGeom 1 column hColumnSmooth hColumnOrb 3 j
    have hRestr : MemLp (coeff j) 2 (μ.restrict B) := by
      letI : IsFiniteMeasure (μ.restrict B) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using hFinite⟩
      exact MemLp.of_bound hMeas.restrict A ((ae_restrict_mem hB).mono (fun q hq => (hBound q hq).1))
    have hInd : B.indicator (coeff j) = coeff j := by
      funext q
      by_cases hq : q ∈ B
      · exact indicator_of_mem hq _
      · rw [indicator_of_notMem hq]
        symm
        apply PiLp.ext
        intro i
        have hz : CovariantSobolev.jetAt ad g Dref.val column j q
            (fun l => CovariantSobolev.metricFrame g q (i.1 l)) = 0 :=
          hAllOutside j _ q hq
        simp [coeff, CovariantSobolev.weightedJet, hz]
    exact hInd ▸ (memLp_indicator_iff_restrict hB).mpr hRestr

  let u : Core 1 s := ⟨⟨column,hColumnSmooth,fun i => hMem i.val⟩,hColumnOrb⟩
  have hu : coreJet 1 s u ∈ (X 1 s : Set (Jet 1 s)) := by
    rw [hX]
    exact subset_closure (mem_range_self u)
  let tau : Ah := ⟨coreJet 1 s u,hu⟩
  let W := ASDAdjoint.Fiber E
  let b := ASDDomains.coefficientBasis
  let jv (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j
  let jread {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have hjRead (p k : ℕ) (u : Core p k) (j : Fin (k+1)) :
      (fun q => (coreJet p k u).ofLp j q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) u.val.val j.val :=
    (u.val.property.2 j).coeFn_toLp
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := W) (p := p) ad g q b
  have cfc_read {p : ℕ} (T : Tensor p) (q : P) :
      jread T q = reads p q (T q) := by
    apply PiLp.ext
    intro a
    simp [jread,reads,CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value] <;> rfl
  have j0_read {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0 q = jread T q := by
    apply PiLp.ext
    intro a
    simp only [jread,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    change CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (a.1 j)) q)) a.2 =
      CovariantSobolev.metricFiberCoefficient ad b q
      (T q (fun j => CovariantSobolev.metricFrame g q (a.1 j))) a.2
    simp only [FiberBundle.extend_apply_self] <;> rfl
  have physical_congr {p k : ℕ} {x : X p k} {U V : Tensor p}
      (h : ∀ᵐ q ∂μ, U q = V q) (hU : Phys p k x U) : Phys p k x V := by
    change jread U =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q) at hU
    change jread V =ᵐ[μ] (fun q => S.weight q • x.val.ofLp 0 q)
    filter_upwards [h,hU] with q hq hr
    simp only [cfc_read] at hr ⊢
    rwa [← hq]
  have physical_from_core (p k : ℕ) (u : Core p k) (x : X p k)
      (hx : x.val = coreJet p k u) : Phys p k x (fun q => S.weight q • u.val.val q) := by
    change jread (fun q => S.weight q • u.val.val q) =ᵐ[μ]
      (fun q => S.weight q • x.val.ofLp 0 q)
    rw [hx]
    filter_upwards [hjRead p k u 0] with q hq
    change (coreJet p k u).ofLp 0 q = CovariantSobolev.weightedJet ad g Dref.val b
      (fun _ => 1) u.val.val 0 q at hq
    have hq' : (coreJet p k u).ofLp 0 q = jread u.val.val q :=
      hq.trans (j0_read u.val.val q)
    simp only [cfc_read] at hq' ⊢
    rw [hq']
    exact map_smul (reads p q) _ _
  refine ⟨tau,physical_congr ?_ (physical_from_core 1 s u tau rfl)⟩
  refine Filter.Eventually.of_forall fun q => ?_
  change S.weight q • ((S.weight q)⁻¹ • first q) = first q
  exact smul_inv_smul₀ (hWeight q).1.ne' _
end

theorem the_same_two_reducible_ends_have_their_actual_physical_rows_and_cartan_cutoff_column :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let k := S.order+1;
  let h := S.order-1;
  let CoreAll := fun n => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 n;
  let jetAll := fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 n;
  ∀ (Xall : (p n : ℕ) → Submodule ℝ (ASDDomains.JetSpace μ p n))
    (hXall : ∀ p n, (Xall p n : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n),
  let Xs := Xall 0;
  let X := Xs 2;
  let Y := Xs 0;
  let Ah := Xall 1 S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (a : Ah) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order :=
    ⟨a.val,by
      change a.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order
      rw [← hXall 1 S.order]
      exact a.property⟩;
  let Phys := fun (a : Ah) (t : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ (enc a) t;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let cR : Tensor 0 := fun p => χ true p • j p;
  let firstA := fun (p : ℕ) (v : Tensor p) (hv : SmoothTensor ad v) =>
    fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q;
  let U := Xs k;
  let V := Xs h;
  (∀ q : P, DA.val (fun p => j p 0) q = 0) ∧
  ∃ (hcR : SmoothTensor ad cR) (tau : Ah) (dA : (U × ℝ) →L[ℝ] Ah) (raw : Ah →L[ℝ] V),
      Phys tau (firstA 0 cR hcR) ∧ dA (0,1) = tau ∧
      (∀ (u : CoreAll k) (x : U), x.val = jetAll k u →
        ∀ c : ℝ, let v := (fun p => φ p • u.val.val p) + c • cR;
          ∀ hv : SmoothTensor ad v, Phys (dA (x,c)) (firstA 0 v hv)) ∧
      (∀ (a : Ah) (T' : Tensor 1) (hT : SmoothTensor ad T'),
        Phys a T' →
        (fun q : P => (raw a).val.ofLp 0 q) =ᵐ[μ]
          weightedJet ad g Dref.val b (fun _ => 1)
            (fun q => (φ q)⁻¹ • originalScalarMetricTrace E g (firstA 1 T' hT) q) 0) := by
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
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hAdj hTan μ Z
  letI : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight k h CoreAll jetAll Xall hXall
    Xs X Y Ah Tensor enc Phys zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom cR firstA U V
  have hXs : ∀ n, (Xs n : Set (Jet n)) = Native n := hXall 0
  have hpar :=
    (OriginalCartanAxisSuppliesEveryActualDualTimeProfile.the_same_original_axis_supplies_every_dual_cartan_time_profile
      S hS hAdj hTan hWeight X Y (hXs 2) (hXs 0) β DA j hj hOrb hj0 hCom).2.1
  have hw :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight).2.2.1
  have hNative : SmoothTensor ad β :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J
      AdjointModelIdentification.modelIdentification Aref Dref β DA
  let aNative : Ah := ⟨aH.val,by
    change aH.val ∈ (Xall 1 S.order : Set _)
    rw [hXall]
    exact aH.property⟩
  have hβ : Phys aNative β := hAWeighted
  have hC := actual_true_column S hS hWeight hw hTan hAdj Xall hXall β DA j hj hOrb hpar
  obtain ⟨q₀⟩ := hC.1
  refine Exists.elim hC.2.2.2 ?_
  intro hcR hTau
  refine Exists.elim hTau ?_
  intro tau htau
  have hPair := actual_both_derivatives S hS hWeight hw hTan hAdj R hC.2.1 hC.2.2.1
    Xall hXall q₀ β aNative hβ hNative DA cR hcR tau htau
  refine Exists.elim hPair ?_
  intro dA hEx
  refine Exists.elim hEx ?_
  intro raw hMaps
  exact ⟨hpar, hcR, tau, dA, raw, htau, hMaps⟩

end KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse

end

attribute [local instance high] actualCoulombBorel147
