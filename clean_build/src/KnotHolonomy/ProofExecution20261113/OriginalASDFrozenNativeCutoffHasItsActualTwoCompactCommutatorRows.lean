import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

open KnotHolonomy.Dots.Development.GaugeGeometry
open private rowProductL rowProductL_read nativeTargetEquiv targetRead_compact dense_core_map oneSlot oneSlot_read wedgeCoeff unitVec preferredOrientationSign native_hodge_on_metricFrame native_trace_on_metricFrame measurable_preferred_orientation nativeSelfDualLinear equal_core_jets_give_same_weighted_derivative from KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

universe u


section Multiplication

variable {P V W : Type*} [MeasurableSpace P] (μ : Measure P)
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private abbrev RowProduct := WithLp 2 (Lp V 2 μ × Lp W 2 μ)

private theorem bounded_row_multiplication {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace V] [CompleteSpace W]
    (c : P → U →L[ℝ] WithLp 2 (V × W)) (hc : AEStronglyMeasurable c μ)
    (B : ℝ) (hB : ∀ᵐ q ∂μ, ‖c q‖ ≤ B) :
    ∃ Kmap : Lp U 2 μ →L[ℝ] RowProduct (V := V) (W := W) μ,
      ∀ x, (fun q => WithLp.toLp 2 ((Kmap x).ofLp.1 q, (Kmap x).ofLp.2 q)) =ᵐ[μ]
        fun q => c q (x q) := by
  let L := WithLp 2 (V × W)
  let E : (U →L[ℝ] L) →L[ℝ] U →L[ℝ] L := (ContinuousLinearMap.apply ℝ L).flip
  have hcLp : MemLp c ∞ μ := memLp_top_of_bound hc B hB
  let : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let M : Lp U 2 μ →L[ℝ] Lp L 2 μ := E.holderL μ ∞ 2 2 (hcLp.toLp c)
  refine ⟨(rowProductL μ).comp M, fun x => ?_⟩
  filter_upwards [rowProductL_read μ (M x), E.coeFn_holder (r := 2) (hcLp.toLp c) x,
    hcLp.coeFn_toLp] with q hrow hM hcq
  change WithLp.toLp 2 (((rowProductL μ (M x)).ofLp.1) q, ((rowProductL μ (M x)).ofLp.2) q) = _
  rw [hrow]
  change E.holder 2 (hcLp.toLp c) x q = _
  rw [hM, hcq]
  rfl

end Multiplication

section LiteralRows

variable {X A : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

private abbrev NativeOne := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => X) A
private abbrev NativeTwo := X [⋀^Fin 2]→L[ℝ] A

private def cutoffTensor (d : X →L[ℝ] ℝ) (b : NativeOne (X := X) (A := A)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A where
  toFun w := d (w 0) • oneSlot b (w 1)
  map_update_add' := by
    intro _ w i x y
    fin_cases i <;> simp [map_add, add_smul, smul_add]
  map_update_smul' := by
    intro _ w i s x
    fin_cases i <;> simp [map_smul, smul_smul, mul_comm]
  cont := (d.continuous.comp (continuous_apply 0)).smul
    ((oneSlot b).continuous.comp (continuous_apply 1))

private theorem cutoffTensor_read (d : X →L[ℝ] ℝ) (b : NativeOne (X := X) (A := A))
    (U V : X) : cutoffTensor d b ![U,V] = d U • b ![V] :=
  congrArg (d U • ·) (oneSlot_read b V)

private def antisymmetricPart
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A) :
    NativeTwo (X := X) (A := A) := by
  refine ⟨T - T.domDomCongr (Equiv.swap 0 1), ?_⟩
  intro w i j he hne
  have he01 : w 0 = w 1 := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hs : (fun i => w (Equiv.swap (0 : Fin 2) 1 i)) = w := by
    funext i
    fin_cases i <;> simp [he01]
  change T w - T (fun i => w (Equiv.swap (0 : Fin 2) 1 i)) = 0
  rw [hs, sub_self]

private theorem antisymmetricPart_read
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A) (U V : X) :
    antisymmetricPart T ![U,V] = T ![U,V] - T ![V,U] := by
  have hs : (fun i => ![U,V] (Equiv.swap (0 : Fin 2) 1 i)) = ![V,U] := by
    funext i
    fin_cases i <;> simp
  change T ![U,V] - T (fun i => ![U,V] (Equiv.swap (0 : Fin 2) 1 i)) = _
  rw [hs]

private def tracePart (v : Fin 4 → X) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 0 => X) A :=
  ContinuousMultilinearMap.constOfIsEmpty ℝ _
    (∑ i : Fin 4, ∑ j : Fin 4, Q i j • T ![v i,v j])

end LiteralRows

section Coefficient

private abbrev Coordinate (p : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0

private abbrev PointRows := WithLp 2 (Coordinate 0 × Coordinate 2)

private def modelEntry (x : Fin 4 → ℝ) (y : Coordinate 1) (i j : Fin 4) :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) :=
  x i • originalCFCCoefficientSlot ASDDomains.coefficientDimension 1 (fun _ => j) y

private def modelExterior (x : Fin 4 → ℝ) (y : Coordinate 1) (i j : Fin 4) :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) :=
  modelEntry x y i j - modelEntry x y j i

private def modelRowsValue (sign : ℝ) (x : Fin 4 → ℝ) (y : Coordinate 1) : PointRows :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun idx => (∑ i : Fin 4, modelEntry x y i i) idx.2),
      WithLp.toLp 2 (fun idx =>
        let t : Fin 2 → Fin 4 := idx.1
        ((1 / 2 : ℝ) • (modelExterior x y (t 0) (t 1) +
          sign • (∑ k : Fin 6, wedgeCoeff (unitVec (t 0)) (unitVec (t 1)) k •
            modelExterior x y
              (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
              (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))))) idx.2))

private def modelRows (sign : ℝ) : (Fin 4 → ℝ) →L[ℝ] Coordinate 1 →L[ℝ] PointRows :=
  (LinearMap.mk₂ ℝ (modelRowsValue sign)
    (by
      intro x y z
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
        simp only [modelRowsValue, modelExterior, modelEntry, WithLp.equiv_apply,
          WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.toLp_apply,
          PiLp.add_apply, Pi.add_apply, add_smul, add_sub_add_comm,
          smul_add, Finset.sum_add_distrib]; all_goals abel)
    (by
      intro a x y
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
        simp only [modelRowsValue, modelExterior, modelEntry, WithLp.equiv_apply,
          WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.toLp_apply,
          PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← smul_sub, ← Finset.smul_sum, smul_comm _ a, ← smul_add])
    (by
      intro x y z
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
        simp only [modelRowsValue, modelExterior, modelEntry, WithLp.equiv_apply,
          WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.toLp_apply,
          PiLp.add_apply, map_add, add_sub_add_comm,
          smul_add, Finset.sum_add_distrib]; all_goals abel)
    (by
      intro a x y
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
        simp only [modelRowsValue, modelExterior, modelEntry, WithLp.equiv_apply,
          WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.toLp_apply,
          PiLp.smul_apply, map_smul, ← smul_sub, ← Finset.smul_sum,
          smul_comm _ a, ← smul_add])).toContinuousBilinearMap

set_option linter.style.haveILetI false in
private theorem measurable_cutoff_derivative
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := G.ambientSecondCountable;
    letI : MeasurableSpace P := borel P;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let Lin := Model 4 →L[ℝ] Model 4;
    (∀ a : P, @Measurable P Lin (borel P) (borel Lin)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      let dχ : ∀ q : P, Tan q →L[ℝ] ℝ := fun q => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q;
      Measurable (fun (q : P) (i : Fin 4) => dχ q (CovariantSobolev.metricFrame g q i)) := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle (𝓡 4) P) := borel _
  letI : BorelSpace (TangentBundle (𝓡 4) P) := ⟨rfl⟩
  intro Tan Lin hTan χ hχ dχ
  apply Measurable.of_eval
  intro i
  have hFrame : Measurable
      (fun q : P => (⟨q, CovariantSobolev.metricFrame g q i⟩ : TangentBundle (𝓡 4) P)) :=
    original_actual_preferred_CFC_metric_frame_measurable g hTan i
  let f := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)) ∘ tangentMap (𝓡 4) 𝓘(ℝ,ℝ) χ
  have hf : Continuous f :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous.comp
      (hχ.continuous_tangentMap (by simp))
  exact hf.snd.measurable.comp hFrame

end Coefficient

set_option linter.style.haveILetI false in
private theorem literal_cutoff_rows
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    let P := ASDGeometry.Complement G;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let _F := ASDAdjoint.Fiber E;
    ∀ (d : ∀ q : P, Tan q →L[ℝ] ℝ) (b : ASDAdjoint.CovariantTensor E 1) (q : P),
      let e := CovariantSobolev.metricFrame g q;
      let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q
          ASDDomains.coefficientBasis (T q);
      let C := fun z => cutoffTensor (d z) (b z);
      let tr : ASDAdjoint.CovariantTensor E 0 := fun z =>
        tracePart (CovariantSobolev.tangentFrame z) (CovariantSobolev.metricGram g z)⁻¹ (C z);
      let A : ASDClosedGraph.TwoForm E := fun z => antisymmetricPart (C z);
      modelRows (preferredOrientationSign G q) (fun i => d q (e i)) (val 1 b) =
        WithLp.toLp 2 (val 0 tr, val 2 (fun z =>
          (ASDClosedGraph.selfDualPart E g A z).toContinuousMultilinearMap)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P Tan F d b q e val C tr A
  let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q
    ASDDomains.coefficientBasis
  let x : Fin 4 → ℝ := fun i => d q (e i)
  let r := ASDDomains.coefficientDimension
  have hslot (i : Fin 4) :
      originalCFCCoefficientSlot r 1 (fun _ => i) (val 1 b) = I (b q ![e i]) := by
    apply PiLp.ext
    intro j
    have he : (fun _ : Fin 1 => e i) = ![e i] := by
      funext k
      have hk : k = 0 := Fin.eq_zero k
      subst k
      rfl
    change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis q
      (b q (fun _ : Fin 1 => e i)) j = _
    rw [he]
    rfl
  have hbil (i j : Fin 4) :
      modelEntry x (val 1 b) i j = I (C q ![e i,e j]) := by
    unfold modelEntry
    rw [hslot, cutoffTensor_read, map_smul]
  have hanti (i j : Fin 4) :
      modelExterior x (val 1 b) i j = I (A q ![e i,e j]) := by
    simp only [modelExterior, hbil]
    change _ = I (antisymmetricPart (C q) ![e i,e j])
    rw [antisymmetricPart_read, map_sub]
  change modelRowsValue (preferredOrientationSign G q) x (val 1 b) = _
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply PiLp.ext
    intro idx
    change (∑ i : Fin 4, modelEntry x (val 1 b) i i) idx.2 =
      I (tr q (fun j => e (idx.1 j))) idx.2
    simp only [hbil, ← map_sum]
    have hTrace := native_trace_on_metricFrame G g q (C q)
    have ht (w : Fin 0 → Tan q) : tr q w = ∑ i : Fin 4, C q ![e i,e i] := hTrace
    rw [ht]
  · apply PiLp.ext
    intro idx
    let t : Fin 2 → Fin 4 := idx.1
    have hw : (fun j : Fin 2 => e (t j)) = ![e (t 0),e (t 1)] := by
      funext j
      fin_cases j <;> simp
    change ((1 / 2 : ℝ) • (modelExterior x (val 1 b) (t 0) (t 1) +
      preferredOrientationSign G q • (∑ k : Fin 6,
        wedgeCoeff (unitVec (t 0)) (unitVec (t 1)) k •
          modelExterior x (val 1 b)
            (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))))) idx.2 =
      I ((ASDClosedGraph.selfDualPart E g A q) (fun j : Fin 2 => e (t j))) idx.2
    rw [hw]
    have hstar :
        ASDGeometry.hodgeAt G g q (A q) ![e (t 0),e (t 1)] =
          preferredOrientationSign G q • (∑ k : Fin 6,
            wedgeCoeff (unitVec (t 0)) (unitVec (t 1)) k •
              A q ![e (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)),
                e (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))]) :=
      native_hodge_on_metricFrame G g q (A q) (t 0) (t 1)
    have hstarI := congrArg (fun x : F q => I x) hstar
    simp only [map_smul, map_sum] at hstarI
    simp only [ASDClosedGraph.selfDualPart, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, hanti, map_smul, map_add]
    rw [hstarI]

section CoreCutoff

set_option linter.style.haveILetI false in
private theorem native_scalar_product_first
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    let E := S.bundle;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    let Tan := TangentSpace (𝓡 4) (M := P);
    S.GeometryConditions →
    ∀ (ψ : P → ℝ) (b : ASDAdjoint.CovariantTensor E 1),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ → CovariantSobolev.SmoothTensor ad b →
      ∀ (q : P) (U V : Tan q),
        let dψ : Tan q →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) ψ q;
        CovariantSobolev.jetAt ad g D.val (fun z => ψ z • b z) 1 q ![U,V] =
          dψ U • b q ![V] + ψ q • CovariantSobolev.jetAt ad g D.val b 1 q ![U,V] := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro E g D ad Tan hGeom ψ b hψ hb
  let B : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 0 :=
    fun z => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (ψ z)
  have hBval (q : P) (w : Fin 0 → Tan q) : B q w = ψ q := rfl
  have hB : CovariantSobolev.SmoothTensor ℝ B := by
    apply (TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ B).2
    intro z _
    exact (hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm z)).contDiffOn
  let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
  obtain ⟨c, _, _, hc⟩ :=
    OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
      S hGeom 0 1 B b hB hb
  have hzero (z : P) (V : Tan z) : c z ![V] = ψ z • b z ![V] := by
    have h := hc z 0 0 0 ![V]
    rw [List.ofFn_zero] at h
    change CovariantSobolev.jetAt ad g D.val c 0 z _ =
      CovariantSobolev.jetAt ℝ g Dr B 0 z _ •
        CovariantSobolev.jetAt ad g D.val b 0 z _ + 0 at h
    have h' : CovariantSobolev.jetAt ad g D.val c 0 z ![V] =
        CovariantSobolev.jetAt ℝ g Dr B 0 z 0 •
          CovariantSobolev.jetAt ad g D.val b 0 z ![V] + 0 := by
      convert h using 5 <;> first | rfl | exact Subsingleton.elim _ _ | funext i; fin_cases i <;> rfl
    simpa only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self, CovariantSobolev.tensorRank, hBval, add_zero] using h'
  have hcEq : c = (fun z => ψ z • b z) := by
    funext z
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw]
    exact hzero z (w 0)
  intro q U V dψ
  rw [← hcEq]
  have h := hc q 1 ![U] 0 ![V]
  have hd : List.ofFn ![U] = [U] := by
    rw [List.ofFn_succ, List.ofFn_zero] <;> rfl
  rw [hd] at h
  change CovariantSobolev.jetAt ad g D.val c 1 q _ =
    CovariantSobolev.jetAt ℝ g Dr B 1 q _ • CovariantSobolev.jetAt ad g D.val b 0 q _ +
      (CovariantSobolev.jetAt ℝ g Dr B 0 q _ • CovariantSobolev.jetAt ad g D.val b 1 q _ + 0) at h
  have h' : CovariantSobolev.jetAt ad g D.val c 1 q ![U,V] =
      CovariantSobolev.jetAt ℝ g Dr B 1 q ![U] •
        CovariantSobolev.jetAt ad g D.val b 0 q ![V] +
        (CovariantSobolev.jetAt ℝ g Dr B 0 q 0 •
          CovariantSobolev.jetAt ad g D.val b 1 q ![U,V] + 0) := by
    convert h using 6 <;> first | rfl | exact Subsingleton.elim _ _ | funext i; fin_cases i <;> rfl
  have hφ : CovariantSobolev.jetAt ℝ g Dr B 1 q ![U] = dψ U := by
    simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      CovariantSobolev.covariantStep, CovariantSobolev.tensorRank, Matrix.cons_val_zero,
      hBval, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    change Dr ψ q (FiberBundle.extend (Model 4) U q) = dψ U
    rw [FiberBundle.extend_apply_self] <;> rfl
  rw [hφ, add_zero] at h'
  simpa only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
    FiberBundle.extend_apply_self, CovariantSobolev.tensorRank, hBval] using h'

set_option linter.style.haveILetI false in
private theorem cutoff_covariant_action
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let φ := S.weight;
    let Tensor := ASDAdjoint.CovariantTensor E 1;
    let act := ASDLinearization.covariantAction E J g S.reference D;
    S.GeometryConditions → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
    ∀ (a b bχ : Tensor), CovariantSobolev.SmoothTensor ad b →
      CovariantSobolev.SmoothTensor ad bχ → bχ = (fun z => χ z • b z) →
      ∀ (q : P) (U V : Tan q) (s : E.Fiber q),
        act a (fun z => φ z • bχ z) q U V s - χ q • act a (fun z => φ z • b z) q U V s =
          ASDAdjoint.AdjointFiber.toEnd _ (φ q • cutoffTensor
            (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q) (b q) ![U,V]) s := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro E J g D ad Tan φ Tensor act hGeom hφ χ hχ a b bχ hb hbχ hVal q U V s
  let eval : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q :=
    (ContinuousLinearMap.apply ℝ (E.Fiber q) s).comp
      (ASDAdjoint.AdjointFiber.realEndInclusion _)
  have hχjet := native_scalar_product_first S hGeom χ b hχ hb q U V
  have hj := native_scalar_product_first S hGeom φ b hφ hb q U V
  have hjχ := native_scalar_product_first S hGeom φ bχ hφ hbχ q U V
  rw [hVal, hχjet] at hjχ
  obtain ⟨bracket, hBracket, _, _⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  have hact (T : Tensor) : act a T q U V s =
      eval (CovariantSobolev.jetAt ad g D.val T 1 q ![U,V] + bracket q (a q ![U]) (T q ![V])) := by
    rw [map_add]
    change act a T q U V s = _ +
      ASDAdjoint.AdjointFiber.toEnd _ (bracket q (a q ![U]) (T q ![V])) s
    rw [hBracket]
    unfold act ASDLinearization.covariantAction
    change eval (CovariantSobolev.jetAt ad g D.val T 1 q ![U,V]) + _ - _ = _
    abel
  rw [hact, hact, hVal, hjχ, hj, cutoffTensor_read]
  let dc : Tan q →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q
  change _ = eval (φ q • (dc U • b q ![V]))
  simp only [smul_apply, map_add, map_smul, smul_add] <;> module

end CoreCutoff
set_option linter.style.haveILetI false in
private theorem actual_core_cutoff_readout
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let φ := S.weight;
    let μ := S.measure;
    let _ad := ASDAdjoint.AdjointModel;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
    let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
    let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      (y.ofLp.1.ofLp (0 : Fin 1) q, y.ofLp.2.ofLp (0 : Fin 1) q);
    S.GeometryConditions → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      let dχ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
        fun q => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q;
      ∀ (a : ASDAdjoint.CovariantTensor E 1) (b bχ : Core) (yχ y : TY),
        bχ.val.val = (fun q => χ q • b.val.val q) →
        (jet bχ, yχ) ∈ CG a → (jet b, y) ∈ CG a →
        (fun q => R yχ q - χ q • R y q) =ᵐ[μ] (fun q =>
          modelRows (preferredOrientationSign G q)
            (fun i => dχ q (CovariantSobolev.metricFrame g q i))
            ((jet b).ofLp (0 : Fin 2) q)) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g D φ μ ad TY Core jet CG R hGeom hφ hpos χ hχ dχ a b bχ yχ y hbχ hgχ hg
  let var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D 1 φ
  let act := ASDLinearization.covariantAction E J g S.reference D
  let bas := ASDDomains.coefficientBasis
  let val (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (q : P) :=
    CFCMetricReadout.originalTensorReadout ad g q bas (T q)
  let C := fun z : P => cutoffTensor (dχ z) (b.val.val z)
  let tr : ASDAdjoint.CovariantTensor E 0 := fun q =>
    tracePart (CovariantSobolev.tangentFrame q) (CovariantSobolev.metricGram g q)⁻¹ (C q)
  let d : ASDClosedGraph.TwoForm E := fun q => antisymmetricPart (C q)
  rcases hgχ with ⟨b', uχ, wχ, tχ, sχ, fχ, hb', ryχ, _, htχ, hsχ, hfχ, hcχ, hpχ⟩
  rcases hg with ⟨b₀, u, w, t, s, f, hb₀, ry, _, ht, hs, hf, hc, hp⟩
  have ha := equal_core_jets_give_same_weighted_derivative S hφ b' bχ hb'.symm
  have h₀ := equal_core_jets_give_same_weighted_derivative S hφ b₀ b hb₀.symm
  have hb : (fun q => (jet b).ofLp (0 : Fin 2) q) =ᵐ[μ] val 1 b.val.val := by
    have h := (b.val.property.2 (0 : Fin 2)).coeFn_toLp
    have he := original_smooth_native_jet_readout_is_actual_weighted_jet E J g S.reference.val.val
      D b.val.val b.val.property.1 0
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero] at he
    exact h.trans (Eventually.of_forall (congrFun he.symm))
  have to_read (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g bas (fun _ => 1) T q = val p T q := by
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout, val]
  change yχ = WithLp.toLp 2 (uχ.val, wχ.val) at ryχ
  change y = WithLp.toLp 2 (u.val, w.val) at ry
  rw [ryχ, ry]
  filter_upwards [ha, h₀, hb, hfχ, hf, hcχ, hc, hpχ, hp, htχ, ht, hsχ, hs] with
    q ha h₀ hbq hfχ hf hcχ hc hpχ hp htχ ht hsχ hs
  let eqV (v : E.Fiber q) : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q :=
    (ContinuousLinearMap.apply ℝ (E.Fiber q) v).comp (ASDAdjoint.AdjointFiber.realEndInclusion _)
  let Tan := TangentSpace (𝓡 4) q
  let fr : Fin 4 → Tan := CovariantSobolev.tangentFrame q
  have hSame (b₁ b₂ : Core) (hEq : b₁.val.val q = b₂.val.val q)
      (hJet : CovariantSobolev.jetAt ad g D.val (var b₁) 1 q =
        CovariantSobolev.jetAt ad g D.val (var b₂) 1 q)
      (x y : Tan) (v : E.Fiber q) : act a (var b₁) q x y v = act a (var b₂) q x y v := by
    have hvar : var b₁ q = var b₂ q := congrArg (φ q • ·) hEq
    unfold act ASDLinearization.covariantAction
    rw [hJet, hvar]
  have hact (x y : Tan) (v : E.Fiber q) :
      act a (var b') q x y v - χ q • act a (var b₀) q x y v =
        eqV v (φ q • C q ![x,y]) := by
    rw [hSame b' bχ ha.1 ha.2, hSame b₀ b h₀.1 h₀.2]
    exact cutoff_covariant_action S hGeom hφ χ hχ a b.val.val bχ.val.val
      b.val.property.1 bχ.val.property.1 hbχ q x y v
  have htr : tχ q - χ q • t q = φ q • tr q := by
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = 0 := Subsingleton.elim _ _
    rw [hw]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change eqV v (tχ q 0 - χ q • t q 0) = eqV v (φ q • tr q 0)
    rw [map_sub, map_smul]
    change ASDAdjoint.AdjointFiber.toEnd _ (tχ q 0) v -
      χ q • ASDAdjoint.AdjointFiber.toEnd _ (t q 0) v = _
    have hz : (0 : Fin 0 → Tan) = Fin.elim0 := Subsingleton.elim _ _
    rw [hz, hcχ v, hc v]
    let H (i j : Fin 4) : ℝ := (CovariantSobolev.metricGram g q)⁻¹ i j
    let Aχ (i j : Fin 4) := act a (var b') q (fr i) (fr j) v
    let A (i j : Fin 4) := act a (var b₀) q (fr i) (fr j) v
    change (∑ i : Fin 4, ∑ j : Fin 4, H i j • Aχ i j) -
        χ q • (∑ i : Fin 4, ∑ j : Fin 4, H i j • A i j) =
      eqV v (φ q • (∑ i : Fin 4, ∑ j : Fin 4, H i j • C q ![fr i,fr j]))
    calc
      _ = ∑ i : Fin 4, ∑ j : Fin 4, H i j • (Aχ i j - χ q • A i j) := by
        simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_comm (χ q)]
      _ = ∑ i : Fin 4, ∑ j : Fin 4, H i j • eqV v (φ q • C q ![fr i,fr j]) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact congrArg (fun x : E.Fiber q => H i j • x) (hact (fr i) (fr j) v)
      _ = _ := by simp only [map_smul, map_sum, Finset.smul_sum, smul_comm _ (φ q)]
  have hfd : fχ q - χ q • f q = φ q • d q := by
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = ![w 0,w 1] := by
      funext k
      fin_cases k <;> simp
    rw [hw]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change eqV v (fχ q ![w 0,w 1] - χ q • f q ![w 0,w 1]) =
      eqV v (φ q • antisymmetricPart (C q) ![w 0,w 1])
    rw [map_sub, map_smul, antisymmetricPart_read, smul_sub, map_sub]
    change ASDAdjoint.AdjointFiber.toEnd _ (fχ q ![w 0,w 1]) v -
      χ q • ASDAdjoint.AdjointFiber.toEnd _ (f q ![w 0,w 1]) v = _
    rw [hfχ, hf, ← hact, ← hact, smul_sub]
    abel
  have hsr : sχ q - χ q • s q = φ q • (ASDClosedGraph.selfDualPart E g d q).toContinuousMultilinearMap := by
    rw [hpχ, hp]
    have hsd := congrArg (nativeSelfDualLinear G g q (ASDAdjoint.Fiber E q)) hfd
    rw [map_sub, map_smul, map_smul] at hsd
    exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hsd
  have hdiff (p : ℕ) (A B T : ASDAdjoint.CovariantTensor E p)
      (yχ y : Coordinate p)
      (hA : CovariantWeakSobolev.weightedTensor ad g bas (fun _ => 1) A q = φ q • yχ)
      (hB : CovariantWeakSobolev.weightedTensor ad g bas (fun _ => 1) B q = φ q • y)
      (h : A q - χ q • B q = φ q • T q) :
      yχ - χ q • y = val p T q := by
    apply smul_right_injective _ (ne_of_gt (hpos q))
    change φ q • (yχ - χ q • y) = φ q • val p T q
    rw [smul_sub, smul_comm (φ q) (χ q), ← hA, ← hB, to_read, to_read]
    let L := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ad g q bas
    change L (A q) - χ q • L (B q) = φ q • L (T q)
    rw [← map_smul, ← map_sub, h, map_smul]
  have h0 := hdiff 0 tχ t tr _ _ htχ ht htr
  have h2 := hdiff 2 sχ s (fun z => (ASDClosedGraph.selfDualPart E g d z).toContinuousMultilinearMap)
    _ _ hsχ hs hsr
  change uχ.val.ofLp (0 : Fin 1) q - χ q • u.val.ofLp (0 : Fin 1) q = val 0 tr q at h0
  change wχ.val.ofLp (0 : Fin 1) q - χ q • w.val.ofLp (0 : Fin 1) q =
    val 2 (fun z => (ASDClosedGraph.selfDualPart E g d z).toContinuousMultilinearMap) q at h2
  change WithLp.toLp 2
    (uχ.val.ofLp (0 : Fin 1) q - χ q • u.val.ofLp (0 : Fin 1) q,
      wχ.val.ofLp (0 : Fin 1) q - χ q • w.val.ofLp (0 : Fin 1) q) =
      modelRows (preferredOrientationSign G q)
        (fun i => dχ q (CovariantSobolev.metricFrame g q i)) ((jet b).ofLp (0 : Fin 2) q)
  rw [h0, h2, hbq]
  exact (literal_cutoff_rows E J g dχ b.val.val q).symm


private def expectedType : Prop :=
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
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P,
    @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
    @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
    @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
    @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Z := fun p : ℕ => CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p 0;
  let val := fun (p : ℕ) (b : Tensor p) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
      ASDDomains.coefficientBasis (b q) : Z p);
  let SX₀ := ASDLinearization.SourceSpace μ 1;
  let TY₀ := ASDLinearization.TargetSpace μ 1;
  let Y := WithLp 2 (Lp (Z 0) 2 μ × Lp (Z 2) 2 μ);
  let ZY := WithLp 2 (Z 0 × Z 2);
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
  let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
  0 < ν → S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q : P, 0 < φ q) →
  ∀ (a₀ : Tensor 1) (SX : Submodule ℝ SX₀) (TY : Submodule ℝ TY₀)
    (P₀ : SX →L[ℝ] TY),
    (SX : Set SX₀) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX TY P₀ →
    (∀ b : Core, ∃ y₀ : TY₀, (jet b, y₀) ∈ CG a₀) →
    ∀ (Kc : Set (Completion.Ambient disk)), IsCompact Kc →
      let K := (fun q : P => q.val) ⁻¹' Kc;
      MeasurableSet K →
      ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) →
        let dχ : ∀ q : P, Tan q →L[ℝ] ℝ := fun q => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) χ q;
        (∀ q ∉ K, dχ q = 0) →
        ∀ M : ℝ, 0 ≤ M →
          (∀ (q : P) (i : Fin 4), ‖dχ q ((CFCMetricReadout.originalMetricONB g q i).val)‖ ≤ M) →
          let Jx := (PiLp.proj (p := 2) (𝕜 := ℝ)
            (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ)
            (0 : Fin 2)).comp SX.subtypeL;
          let R := fun (y : TY) (q : P) => WithLp.toLp 2
            (y.val.ofLp.1.ofLp (0 : Fin 1) q, y.val.ofLp.2.ofLp (0 : Fin 1) q);
          let RY := fun (y : Y) (q : P) => WithLp.toLp 2 (y.ofLp.1 q, y.ofLp.2 q);
          ∀ (MX : SX →L[ℝ] SX) (MY : TY →L[ℝ] TY),
            (∀ (b : Core) (x : SX), x.val = jet b →
              ∃ bχ : Core, bχ.val.val = (fun q => χ q • b.val.val q) ∧ (MX x).val = jet bχ) →
            (∀ y : TY, R (MY y) =ᵐ[μ] fun q => χ q • R y q) →
            ∃ (χcoeff : P → Z 1 →L[ℝ] ZY)
              (JK : SX →L[ℝ] Lp (Z 1) 2 μ) (Kmap : Lp (Z 1) 2 μ →L[ℝ] Y)
              (liftY : TY →L[ℝ] Y) (Dχ : SX →L[ℝ] TY),
              (∀ (b : Tensor 1) (q : P),
                let c := fun (U V : Tan q) => (dχ q U) • b q ![V];
                let trace := ∑ i : Fin 4, ∑ j : Fin 4,
                  ((CovariantSobolev.metricGram g q)⁻¹ i j) •
                    c (CovariantSobolev.tangentFrame q i) (CovariantSobolev.tangentFrame q j);
                ∃ (r0 : Tensor 0) (F : ASDClosedGraph.TwoForm E),
                  r0 q 0 = trace ∧ (∀ U V : Tan q, F q ![U,V] = c U V - c V U) ∧
                  χcoeff q (val 1 b q) = WithLp.toLp 2
                    (val 0 r0 q, val 2 (fun p => (ASDClosedGraph.selfDualPart E g F p).toContinuousMultilinearMap) q)) ∧
              AEStronglyMeasurable χcoeff μ ∧
              (∀ q ∉ K, χcoeff q = 0) ∧ (∃ D > (0 : ℝ), ∀ᵐ q ∂μ, ‖χcoeff q‖ ≤ D * M) ∧
              IsCompactOperator (JK : SX → Lp (Z 1) 2 μ) ∧
              (∀ x : SX, (fun q => JK x q) =ᵐ[μ] K.indicator (fun q => Jx x q)) ∧
              (∀ v : Lp (Z 1) 2 μ, RY (Kmap v) =ᵐ[μ] fun q => χcoeff q (v q)) ∧
              Isometry liftY ∧ (∀ y : TY, RY (liftY y) =ᵐ[μ] R y) ∧
              Dχ = P₀.comp MX - MY.comp P₀ ∧
              liftY.comp Dχ = Kmap.comp JK ∧ IsCompactOperator (Dχ : SX → TY) ∧
              (∀ x : SX, R (Dχ x) =ᵐ[μ] fun q => χcoeff q (Jx x q))


set_option linter.style.haveILetI false in
theorem the_same_original_frozen_graph_cutoff_has_the_actual_compact_commutator : expectedType := by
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
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro E J g μ D φ ad Tan Adj AdjV AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    Tensor Z val SX₀ TY₀ Y ZY Core jet CG hν hGeom hφ hpos a₀ SX TY P₀ hSX hP₀ hCore
    Kc hKc B _hB χ hχ _hχrange dχ hSupport M hM hD Jx R RY MX MY hMX hMY
  let good : Set P := {q | 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)}
  have hGood : MeasurableSet good :=
    measurable_preferred_orientation G (fun q => (hFrames q).2.2.2)
  let dframe (q : P) (i : Fin 4) : ℝ := dχ q (CovariantSobolev.metricFrame g q i)
  have hDmeas : Measurable dframe :=
    measurable_cutoff_derivative G g (fun q => (hFrames q).2.2.2) χ hχ
  let coeff : P → Z 1 →L[ℝ] ZY :=
    good.piecewise (fun q => modelRows 1 (dframe q)) (fun q => modelRows (-1) (dframe q))
  have hcoeff (q : P) : coeff q = modelRows (preferredOrientationSign G q) (dframe q) := by
    by_cases hq : q ∈ good
    · have hp : 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) := hq
      simp [coeff, hq, preferredOrientationSign, hp]
    · have hp : ¬0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) := hq
      simp [coeff, hq, preferredOrientationSign, hp]
  have hMeas : AEStronglyMeasurable coeff μ :=
    (((modelRows 1).continuous.measurable.comp hDmeas).piecewise hGood
      ((modelRows (-1)).continuous.measurable.comp hDmeas)).aestronglyMeasurable
  have hZero (q : P) (hq : q ∉ B) : coeff q = 0 := by
    have hd : dframe q = 0 := by
      funext i
      change dχ q (CovariantSobolev.metricFrame g q i) = 0
      rw [hSupport q hq, zero_apply]
    rw [hcoeff, hd, map_zero]
  let C : ℝ := ‖modelRows 1‖ + ‖modelRows (-1)‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hBound : ∀ᵐ q ∂μ, ‖coeff q‖ ≤ C * M := by
    apply Eventually.of_forall
    intro q
    have hd : ‖dframe q‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).2 (fun i => by
      have hi := hD q i
      rw [CFCMetricReadout.originalMetricONB_full_value] at hi
      dsimp only at hi
      rw [PhysicalTangentMetric.PhysicalTangent.toNative_symm_apply] at hi
      exact hi)
    have haux (t : ℝ) (ht : ‖modelRows t‖ ≤ C) :
        ‖modelRows t (dframe q)‖ ≤ C * M :=
      ((modelRows t).le_opNorm (dframe q)).trans
        (mul_le_mul ht hd (norm_nonneg _) hC.le)
    rw [hcoeff]
    by_cases hp : 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
    · simp only [preferredOrientationSign, ite_eq_left hp]
      apply haux
      dsimp [C]
      linarith [norm_nonneg (modelRows (-1))]
    · simp only [preferredOrientationSign, ite_eq_right hp]
      apply haux
      dsimp [C]
      linarith [norm_nonneg (modelRows 1)]
  obtain ⟨JK, _, hCompactJK, hJK⟩ :=
    OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich.the_same_original_order_one_source_has_compact_native_zero_read_on_every_physical_compact
      S hν hGeom SX hSX Kc hKc
  obtain ⟨Kmap, hKmap⟩ := bounded_row_multiplication μ coeff hMeas (C * M) hBound
  let I := nativeTargetEquiv μ
  let liftY : TY →L[ℝ] Y := I.toContinuousLinearEquiv.toContinuousLinearMap.comp TY.subtypeL
  let Dχ : SX →L[ℝ] TY := P₀.comp MX - MY.comp P₀
  have hLift : Isometry liftY := I.isometry.comp (fun (_ _ : TY) => rfl)
  have hRead (y : TY) : RY (liftY y) = R y := rfl
  have hOut (x : SX) : RY (Kmap (JK x)) =ᵐ[μ] fun q => coeff q (Jx x q) := by
    refine (hKmap (JK x)).trans ((hJK x).mono fun q hq => ?_)
    change coeff q (JK x q) = coeff q (Jx x q)
    have hq₁ : JK x q = B.indicator (fun p => Jx x p) q := hq
    rw [hq₁]
    by_cases hq' : q ∈ B
    · rw [Set.indicator_of_mem hq']
    · rw [hZero q hq', zero_apply, zero_apply]
  have hRsub (x : SX) : R (Dχ x) =ᵐ[μ] fun q => R (P₀ (MX x)) q - R (MY (P₀ x)) q := by
    let a := P₀ (MX x)
    let b := MY (P₀ x)
    filter_upwards [Lp.coeFn_sub (a.val.ofLp.1.ofLp (0 : Fin 1)) (b.val.ofLp.1.ofLp (0 : Fin 1)),
      Lp.coeFn_sub (a.val.ofLp.2.ofLp (0 : Fin 1)) (b.val.ofLp.2.ofLp (0 : Fin 1))] with q h₀ h₂
    change WithLp.toLp 2
      (((a.val.ofLp.1.ofLp - b.val.ofLp.1.ofLp) (0 : Fin 1)) q,
        ((a.val.ofLp.2.ofLp - b.val.ofLp.2.ofLp) (0 : Fin 1)) q) =
      WithLp.toLp 2
        (a.val.ofLp.1.ofLp (0 : Fin 1) q - b.val.ofLp.1.ofLp (0 : Fin 1) q,
          a.val.ofLp.2.ofLp (0 : Fin 1) q - b.val.ofLp.2.ofLp (0 : Fin 1) q)
    rw [Pi.sub_apply, Pi.sub_apply]
    exact congrArg (WithLp.toLp 2) (Prod.ext h₀ h₂)
  have hClosure : (SX : Set SX₀) = closure (range jet) := hSX
  let liftCore (b : Core) : SX := ⟨jet b, by
    change jet b ∈ (SX : Set SX₀)
    rw [hClosure]
    exact subset_closure (mem_range_self b)⟩
  have hDense : DenseRange liftCore := dense_core_map jet SX hClosure
  have hCoreGraph (b : Core) (x : SX) (hx : x.val = jet b) :
      (jet b, (P₀ x).val) ∈ CG a₀ := by
    obtain ⟨y, hy⟩ := hCore b
    have hc : (jet b, y) ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D 1 φ a₀ :=
      subset_closure hy
    rw [← hP₀.2.2.2.2] at hc
    rcases hc with ⟨x', hx'⟩
    have he : x' = x := Subtype.ext ((congrArg Prod.fst hx').trans hx.symm)
    have hy' : (P₀ x).val = y := by simpa only [he] using congrArg Prod.snd hx'
    rwa [hy']
  have hOnCore (b : Core) : (liftY.comp Dχ) (liftCore b) = (Kmap.comp JK) (liftCore b) := by
    let x := liftCore b
    obtain ⟨bχ, hbχ, hxχ⟩ := hMX b x rfl
    have hPhysical := actual_core_cutoff_readout S hGeom hφ hpos χ hχ a₀ b bχ (P₀ (MX x)).val
      (P₀ x).val hbχ (hCoreGraph bχ (MX x) hxχ) (hCoreGraph b x rfl)
    have hEq : RY (liftY (Dχ x)) =ᵐ[μ] RY (Kmap (JK x)) := by
      rw [hRead]
      filter_upwards [hPhysical, hRsub x, hMY (P₀ x), hOut x] with q hP hsub hY hK
      rw [hsub, hY, hP, hK, hcoeff]
      rfl
    change liftY (Dχ x) = Kmap (JK x)
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact Lp.ext (hEq.mono (fun q h => congrArg (fun z : ZY => z.ofLp.1) h))
    · exact Lp.ext (hEq.mono (fun q h => congrArg (fun z : ZY => z.ofLp.2) h))
  have hFactor : liftY.comp Dχ = Kmap.comp JK := by
    have hclosed : IsClosed {x | (liftY.comp Dχ) x = (Kmap.comp JK) x} :=
      isClosed_eq (liftY.comp Dχ).continuous (Kmap.comp JK).continuous
    apply ContinuousLinearMap.ext
    intro x
    exact closure_minimal (range_subset_iff.mpr hOnCore) hclosed (hDense x)
  have hCompact : IsCompactOperator (Dχ : SX → TY) := by
    have hout : IsCompactOperator (Kmap.comp JK : SX → Y) := hCompactJK.clm_comp Kmap
    exact targetRead_compact I TY hP₀.2.2.2.1 Dχ (Kmap.comp JK) hFactor.symm hout
  refine ⟨coeff, JK, Kmap, liftY, Dχ, ?_, hMeas, hZero, ⟨C, hC, hBound⟩,
    hCompactJK, hJK, hKmap, hLift, fun y => EventuallyEq.of_eq (hRead y),
    rfl, hFactor, hCompact, ?_⟩
  · intro b q c trace
    let T := fun z : P => cutoffTensor (dχ z) (b z)
    let tr : Tensor 0 := fun z =>
      tracePart (CovariantSobolev.tangentFrame z) (CovariantSobolev.metricGram g z)⁻¹ (T z)
    let F : ASDClosedGraph.TwoForm E := fun z => antisymmetricPart (T z)
    refine ⟨tr, F, ?_, ?_, ?_⟩
    · change (∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
        T q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = trace
      simp only [trace, c, T, cutoffTensor_read]
      rfl
    · intro U V
      change antisymmetricPart (T q) ![U,V] = _
      simp only [antisymmetricPart_read, T, cutoffTensor_read, c]
      rfl
    · rw [hcoeff]
      exact literal_cutoff_rows E J g dχ b q
  · intro x
    have hEq := congrArg (fun Q : SX →L[ℝ] Y => Q x) hFactor
    change liftY (Dχ x) = Kmap (JK x) at hEq
    rw [← hRead, hEq]
    exact hOut x

end KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
