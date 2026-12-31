import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

section AllRankProductFragment1
/- Follow-up for the original scalar and rank-two target normalization.
This source is not part of the currently frozen Ordered V004 diagnostic. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

universe u

open private castSlots castSlots_eval from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets

private theorem same_rank_cast_native_jet_value
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ {p r : ℕ} (h : p = r) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (j : ℕ) (q : ASDGeometry.Complement S.completion)
      (v : Fin (CovariantSobolev.tensorRank r j) → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val (castSlots (A := ASDAdjoint.CovariantTensor S.bundle) h T) j q v =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T j q
          (fun i => v (Fin.cast (congrArg (fun n => CovariantSobolev.tensorRank n j) h) i)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p r h T j q v
  cases h
  rfl

private theorem same_append_second_rank_cast
    {A : Type*} {n m p : ℕ} (h : n = m) (d : Fin p → A) (w : Fin n → A)
    (t : Fin (p+n)) :
    Fin.append d w t = Fin.append d (fun i => w (Fin.cast h.symm i))
      (Fin.cast (congrArg (fun n => p+n) h) t) := by
  cases h
  rfl

/-- The same ordered product rule at any original tensor rank. This is used
for the actual scalar and self-dual target tensors after their native
differential identities are supplied. -/
theorem same_original_scalar_multiple_has_its_literal_all_rank_ordered_leibniz
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
    ∀ (p : ℕ) (φ : P → ℝ) (b : ASDAdjoint.CovariantTensor S.bundle p),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b →
      let B : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 0 :=
        fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (φ q);
      ∀ (q : P) (j : ℕ) (d : Fin j → Tan q) (w : Fin p → Tan q),
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val (fun z => φ z • b z) j q (nativeAppend p j d w) =
        ((orderedParts (List.ofFn d)).map fun ab =>
          CovariantSobolev.jetAt ℝ S.metricData.metric Dr B ab.1.length q
            (nativeAppend 0 ab.1.length ab.1.get Fin.elim0) •
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val b ab.2.length q
              (nativeAppend p ab.2.length ab.2.get w)).sum := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro Tan Dr p φ b hφ hb B
  have hBval (q : P) (v : Fin 0 → Tan q) : B q v = φ q := rfl
  have hB : CovariantSobolev.SmoothTensor ℝ B := by
    apply (TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ B).2
    intro a _
    exact (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  obtain ⟨c, _hcs, _hco, hc⟩ :=
    OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
      S hGeom 0 p B b hB hb
  let hr : 0+p = p := Nat.zero_add p
  let c' : ASDAdjoint.CovariantTensor S.bundle p :=
    castSlots (A := ASDAdjoint.CovariantTensor S.bundle) hr c
  have hzero (q : P) (w : Fin p → Tan q) :
      c q (Fin.append (Fin.elim0 : Fin 0 → Tan q) w) = φ q • b q w := by
    have h := hc q 0 Fin.elim0 Fin.elim0 w
    rw [List.ofFn_zero] at h
    change CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val c 0 q _ =
      CovariantSobolev.jetAt ℝ S.metricData.metric Dr B 0 q _ •
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b 0 q _ + 0 at h
    have hnil : ([] : List (Tan q)).get = (Fin.elim0 : Fin 0 → Tan q) := by
      funext i
      exact Fin.elim0 i
    have h' : CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val c 0 q (Fin.append (Fin.elim0 : Fin 0 → Tan q) w) =
      CovariantSobolev.jetAt ℝ S.metricData.metric Dr B 0 q Fin.elim0 •
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b 0 q w + 0 := by
      convert h using 5 <;>
        first | rfl | exact Subsingleton.elim _ _ |
          (funext i; simp only [hnil, Fin.elim0_append, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self])
    simpa only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self, CovariantSobolev.tensorRank, hBval, add_zero] using h'
  have hcEq : c' = (fun q => φ q • b q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    calc
      c' q w = c q (fun i => w (Fin.cast hr i)) :=
        castSlots_eval (A := ASDAdjoint.CovariantTensor S.bundle)
          (fun _ T q w => T q w) hr c q w
      _ = c q (Fin.append (Fin.elim0 : Fin 0 → Tan q) w) := by
        apply congrArg (c q)
        funext i
        simp only [Fin.elim0_append, Function.comp_apply]
      _ = φ q • b q w := hzero q w
  intro q j d w
  rw [← hcEq]
  have h := hc q j d Fin.elim0 w
  change CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val c j q (nativeAppend (0+p) j d (Fin.append Fin.elim0 w)) = _ at h
  have hw : (fun i : Fin p =>
      (Fin.append (Fin.elim0 : Fin 0 → Tan q) w) (Fin.cast hr.symm i)) = w := by
    funext i
    simp only [Fin.elim0_append, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  have hArgs : (fun i => nativeAppend p j d w
      (Fin.cast (congrArg (fun n => CovariantSobolev.tensorRank n j) hr) i)) =
      nativeAppend (0+p) j d (Fin.append Fin.elim0 w) := by
    funext i
    have ha := same_append_second_rank_cast hr d (Fin.append Fin.elim0 w)
      (Fin.cast (native_tensor_rank_eq (0+p) j) i)
    rw [hw] at ha
    change Fin.append d w
      (Fin.cast (native_tensor_rank_eq p j)
        (Fin.cast (congrArg (fun n => CovariantSobolev.tensorRank n j) hr) i)) =
      Fin.append d (Fin.append Fin.elim0 w) (Fin.cast (native_tensor_rank_eq (0+p) j) i)
    exact (congrArg (Fin.append d w) (Fin.ext rfl)).trans ha.symm
  calc
    CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val c' j q (nativeAppend p j d w) =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val c j q
        (fun i => nativeAppend p j d w
          (Fin.cast (congrArg (fun n => CovariantSobolev.tensorRank n j) hr) i)) :=
      same_rank_cast_native_jet_value S hr c j q (nativeAppend p j d w)
    _ = CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val c j q (nativeAppend (0+p) j d (Fin.append Fin.elim0 w)) :=
      congrArg (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val c j q) hArgs
    _ = _ := h.trans (by rw [orderedParts_eq_parent_rec]; rfl)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
end AllRankProductFragment1

section AllRankProductFragment2
/- All-rank target-coordinate continuation; not in frozen V004. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

universe u

/-- The actual all-order product formula with a fixed finite list of original
derivative indices. Its scalar and adjoint coordinates are the original CFC
coordinates, so it can be combined directly with the measured core products. -/
theorem same_original_scalar_multiple_has_its_literal_all_rank_native_coordinates
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (p : ℕ) (φ : P → ℝ) (b : ASDAdjoint.CovariantTensor S.bundle p)
      (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
      (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b),
      let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric φ hφ;
      ∀ (q : P) (j : ℕ) (d : Fin j → Fin 4) (w : Fin p → Fin 4)
        (c : Fin ASDDomains.coefficientDimension),
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          (fun z => φ z • b z) j q).ofLp (nativeAppend p j d w, c) =
          ((orderedParts (List.finRange j)).map fun ab =>
            Jφ ab.1.length q (fun i => CovariantSobolev.metricFrame S.metricData.metric q
              (nativeAppend 0 ab.1.length (fun t => d (ab.1.get t)) Fin.elim0 i)) *
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b ab.2.length q).ofLp
              (nativeAppend p ab.2.length (fun t => d (ab.2.get t)) w, c)).sum := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p φ b hφ hb Jφ q j d w c
  let e := CovariantSobolev.metricFrame S.metricData.metric q
  let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  let R : ASDAdjoint.Fiber S.bundle q →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin ASDDomains.coefficientDimension => ℝ) c).comp
      I.toContinuousLinearMap
  have h := same_original_scalar_multiple_has_its_literal_all_rank_ordered_leibniz
    S hGeom p φ b hφ hb q j (fun i => e (d i)) (fun i => e (w i))
  rw [List.ofFn_eq_map, orderedParts_map, List.map_map] at h
  try simp only [List.length_map, List.get_eq_getElem, List.getElem_map] at h
  have hRead := congrArg R h
  simp only [map_list_sum, List.map_map, map_smul, PiLp.smul_apply, smul_eq_mul] at hRead
  simp only [CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
  change I (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val (fun z => φ z • b z) j q
      (fun i => e (nativeAppend p j d w i))) c = _
  rw [nativeAppend_map]
  refine hRead.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro ab _
  rw [same_original_real_scalar_jet_is_literal]
  simp only [Function.comp_def, List.length_map, List.get_eq_getElem, List.getElem_map,
    map_smul, smul_eq_mul]
  have hMappedRead (p : ℕ)
      (F : ∀ n, (Fin (CovariantSobolev.tensorRank p n) → TangentSpace (𝓡 4) q) → ℝ)
      (xs : List (Fin j)) (v : Fin p → TangentSpace (𝓡 4) q) :
      F (xs.map (fun t => e (d t))).length
        (nativeAppend p (xs.map (fun t => e (d t))).length
          (xs.map (fun t => e (d t))).get v) =
        F xs.length (nativeAppend p xs.length (fun i => e (d (xs.get i))) v) := by
    have hCast (m n : ℕ) (h : m = n) (z : Fin m → TangentSpace (𝓡 4) q) :
        F m (nativeAppend p m z v) =
          F n (nativeAppend p n (fun i => z (Fin.cast h.symm i)) v) := by
      cases h
      rfl
    have hLen : (xs.map (fun t => e (d t))).length = xs.length := by
      simp only [List.length_map]
    refine (hCast _ _ hLen (xs.map (fun t => e (d t))).get).trans ?_
    apply congrArg (F xs.length)
    apply congrArg (fun z => nativeAppend p xs.length z v)
    funext i
    simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  apply congrArg₂ (fun x y : ℝ => x * y)
  · have hMap := nativeAppend_map e 0 ab.1.length (fun t => d (ab.1.get t)) Fin.elim0
    have hEmpty : (fun i : Fin 0 => e (Fin.elim0 i)) =
        (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) q) := Subsingleton.elim _ _
    rw [hEmpty] at hMap
    exact (hMappedRead 0
      (fun n w => CovariantSobolev.jetAt ℝ S.metricData.metric
        (trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ)
        (OriginalASDDataToCoulombQuotient.originalRealScalarTensor φ) n q w)
      ab.1 Fin.elim0).trans (congrArg
        (CovariantSobolev.jetAt ℝ S.metricData.metric
          (trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ)
          (OriginalASDDataToCoulombQuotient.originalRealScalarTensor φ) ab.1.length q)
        hMap.symm)
  · exact (hMappedRead p
      (fun n w => I (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val b n q w) c) ab.2 (fun i => e (w i))).trans
      (congrArg (fun v => I v c) (congrArg
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b ab.2.length q)
        (nativeAppend_map e p ab.2.length (fun t => d (ab.2.get t)) w).symm))


end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

end AllRankProductFragment2

section AllRankProductFragment3
/- All-rank normalized target-jet continuation; not in frozen V004. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

universe u

/-- Measurability and L2 membership of the exact finitely many normalized
coefficient/core products give L2 membership of every same scalar-product jet.
No coordinate measurability assumption is added to this implication. -/
theorem same_literal_scalar_product_all_rank_jets_have_normalized_memLp
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (p : ℕ) (φ η : P → ℝ) (b : ASDAdjoint.CovariantTensor S.bundle p)
      (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
      (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b) (k : ℕ),
      let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric φ hφ;
      (∀ (n l : ℕ), n ≤ k → l ≤ k →
        ∀ (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4)
          (idx : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) p l),
          MemLp (fun q =>
            (η q * Jφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))) *
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b l q).ofLp idx)
            2 S.measure) →
      ∀ j : Fin (k + 1),
        MemLp (fun q => η q •
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
            (fun z => φ z • b z) j q) 2 S.measure := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro p φ η b hφ hb k Jφ hProducts j
  apply memLp_original_real_tuple_of_coordinates
  intro idx
  let d (i : Fin j.val) :=
    idx.1 (Fin.cast (native_tensor_rank_eq p j.val).symm (Fin.castAdd p i))
  let w (i : Fin p) :=
    idx.1 (Fin.cast (native_tensor_rank_eq p j.val).symm (Fin.natAdd j.val i))
  have hIdx : nativeAppend p j.val d w = idx.1 := nativeAppend_split p j.val idx.1
  let xs := orderedParts (List.finRange j.val)
  let f (ab : List (Fin j.val) × List (Fin j.val)) (q : P) : ℝ :=
    (η q * Jφ ab.1.length q (fun i => CovariantSobolev.metricFrame S.metricData.metric q
      (nativeAppend 0 ab.1.length (fun t => d (ab.1.get t)) Fin.elim0 i))) *
    (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b ab.2.length q).ofLp
      (nativeAppend p ab.2.length (fun t => d (ab.2.get t)) w, idx.2)
  have hf : ∀ ab ∈ xs, MemLp (f ab) 2 S.measure := by
    intro ab hab
    have hn : ab.1.length ≤ j.val := by
      simpa only [List.length_finRange] using
        orderedParts_left_length_le (List.finRange j.val) ab hab
    have hl : ab.2.length ≤ j.val := by
      simpa only [List.length_finRange] using
        orderedParts_right_length_le (List.finRange j.val) ab hab
    exact hProducts ab.1.length ab.2.length (hn.trans (Nat.le_of_lt_succ j.isLt))
      (hl.trans (Nat.le_of_lt_succ j.isLt)) _ _
  have hsum := memLp_ordered_list_sum S.measure xs f hf
  apply (memLp_congr_ae ?_).mp hsum
  exact Eventually.of_forall fun q => by
    change (xs.map (fun ab => f ab q)).sum = η q *
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
        (fun z => φ z • b z) j.val q).ofLp idx
    have h := same_original_scalar_multiple_has_its_literal_all_rank_native_coordinates
      S hGeom p φ b hφ hb q j.val d w idx.2
    rw [hIdx] at h
    rw [h, mul_ordered_list_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ab _
    exact mul_assoc _ _ _


end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

end AllRankProductFragment3

section AllRankProductFragment4
/- Same all-rank ordered scalar product with an explicit reciprocal pair of
normalizations. Source-only continuation; not part of a completed gate. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound

/-- Uniform bounds for the actual normalized scalar coordinates control every
literal original product jet by the same finite family of source jet norms. -/
theorem same_literal_all_rank_scalar_product_jets_have_the_actual_normalized_pointwise_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (p : ℕ) (φ η σ ρ : P → ℝ)
      (hScale : ∀ q, σ q * ρ q = η q) (b : ASDAdjoint.CovariantTensor S.bundle p)
      (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
      (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b) (k : ℕ),
      let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric φ hφ;
      ∀ C : ℝ, 0 ≤ C →
      (∀ n, n ≤ k → ∀ (q : P)
        (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
          ‖σ q * Jφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))‖ ≤ C) →
      ∀ (j : Fin (k + 1)) (q : P),
        ‖η q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          (fun z => φ z • b z) j q‖ ≤
        ((Fintype.card (CovariantSobolev.JetIndex (n := 4)
          (r := ASDDomains.coefficientDimension) p j.val) : ℝ) *
          (orderedParts (List.finRange j.val)).length * C) *
          ∑ l : Fin (k + 1), ‖ρ q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
            (fun _ => 1) b l q‖ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p φ η σ ρ hScale b hφ hb k Jφ C hC hCoeff j q
  let I := CovariantSobolev.JetIndex (n := 4)
    (r := ASDDomains.coefficientDimension) p j.val
  let xs := orderedParts (List.finRange j.val)
  let d (idx : I) (i : Fin j.val) :=
    idx.1 (Fin.cast (native_tensor_rank_eq p j.val).symm (Fin.castAdd p i))
  let w (idx : I) (i : Fin p) :=
    idx.1 (Fin.cast (native_tensor_rank_eq p j.val).symm (Fin.natAdd j.val i))
  have hIdx (idx : I) : nativeAppend p j.val (d idx) (w idx) = idx.1 :=
    nativeAppend_split p j.val idx.1
  let v (l : ℕ) := ρ q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
    S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
    (fun _ => 1) b l q
  let total : ℝ := ∑ l : Fin (k+1), ‖v l.val‖
  let f (idx : I) (ab : List (Fin j.val) × List (Fin j.val)) : ℝ :=
    (σ q * Jφ ab.1.length q (fun i => CovariantSobolev.metricFrame S.metricData.metric q
      (nativeAppend 0 ab.1.length (fun t => d idx (ab.1.get t)) Fin.elim0 i))) *
    (v ab.2.length).ofLp (nativeAppend p ab.2.length (fun t => d idx (ab.2.get t)) (w idx), idx.2)
  have hRows (idx : I) :
      (η q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
        (fun z => φ z • b z) j.val q) idx = (xs.map (f idx)).sum := by
    change η q * (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      (fun z => φ z • b z) j.val q).ofLp idx = _
    have h := same_original_scalar_multiple_has_its_literal_all_rank_native_coordinates
      S hGeom p φ b hφ hb q j.val (d idx) (w idx) idx.2
    rw [hIdx idx] at h
    rw [h, mul_ordered_list_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ab _
    dsimp only [f, v]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← hScale q]
    ring
  have hTerms (idx : I) (ab : List (Fin j.val) × List (Fin j.val)) (hab : ab ∈ xs) :
      ‖f idx ab‖ ≤ C * total := by
    have hn : ab.1.length ≤ k := by
      have h := orderedParts_left_length_le (List.finRange j.val) ab hab
      simp only [List.length_finRange] at h
      exact h.trans (Nat.le_of_lt_succ j.isLt)
    have hl : ab.2.length ≤ k := by
      have h := orderedParts_right_length_le (List.finRange j.val) ab hab
      simp only [List.length_finRange] at h
      exact h.trans (Nat.le_of_lt_succ j.isLt)
    have hSlot : ‖(v ab.2.length).ofLp
        (nativeAppend p ab.2.length (fun t => d idx (ab.2.get t)) (w idx), idx.2)‖ ≤
        ‖v ab.2.length‖ := PiLp.norm_apply_le _ _
    have hSum : ‖v ab.2.length‖ ≤ total :=
      Finset.single_le_sum (fun l _ => norm_nonneg (v l.val))
        (Finset.mem_univ (⟨ab.2.length, Nat.lt_succ_of_le hl⟩ : Fin (k+1)))
    change ‖(σ q * Jφ ab.1.length q _) * _‖ ≤ C * total
    rw [norm_mul]
    exact mul_le_mul (hCoeff ab.1.length hn q _) (hSlot.trans hSum)
      (norm_nonneg _) hC
  have h := same_real_coordinate_list_formula_controls_the_actual_tuple_norm
    (η q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      (fun z => φ z • b z) j.val q) xs f (C * total) hRows hTerms
  simpa only [mul_assoc] using h

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

end AllRankProductFragment4

end
