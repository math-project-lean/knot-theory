import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
import Mathlib.Data.List.FinRange

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

universe u v

/-- The unchanged ordered Leibniz list. Both sublists retain the order of the
original derivative slots. -/
def orderedParts {A : Type u} : List A → List (List A × List A)
  | [] => [([], [])]
  | x :: xs => (orderedParts xs).flatMap fun ab =>
      [(x :: ab.1, ab.2), (ab.1, x :: ab.2)]

theorem orderedParts_eq_parent_rec {A : Type u} (xs : List A) :
    orderedParts xs = List.rec [([], [])]
      (fun x _ acc => acc.flatMap fun ab => [(x :: ab.1, ab.2), (ab.1, x :: ab.2)]) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [orderedParts] using (congrArg
      (fun acc : List (List A × List A) =>
        acc.flatMap fun ab => [(x :: ab.1, ab.2), (ab.1, x :: ab.2)]) ih)

theorem orderedParts_map {A : Type u} {B : Type v} (f : A → B) (xs : List A) :
    orderedParts (xs.map f) =
      (orderedParts xs).map (fun ab => (ab.1.map f, ab.2.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.map_nil, orderedParts, ih,
      List.flatMap_map, List.map_flatMap, Function.comp_def]

theorem orderedParts_lengths {A : Type u} (xs : List A) :
    ∀ ab ∈ orderedParts xs, ab.1.length + ab.2.length = xs.length := by
  induction xs with
  | nil =>
    intro ab hab
    simp only [orderedParts, List.mem_singleton] at hab
    subst ab
    rfl
  | cons x xs ih =>
    intro ab hab
    obtain ⟨cd, hcd, hab⟩ := List.mem_flatMap.mp hab
    have h := ih cd hcd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl <;> simp only [List.length_cons] <;> omega

theorem orderedParts_left_length_le {A : Type u} (xs : List A)
    (ab : List A × List A) (hab : ab ∈ orderedParts xs) :
    ab.1.length ≤ xs.length := by
  have h := orderedParts_lengths xs ab hab
  omega

theorem orderedParts_right_length_le {A : Type u} (xs : List A)
    (ab : List A × List A) (hab : ab ∈ orderedParts xs) :
    ab.2.length ≤ xs.length := by
  have h := orderedParts_lengths xs ab hab
  omega

theorem native_tensor_rank_eq (p j : ℕ) : CovariantSobolev.tensorRank p j = j + p := by
  induction j with
  | zero => simp only [CovariantSobolev.tensorRank, Nat.zero_add]
  | succ j ih => simp only [CovariantSobolev.tensorRank, ih] <;> omega

/-- The exact original derivative slots followed by the original tensor slots. -/
def nativeAppend {A : Type u} (p j : ℕ) (d : Fin j → A) (v : Fin p → A) :
    Fin (CovariantSobolev.tensorRank p j) → A :=
  fun i => Fin.append d v (Fin.cast (native_tensor_rank_eq p j) i)

/-- The actual original all-order parent applies to the literal pointwise
scalar multiple of the same one-form. No independently selected product or
coordinate field occurs in this conclusion. -/
theorem same_original_scalar_multiple_has_its_literal_all_order_leibniz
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
    ∀ (φ : P → ℝ) (b : ASDAdjoint.CovariantTensor S.bundle 1),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b →
      let B : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 0 :=
        fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (φ q);
      ∀ (q : P) (j : ℕ) (d : Fin j → Tan q) (w : Fin 1 → Tan q),
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val (fun z => φ z • b z) j q (nativeAppend 1 j d w) =
        ((orderedParts (List.ofFn d)).map fun ab =>
          CovariantSobolev.jetAt ℝ S.metricData.metric Dr B ab.1.length q
            (nativeAppend 0 ab.1.length ab.1.get Fin.elim0) •
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val b ab.2.length q
              (nativeAppend 1 ab.2.length ab.2.get w)).sum := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro Tan Dr φ b hφ hb B
  have hBval (q : P) (v : Fin 0 → Tan q) : B q v = φ q := rfl
  have hB : CovariantSobolev.SmoothTensor ℝ B := by
    apply (TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ B).2
    intro a _
    exact (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  obtain ⟨c, _, _, hc⟩ :=
    OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
      S hGeom 0 1 B b hB hb
  have hzero (q : P) (v : Tan q) : c q ![v] = φ q • b q ![v] := by
    have h := hc q 0 0 0 ![v]
    rw [List.ofFn_zero] at h
    change CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val c 0 q _ =
      CovariantSobolev.jetAt ℝ S.metricData.metric Dr B 0 q _ •
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b 0 q _ + 0 at h
    have h' : CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val c 0 q ![v] =
      CovariantSobolev.jetAt ℝ S.metricData.metric Dr B 0 q 0 •
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b 0 q ![v] + 0 := by
      convert h using 5 <;>
        first | rfl | exact Subsingleton.elim _ _ | funext i; fin_cases i <;> rfl
    simpa only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self, CovariantSobolev.tensorRank, hBval, add_zero] using h'
  have hcEq : c = (fun q => φ q • b q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv]
    exact hzero q (v 0)
  intro q j d w
  rw [← hcEq]
  have h := hc q j d Fin.elim0 w
  have hAppend : Fin.append (Fin.elim0 : Fin 0 → Tan q) w = w := by
    funext i
    fin_cases i
    rfl
  rw [hAppend] at h
  change CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val c j q _ = _ at h
  convert h using 1
  · apply congrArg (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val c j q)
    funext i
    rfl
  · rw [orderedParts_eq_parent_rec]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts


/- Candidate continuation of RealizationOrderedScalarProducts. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

universe u v

theorem nativeAppend_map {A : Type u} {B : Type v} (f : A → B)
    (p j : ℕ) (d : Fin j → A) (w : Fin p → A) :
    (fun i => f (nativeAppend p j d w i)) =
      nativeAppend p j (fun i => f (d i)) (fun i => f (w i)) := by
  funext i
  change f (Fin.append d w (Fin.cast (native_tensor_rank_eq p j) i)) =
    Fin.append (fun i => f (d i)) (fun i => f (w i))
      (Fin.cast (native_tensor_rank_eq p j) i)
  generalize Fin.cast (native_tensor_rank_eq p j) i = t
  refine Fin.addCases ?_ ?_ t <;> intro t <;>
    simp only [Fin.append_left, Fin.append_right]

/-- The B1486 scalar jets are exactly the original iterated covariant
derivatives of the same scalar rank-zero tensor. -/
theorem same_original_real_scalar_jet_is_literal
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (j : ℕ) (q : M) (v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q) :
    OriginalASDDataToCoulombQuotient.originalRealScalarJet g φ hφ j q v =
      CovariantSobolev.jetAt ℝ g
        (trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ)
        (OriginalASDDataToCoulombQuotient.originalRealScalarTensor φ) j q v := by
  exact congrFun
    (OriginalASDDataToCoulombQuotient.OriginalRealHigherJets.smoothJetTensor_full_value
      ℝ g _ _ _ _ j q) v

/-- The actual all-order product formula with a fixed finite list of original
derivative indices. Its scalar and adjoint coordinates are the original CFC
coordinates, so it can be combined directly with the measured core products. -/
theorem same_original_scalar_multiple_has_its_literal_native_coordinates
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (φ : P → ℝ) (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
      (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b),
      let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric φ hφ;
      ∀ (q : P) (j : ℕ) (d : Fin j → Fin 4) (w : Fin 1 → Fin 4)
        (c : Fin ASDDomains.coefficientDimension),
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          (fun z => φ z • b z) j q).ofLp (nativeAppend 1 j d w, c) =
          ((orderedParts (List.finRange j)).map fun ab =>
            Jφ ab.1.length q (fun i => CovariantSobolev.metricFrame S.metricData.metric q
              (nativeAppend 0 ab.1.length (fun t => d (ab.1.get t)) Fin.elim0 i)) *
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b ab.2.length q).ofLp
              (nativeAppend 1 ab.2.length (fun t => d (ab.2.get t)) w, c)).sum := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro φ b hφ hb Jφ q j d w c
  let e := CovariantSobolev.metricFrame S.metricData.metric q
  let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  let R : ASDAdjoint.Fiber S.bundle q →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin ASDDomains.coefficientDimension => ℝ) c).comp
      I.toContinuousLinearMap
  have h := same_original_scalar_multiple_has_its_literal_all_order_leibniz
    S hGeom φ b hφ hb q j (fun i => e (d i)) (fun i => e (w i))
  rw [List.ofFn_eq_map, orderedParts_map, List.map_map] at h
  try simp only [List.length_map, List.get_eq_getElem, List.getElem_map] at h
  have hRead := congrArg R h
  simp only [map_list_sum, List.map_map, map_smul, PiLp.smul_apply, smul_eq_mul] at hRead
  simp only [CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
  change I (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val (fun z => φ z • b z) j q
      (fun i => e (nativeAppend 1 j d w i))) c = _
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
  · exact (hMappedRead 1
      (fun n w => I (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val b n q w) c) ab.2 (fun i => e (w i))).trans
      (congrArg (fun v => I v c) (congrArg
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val b ab.2.length q)
        (nativeAppend_map e 1 ab.2.length (fun t => d (ab.2.get t)) w).symm))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts


/- Candidate continuation after the exact native ordered-product coordinates. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

universe u v

theorem nativeAppend_split {A : Type u} (p j : ℕ)
    (a : Fin (CovariantSobolev.tensorRank p j) → A) :
    nativeAppend p j
      (fun i => a (Fin.cast (native_tensor_rank_eq p j).symm (Fin.castAdd p i)))
      (fun i => a (Fin.cast (native_tensor_rank_eq p j).symm (Fin.natAdd j i))) = a := by
  let f : Fin (j + p) → A := fun i => a (Fin.cast (native_tensor_rank_eq p j).symm i)
  have h := Fin.append_castAdd_natAdd (f := f)
  funext i
  exact (congrFun h (Fin.cast (native_tensor_rank_eq p j) i)).trans (by rfl)

/-- Assemble the same finite real native tuple from its L2 coordinates.
This uses only the already imported PiLp single-coordinate isometries. -/
theorem memLp_original_real_tuple_of_coordinates
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type v} [Fintype ι] (f : Ω → EuclideanSpace ℝ ι)
    (hf : ∀ i, MemLp (fun q => f q i) 2 μ) : MemLp f 2 μ := by
  classical
  have hLipschitz (i : ι) : LipschitzWith 1
      (fun t : ℝ => (PiLp.single 2 i t : EuclideanSpace ℝ ι)) := by
    intro x y
    rw [PiLp.edist_single_same]
    simp
  have hEach (i : ι) : MemLp
      (fun q => (PiLp.single 2 i (f q i) : EuclideanSpace ℝ ι)) 2 μ :=
    (hLipschitz i).comp_memLp (by simp [PiLp.single]) (hf i)
  have hSum : MemLp (fun q => ∑ i, (PiLp.single 2 i (f q i) : EuclideanSpace ℝ ι)) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => hEach i)
  have hEq (q : Ω) : (∑ i, (PiLp.single 2 i (f q i) : EuclideanSpace ℝ ι)) = f q := by
    apply PiLp.ext
    intro i
    calc
      (∑ j, (PiLp.single 2 j (f q j) : EuclideanSpace ℝ ι)) i =
          ∑ j, (PiLp.single 2 j (f q j) : EuclideanSpace ℝ ι) i :=
        map_sum (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : ι => ℝ) i) _ _
      _ = f q i := by simp only [PiLp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact (memLp_congr_ae (Eventually.of_forall hEq)).mp hSum

theorem memLp_ordered_list_sum
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {A : Type v} (xs : List A) (f : A → Ω → ℝ)
    (hf : ∀ a ∈ xs, MemLp (f a) 2 μ) :
    MemLp (fun q => (xs.map (fun a => f a q)).sum) 2 μ := by
  induction xs with
  | nil => simpa using (memLp_zero : MemLp (fun _ : Ω => (0 : ℝ)) 2 μ)
  | cons a xs ih =>
    have ha := hf a (List.mem_cons_self)
    have hs := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    exact ha.add hs

theorem mul_ordered_list_sum {A : Type u} (s : ℝ) (xs : List A) (f : A → ℝ) :
    s * (xs.map f).sum = (xs.map (fun a => s * f a)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- Measurability and L2 membership of the exact finitely many normalized
coefficient/core products give L2 membership of every same scalar-product jet.
No coordinate measurability assumption is added to this implication. -/
theorem same_literal_scalar_product_jets_have_normalized_memLp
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
    ∀ (φ η : P → ℝ) (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
      (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b) (k : ℕ),
      let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric φ hφ;
      (∀ (n l : ℕ), n ≤ k → l ≤ k →
        ∀ (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4)
          (idx : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 l),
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
  intro φ η b hφ hb k Jφ hProducts j
  apply memLp_original_real_tuple_of_coordinates
  intro idx
  let d (i : Fin j.val) :=
    idx.1 (Fin.cast (native_tensor_rank_eq 1 j.val).symm (Fin.castAdd 1 i))
  let w (i : Fin 1) :=
    idx.1 (Fin.cast (native_tensor_rank_eq 1 j.val).symm (Fin.natAdd j.val i))
  have hIdx : nativeAppend 1 j.val d w = idx.1 := nativeAppend_split 1 j.val idx.1
  let xs := orderedParts (List.finRange j.val)
  let f (ab : List (Fin j.val) × List (Fin j.val)) (q : P) : ℝ :=
    (η q * Jφ ab.1.length q (fun i => CovariantSobolev.metricFrame S.metricData.metric q
      (nativeAppend 0 ab.1.length (fun t => d (ab.1.get t)) Fin.elim0 i))) *
    (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b ab.2.length q).ofLp
      (nativeAppend 1 ab.2.length (fun t => d (ab.2.get t)) w, idx.2)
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
    have h := same_original_scalar_multiple_has_its_literal_native_coordinates
      S hGeom φ b hφ hb q j.val d w idx.2
    rw [hIdx] at h
    rw [h, mul_ordered_list_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ab _
    exact mul_assoc _ _ _

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
