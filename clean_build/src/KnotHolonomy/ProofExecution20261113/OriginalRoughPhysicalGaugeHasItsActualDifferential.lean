import KnotHolonomy.ProofExecution20261113.OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement
import KnotHolonomy.ProofExecution20261113.OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open scoped KnotHolonomy.ProofExecution20261113.OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

namespace KnotHolonomy.ProofExecution20261113.OriginalRoughPhysicalGaugeHasItsActualDifferential

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement (V Sphere σ)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows bracket matrixRead)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications (FirstJet firstRows)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

scoped instance (priority := 1100) firstJetNormedSpace {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (FirstJet W) :=
  Prod.normedSpace

scoped instance (priority := 1100) firstGraphNormedSpace {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (X : Submodule ℝ (FirstJet W)) :
    NormedSpace ℝ X where
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact norm_smul_le c x.val

structure RoughGaugeOperations (Y : Submodule ℝ (Jet Matrix2))
    (Z : Submodule ℝ (FirstJet V)) (M : Submodule ℝ (FirstJet Matrix2)) where
  read : Z →L[ℝ] M
  project : M →L[ℝ] Z
  starJet : Y →L[ℝ] Y
  d : Fin 4 → Y →L[ℝ] M
  left : Y →L[ℝ] M →L[ℝ] M
  right : M →L[ℝ] Y →L[ℝ] M

def transform {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    (B : RoughGaugeOperations Y Z M) (a : Fin 4 → Z) (v : Y) : Fin 4 → Z :=
  fun i => B.project (B.right (B.left v (B.read (a i)) - B.d i v) (B.starJet v))

def ExpectedActualRoughGaugeOperations : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (Y : Submodule ℝ (Jet Matrix2)) (Z : Submodule ℝ (FirstJet V))
    (tr : Z →L[ℝ] Lp V 3 σ),
    (Y : Set (Jet Matrix2)) = {a | weakJet a} → actualTraceGraph Z tr →
    ∃ (M : Submodule ℝ (FirstJet Matrix2)) (B : RoughGaugeOperations Y Z M),
      (M : Set (FirstJet Matrix2)) = {a | firstRows a} ∧
      (∀ a : Z,
        ((fun x : E4 => (B.read a).val.1 x) =ᵐ[μ] fun x => matrixRead (a.val.1 x)) ∧
        ∀ k, (fun x : E4 => (B.read a).val.2 k x) =ᵐ[μ] fun x => matrixRead (a.val.2 k x)) ∧
      (∀ w : M, ∀ᵐ x ∂μ,
        matrixRead ((B.project w).val.1 x) =
          OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.skewTracePart (w.val.1 x)) ∧
      (∀ v : Y, (fun x : E4 => (B.starJet v).val.1 x) =ᵐ[μ] fun x => star (v.val.1 x)) ∧
      (∀ i (v : Y), (B.d i v).val = (v.val.2.1 i, v.val.2.2 i)) ∧
      (∀ v : Y, ∀ a : M,
        ((fun x : E4 => (B.left v a).val.1 x) =ᵐ[μ] fun x => v.val.1 x * a.val.1 x) ∧
        ((fun x : E4 => (B.right a v).val.1 x) =ᵐ[μ] fun x => a.val.1 x * v.val.1 x) ∧
        ∀ k,
          ((fun x : E4 => (B.left v a).val.2 k x) =ᵐ[μ]
            fun x => v.val.2.1 k x * a.val.1 x + v.val.1 x * a.val.2 k x) ∧
          ((fun x : E4 => (B.right a v).val.2 k x) =ᵐ[μ]
            fun x => a.val.2 k x * v.val.1 x + a.val.1 x * v.val.2.1 k x)) ∧
      ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y => transform B p.1 p.2) ∧
      ∀ (v : Y) (U : E4 → SU2),
        ((fun x : E4 => v.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
        ∀ a : Fin 4 → Z, ∀ᵐ x ∂μ,
          actualGaugeRows (U x) (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)
            (fun i => v.val.2.1 i x) (fun k i => v.val.2.2 i k x)
            (fun i => (transform B a v i).val.1 x) (fun k i => (transform B a v i).val.2 k x)

def ExpectedActualRoughPhysicalGaugeDifferential : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet V)) (Y : Submodule ℝ (Jet Matrix2)) [CompleteSpace Y]
    (Z : Submodule ℝ (FirstJet V)) (tr : Z →L[ℝ] Lp V 3 σ),
    (X : Set (Jet V)) = {a | weakJet a} →
    (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    actualTraceGraph Z tr →
    ∃ (I : X →L[ℝ] Y) (G : X → Y) (U : X → E4 → SU2)
      (M : Submodule ℝ (FirstJet Matrix2)) (B : RoughGaugeOperations Y Z M),
      (∀ ξ : X, (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x)) ∧
      ContDiff ℝ ∞ G ∧ HasFDerivAt G (-I) 0 ∧
      (∀ ξ, AEMeasurable (U ξ) μ ∧
        ((fun x : E4 => (G ξ).val.1 x) =ᵐ[μ] fun x => (U ξ x : Matrix2))) ∧
      let action := fun (a : Fin 4 → Z) (ξ : X) => transform B a (G ξ)
      ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × X => action p.1 p.2) ∧
      (∀ (a : Fin 4 → Z) (ξ : X), ∀ᵐ x ∂μ,
        actualGaugeRows (U ξ x) (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)
          (fun i => (G ξ).val.2.1 i x) (fun k i => (G ξ).val.2.2 i k x)
          (fun i => (action a ξ i).val.1 x) (fun k i => (action a ξ i).val.2 k x)) ∧
      ∀ a : Fin 4 → Z, action a 0 = a ∧
        ∃ H : X →L[ℝ] (Fin 4 → Z), HasFDerivAt (action a) H 0 ∧
          ∀ (ξ : X) (i : Fin 4),
            ((fun x : E4 => (H ξ i).val.1 x) =ᵐ[μ]
              fun x => ξ.val.2.1 i x + bracket ((a i).val.1 x) (ξ.val.1 x)) ∧
            ∀ k, (fun x : E4 => (H ξ i).val.2 k x) =ᵐ[μ]
              fun x => ξ.val.2.2 i k x + bracket ((a i).val.2 k x) (ξ.val.1 x) +
                bracket ((a i).val.1 x) (ξ.val.2.1 k x)


set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
  (Ball L3 weak TestDerivative the_same_bounded_weak_test_is_an_actual_continuous_linear_map
    the_same_actual_second_weak_jets_have_symmetric_mixed_rows)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (mapL3 mapJet the_same_actual_first_weak_row_has_unique_derivative
    the_same_actual_linear_read_preserves_the_weak_rows
    the_same_actual_constant_field_has_its_zero_second_jet)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (skewTracePart the_actual_adjoint_matrix_read_has_its_skew_trace_projection
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
    the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications
  (the_same_first_graph_preserves_its_actual_linear_reads
    the_same_ordered_coordinates_enter_the_actual_first_graph
    the_same_matrix_graphs_have_their_actual_mixed_left_and_right_multiplications)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (transformedValue transformedDerivative the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows
  (the_same_actual_weak_special_unitary_field_has_its_inverse_rows)
open OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement
  (the_same_physical_increment_supplies_its_actual_gauge_rows)
open private compact_test_bound test_derivative_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

private theorem first_member {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : Submodule ℝ (FirstJet W)} (hM : (M : Set (FirstJet W)) = {a | firstRows a})
    (m : M) : firstRows m.val := by
  have hm := m.property
  change m.val ∈ (M : Set (FirstJet W)) at hm
  rwa [hM] at hm

private theorem second_member {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Y : Submodule ℝ (Jet W)} (hY : (Y : Set (Jet W)) = {a | weakJet a})
    (y : Y) : weakJet y.val := by
  have hy := y.property
  change y.val ∈ (Y : Set (Jet W)) at hy
  rwa [hY] at hy

private theorem first_eq_of_value {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {M : Submodule ℝ (FirstJet W)}
    (hM : (M : Set (FirstJet W)) = {a | firstRows a})
    {a b : M} (h : (fun x : E4 => a.val.1 x) =ᵐ[μ] fun x => b.val.1 x) : a = b := by
  have h0 := Lp.ext h
  apply Subtype.ext
  refine Prod.ext h0 (funext fun i => ?_)
  exact the_same_actual_first_weak_row_has_unique_derivative W a.val.1 _ _ i
    (first_member hM a i) (h0.symm ▸ first_member hM b i)

private theorem second_eq_of_value {a b : Jet Matrix2} (ha : weakJet a) (hb : weakJet b)
    (h : (fun x : E4 => a.1 x) =ᵐ[μ] fun x => b.1 x) : a = b := by
  have h0 := Lp.ext h
  have h1 (i : Fin 4) : a.2.1 i = b.2.1 i :=
    the_same_actual_first_weak_row_has_unique_derivative Matrix2 a.1 _ _ i
      (ha.1 i) (h0.symm ▸ hb.1 i)
  have h2 (i j : Fin 4) : a.2.2 i j = b.2.2 i j :=
    the_same_actual_first_weak_row_has_unique_derivative Matrix2 (a.2.1 i) _ _ j
      (ha.2 i j) ((h1 i).symm ▸ hb.2 i j)
  exact Prod.ext h0 (Prod.ext (funext h1) (funext fun i => funext (h2 i)))

private theorem firstPhysicalGraph {Z : Submodule ℝ (FirstJet V)} {tr : Z →L[ℝ] Lp V 3 σ}
    (hZ : actualTraceGraph Z tr) : (Z : Set (FirstJet V)) = {a | firstRows a} := by
  rw [hZ.1]
  ext a
  constructor
  · intro ha i ψ hs hk ht
    exact ha ψ hs hk ht i
  · intro ha ψ hs hk ht i
    exact ha i ψ hs hk ht

private abbrev SmoothTest :=
  {ψ : E4 → ℝ // ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ball}

private theorem matrixFirstGraph : ∃ M : Submodule ℝ (FirstJet Matrix2),
    (M : Set (FirstJet Matrix2)) = {a | firstRows a} ∧ IsClosed (M : Set (FirstJet Matrix2)) := by
  classical
  obtain ⟨_, _, hTest⟩ := the_same_bounded_weak_test_is_an_actual_continuous_linear_map Matrix2
  have hOperator (ψ : E4 → ℝ) (hs : Continuous ψ) (hk : HasCompactSupport ψ) :
      ∃ T : L3 Matrix2 →L[ℝ] Matrix2, ∀ f : L3 Matrix2, T f = ∫ x : E4, ψ x • f x ∂μ := by
    obtain ⟨N, hN, hBound⟩ := compact_test_bound ψ hs hk
    obtain ⟨T, hT, _⟩ := hTest ψ N hs.aestronglyMeasurable hN (Eventually.of_forall hBound)
    exact ⟨T, hT⟩
  choose T hT using fun ψ : SmoothTest => hOperator ψ.val ψ.property.1.continuous ψ.property.2.1
  choose D hD using fun (ψ : SmoothTest) (i : Fin 4) =>
    hOperator (TestDerivative ψ.val i) (test_derivative_smooth ψ.property.1 i).continuous
      (ψ.property.2.1.fderiv_apply ℝ _)
  let val : FirstJet Matrix2 →L[ℝ] L3 Matrix2 := ContinuousLinearMap.fst ℝ _ _
  let row (i : Fin 4) : FirstJet Matrix2 →L[ℝ] L3 Matrix2 :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let test (i : Fin 4) (ψ : SmoothTest) : FirstJet Matrix2 →L[ℝ] Matrix2 :=
    (T ψ).comp (row i) + (D ψ i).comp val
  let M : Submodule ℝ (FirstJet Matrix2) :=
    ⨅ i : Fin 4, ⨅ ψ : SmoothTest, (test i ψ).ker
  have hEval (a : FirstJet Matrix2) (i : Fin 4) (ψ : SmoothTest) : test i ψ a =
      (∫ x : E4, ψ.val x • a.2 i x ∂μ) + ∫ x : E4, TestDerivative ψ.val i x • a.1 x ∂μ := by
    change T ψ (a.2 i) + D ψ i a.1 = _
    rw [hT, hD]
  refine ⟨M, Set.ext fun a => ?_, ?_⟩
  · simp only [M, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, hEval]
    exact ⟨fun h i ψ hs hk hb => eq_neg_of_add_eq_zero_left (h i ⟨ψ, hs, hk, hb⟩),
      fun h i ψ => by rw [h i ψ.val ψ.property.1 ψ.property.2.1 ψ.property.2.2, neg_add_cancel]⟩
  · simp only [M, Submodule.coe_iInf]
    exact isClosed_iInter fun i => isClosed_iInter fun ψ => (test i ψ).isClosed_ker

private theorem liftStar {Y : Submodule ℝ (Jet Matrix2)}
    (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a}) :
    ∃ S : Y →L[ℝ] Y, ∀ v : Y,
      (fun x : E4 => (S v).val.1 x) =ᵐ[μ] fun x => star (v.val.1 x) := by
  obtain ⟨_, starR, _, _, hStar, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨hRead, _, hMap⟩ := the_same_actual_linear_read_preserves_the_weak_rows Matrix2 Matrix2 starR
  let tail : Jet Matrix2 →L[ℝ] ((Fin 4 → L3 Matrix2) × (Fin 4 → Fin 4 → L3 Matrix2)) :=
    ContinuousLinearMap.snd ℝ _ _
  let f := ContinuousLinearMap.fst ℝ (L3 Matrix2) ((Fin 4 → L3 Matrix2) × (Fin 4 → Fin 4 → L3 Matrix2))
  let g := (ContinuousLinearMap.fst ℝ _ _).comp tail
  let h := (ContinuousLinearMap.snd ℝ _ _).comp tail
  let Q : Jet Matrix2 →L[ℝ] Jet Matrix2 :=
    ((mapL3 starR).comp f).prod
      ((ContinuousLinearMap.pi fun i => (mapL3 starR).comp ((ContinuousLinearMap.proj i).comp g)).prod
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
          (mapL3 starR).comp ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp h))))
  have hQ (v : Y) : Q v.val ∈ Y := by
    change Q v.val ∈ (Y : Set (Jet Matrix2))
    rw [hY]
    exact hMap v.val (second_member hY v)
  refine ⟨(Q.comp Y.subtypeL).codRestrict Y hQ, fun v => ?_⟩
  exact (hRead v.val.1).mono fun _ hx => hx.trans (hStar _)

private structure AdjointMaps where
  read : V →L[ℝ] Matrix2
  project : Matrix2 →L[ℝ] V
  read_eq : ∀ a, read a = matrixRead a
  project_eq : ∀ w, read (project w) = skewTracePart w
  retract : project.comp read = ContinuousLinearMap.id ℝ V
  skew : ∀ a, star (matrixRead a) = -matrixRead a

private theorem actualAdjointMaps : Nonempty AdjointMaps := by
  obtain ⟨r, p, hr, hp, hpr, hRange⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  refine ⟨⟨r, p, hr, hp, hpr, fun a => ?_⟩⟩
  have h : r a ∈ Set.range r := ⟨a, rfl⟩
  rw [hRange] at h
  rw [← hr a]
  exact h.1

private structure OperationRows (A : AdjointMaps) {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    (B : RoughGaugeOperations Y Z M) : Prop where
  read (a : Z) :
    ((fun x : E4 => (B.read a).val.1 x) =ᵐ[μ] fun x => matrixRead (a.val.1 x)) ∧
    ∀ k, (fun x : E4 => (B.read a).val.2 k x) =ᵐ[μ] fun x => matrixRead (a.val.2 k x)
  project (w : M) :
    ((fun x : E4 => (B.project w).val.1 x) =ᵐ[μ] fun x => A.project (w.val.1 x)) ∧
    ∀ k, (fun x : E4 => (B.project w).val.2 k x) =ᵐ[μ] fun x => A.project (w.val.2 k x)
  star (v : Y) : (fun x : E4 => (B.starJet v).val.1 x) =ᵐ[μ] fun x => star (v.val.1 x)
  d (i : Fin 4) (v : Y) : (B.d i v).val = (v.val.2.1 i, v.val.2.2 i)
  product (v : Y) (a : M) :
    ((fun x : E4 => (B.left v a).val.1 x) =ᵐ[μ] fun x => v.val.1 x * a.val.1 x) ∧
    ((fun x : E4 => (B.right a v).val.1 x) =ᵐ[μ] fun x => a.val.1 x * v.val.1 x) ∧
    ∀ k,
      ((fun x : E4 => (B.left v a).val.2 k x) =ᵐ[μ]
        fun x => v.val.2.1 k x * a.val.1 x + v.val.1 x * a.val.2 k x) ∧
      ((fun x : E4 => (B.right a v).val.2 k x) =ᵐ[μ]
        fun x => a.val.2 k x * v.val.1 x + a.val.1 x * v.val.2.1 k x)

private theorem buildOperations (A : AdjointMaps) {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a})
    (hZ : (Z : Set (FirstJet V)) = {a | firstRows a})
    (hM : (M : Set (FirstJet Matrix2)) = {a | firstRows a}) :
    ∃ B : RoughGaugeOperations Y Z M, OperationRows A B := by
  obtain ⟨R, hR⟩ := the_same_first_graph_preserves_its_actual_linear_reads V Matrix2 Z M hZ hM A.read
  obtain ⟨P, hP⟩ := the_same_first_graph_preserves_its_actual_linear_reads Matrix2 V M Z hM hZ A.project
  obtain ⟨S, hS⟩ := liftStar hY
  obtain ⟨D, hD⟩ := the_same_ordered_coordinates_enter_the_actual_first_graph Matrix2 M Y hM hY
  obtain ⟨L, Q, _, _, _, hLQ⟩ := the_same_matrix_graphs_have_their_actual_mixed_left_and_right_multiplications M Y hM hY
  have hRead := (the_same_actual_linear_read_preserves_the_weak_rows V Matrix2 A.read).1
  have hProj := (the_same_actual_linear_read_preserves_the_weak_rows Matrix2 V A.project).1
  refine ⟨⟨R, P, S, D, L, Q⟩, ⟨?_, ?_, hS, hD, fun v a => hLQ a v⟩⟩
  · intro a
    refine ⟨?_, fun k => ?_⟩
    · rw [(hR a).1]
      exact (hRead a.val.1).mono fun _ hx => hx.trans (A.read_eq _)
    · rw [(hR a).2 k]
      exact (hRead (a.val.2 k)).mono fun _ hx => hx.trans (A.read_eq _)
  · intro w
    refine ⟨?_, fun k => ?_⟩
    · rw [(hP w).1]
      exact hProj w.val.1
    · rw [(hP w).2 k]
      exact hProj (w.val.2 k)

set_option maxHeartbeats 5500000 in
private theorem smooth_transform {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    (B : RoughGaugeOperations Y Z M) :
    ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y => transform B p.1 p.2) := by
  let _ : NormedSpace ℝ Z := firstGraphNormedSpace Z
  let _ : NormedSpace ℝ M := firstGraphNormedSpace M
  let _ : NormedSpace ℝ Y := OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement.matrixGraphNormedSpace Y
  let _ : NormedSpace ℝ (Fin 4 → Z) := Pi.normedSpace
  apply contDiff_pi.2
  intro i
  have ha : ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y => p.1 i) :=
    (ContinuousLinearMap.proj i : (Fin 4 → Z) →L[ℝ] Z).contDiff.comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y => p.2) := contDiff_snd
  have hA : ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y => B.read (p.1 i)) :=
    B.read.contDiff.comp ha
  have hL : ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y => B.left p.2 (B.read (p.1 i))) :=
    (ContinuousLinearMap.isBoundedBilinearMap (E := Y) (F := M) (G := M) B.left).contDiff.comp
      (hv.prodMk hA)
  have hD : ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y => B.d i p.2) :=
    (B.d i).contDiff.comp hv
  have hS : ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y => B.starJet p.2) :=
    B.starJet.contDiff.comp hv
  have hR : ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y =>
      B.right (B.left p.2 (B.read (p.1 i)) - B.d i p.2) (B.starJet p.2)) :=
    (ContinuousLinearMap.isBoundedBilinearMap (E := M) (F := Y) (G := M) B.right).contDiff.comp
      ((hL.sub hD).prodMk hS)
  exact B.project.contDiff.comp hR

open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (the_same_actual_fixed_linear_range_keeps_the_weak_rows)
open private sub_read from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows

private theorem read_project_fixed (A : AdjointMaps) {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    {B : RoughGaugeOperations Y Z M} (hB : OperationRows A B)
    (hM : (M : Set (FirstJet Matrix2)) = {a | firstRows a}) (w : M)
    (h : (fun x : E4 => A.read (A.project (w.val.1 x))) =ᵐ[μ] fun x => w.val.1 x) :
    ((fun x : E4 => matrixRead ((B.project w).val.1 x)) =ᵐ[μ] fun x => w.val.1 x) ∧
    ∀ k, (fun x : E4 => matrixRead ((B.project w).val.2 k x)) =ᵐ[μ] fun x => w.val.2 k x := by
  have h₁ (k : Fin 4) :
      (fun x : E4 => A.read (A.project (w.val.2 k x))) =ᵐ[μ] fun x => w.val.2 k x :=
    (the_same_actual_fixed_linear_range_keeps_the_weak_rows Matrix2 (A.read.comp A.project)).1
      w.val.1 (w.val.2 k) k (first_member hM w k) h
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [(hB.project w).1, h] with x hpx hx
    exact (A.read_eq _).symm.trans ((congrArg A.read hpx).trans hx)
  · filter_upwards [(hB.project w).2 k, h₁ k] with x hpx hx
    exact (A.read_eq _).symm.trans ((congrArg A.read hpx).trans hx)

private theorem adjoint_range_fixed (A : AdjointMaps) (a : V) :
    A.read (A.project (matrixRead a)) = matrixRead a := by
  have h := congrArg (fun (f : V →L[ℝ] V) => f a) A.retract
  change A.project (A.read a) = a at h
  rw [← A.read_eq a, h]

private theorem transform_rows (A : AdjointMaps) {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    {B : RoughGaugeOperations Y Z M} (hB : OperationRows A B)
    (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a})
    (hM : (M : Set (FirstJet Matrix2)) = {a | firstRows a})
    (v : Y) (U : E4 → SU2)
    (hU : (fun x : E4 => v.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2))
    (a : Fin 4 → Z) : ∀ᵐ x ∂μ,
      actualGaugeRows (U x) (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)
        (fun i => v.val.2.1 i x) (fun k i => v.val.2.2 i k x)
        (fun i => (transform B a v i).val.1 x) (fun k i => (transform B a v i).val.2 k x) := by
  obtain ⟨Q, hQ, hQ₁, _, hVel⟩ :=
    the_same_actual_weak_special_unitary_field_has_its_inverse_rows Y hY v U hU
  have hStar : B.starJet v = Q := by
    apply Subtype.ext
    apply second_eq_of_value (second_member hY _) (second_member hY _)
    filter_upwards [hB.star v, hU, hQ] with x hs hu hq
    exact hs.trans ((congrArg star hu).trans hq.symm)
  let N (i : Fin 4) : M := B.left v (B.read (a i)) - B.d i v
  let w (i : Fin 4) : M := B.right (N i) Q
  have hD₀ (i : Fin 4) : (fun x : E4 => (B.d i v).val.1 x) = fun x => v.val.2.1 i x := by
    rw [hB.d i v]
  have hD₁ (i k : Fin 4) : (fun x : E4 => (B.d i v).val.2 k x) = fun x => v.val.2.2 i k x := by
    rw [hB.d i v]
  have hN₀ (i : Fin 4) : (fun x : E4 => (N i).val.1 x) =ᵐ[μ]
      fun x => (U x : Matrix2) * matrixRead ((a i).val.1 x) - v.val.2.1 i x := by
    change (fun x : E4 => ((B.left v (B.read (a i))).val.1 - (B.d i v).val.1) x) =ᵐ[μ] _
    refine sub_read ?_ (Filter.EventuallyEq.of_eq (hD₀ i))
    filter_upwards [(hB.product v (B.read (a i))).1, (hB.read (a i)).1, hU] with x hx ha hu
    rw [hx, ha, hu]
  have hN₁ (i k : Fin 4) : (fun x : E4 => (N i).val.2 k x) =ᵐ[μ]
      fun x => (v.val.2.1 k x * matrixRead ((a i).val.1 x) +
        (U x : Matrix2) * matrixRead ((a i).val.2 k x)) - v.val.2.2 i k x := by
    change (fun x : E4 => ((B.left v (B.read (a i))).val.2 k - (B.d i v).val.2 k) x) =ᵐ[μ] _
    refine sub_read ?_ (Filter.EventuallyEq.of_eq (hD₁ i k))
    filter_upwards [((hB.product v (B.read (a i))).2.2 k).1,
      (hB.read (a i)).1, (hB.read (a i)).2 k, hU] with x hx ha hd hu
    rw [hx, ha, hd, hu]
  have hW₀ (i : Fin 4) : (fun x : E4 => (w i).val.1 x) =ᵐ[μ]
      fun x => transformedValue (U x) ((a i).val.1 x) (v.val.2.1 i x) := by
    filter_upwards [(hB.product Q (N i)).2.1, hN₀ i, hQ] with x hx hn hq
    change (B.right (N i) Q).val.1 x = _
    rw [hx, hn, hq]
    exact sub_mul _ _ _
  have hW₁ (i k : Fin 4) : (fun x : E4 => (w i).val.2 k x) =ᵐ[μ]
      fun x => transformedDerivative (U x) ((a i).val.1 x) ((a i).val.2 k x)
        (v.val.2.1 k x) (v.val.2.1 i x) (v.val.2.2 i k x) := by
    filter_upwards [((hB.product Q (N i)).2.2 k).2, hN₀ i, hN₁ i k, hQ, (hQ₁ k).2] with x hx hn hd hq hq₁
    change (B.right (N i) Q).val.2 k x = _
    rw [hx, hn, hd, hq, hq₁]
    simp only [transformedDerivative, sub_mul]
    abel
  have hFixed (i : Fin 4) :
      (fun x : E4 => A.read (A.project ((w i).val.1 x))) =ᵐ[μ] fun x => (w i).val.1 x := by
    filter_upwards [hW₀ i, hVel] with x hx hv
    obtain ⟨b, hb, _⟩ := the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value
      (U x) ((a i).val.1 x) (v.val.2.1 i x) (hv i)
    rw [hx, ← hb]
    exact adjoint_range_fixed A b
  have hp (i : Fin 4) := read_project_fixed A hB hM (w i) (hFixed i)
  have hSym := (the_same_actual_second_weak_jets_have_symmetric_mixed_rows Matrix2 v.val
    (second_member hY v)).2
  have h₀ (i : Fin 4) :
      (fun x : E4 => matrixRead ((transform B a v i).val.1 x)) =ᵐ[μ]
      fun x => transformedValue (U x) ((a i).val.1 x) (v.val.2.1 i x) := by
    simpa only [transform, hStar] using (hp i).1.trans (hW₀ i)
  have h₁ (k i : Fin 4) :
      (fun x : E4 => matrixRead ((transform B a v i).val.2 k x)) =ᵐ[μ]
      fun x => transformedDerivative (U x) ((a i).val.1 x) ((a i).val.2 k x)
        (v.val.2.1 k x) (v.val.2.1 i x) (v.val.2.2 i k x) := by
    simpa only [transform, hStar] using ((hp i).2 k).trans (hW₁ i k)
  filter_upwards [ae_all_iff.2 (fun k => ae_all_iff.2 (fun i => hSym i k)),
    ae_all_iff.2 h₀, ae_all_iff.2 (fun k => ae_all_iff.2 (h₁ k))] with x hs h0 h1
  exact ⟨hs, h0, h1⟩

theorem the_same_rough_gauge_has_its_actual_operations : ExpectedActualRoughGaugeOperations := by
  intro Y Z tr hY hZ
  obtain ⟨A⟩ := actualAdjointMaps
  obtain ⟨M, hM, _⟩ := matrixFirstGraph
  obtain ⟨B, hB⟩ := buildOperations A hY (firstPhysicalGraph hZ) hM
  refine ⟨M, B, hM, hB.read, ?_, hB.star, hB.d, hB.product, smooth_transform B,
    transform_rows A hB hY hM⟩
  intro w
  filter_upwards [(hB.project w).1] with x hx
  exact (congrArg matrixRead hx).trans ((A.read_eq _).symm.trans (A.project_eq _))

#print axioms the_same_rough_gauge_has_its_actual_operations


private theorem adjoint_project_read (A : AdjointMaps) (a : V) :
    A.project (matrixRead a) = a := by
  rw [← A.read_eq a]
  exact congrArg (fun (f : V →L[ℝ] V) => f a) A.retract

private theorem oneJet_rows {Y : Submodule ℝ (Jet Matrix2)}
    (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a}) (v : Y)
    (hv : (fun x : E4 => v.val.1 x) =ᵐ[μ] fun _ => (1 : Matrix2)) : v.val.2 = 0 := by
  obtain ⟨K, _, _, _, hK⟩ := the_same_actual_constant_field_has_its_zero_second_jet Matrix2 Y hY
  exact (congrArg (fun a : Y => a.val.2) ((hK 1).2.2 v hv)).trans (hK 1).2.1

private theorem identity_at_one (A : AdjointMaps) {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    {B : RoughGaugeOperations Y Z M} (hB : OperationRows A B)
    (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a})
    (hZ : (Z : Set (FirstJet V)) = {a | firstRows a})
    (hM : (M : Set (FirstJet Matrix2)) = {a | firstRows a})
    (v : Y) (hv : (fun x : E4 => v.val.1 x) =ᵐ[μ] fun _ => (1 : Matrix2)) :
    B.starJet v = v ∧ (∀ i, B.d i v = 0) ∧
      (∀ w, B.left v w = w) ∧ (∀ w, B.right w v = w) ∧
      ∀ a : Z, B.project (B.read a) = a := by
  have hZero := oneJet_rows hY v hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply second_eq_of_value (second_member hY _) (second_member hY _)
    filter_upwards [hB.star v, hv] with x hs hx
    rw [hs, hx, star_one]
  · intro i
    apply Subtype.ext
    rw [hB.d i v, hZero]
    rfl
  · intro w
    apply first_eq_of_value hM
    filter_upwards [(hB.product v w).1, hv] with x hp hx
    rw [hp, hx, one_mul]
  · intro w
    apply first_eq_of_value hM
    filter_upwards [(hB.product v w).2.1, hv] with x hp hx
    rw [hp, hx, mul_one]
  · intro a
    apply first_eq_of_value hZ
    filter_upwards [(hB.project (B.read a)).1, (hB.read a).1] with x hp hRead
    rw [hp, hRead, adjoint_project_read A]

private theorem skew_of_mapped_value (A : AdjointMaps) {X : Submodule ℝ (Jet V)}
    {Y : Submodule ℝ (Jet Matrix2)} {Z : Submodule ℝ (FirstJet V)}
    {M : Submodule ℝ (FirstJet Matrix2)} {B : RoughGaugeOperations Y Z M}
    (hB : OperationRows A B) (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a})
    (I : X →L[ℝ] Y)
    (hI : ∀ ξ : X, (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x))
    (ξ : X) : B.starJet (I ξ) = -(I ξ) := by
  apply Subtype.ext
  apply second_eq_of_value (second_member hY _) (second_member hY _)
  change (fun x : E4 => (B.starJet (I ξ)).val.1 x) =ᵐ[μ] fun x => (-(I ξ).val.1) x
  filter_upwards [hB.star (I ξ), hI ξ, Lp.coeFn_neg (I ξ).val.1] with x hs hx hn
  change (-(I ξ).val.1) x = -((I ξ).val.1 x) at hn
  rw [hs, hn, hx]
  exact A.skew _

private theorem increment_mixed_rows (A : AdjointMaps)
    {X : Submodule ℝ (Jet V)} {Y : Submodule ℝ (Jet Matrix2)}
    (hX : (X : Set (Jet V)) = {a | weakJet a})
    (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a})
    (I : X →L[ℝ] Y)
    (hI : ∀ ξ : X, (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x))
    (ξ : X) :
    (∀ i, (fun x : E4 => (I ξ).val.2.1 i x) =ᵐ[μ] fun x => matrixRead (ξ.val.2.1 i x)) ∧
    ∀ i k, (fun x : E4 => (I ξ).val.2.2 i k x) =ᵐ[μ] fun x => matrixRead (ξ.val.2.2 i k x) := by
  obtain ⟨hRead, _, hWeak⟩ := the_same_actual_linear_read_preserves_the_weak_rows V Matrix2 A.read
  have hEq : (I ξ).val = mapJet A.read ξ.val := by
    refine second_eq_of_value (second_member hY _) (hWeak _ (second_member hX ξ)) ?_
    have hm : (fun x : E4 => (mapJet A.read ξ.val).1 x) =ᵐ[μ]
        fun x => matrixRead (ξ.val.1 x) :=
      (hRead ξ.val.1).mono fun _ hx => hx.trans (A.read_eq _)
    exact (hI ξ).trans hm.symm
  refine ⟨fun i => ?_, fun i k => ?_⟩
  · rw [hEq]
    exact (hRead (ξ.val.2.1 i)).mono fun _ hx => hx.trans (A.read_eq _)
  · rw [hEq]
    exact (hRead (ξ.val.2.2 i k)).mono fun _ hx => hx.trans (A.read_eq _)

private def matrixVariation {X : Submodule ℝ (Jet V)} {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    (B : RoughGaugeOperations Y Z M) (I : X →L[ℝ] Y) (a : Z) (i : Fin 4) : X →L[ℝ] M :=
  (B.d i).comp I + (B.right (B.read a)).comp I - (B.left.flip (B.read a)).comp I

private theorem mixed_transform_derivative
    {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L D : H →L[ℝ] P) (S : H →L[ℝ] H) (R : P →L[ℝ] H →L[ℝ] P)
    (I : E →L[ℝ] H) (G : E → H) (u : P)
    (hG : HasFDerivAt G (-I) 0) (hS : S (G 0) = G 0)
    (hSI : ∀ ξ, S (I ξ) = -(I ξ)) (hD : D (G 0) = 0) (hL : L (G 0) = u)
    (hR : ∀ w, R w (G 0) = w) :
    HasFDerivAt (fun ξ => R (L (G ξ) - D (G ξ)) (S (G ξ)))
      (D.comp I + (R u).comp I - L.comp I) 0 := by
  have hQ : HasFDerivAt (fun ξ => S (G ξ)) I 0 := by
    refine (S.hasFDerivAt.comp 0 hG).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro ξ
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg, hSI, neg_neg]
  have hN : HasFDerivAt (fun ξ => (L - D) (G ξ)) ((L - D).comp (-I)) 0 :=
    (L - D).hasFDerivAt.comp 0 hG
  refine (R.hasFDerivAt_of_bilinear hN hQ).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro ξ
  change R ((L - D) (G 0)) (I ξ) + R ((L - D) ((-I) ξ)) (S (G 0)) =
    (D.comp I + (R u).comp I - L.comp I) ξ
  rw [hS, hR]
  simp only [_root_.sub_apply, hL, hD, sub_zero, ContinuousLinearMap.comp_apply,
    _root_.add_apply, _root_.neg_apply, map_neg, neg_sub]
  abel


set_option maxHeartbeats 5000000 in
private theorem transform_derivative {X : Submodule ℝ (Jet V)} {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    (B : RoughGaugeOperations Y Z M) (I : X →L[ℝ] Y) (G : X → Y) (a : Fin 4 → Z)
    (hG : HasFDerivAt G (-I) 0) (hStarG : B.starJet (G 0) = G 0)
    (hStarI : ∀ ξ, B.starJet (I ξ) = -(I ξ)) (hD : ∀ i, B.d i (G 0) = 0)
    (hLeft : ∀ w, B.left (G 0) w = w) (hRight : ∀ w, B.right w (G 0) = w) :
    HasFDerivAt (fun ξ => transform B a (G ξ))
      (ContinuousLinearMap.pi fun i => B.project.comp (matrixVariation B I (a i) i)) 0 := by
  let _ : NormedSpace ℝ Z := firstGraphNormedSpace Z
  let _ : NormedSpace ℝ M := firstGraphNormedSpace M
  let _ : NormedSpace ℝ Y := OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement.matrixGraphNormedSpace Y
  let _ : NormedSpace ℝ X := OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement.physicalGraphNormedSpace X
  let _ : NormedSpace ℝ (Fin 4 → Z) := Pi.normedSpace
  apply hasFDerivAt_pi.2
  intro i
  let L := B.left.flip (B.read (a i))
  have hL : L (G 0) = B.read (a i) := hLeft (B.read (a i))
  have h : HasFDerivAt (fun ξ =>
      B.right (B.left (G ξ) (B.read (a i)) - B.d i (G ξ)) (B.starJet (G ξ)))
      (matrixVariation B I (a i) i) 0 :=
    mixed_transform_derivative (E := X) (H := Y) (P := M) L (B.d i) B.starJet B.right
      I G (B.read (a i)) hG hStarG hStarI (hD i) hL hRight
  exact B.project.hasFDerivAt.comp 0 h

private theorem matrixRead_variation_identity (j a ak u uk : V) :
    matrixRead j + (matrixRead ak * matrixRead u + matrixRead a * matrixRead uk) -
      (matrixRead uk * matrixRead a + matrixRead u * matrixRead ak) =
    matrixRead (j + bracket ak u + bracket a uk) := by
  obtain ⟨_, _, hAdd, hBracket, _⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  rw [hAdd (j + bracket ak u) (bracket a uk), hAdd j (bracket ak u), hBracket ak u, hBracket a uk]
  abel

private theorem matrixRead_variation_value_identity (j a u : V) :
    matrixRead j + matrixRead a * matrixRead u - matrixRead u * matrixRead a =
      matrixRead (j + bracket a u) := by
  obtain ⟨_, _, hAdd, hBracket, _⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  rw [hAdd j (bracket a u), hBracket a u]
  exact add_sub_assoc (matrixRead j) (matrixRead a * matrixRead u) (matrixRead u * matrixRead a)

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency true in
private theorem variation_reads (A : AdjointMaps)
    {X : Submodule ℝ (Jet V)} {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    {B : RoughGaugeOperations Y Z M} (hB : OperationRows A B) (I : X →L[ℝ] Y)
    (ξ : X) (a : Z) (i : Fin 4)
    (hI₀ : (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x))
    (hI₁ : ∀ j, (fun x : E4 => (I ξ).val.2.1 j x) =ᵐ[μ] fun x => matrixRead (ξ.val.2.1 j x))
    (hI₂ : ∀ j k, (fun x : E4 => (I ξ).val.2.2 j k x) =ᵐ[μ] fun x => matrixRead (ξ.val.2.2 j k x)) :
    ((fun x : E4 => (B.project (matrixVariation B I a i ξ)).val.1 x) =ᵐ[μ]
        fun x => ξ.val.2.1 i x + bracket (a.val.1 x) (ξ.val.1 x)) ∧
      ∀ k, (fun x : E4 => (B.project (matrixVariation B I a i ξ)).val.2 k x) =ᵐ[μ]
        fun x => ξ.val.2.2 i k x + bracket (a.val.2 k x) (ξ.val.1 x) +
          bracket (a.val.1 x) (ξ.val.2.1 k x) := by
  let w := matrixVariation B I a i ξ
  let p := B.d i (I ξ)
  let r := B.right (B.read a) (I ξ)
  let l := B.left (I ξ) (B.read a)
  have hP₀ : (fun x : E4 => p.val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.2.1 i x) := by
    change (fun x : E4 => (B.d i (I ξ)).val.1 x) =ᵐ[μ] _
    rw [hB.d i (I ξ)]
    exact hI₁ i
  have hP₁ (k : Fin 4) : (fun x : E4 => p.val.2 k x) =ᵐ[μ] fun x => matrixRead (ξ.val.2.2 i k x) := by
    change (fun x : E4 => (B.d i (I ξ)).val.2 k x) =ᵐ[μ] _
    rw [hB.d i (I ξ)]
    exact hI₂ i k
  have hSum₀ :
      (fun x : E4 => w.val.1 x) =ᵐ[μ] fun x => p.val.1 x + r.val.1 x - l.val.1 x := by
    change (fun x : E4 => ((p.val.1 + r.val.1) - l.val.1) x) =ᵐ[μ] _
    exact sub_read (Lp.coeFn_add _ _) Filter.EventuallyEq.rfl
  have hSum₁ (k : Fin 4) :
      (fun x : E4 => w.val.2 k x) =ᵐ[μ] fun x => p.val.2 k x + r.val.2 k x - l.val.2 k x := by
    change (fun x : E4 => ((p.val.2 k + r.val.2 k) - l.val.2 k) x) =ᵐ[μ] _
    exact sub_read (Lp.coeFn_add _ _) Filter.EventuallyEq.rfl
  have h₀ : (fun x : E4 => w.val.1 x) =ᵐ[μ]
      fun x => matrixRead (ξ.val.2.1 i x + bracket (a.val.1 x) (ξ.val.1 x)) := by
    filter_upwards [hSum₀, hP₀, (hB.product (I ξ) (B.read a)).1,
      (hB.product (I ξ) (B.read a)).2.1, (hB.read a).1, hI₀] with x hw hp hl hr ha hu
    change l.val.1 x = _ at hl
    change r.val.1 x = _ at hr
    let addM (A B : Matrix2) := A + B
    let mulM (A B : Matrix2) := A * B
    let subM (A B : Matrix2) := A - B
    have hLeft := hl.trans (congrArg₂ mulM hu ha)
    have hRight := hr.trans (congrArg₂ mulM ha hu)
    exact hw.trans ((congrArg₂ subM (congrArg₂ addM hp hRight) hLeft).trans
      (matrixRead_variation_value_identity _ _ _))
  have h₁ (k : Fin 4) : (fun x : E4 => w.val.2 k x) =ᵐ[μ]
      fun x => matrixRead (ξ.val.2.2 i k x + bracket (a.val.2 k x) (ξ.val.1 x) +
        bracket (a.val.1 x) (ξ.val.2.1 k x)) := by
    filter_upwards [hSum₁ k, hP₁ k, ((hB.product (I ξ) (B.read a)).2.2 k).1,
      ((hB.product (I ξ) (B.read a)).2.2 k).2, (hB.read a).1, (hB.read a).2 k, hI₀, hI₁ k]
      with x hw hp hl hr ha had hu hud
    change l.val.2 k x = _ at hl
    change r.val.2 k x = _ at hr
    let addM (A B : Matrix2) := A + B
    let mulM (A B : Matrix2) := A * B
    let subM (A B : Matrix2) := A - B
    have hLeft := hl.trans (congrArg₂ addM (congrArg₂ mulM hud ha) (congrArg₂ mulM hu had))
    have hRight := hr.trans (congrArg₂ addM (congrArg₂ mulM had hu) (congrArg₂ mulM ha hud))
    exact hw.trans ((congrArg₂ subM (congrArg₂ addM hp hRight) hLeft).trans
      (matrixRead_variation_identity _ _ _ _ _))
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [(hB.project w).1, h₀] with x hp hx
    change (B.project w).val.1 x = _
    exact hp.trans ((congrArg A.project hx).trans (adjoint_project_read A _))
  · filter_upwards [(hB.project w).2 k, h₁ k] with x hp hx
    change (B.project w).val.2 k x = _
    exact hp.trans ((congrArg A.project hx).trans (adjoint_project_read A _))

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency true in
private theorem physicalGaugeParts (X : Submodule ℝ (Jet V)) (Y : Submodule ℝ (Jet Matrix2))
    [CompleteSpace Y] (hX : (X : Set (Jet V)) = {a | weakJet a})
    (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a}) :
    ∃ (I : X →L[ℝ] Y) (G : X → Y) (U : X → E4 → SU2),
      (∀ ξ : X, (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x)) ∧
      ContDiff ℝ ∞ G ∧ HasFDerivAt G (-I) 0 ∧
      (∀ᵐ x ∂μ, (G 0).val.1 x = (1 : Matrix2)) ∧
      ∀ ξ, AEMeasurable (U ξ) μ ∧ ((fun x : E4 => (G ξ).val.1 x) =ᵐ[μ] fun x => (U ξ x : Matrix2)) := by
  classical
  obtain ⟨I, G, hI, hG, hDerivative, hUnit, hLift⟩ :=
    the_same_physical_increment_supplies_its_actual_gauge_rows X Y hX hY
  let U (ξ : X) : E4 → SU2 := Classical.choose (hLift ξ)
  refine ⟨I, G, U, hI, hG, hDerivative, hUnit, fun ξ => ?_⟩
  have hU := Classical.choose_spec (hLift ξ)
  exact ⟨hU.1, hU.2.1⟩

private theorem smooth_second_input {E H P R : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {g : H → P} {F : E × P → R} (hF : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : E × H => F (p.1, g p.2)) :=
  hF.comp (contDiff_fst.prodMk (hg.comp contDiff_snd))

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency true in
private theorem smooth_physical_action
    {X : Submodule ℝ (Jet V)} {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    (B : RoughGaugeOperations Y Z M) (G : X → Y) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × X => transform B p.1 (G p.2)) := by
  let _ : NormedSpace ℝ Z := firstGraphNormedSpace Z
  let _ : NormedSpace ℝ (Fin 4 → Z) := Pi.normedSpace
  let _ : NormedSpace ℝ Y := OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement.matrixGraphNormedSpace Y
  let _ : NormedSpace ℝ X := OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement.physicalGraphNormedSpace X
  exact smooth_second_input (E := Fin 4 → Z) (H := X) (P := Y) (R := Fin 4 → Z)
    (g := G) (F := fun p : (Fin 4 → Z) × Y => transform B p.1 p.2)
    (smooth_transform B) hG

private def gaugeVariation {X : Submodule ℝ (Jet V)} {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    (B : RoughGaugeOperations Y Z M) (I : X →L[ℝ] Y) (a : Fin 4 → Z) :
    X →L[ℝ] (Fin 4 → Z) :=
  ContinuousLinearMap.pi fun i => B.project.comp (matrixVariation B I (a i) i)

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency true in
private theorem action_at_zero (A : AdjointMaps)
    {X : Submodule ℝ (Jet V)} {Y : Submodule ℝ (Jet Matrix2)}
    {Z : Submodule ℝ (FirstJet V)} {M : Submodule ℝ (FirstJet Matrix2)}
    {B : RoughGaugeOperations Y Z M} (hB : OperationRows A B)
    (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a})
    (hZ : (Z : Set (FirstJet V)) = {a | firstRows a})
    (hM : (M : Set (FirstJet Matrix2)) = {a | firstRows a})
    (I : X →L[ℝ] Y) (G : X → Y) (a : Fin 4 → Z)
    (hI : ∀ ξ : X, (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x))
    (hG : HasFDerivAt G (-I) 0) (hG₀ : ∀ᵐ x ∂μ, (G 0).val.1 x = (1 : Matrix2)) :
    transform B a (G 0) = a ∧
      HasFDerivAt (fun ξ => transform B a (G ξ)) (gaugeVariation B I a) 0 := by
  obtain ⟨hStar, hD, hL, hR, hProject⟩ := identity_at_one A hB hY hZ hM (G 0) hG₀
  have hStarI := skew_of_mapped_value A hB hY I hI
  refine ⟨?_, transform_derivative B I G a hG hStar hStarI hD hL hR⟩
  funext i
  simp only [transform, hStar, hD, hL, hR, hProject, sub_zero]

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency true in
theorem the_same_rough_physical_gauge_has_its_actual_differential :
    ExpectedActualRoughPhysicalGaugeDifferential := by
  intro X Y _ Z tr hX hY hZ
  obtain ⟨I, G, U, hI, hG, hG', hG₀, hU⟩ := physicalGaugeParts X Y hX hY
  obtain ⟨A⟩ := actualAdjointMaps
  obtain ⟨M, hM, _⟩ := matrixFirstGraph
  have hZ' := firstPhysicalGraph hZ
  obtain ⟨B, hB⟩ := buildOperations A hY hZ' hM
  have hSmooth := smooth_physical_action B G hG
  refine ⟨I, G, U, M, B, hI, hG, hG', hU, hSmooth, ?_, ?_⟩
  · exact fun a ξ => transform_rows A hB hY hM (G ξ) (U ξ) (hU ξ).2 a
  · intro a
    obtain ⟨hAtZero, hDerivative⟩ := action_at_zero A hB hY hZ' hM I G a hI hG' hG₀
    refine ⟨hAtZero, gaugeVariation B I a, hDerivative, ?_⟩
    intro ξ i
    have hRows := increment_mixed_rows A hX hY I hI ξ
    exact variation_reads A hB I ξ (a i) i (hI ξ) hRows.1 hRows.2

#print axioms the_same_rough_physical_gauge_has_its_actual_differential

end KnotHolonomy.ProofExecution20261113.OriginalRoughPhysicalGaugeHasItsActualDifferential

