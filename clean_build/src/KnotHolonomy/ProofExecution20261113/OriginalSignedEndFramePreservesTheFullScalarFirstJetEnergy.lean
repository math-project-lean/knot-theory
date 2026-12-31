import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndFramePreservesTheFullScalarFirstJetEnergy

universe u

open private functional_parseval native_basis_values
  from KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates

section Native

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]

/- The three entries of a first jet have distinct roles. Keep all three
linear maps separate so no interchange of derivative and form slots is used. -/
set_option maxHeartbeats 900000 in
private theorem linear_first (W : V [×3]→L[ℝ] ℝ) (y z : V) :
    ∃ R : V →ₗ[ℝ] ℝ, ∀ x, R x = W ![x,y,z] := by
  let R := W.toMultilinearMap.toLinearMap ![0,y,z] 0
  refine ⟨R,?_⟩
  intro x
  have h : Function.update (![0,y,z] : Fin 3 → V) 0 x = ![x,y,z] := by
    funext i
    fin_cases i <;> simp
  change W (Function.update (![0,y,z] : Fin 3 → V) 0 x) = _
  rw [h]

set_option maxHeartbeats 900000 in
private theorem linear_middle (W : V [×3]→L[ℝ] ℝ) (x z : V) :
    ∃ R : V →ₗ[ℝ] ℝ, ∀ y, R y = W ![x,y,z] := by
  let R := W.toMultilinearMap.toLinearMap ![x,0,z] 1
  refine ⟨R,?_⟩
  intro y
  have h : Function.update (![x,0,z] : Fin 3 → V) 1 y = ![x,y,z] := by
    funext i
    fin_cases i <;> simp
  change W (Function.update (![x,0,z] : Fin 3 → V) 1 y) = _
  rw [h]

set_option maxHeartbeats 900000 in
private theorem linear_last (W : V [×3]→L[ℝ] ℝ) (x y : V) :
    ∃ R : V →ₗ[ℝ] ℝ, ∀ z, R z = W ![x,y,z] := by
  let R := W.toMultilinearMap.toLinearMap ![x,y,0] 2
  refine ⟨R,?_⟩
  intro z
  have h : Function.update (![x,y,0] : Fin 3 → V) 2 z = ![x,y,z] := by
    funext i
    fin_cases i <;> simp
  change W (Function.update (![x,y,0] : Fin 3 → V) 2 z) = _
  rw [h]

private def sameSquares (e f : Fin 4 → V) : Prop :=
  ∀ R : V →ₗ[ℝ] ℝ, (∑ i, (R (e i)) ^ 2) = ∑ i, (R (f i)) ^ 2

set_option maxHeartbeats 900000 in
omit [TopologicalSpace V] in
private theorem native_parseval
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b c : OrthonormalBasis (Fin 4) ℝ H) (t : H ≃ₗ[ℝ] V)
    (e f : Fin 4 → V) (he : ∀ i, t (b i) = e i) (hf : ∀ i, t (c i) = f i) :
    sameSquares e f := by
  intro R
  have h := functional_parseval b c (R.comp t.toLinearMap)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,he,hf] using h

set_option maxHeartbeats 900000 in
private theorem change_derivative (W : V [×3]→L[ℝ] ℝ)
    (e f : Fin 4 → V) (h : sameSquares e f) (y z : V) :
    (∑ k, (W ![e k,y,z]) ^ 2) = ∑ k, (W ![f k,y,z]) ^ 2 := by
  obtain ⟨R,hR⟩ := linear_first W y z
  simpa only [hR] using h R

set_option maxHeartbeats 900000 in
private theorem change_left_form (W : V [×3]→L[ℝ] ℝ)
    (e f : Fin 4 → V) (h : sameSquares e f) (x z : V) :
    (∑ i, (W ![x,e i,z]) ^ 2) = ∑ i, (W ![x,f i,z]) ^ 2 := by
  obtain ⟨R,hR⟩ := linear_middle W x z
  simpa only [hR] using h R

set_option maxHeartbeats 900000 in
private theorem change_right_form (W : V [×3]→L[ℝ] ℝ)
    (e f : Fin 4 → V) (h : sameSquares e f) (x y : V) :
    (∑ j, (W ![x,y,e j]) ^ 2) = ∑ j, (W ![x,y,f j]) ^ 2 := by
  obtain ⟨R,hR⟩ := linear_last W x y
  simpa only [hR] using h R

/- A fixed covariant derivative direction can be kept even when it
is neither one of the stock axes nor one of the signed axes. -/
set_option maxHeartbeats 900000 in
private theorem direction_energy (W : V [×3]→L[ℝ] ℝ)
    (e f : Fin 4 → V) (h : sameSquares e f) (x : V) :
    (∑ i, ∑ j, (W ![x,e i,e j]) ^ 2) =
      ∑ i, ∑ j, (W ![x,f i,f j]) ^ 2 := by
  calc
    _ = ∑ i, ∑ j, (W ![x,e i,f j]) ^ 2 :=
      Finset.sum_congr rfl fun i _ => change_right_form W e f h x (e i)
    _ = ∑ j, ∑ i, (W ![x,e i,f j]) ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, (W ![x,f i,f j]) ^ 2 :=
      Finset.sum_congr rfl fun j _ => change_left_form W e f h x (f j)
    _ = _ := Finset.sum_comm

set_option maxHeartbeats 900000 in
private theorem rotate_sums (A : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ k, ∑ i, ∑ j, A k i j) = ∑ i, ∑ j, ∑ k, A k i j := by
  calc
    _ = ∑ i, ∑ k, ∑ j, A k i j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 900000 in
private theorem triple_energy (W : V [×3]→L[ℝ] ℝ)
    (e f : Fin 4 → V) (h : sameSquares e f) :
    (∑ k, ∑ i, ∑ j, (W ![e k,e i,e j]) ^ 2) =
      ∑ k, ∑ i, ∑ j, (W ![f k,f i,f j]) ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ∑ k, (W ![e k,e i,e j]) ^ 2 :=
      rotate_sums (fun k i j => (W ![e k,e i,e j]) ^ 2)
    _ = ∑ i, ∑ j, ∑ k, (W ![f k,e i,e j]) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun j _ => change_derivative W e f h (e i) (e j)
    _ = ∑ k, ∑ i, ∑ j, (W ![f k,e i,e j]) ^ 2 :=
      (rotate_sums (fun k i j => (W ![f k,e i,e j]) ^ 2)).symm
    _ = _ := Finset.sum_congr rfl fun k _ => direction_energy W e f h (f k)

/- Pass from a multilinear representative to the actual jet as a function.
The equality of functions controls the mixed evaluations as well. -/
set_option maxHeartbeats 900000 in
private theorem jet_energy_of_tensor
    (L : (Fin 3 → V) → ℝ) (W : V [×3]→L[ℝ] ℝ) (hW : ⇑W = L)
    (e f : Fin 4 → V) (h : sameSquares e f) :
    (∑ k, ∑ i, ∑ j, (L ![e k,e i,e j]) ^ 2) =
      (∑ k, ∑ i, ∑ j, (L ![f k,f i,f j]) ^ 2) ∧
    ∀ x : V,
      (∑ i, ∑ j, (L ![x,e i,e j]) ^ 2) =
        ∑ i, ∑ j, (L ![x,f i,f j]) ^ 2 := by
  rw [← hW]
  exact ⟨triple_energy W e f h, direction_energy W e f h⟩

end Native

section Metric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 1400000 in
private theorem native_metric_parseval
    (g : SmoothMetric (n := 4) M) (q : M)
    (f : Fin 4 → TangentSpace (𝓡 4) q)
    (hf : ∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0) :
    sameSquares (V := TangentSpace (𝓡 4) q) (CovariantSobolev.metricFrame g q) f := by
  obtain ⟨c,hc⟩ :=
    OriginalASDRegularSourcePRO002ActualMetricFrameNorm.actual_metric_frame_has_its_same_physical_orthonormal_basis
      g q f hf
  exact native_parseval
    (H := PhysicalTangentMetric.PhysicalTangent g q) (V := TangentSpace (𝓡 4) q)
    (CFCMetricReadout.originalMetricONB g q) c
    (PhysicalTangentMetric.PhysicalTangent.toNative g q)
    (CovariantSobolev.metricFrame g q) f (native_basis_values g q) hc

set_option maxHeartbeats 2000000 in
private theorem actual_metric_jet
    (g : SmoothMetric (n := 4) M)
    (D : CovariantDerivative (𝓡 4) ℝ (Bundle.Trivial M ℝ))
    (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) 2)
    (hT : CovariantSobolev.SmoothTensor ℝ T) (q : M)
    (f : Fin 4 → TangentSpace (𝓡 4) q)
    (hf : ∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0) :
    let L := CovariantSobolev.jetAt ℝ g D T 1 q
    let e := CovariantSobolev.metricFrame g q
    (∑ k, ∑ i, ∑ j, (L ![e k,e i,e j]) ^ 2) =
      (∑ k, ∑ i, ∑ j, (L ![f k,f i,f j]) ^ 2) ∧
    ∀ x : TangentSpace (𝓡 4) q,
      (∑ i, ∑ j, (L ![x,e i,e j]) ^ 2) =
        ∑ i, ∑ j, (L ![x,f i,f j]) ^ 2 := by
  intro L e
  let W := FirstCovariantTensor.firstTensor ℝ g D T hT q
  have hW : ⇑W = L := FirstCovariantTensor.firstTensor_full_value ℝ g D T hT q
  exact jet_energy_of_tensor (V := TangentSpace (𝓡 4) q) L W hW e f
    (native_metric_parseval g q f hf)

end Metric

set_option maxHeartbeats 900000 in
private theorem ordered_norm (E : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    let v := fun i : Fin 4 × Fin 4 × Fin 4 => E i.1 i.2.1 i.2.2
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))‖ ^ 2 =
      ∑ k, ∑ i, ∑ j, (E k i j) ^ 2 := by
  intro v
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Fin 4 × Fin 4 × Fin 4, (v i) ^ 2) = _
  simp only [v,Fintype.sum_prod_type]

set_option maxHeartbeats 900000 in
private theorem direction_le_total
    (J : Fin 4 → Fin 4 → Fin 4 → ℝ) (k : Fin 4) :
    (∑ i, ∑ j, (J k i j) ^ 2) ≤ ∑ l, ∑ i, ∑ j, (J l i j) ^ 2 := by
  have hnonneg (l : Fin 4) : 0 ≤ ∑ i, ∑ j, (J l i j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg fun j _ => sq_nonneg (J l i j)
  exact Finset.single_le_sum (f := fun l => ∑ i, ∑ j, (J l i j) ^ 2)
    (fun l _ => hnonneg l) (Finset.mem_univ k)

/- Control individual coefficients even for a signed derivative read
against two stock form axes. This also applies to each of the physical
mixed rows before any use of self-duality in the derivative slots. -/
set_option maxHeartbeats 900000 in
private theorem coefficient_bound
    (A : Fin 4 → Fin 4 → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : (∑ i, ∑ j, (A i j) ^ 2) ≤ r ^ 2) (i j : Fin 4) :
    |A i j| ≤ r := by
  have hEntry : (A i j) ^ 2 ≤ ∑ l, (A i l) ^ 2 :=
    Finset.single_le_sum (f := fun l => (A i l) ^ 2)
      (fun l _ => sq_nonneg (A i l)) (Finset.mem_univ j)
  have hRow : (∑ l, (A i l) ^ 2) ≤ ∑ k, ∑ l, (A k l) ^ 2 := by
    refine Finset.single_le_sum (f := fun k => ∑ l, (A k l) ^ 2) ?_ (Finset.mem_univ i)
    intro k _
    exact Finset.sum_nonneg fun l _ => sq_nonneg (A k l)
  have hsq : |A i j| ^ 2 ≤ r ^ 2 := by
    rw [sq_abs]
    exact hEntry.trans (hRow.trans h)
  exact le_of_sq_le_sq hsq hr

/- On the chosen end the six values reduce to three mixed values. The
ordered first jet keeps all 64 entries. Its energy, including the
two form slots in each fixed signed direction, is independent of the
orthonormal axes used to read it. -/
set_option maxHeartbeats 5000000 in
theorem signed_end_frame_preserves_the_full_scalar_first_jet_energy :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := CovariantSobolev.metricFrame g
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6))
    let readOne := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ w : NativeEndCylinder K side,
        let q := (c w).val
        let f := frame (c w)
        let L := CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        let E := fun k i j : Fin 4 => L ![e q k,e q i,e q j]
        let J := fun k i j : Fin 4 => L ![f k,f i,f j]
        ‖readZero β q‖ ^ 2 = 2 * ∑ i : Fin 3, (β q ![f 0,f i.succ]) ^ 2 ∧
        ‖readOne β q‖ ^ 2 = (∑ k, ∑ i, ∑ j, (E k i j) ^ 2) ∧
        (∑ k, ∑ i, ∑ j, (E k i j) ^ 2) = (∑ k, ∑ i, ∑ j, (J k i j) ^ 2) ∧
        ∀ k : Fin 4,
          (∑ i, ∑ j, (L ![f k,e q i,e q j]) ^ 2) = (∑ i, ∑ j, (J k i j) ^ 2) ∧
          (∑ i, ∑ j, (J k i j) ^ 2) ≤ ‖readOne β q‖ ^ 2 ∧
          ∀ i j : Fin 4,
            |J k i j| ≤ ‖readOne β q‖ ∧
            |L ![f k,e q i,e q j]| ≤ ‖readOne β q‖ := by
  classical
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g F e Dref tensor readZero readOne frame hFrame β hT hSelf w q f L E J
  have hSix :=
    OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates.the_signed_end_frame_measures_the_actual_six_scalar_coordinates
      S hG hG.metric.1 side c frame hFrame β hSelf w
  have hZero : ‖readZero β q‖ ^ 2 = 2 * ∑ i : Fin 3, (β q ![f 0,f i.succ]) ^ 2 :=
    hSix.2.2.2.1.trans hSix.2.2.2.2
  have hf : ∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0 := hSix.2.1
  have hJet := actual_metric_jet g Dref (tensor β) hT q f hf
  have hRead : ‖readOne β q‖ ^ 2 = ∑ k, ∑ i, ∑ j, (E k i j) ^ 2 :=
    ordered_norm E
  have hTotal : (∑ k, ∑ i, ∑ j, (E k i j) ^ 2) =
      ∑ k, ∑ i, ∑ j, (J k i j) ^ 2 := hJet.1
  refine ⟨hZero,hRead,hTotal,?_⟩
  intro k
  let A := fun i j : Fin 4 => L ![f k,e q i,e q j]
  have hA : (∑ i, ∑ j, (A i j) ^ 2) = (∑ i, ∑ j, (J k i j) ^ 2) :=
    hJet.2 (f k)
  have hSlice : (∑ i, ∑ j, (J k i j) ^ 2) ≤ ‖readOne β q‖ ^ 2 := by
    rw [hRead,hTotal]
    exact direction_le_total J k
  refine ⟨hA,hSlice,?_⟩
  intro i j
  have hr := norm_nonneg (readOne β q)
  exact ⟨coefficient_bound (J k) _ hr hSlice i j,
    coefficient_bound A _ hr (hA.le.trans hSlice) i j⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := CovariantSobolev.metricFrame g
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6))
    let readOne := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ w : NativeEndCylinder K side,
        let q := (c w).val
        let f := frame (c w)
        let L := CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        let E := fun k i j : Fin 4 => L ![e q k,e q i,e q j]
        let J := fun k i j : Fin 4 => L ![f k,f i,f j]
        ‖readZero β q‖ ^ 2 = 2 * ∑ i : Fin 3, (β q ![f 0,f i.succ]) ^ 2 ∧
        ‖readOne β q‖ ^ 2 = (∑ k, ∑ i, ∑ j, (E k i j) ^ 2) ∧
        (∑ k, ∑ i, ∑ j, (E k i j) ^ 2) = (∑ k, ∑ i, ∑ j, (J k i j) ^ 2) ∧
        ∀ k : Fin 4,
          (∑ i, ∑ j, (L ![f k,e q i,e q j]) ^ 2) = (∑ i, ∑ j, (J k i j) ^ 2) ∧
          (∑ i, ∑ j, (J k i j) ^ 2) ≤ ‖readOne β q‖ ^ 2 ∧
          ∀ i j : Fin 4,
            |J k i j| ≤ ‖readOne β q‖ ∧
            |L ![f k,e q i,e q j]| ≤ ‖readOne β q‖ := signed_end_frame_preserves_the_full_scalar_first_jet_energy.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndFramePreservesTheFullScalarFirstJetEnergy
