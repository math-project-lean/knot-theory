import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameHasItsSameSelfDualRows
import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualSmoothMetricFrameNorm

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates

universe u

set_option maxHeartbeats 200000

/- The order is 01, 02, 03, 23, 31, 12. In particular the fifth
   entry is 31 and the three self-duality equations have positive signs. -/
private theorem ordered_sum (h : Fin 4 → Fin 4 → ℝ) :
    (∑ k : Fin 6, h (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) =
      h 0 1 + h 0 2 + h 0 3 + h 2 3 + h 3 1 + h 1 2 := by
  rw [Fin.sum_univ_six]
  rfl

private theorem paired_sum (a b c d e f : ℝ) :
    (a+b+c) + (a+f+e) + (b+f+d) + (c+e+d) =
      2 * (a+b+c+d+e+f) := by
  rw [two_mul]
  ac_rfl

private theorem symmetric_sum (h : Fin 4 → Fin 4 → ℝ)
    (diag : ∀ i, h i i = 0) (symm : ∀ i j, h i j = h j i) :
    (∑ i : Fin 4, ∑ j : Fin 4, h i j) =
      2 * ∑ k : Fin 6, h (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) := by
  rw [ordered_sum]
  simp only [Fin.sum_univ_four,diag]
  rw [symm 1 0,symm 2 0,symm 3 0,symm 2 1,symm 1 3,symm 3 2]
  simp only [zero_add,add_zero]
  exact paired_sum (h 0 1) (h 0 2) (h 0 3) (h 2 3) (h 3 1) (h 1 2)

private theorem signed_mixed_sum (ξ : Fin 4 → Fin 4 → ℝ)
    (h23 : ξ 2 3 = ξ 0 1)
    (h31 : ξ 3 1 = ξ 0 2)
    (h12 : ξ 1 2 = ξ 0 3) :
    (∑ k : Fin 6, (ξ (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) ^ 2) =
      2 * ∑ i : Fin 3, (ξ 0 i.succ) ^ 2 := by
  rw [ordered_sum (fun i j => (ξ i j) ^ 2), Fin.sum_univ_three]
  change ξ 0 1 ^ 2 + ξ 0 2 ^ 2 + ξ 0 3 ^ 2 + ξ 2 3 ^ 2 + ξ 3 1 ^ 2 +
    ξ 1 2 ^ 2 = 2 * (ξ 0 1 ^ 2 + ξ 0 2 ^ 2 + ξ 0 3 ^ 2)
  rw [h23,h31,h12]
  simp only [two_mul,add_assoc]

section Alternating

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem alternating_square_symmetric
    (B : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    (B ![x,y]) ^ 2 = (B ![y,x]) ^ 2 := by
  have swap : (![x,y] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![y,x] := by
    funext i
    fin_cases i <;> rfl
  have neg : B ![y,x] = -B ![x,y] := by
    rw [← swap]
    exact B.map_swap (v := ![x,y]) (i := 0) (j := 1) (by decide)
  rw [neg,neg_sq]

private theorem alternating_full_sum
    (B : E [⋀^Fin 2]→L[ℝ] ℝ) (f : Fin 4 → E) :
    (∑ i : Fin 4, ∑ j : Fin 4, (B ![f i,f j]) ^ 2) =
      2 * ∑ k : Fin 6, (B ![f (ASDGeometry.pairFirst k),f (ASDGeometry.pairSecond k)]) ^ 2 := by
  apply symmetric_sum (fun i j => (B ![f i,f j]) ^ 2)
  · intro i
    have hzero : B ![f i,f i] = 0 :=
      B.map_eq_zero_of_eq ![f i,f i] (i := 0) (j := 1) rfl (by decide)
    rw [hzero]
    norm_num
  · intro i j
    exact alternating_square_symmetric B (f i) (f j)

private theorem same_six_of_same_full
    (B : E [⋀^Fin 2]→L[ℝ] ℝ) (e f : Fin 4 → E)
    (hfull : (∑ i : Fin 4, ∑ j : Fin 4, (B ![e i,e j]) ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, (B ![f i,f j]) ^ 2) :
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let read := (WithLp.toLp 2 (fun i : Fin 6 =>
      B ![e (ASDGeometry.pairFirst i),e (ASDGeometry.pairSecond i)]) : V₂)
    ‖read‖ ^ 2 =
      ∑ k : Fin 6, (B ![f (ASDGeometry.pairFirst k),f (ASDGeometry.pairSecond k)]) ^ 2 := by
  intro V₂ read
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [alternating_full_sum B e, alternating_full_sum B f] at hfull
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hfull

end Alternating

section Parseval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- A scalar functional on a finite orthonormal basis has a concrete
representing vector. No continuity instance for a tangent map is used. -/
private theorem functional_representation {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (L : E →ₗ[ℝ] ℝ) :
    ∃ x : E, ∀ y : E, L y = inner ℝ x y := by
  refine ⟨∑ i : Fin n, L (b i) • b i,?_⟩
  intro y
  have h := congrArg L (b.sum_repr y)
  rw [map_sum] at h
  refine h.symm.trans ?_
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,b.repr_apply_apply,real_inner_smul_left,mul_comm]

private theorem functional_parseval {n : ℕ}
    (b c : OrthonormalBasis (Fin n) ℝ E) (L : E →ₗ[ℝ] ℝ) :
    (∑ i : Fin n, (L (b i)) ^ 2) = ∑ i : Fin n, (L (c i)) ^ 2 := by
  obtain ⟨x,hx⟩ := functional_representation b L
  simp only [hx]
  exact (b.sum_sq_inner_left x).trans (c.sum_sq_inner_left x).symm

/-- Insertion in the second slot is the only linear map needed.
Alternation converts the first slot to a second slot after squaring. -/
private theorem second_slot (B : V [⋀^Fin 2]→L[ℝ] ℝ) (x : V) :
    ∃ R : V →ₗ[ℝ] ℝ, ∀ y, R y = B ![x,y] := by
  let C := B.toContinuousMultilinearMap.toMultilinearMap
  let R := C.toLinearMap ![x,0] 1
  refine ⟨R,?_⟩
  intro y
  have h : Function.update (![x,0] : Fin 2 → V) 1 y = ![x,y] := by
    funext i
    fin_cases i <;> simp
  change B (Function.update (![x,0] : Fin 2 → V) 1 y) = _
  rw [h]

private theorem row_parseval {n : ℕ} (B : V [⋀^Fin 2]→L[ℝ] ℝ)
    (b c : OrthonormalBasis (Fin n) ℝ E) (t : E ≃ₗ[ℝ] V)
    (e f : Fin n → V) (he : ∀ i, t (b i) = e i) (hf : ∀ i, t (c i) = f i)
    (x : V) :
    (∑ j : Fin n, (B ![x,e j]) ^ 2) = ∑ j : Fin n, (B ![x,f j]) ^ 2 := by
  obtain ⟨R,hR⟩ := second_slot B x
  have h := functional_parseval b c (R.comp t.toLinearMap)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,he,hf,hR] using h

private theorem exchange_slots {n : ℕ} (B : V [⋀^Fin 2]→L[ℝ] ℝ)
    (e f : Fin n → V) :
    (∑ i : Fin n, ∑ j : Fin n, (B ![e i,f j]) ^ 2) =
      ∑ j : Fin n, ∑ i : Fin n, (B ![f j,e i]) ^ 2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun i _ => alternating_square_symmetric B (e i) (f j)

private theorem double_parseval {n : ℕ} (B : V [⋀^Fin 2]→L[ℝ] ℝ)
    (b c : OrthonormalBasis (Fin n) ℝ E) (t : E ≃ₗ[ℝ] V)
    (e f : Fin n → V) (he : ∀ i, t (b i) = e i) (hf : ∀ i, t (c i) = f i) :
    (∑ i : Fin n, ∑ j : Fin n, (B ![e i,e j]) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (B ![f i,f j]) ^ 2 := by
  have h := row_parseval B b c t e f he hf
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (B ![e i,f j]) ^ 2 :=
      Finset.sum_congr rfl fun i _ => h (e i)
    _ = ∑ j : Fin n, ∑ i : Fin n, (B ![f j,e i]) ^ 2 := exchange_slots B e f
    _ = _ := Finset.sum_congr rfl fun j _ => h (f j)

/-- State the conclusion for all scalar two-forms before passing to
the tangent fiber. The target only carries its additive, module, and
topological structures. No norm on a native tangent space is needed. -/
private def sameSixNorm (e f : Fin 4 → V) : Prop :=
  ∀ B : V [⋀^Fin 2]→L[ℝ] ℝ,
    let read := (WithLp.toLp 2 (fun k : Fin 6 =>
      B ![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)]) :
      EuclideanSpace ℝ (Fin 6))
    ‖read‖ ^ 2 =
      ∑ k : Fin 6, (B ![f (ASDGeometry.pairFirst k),f (ASDGeometry.pairSecond k)]) ^ 2

private theorem same_six_norm_of_bases
    (b : OrthonormalBasis (Fin 4) ℝ E) (t : E ≃ₗ[ℝ] V)
    (e f : Fin 4 → V) (he : ∀ i, t (b i) = e i)
    (hf : ∃ c : OrthonormalBasis (Fin 4) ℝ E, ∀ i, t (c i) = f i) :
    sameSixNorm e f := by
  obtain ⟨c,hc⟩ := hf
  intro B
  exact same_six_of_same_full B e f (double_parseval B b c t e f he hc)

end Parseval

set_option maxHeartbeats 300000

section Metric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

private theorem native_basis_values (g : SmoothMetric (n := n) M) (q : M) (i : Fin n) :
    PhysicalTangentMetric.PhysicalTangent.toNative g q
        (CFCMetricReadout.originalMetricONB g q i) = CovariantSobolev.metricFrame g q i := by
  let t := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let b := CFCMetricReadout.originalMetricONB g q
  change t (b i) = _
  rw [show b i = t.symm (CovariantSobolev.metricFrame g q i) from
    congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i,t.apply_symm_apply]

end Metric

section Four

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 550000 in
private theorem scalar_readout_eq_physical_sum
    (g : SmoothMetric (n := 4) M) (q : M)
    (f : Fin 4 → TangentSpace (𝓡 4) q)
    (hf : ∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0) :
    sameSixNorm (V := TangentSpace (𝓡 4) q) (CovariantSobolev.metricFrame g q) f :=
  same_six_norm_of_bases
    (E := PhysicalTangentMetric.PhysicalTangent g q) (V := TangentSpace (𝓡 4) q)
    (CFCMetricReadout.originalMetricONB g q)
    (PhysicalTangentMetric.PhysicalTangent.toNative g q)
    (CovariantSobolev.metricFrame g q) f (native_basis_values g q)
    (OriginalASDRegularSourcePRO002ActualMetricFrameNorm.actual_metric_frame_has_its_same_physical_orthonormal_basis
      g q f hf)

end Four

/- A selected homeomorphism supplies equality of points and heterogeneous
equalities of the columns. Transport the complete Gram and orientation
test before evaluating the scalar form. -/
private theorem transport_frame
    {P : Type*} (E : P → Type*) (test : (q : P) → (Fin 4 → E q) → Prop)
    {x y : P} (h : x = y) (e : Fin 4 → E x) (f : Fin 4 → E y)
    (heq : ∀ i, HEq (f i) (e i)) (he : test x e) :
    test y f := by
  subst y
  have hf : f = e := funext fun i => eq_of_heq (heq i)
  rw [hf]
  exact he

private theorem selected_frame_geometry
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ w : NativeEndCylinder K side,
        let q := (c w).val
        let f := frame (c w)
        0 < ASDGeometry.orientationForm G q f ∧
        (∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0) := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g frame hFrame w
  let p : UnitS3 × Completion.PositiveTime :=
    (w.1.val, ⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
  have ht : 1 < p.2.val := w.2.property
  refine Exists.elim (hFrame w) ?_
  intro hp hdata
  refine Exists.elim
    (OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame
      S hG side p ht hp) ?_
  intro e he
  let x := ASDGeometry.endPoint G side p hp
  let v : Fin 4 → TangentSpace (𝓡 4) x :=
    fun i => e (EuclideanSpace.single i (1 : ℝ))
  have hselected (i : Fin 4) : HEq (frame (c w) i) (v i) :=
    (hdata.2 i).trans (heq_of_eq (he.1 i).symm)
  let P := ASDGeometry.Complement G
  let test := fun (q : P) (f : Fin 4 → TangentSpace (𝓡 4) q) =>
    0 < ASDGeometry.orientationForm G q f ∧
    ∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0
  exact transport_frame (fun q : P => TangentSpace (𝓡 4) q) test
    hdata.1 v (frame (c w)) hselected ⟨he.2.2,he.2.1⟩

set_option maxHeartbeats 400000

/-- The scalar norm computed in the original metric frame agrees with
the signed physical six-coordinate norm and twice the energy of its
three time-space entries, for the very choice of frame made on the end. -/
theorem the_signed_end_frame_measures_the_actual_six_scalar_coordinates :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → 0 < ν →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : V₂)
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : F, (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ w : NativeEndCylinder K side,
        let q := (c w).val
        let f := frame (c w)
        let ξ := fun i j => β q ![f i,f j]
        let energy := ∑ k : Fin 6, (ξ (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) ^ 2
        0 < ASDGeometry.orientationForm G q f ∧
        (∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0) ∧
        (ξ 2 3 = ξ 0 1 ∧ ξ 3 1 = ξ 0 2 ∧ ξ 1 2 = ξ 0 3) ∧
        ‖readZero β q‖ ^ 2 = energy ∧
        energy = 2 * ∑ i : Fin 3, (ξ 0 i.succ) ^ 2 := by
  classical
  intro K disk ν omega S hG _hν side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g V₂ F e readZero frame hFrame β hSelf w q f ξ energy
  have hgeo := selected_frame_geometry S hG side c frame hFrame w
  have hrows :=
    (OriginalSignedEndFrameHasItsSameSelfDualRows.the_same_signed_end_frame_has_its_self_dual_rows
      S hG side c frame hFrame β hSelf w).2.2
  have hread : ‖readZero β q‖ ^ 2 = energy :=
    scalar_readout_eq_physical_sum g q f hgeo.2 (β q)
  have hmixed : energy = 2 * ∑ i : Fin 3, (ξ 0 i.succ) ^ 2 :=
    signed_mixed_sum ξ hrows.1 hrows.2.1 hrows.2.2
  exact ⟨hgeo.1,hgeo.2,hrows,hread,hmixed⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → 0 < ν →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : V₂)
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : F, (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ w : NativeEndCylinder K side,
        let q := (c w).val
        let f := frame (c w)
        let ξ := fun i j => β q ![f i,f j]
        let energy := ∑ k : Fin 6, (ξ (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) ^ 2
        0 < ASDGeometry.orientationForm G q f ∧
        (∀ i j, g.tensor q (f i) (f j) = if i = j then 1 else 0) ∧
        (ξ 2 3 = ξ 0 1 ∧ ξ 3 1 = ξ 0 2 ∧ ξ 1 2 = ξ 0 3) ∧
        ‖readZero β q‖ ^ 2 = energy ∧
        energy = 2 * ∑ i : Fin 3, (ξ 0 i.succ) ^ 2 := the_signed_end_frame_measures_the_actual_six_scalar_coordinates.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates
