import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFramePreservesTheFullScalarFirstJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalScalarActualSignedEndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndMixedRowsMeasureTheScalarGraphEnergies

universe u

open private scalar_triple_scaling
  from KnotHolonomy.ProofExecution20261113.OriginalScalarActualSignedEndCodifferential

/- All sixteen entries of one derivative slice contribute. Diagonal
entries vanish, and each of the three time-space entries occurs with
the same square in four places. -/
set_option maxHeartbeats 900000 in
private theorem slice_energy
    (A : Fin 4 → Fin 4 → ℝ)
    (skew : ∀ i j, A j i = -A i j)
    (h23 : (A 2 3) ^ 2 = (A 0 1) ^ 2)
    (h31 : (A 3 1) ^ 2 = (A 0 2) ^ 2)
    (h12 : (A 1 2) ^ 2 = (A 0 3) ^ 2) :
    (∑ i, ∑ j, (A i j) ^ 2) = 4 * ∑ i : Fin 3, (A 0 i.succ) ^ 2 := by
  have diag (i : Fin 4) : A i i = 0 := by linarith [skew i i]
  have symm (i j : Fin 4) : (A j i) ^ 2 = (A i j) ^ 2 := by
    rw [skew i j,neg_sq]
  simp only [Fin.sum_univ_four,Fin.sum_univ_three,diag]
  rw [symm 0 1,symm 0 2,symm 0 3,symm 1 2,symm 3 1,symm 2 3]
  rw [h23,h31,h12]
  change _ = 4 * ((A 0 1) ^ 2 + (A 0 2) ^ 2 + (A 0 3) ^ 2)
  ring

set_option maxHeartbeats 900000 in
private theorem unsigned_slice
    (A : Fin 4 → Fin 4 → ℝ) (σ : ℝ) (hσ : σ * σ = 1)
    (skew : ∀ i j, A j i = -A i j)
    (pair : ∀ l : Fin 6,
      A (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) =
        σ * A (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))) :
    (∑ i, ∑ j, (A i j) ^ 2) = 4 * ∑ i : Fin 3, (A 0 i.succ) ^ 2 := by
  have same (a b : ℝ) (h : a = σ * b) : a ^ 2 = b ^ 2 := by
    rw [h,mul_pow,show σ ^ 2 = 1 from (sq σ).trans hσ,one_mul]
  exact slice_energy A skew
    (same (A 2 3) (A 0 1) (pair 3))
    (same (A 3 1) (A 0 2) (pair 4))
    (same (A 1 2) (A 0 3) (pair 5))

set_option maxHeartbeats 900000 in
private theorem signed_squares
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (L : (Fin 3 → V) → ℝ) (W : V [×3]→L[ℝ] ℝ) (hW : ⇑W = L)
    (f old : Fin 4 → V) (σ : ℝ) (hσ : σ * σ = 1)
    (hf : ∀ i, f i = (if i = 0 then σ else 1) • old i) :
    ∀ k i j, (L ![f k,f i,f j]) ^ 2 = (L ![old k,old i,old j]) ^ 2 := by
  let s : Fin 4 → ℝ := fun i => if i = 0 then σ else 1
  have hs (i : Fin 4) : (s i) ^ 2 = 1 := by
    by_cases h : i = 0 <;> simp [s,h,sq,hσ]
  have hv (i : Fin 4) : f i = s i • old i := hf i
  intro k i j
  rw [← hW,hv k,hv i,hv j,scalar_triple_scaling]
  simp only [mul_pow,hs,one_mul]

set_option maxHeartbeats 900000 in
private theorem signed_slice
    (A B : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, (A i j) ^ 2 = (B i j) ^ 2)
    (hb : (∑ i, ∑ j, (B i j) ^ 2) = 4 * ∑ i : Fin 3, (B 0 i.succ) ^ 2) :
    (∑ i, ∑ j, (A i j) ^ 2) = 4 * ∑ i : Fin 3, (A 0 i.succ) ^ 2 := by
  simpa only [hs] using hb

set_option maxHeartbeats 900000 in
private theorem split_signed_derivatives
    (J : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : ∀ k, (∑ i, ∑ j, (J k i j) ^ 2) =
      4 * ∑ i : Fin 3, (J k 0 i.succ) ^ 2) :
    (∑ k, ∑ i, ∑ j, (J k i j) ^ 2) =
      4 * ((∑ i : Fin 3, (J 0 0 i.succ) ^ 2) +
        ∑ j : Fin 3, ∑ i : Fin 3, (J j.succ 0 i.succ) ^ 2) := by
  calc
    _ = ∑ k : Fin 4, 4 * ∑ i : Fin 3, (J k 0 i.succ) ^ 2 :=
      Finset.sum_congr rfl fun k _ => h k
    _ = 4 * ∑ k : Fin 4, ∑ i : Fin 3, (J k 0 i.succ) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [Fin.sum_univ_succ]

set_option maxHeartbeats 900000 in
private theorem stock_trace_energy
    (δ δstock : Fin 4 → ℝ) (aDt rot : Fin 3 → ℝ) (div : ℝ)
    (hNorm : ‖(WithLp.toLp 2 δ : EuclideanSpace ℝ (Fin 4))‖ =
      ‖(WithLp.toLp 2 δstock : EuclideanSpace ℝ (Fin 4))‖)
    (ht : δ 0 = -div)
    (hs : ∀ i : Fin 3, δ i.succ = -(aDt i - rot i)) :
    (∑ i, (δstock i) ^ 2) = (∑ i, (aDt i - rot i) ^ 2) + div ^ 2 := by
  have h := congrArg (fun r : ℝ => r ^ 2) hNorm.symm
  dsimp only at h
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h
  have he : (∑ i, (δstock i) ^ 2) = ∑ i, (δ i) ^ 2 := h
  rw [he,Fin.sum_univ_succ,ht,neg_sq,add_comm]
  simp only [hs,neg_sq]

private def signedRows (J E : Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
  let δstock := fun i : Fin 4 => -(∑ j : Fin 4, E j j i)
  let aDt := fun i : Fin 3 => J 0 0 i.succ
  let y := fun j i : Fin 3 => J j.succ 0 i.succ
  let rot : Fin 3 → ℝ := ![y 1 2 - y 2 1, y 2 0 - y 0 2, y 0 1 - y 1 0]
  let div := -(∑ i : Fin 3, y i i)
  (∀ k, (∑ i, ∑ j, (J k i j) ^ 2) = 4 * ∑ i : Fin 3, (J k 0 i.succ) ^ 2) ∧
  δ 0 = -div ∧
  (∀ i : Fin 3, δ i.succ = -(aDt i - rot i)) ∧
  (∑ i, (δstock i) ^ 2) = (∑ i, (aDt i - rot i) ^ 2) + div ^ 2

set_option maxHeartbeats 900000 in
private theorem transport_rows
    {P : Type*} (V : P → Type*) (L : ∀ q, (Fin 3 → V q) → ℝ)
    (e : ∀ q, Fin 4 → V q)
    {x q : P} (hx : x = q)
    (v : Fin 4 → V x) (f : Fin 4 → V q)
    (hf : ∀ i, HEq (f i) (v i))
    (h : signedRows (fun k i j => L x ![v k,v i,v j])
      (fun k i j => L x ![e x k,e x i,e x j])) :
    signedRows (fun k i j => L q ![f k,f i,f j])
      (fun k i j => L q ![e q k,e q i,e q j]) := by
  subst q
  have hfv : f = v := funext fun i => eq_of_heq (hf i)
  rw [hfv]
  exact h

/- First carry out both computations at the actual end point, where
the increasing-time frame and the signed frame coexist. -/
set_option maxHeartbeats 5000000 in
private theorem rows_at_end_point
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side p hp
      let Kb := ASDGeometry.endKnot (K := K) side
      let b := ASDGeometry.endBoundaryPoint G side p hp
      let spatial := fun j : Fin 3 =>
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
          (patchedConeFrame Kb (ν : ℝ) 1 b j)
      let σ := ASDGeometry.endTimeSign side
      let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
        Fin.cons (0,σ) (fun j => (spatial j,0))
      let f := fun i => ASDGeometry.endVector G side p hp (v i)
      let e := CovariantSobolev.metricFrame g q
      ∀ (β : (z : P) → TangentSpace (𝓡 4) z [⋀^Fin 2]→L[ℝ] ℝ),
        let T := fun z => (β z).toContinuousMultilinearMap
        CovariantSobolev.SmoothTensor ℝ T →
        (∀ z, ASDGeometry.hodgeAt G g z (β z) = β z) →
        let L := CovariantSobolev.jetAt ℝ g D T 1 q
        let J := fun k i j : Fin 4 => L ![f k,f i,f j]
        let E := fun k i j : Fin 4 => L ![e k,e i,e j]
        signedRows J E := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g D side p ht hp q Kb b spatial σ v f e β T hT hSelf L J E
  let old := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
  let J₀ := fun k i j : Fin 4 => L ![old k,old i,old j]
  have hσ : σ * σ = 1 := by cases side <;> norm_num [σ,ASDGeometry.endTimeSign]
  have hSigned :=
    OriginalScalarActualSignedEndCodifferential.the_same_actual_signed_end_jet_has_its_stock_codifferential
      S hG side p ht hp
  have hOld :=
    OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows.the_same_scalar_self_dual_end_jet_has_its_actual_codifferential_rows
      S hG β hT hSelf side p ht hp
  have hUnsigned (k : Fin 4) :
      (∑ i, ∑ j, (J₀ k i j) ^ 2) = 4 * ∑ i : Fin 3, (J₀ k 0 i.succ) ^ 2 :=
    unsigned_slice (J₀ k) σ hσ (hOld.1 k) (hOld.2.1 k)
  let W := FirstCovariantTensor.firstTensor ℝ g D T hT q
  have hW : ⇑W = L := FirstCovariantTensor.firstTensor_full_value ℝ g D T hT q
  have hsq : ∀ k i j, (J k i j) ^ 2 = (J₀ k i j) ^ 2 :=
    signed_squares (V := TangentSpace (𝓡 4) q) L W hW f old σ hσ hSigned.1
  have hTrace := hSigned.2 β hT hSelf
  unfold signedRows
  intro δ δstock aDt y rot div
  have ht0 : δ 0 = -div := hTrace.2.2.2.1
  have hts : ∀ i : Fin 3, δ i.succ = -(aDt i - rot i) := hTrace.2.2.2.2
  exact ⟨fun k => signed_slice (J k) (J₀ k) (hsq k) (hUnsigned k),ht0,hts,
    stock_trace_energy δ δstock aDt rot div hTrace.2.1 ht0 hts⟩

set_option maxHeartbeats 5000000 in
private theorem selected_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let e := CovariantSobolev.metricFrame g
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : (z : P) → TangentSpace (𝓡 4) z [⋀^Fin 2]→L[ℝ] ℝ,
      let T := fun z => (β z).toContinuousMultilinearMap
      CovariantSobolev.SmoothTensor ℝ T →
      (∀ z, ASDGeometry.hodgeAt G g z (β z) = β z) →
      ∀ w : NativeEndCylinder K side,
        let q := (c w).val
        let f := frame (c w)
        let L := CovariantSobolev.jetAt ℝ g D T 1 q
        signedRows (fun k i j => L ![f k,f i,f j])
          (fun k i j => L ![e q k,e q i,e q j]) := by
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g D e frame hFrame β T hT hSelf w q f L
  let p : UnitS3 × Completion.PositiveTime :=
    (w.1.val, ⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
  have ht : 1 < p.2.val := w.2.property
  refine Exists.elim (hFrame w) ?_
  intro hp hd
  let Kb := ASDGeometry.endKnot (K := K) side
  let b := ASDGeometry.endBoundaryPoint G side p hp
  let spatial := fun j : Fin 3 =>
    mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
      (patchedConeFrame Kb (ν : ℝ) 1 b j)
  let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
    Fin.cons (0,ASDGeometry.endTimeSign side) (fun j => (spatial j,0))
  let a := fun i => ASDGeometry.endVector G side p hp (v i)
  have hv : ∀ i, HEq (f i) (a i) := hd.2
  exact transport_rows (fun z : P => TangentSpace (𝓡 4) z)
    (fun z => CovariantSobolev.jetAt ℝ g D T 1 z) e hd.1 a f hv
    (rows_at_end_point S hG side p ht hp β hT hSelf)

/- All three identities refer to the same point, the same tensor and
the same signed columns. No measure or coordinate regularity hypothesis
on the chosen homeomorphism is needed for these pointwise identities. -/
set_option maxHeartbeats 5000000 in
theorem signed_end_mixed_rows_measure_the_scalar_graph_energies :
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
        let δstock := fun i : Fin 4 => -(∑ j : Fin 4, E j j i)
        let aDt := fun i : Fin 3 => J 0 0 i.succ
        let y := fun j i : Fin 3 => J j.succ 0 i.succ
        let rot : Fin 3 → ℝ := ![y 1 2 - y 2 1, y 2 0 - y 0 2, y 0 1 - y 1 0]
        let div := -(∑ i : Fin 3, y i i)
        ‖readZero β q‖ ^ 2 = 2 * ∑ i : Fin 3, (β q ![f 0,f i.succ]) ^ 2 ∧
        ‖readOne β q‖ ^ 2 =
          4 * ((∑ i, (aDt i) ^ 2) + ∑ j, ∑ i, (y j i) ^ 2) ∧
        (∑ i, (δstock i) ^ 2) = (∑ i, (aDt i - rot i) ^ 2) + div ^ 2 := by
  classical
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g F e Dref tensor readZero readOne frame hFrame β hT hSelf w q f L E J δstock aDt y rot div
  have hEnergy :=
    OriginalSignedEndFramePreservesTheFullScalarFirstJetEnergy.signed_end_frame_preserves_the_full_scalar_first_jet_energy
      S hG side c frame hFrame β hT hSelf w
  have hRows : signedRows J E := selected_rows S hG side c frame hFrame β hT hSelf w
  have hAll : ‖readOne β q‖ ^ 2 = ∑ k, ∑ i, ∑ j, (J k i j) ^ 2 :=
    hEnergy.2.1.trans hEnergy.2.2.1
  exact ⟨hEnergy.1,hAll.trans (split_signed_derivatives J hRows.1),hRows.2.2.2⟩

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
        let δstock := fun i : Fin 4 => -(∑ j : Fin 4, E j j i)
        let aDt := fun i : Fin 3 => J 0 0 i.succ
        let y := fun j i : Fin 3 => J j.succ 0 i.succ
        let rot : Fin 3 → ℝ := ![y 1 2 - y 2 1, y 2 0 - y 0 2, y 0 1 - y 1 0]
        let div := -(∑ i : Fin 3, y i i)
        ‖readZero β q‖ ^ 2 = 2 * ∑ i : Fin 3, (β q ![f 0,f i.succ]) ^ 2 ∧
        ‖readOne β q‖ ^ 2 =
          4 * ((∑ i, (aDt i) ^ 2) + ∑ j, ∑ i, (y j i) ^ 2) ∧
        (∑ i, (δstock i) ^ 2) = (∑ i, (aDt i - rot i) ^ 2) + div ^ 2 := signed_end_mixed_rows_measure_the_scalar_graph_energies.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndMixedRowsMeasureTheScalarGraphEnergies
