import P053DeckDerivativeNaturality
import GeometryAdjointSlots
import GeometryOrthonormalGram
import GeometryTargetChartCore

/-! Naturality of the original covariant derivative and metric trace under
one actual native deck map. The input is the original GG30 coefficient
covariance, not an operator or elliptic-estimate assumption. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 1
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P026LC P026TensorAllSlots NativeFiniteJets P038Geometry
namespace P053.DeckConnection
universe u v
variable {M : Type u} [TopologicalSpace M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A)
  (C : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)


section Trace
variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem sum_finTwo {E : Type*} [AddCommMonoid E]
    (f : (Fin 2 → Fin d) → E) :
    (∑ a : Fin 2 → Fin d, f a) = ∑ j : Fin d, ∑ k : Fin d, f ![j,k] := by
  let e : (Fin 2 → Fin d) ≃ Fin d × Fin d :=
    { toFun := fun a => (a 0,a 1)
      invFun := fun p => ![p.1,p.2]
      left_inv := by intro a; funext j; fin_cases j <;> rfl
      right_inv := by intro p; rfl }
  have h := Fintype.sum_equiv e f (fun p => f ![p.1,p.2]) (by
    intro a
    congr 1
    funext j
    fin_cases j <;> rfl)
  simpa only [Fintype.sum_prod_type] using h

/- The same inverse-Gram trace calculation in any finite native dimension. -/
theorem twoTrace_coordinates (e : Fin d → NativeE d) (G : Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ j k, (∑ a, orderedFrameCoordinates e j a * orderedFrameCoordinates e k a) = G j k)
    (T : NativeOrdered d 2 W) :
    (∑ a, T ![e a,e a]) = ∑ j, ∑ k, G j k •
      T ![EuclideanSpace.basisFun (Fin d) ℝ j,EuclideanSpace.basisFun (Fin d) ℝ k] := by
  have he (a : Fin d) : T ![e a,e a] = ∑ b : Fin 2 → Fin d,
      (∏ j : Fin 2, orderedFrameCoordinates e (b j) a) •
        T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (b j)) := by
    have h := ordered_frame_expansion e T (fun _ : Fin 2 => a)
    have hh : (fun _ : Fin 2 => e a) = ![e a,e a] := by
      funext j
      fin_cases j <;> rfl
    simpa only [hh] using h
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [sum_finTwo]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hG]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  funext a
  fin_cases a <;> rfl

theorem threeTrace_coordinates (e : Fin d → NativeE d) (G : Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ j k, (∑ a, orderedFrameCoordinates e j a * orderedFrameCoordinates e k a) = G j k)
    (T : NativeOrdered d 3 W) (w : NativeE d) :
    (∑ a, T ![e a,e a,w]) = ∑ j, ∑ k, G j k •
      T ![EuclideanSpace.basisFun (Fin d) ℝ j,EuclideanSpace.basisFun (Fin d) ℝ k,w] := by
  let L : NativeOrdered d 2 W :=
    (ContinuousLinearMap.apply ℝ W w).compContinuousMultilinearMap T.curryRight
  have hL (a b : NativeE d) : L ![a,b] = T ![a,b,w] := by
    change T.curryRight ![a,b] w = _
    rw [ContinuousMultilinearMap.curryRight_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  simpa only [hL] using twoTrace_coordinates e G hG L
end Trace

variable [T2Space M]

/- Contraction of the first two slots in any actual metric orthonormal
basis equals the contraction in the constructed native frame. -/
theorem trace_orthonormal (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (c : Module.Basis (Fin A.dimension) ℝ A.Model)
    (hc : ∀ a b, g.tensor i z (c a) (c b) = if a = b then 1 else 0)
    (T : NativeOrdered A.dimension 3 (V i)) (w : A.Model) :
    (∑ a, T ![c a,c a,w]) = ∑ a, T ![actualTangentFrame g i z a,actualTangentFrame g i z a,w] := by
  rw [threeTrace_coordinates c _ (orthonormalBasis_inverseGram_entry (g.tensor i z) c hc),
    threeTrace_coordinates (actualTangentFrame g i z) _ (actualTangentFrame_inverseGram g i z hz)]

/- Metric trace commutes with the true derivative in every deck slot. -/
theorem divergence_true_slots (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i)
    (T T' : NativeOrdered A.dimension 3 (V i))
    (hT : ∀ a : Fin 3 → A.Model,
      T' (fun j => A.deckDerivative i k z (a j)) = B.deck i k (T a))
    (w : Fin 1 → A.Model) :
    nativeDivergenceContraction g i (A.deck i k z) T'
        (fun j => A.deckDerivative i k z (w j)) =
      B.deck i k (nativeDivergenceContraction g i z T w) := by
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  let c0 : Module.Basis (Fin A.dimension) ℝ A.Model :=
    metricUnitBasis (g.tensor i z) (g.symmetric i z hz) (g.positive i z hz) b
  let c : Module.Basis (Fin A.dimension) ℝ A.Model :=
    c0.map (A.deckDerivative i k z).toLinearEquiv
  have hc0 (a : Fin A.dimension) : c0 a = actualTangentFrame g i z a := by
    dsimp [c0,b]
    rw [metricUnitBasis_apply,actualTangentFrame_on g i z hz]
  have hc (a : Fin A.dimension) : c a = A.deckDerivative i k z (actualTangentFrame g i z a) := by
    change (A.deckDerivative i k z).toLinearEquiv (c0 a) = _
    rw [hc0]
    rfl
  have hcorth (a b' : Fin A.dimension) :
      g.tensor i (A.deck i k z) (c a) (c b') = if a = b' then 1 else 0 := by
    rw [hc a,hc b',g.deck_covariant i k z hz]
    rw [actualTangentFrame_on g i z hz,actualTangentFrame_on g i z hz]
    exact metricUnitFrame_orthonormal (g.tensor i z) (g.symmetric i z hz)
      (g.positive i z hz) b a b'
  rw [nativeDivergenceContraction_apply,nativeDivergenceContraction_apply]
  rw [← trace_orthonormal A V g i (A.deck i k z) (A.deck_mem i k z hz) c hcorth]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hc]
  have ht := hT ![actualTangentFrame g i z a,actualTangentFrame g i z a,w 0]
  have hv : (fun j : Fin 3 => A.deckDerivative i k z
      (![actualTangentFrame g i z a,actualTangentFrame g i z a,w 0] j)) =
      ![A.deckDerivative i k z (actualTangentFrame g i z a),
        A.deckDerivative i k z (actualTangentFrame g i z a),A.deckDerivative i k z (w 0)] := by
    funext j
    fin_cases j <;> rfl
  simpa only [hv] using ht

/- The local connection uses the actual native Levi-Civita coefficients. -/
def actualConnection : LocalConnectionCoefficients A V where
  coefficient := C
  christoffel := P026LC.nativeLC A g

/- The jet and all-slot presentations are the same local operator. -/
theorem covariant_is_operator {q : ℕ} (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension q (V i)) (z : A.Model) :
    orderedCovariantTensor (actualConnection A V g C) i s z =
      P026NativeTensorOperator.operator A g V C i s z := by
  ext a
  unfold P026NativeTensorOperator.operator
  rw [orderedCovariantTensor_apply, P026TensorAllSlots.derivative_apply,
    tangentSlotDifferential_apply]
  rfl

/- The original normalized adjoint itself is natural for two fields. All
base derivatives and the metric trace are proved; only the original GG30
connection covariance and the literal field readbacks are consumed. -/
include AL in
theorem normalizedAdjoint_deck_two
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (s t : A.Model → V i × NativeAlternating A.dimension 2 (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i))
    (ht : ContDiffOn ℝ ∞ t (A.domain i))
    (hscalar : ∀ y ∈ A.domain i, (t (A.deck i k y)).1 = B.deck i k (s y).1)
    (hform : ∀ y ∈ A.domain i, ∀ a : Fin 2 → A.Model,
      (t (A.deck i k y)).2 (fun j => A.deckDerivative i k y (a j)) =
        B.deck i k ((s y).2 a))
    (hC : ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v))
    (a : Fin 1 → A.Model) :
    nativeNormalizedAdjoint g (actualConnection A V g C) i t (A.deck i k z)
        (fun j => A.deckDerivative i k z (a j)) =
      B.deck i k (nativeNormalizedAdjoint g (actualConnection A V g C) i s z a) := by
  let s0 := fun y => normalizedScalarLift (A:=A) (V:=V) i (s y)
  let t0 := fun y => normalizedScalarLift (A:=A) (V:=V) i (t y)
  let s2 := fun y => normalizedFormLift (A:=A) (V:=V) i (s y)
  let t2 := fun y => normalizedFormLift (A:=A) (V:=V) i (t y)
  have hs0 : ContDiffOn ℝ ∞ s0 (A.domain i) :=
    (normalizedScalarLift (A:=A) (V:=V) i).contDiff.comp_contDiffOn hs
  have ht0 : ContDiffOn ℝ ∞ t0 (A.domain i) :=
    (normalizedScalarLift (A:=A) (V:=V) i).contDiff.comp_contDiffOn ht
  have hs2 : ContDiffOn ℝ ∞ s2 (A.domain i) :=
    (normalizedFormLift (A:=A) (V:=V) i).contDiff.comp_contDiffOn hs
  have ht2 : ContDiffOn ℝ ∞ t2 (A.domain i) :=
    (normalizedFormLift (A:=A) (V:=V) i).contDiff.comp_contDiffOn ht
  have h0 := derivative_deck_two A AL V B g C i k z hz s0 t0 hs0 ht0
    (by
      intro y hy b
      change -(t (A.deck i k y)).1 = B.deck i k (-(s y).1)
      rw [hscalar y hy,map_neg]) hC a
  have h2 := fun b => derivative_deck_two A AL V B g C i k z hz s2 t2 hs2 ht2
    (by
      intro y hy v
      change Real.sqrt 2 • (t (A.deck i k y)).2
          (fun j => A.deckDerivative i k y (v j)) =
        B.deck i k (Real.sqrt 2 • (s y).2 v)
      rw [hform y hy,map_smul]) hC b
  have hd := divergence_true_slots A V B g i k z hz
    (P026NativeTensorOperator.operator A g V C i s2 z)
    (P026NativeTensorOperator.operator A g V C i t2 (A.deck i k z)) h2 a
  unfold nativeNormalizedAdjoint
  rw [covariant_is_operator,covariant_is_operator,covariant_is_operator,covariant_is_operator]
  change -(P026NativeTensorOperator.operator A g V C i t0 (A.deck i k z)
        (fun j => A.deckDerivative i k z (a j))) -
      nativeDivergenceContraction g i (A.deck i k z)
        (P026NativeTensorOperator.operator A g V C i t2 (A.deck i k z))
        (fun j => A.deckDerivative i k z (a j)) =
    B.deck i k (-(P026NativeTensorOperator.operator A g V C i s0 z a) -
      nativeDivergenceContraction g i z (P026NativeTensorOperator.operator A g V C i s2 z) a)
  rw [h0,hd,map_sub,map_neg]

/- The same metric trace proof for an actual overlap arrow. -/
theorem divergence_arrow_true_slots (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (T : NativeOrdered A.dimension 3 (V (A.sourceChart a)))
    (T' : NativeOrdered A.dimension 3 (V (A.targetChart a)))
    (hT : ∀ b : Fin 3 → A.Model,
      T' (fun j => A.derivative a z (b j)) = B.transition a z (T b))
    (w : Fin 1 → A.Model) :
    nativeDivergenceContraction g (A.targetChart a) (A.arrow a z) T'
        (fun j => A.derivative a z (w j)) =
      B.transition a z (nativeDivergenceContraction g (A.sourceChart a) z T w) := by
  have hsrc := A.arrowDomain_subset a hz
  have htgt := A.arrow_mem a z hz
  let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
  let c0 : Module.Basis (Fin A.dimension) ℝ A.Model :=
    metricUnitBasis (g.tensor (A.sourceChart a) z)
      (g.symmetric (A.sourceChart a) z hsrc) (g.positive (A.sourceChart a) z hsrc) b
  let c : Module.Basis (Fin A.dimension) ℝ A.Model :=
    c0.map (A.derivative a z).toLinearEquiv
  have hc0 (j : Fin A.dimension) : c0 j = actualTangentFrame g (A.sourceChart a) z j := by
    dsimp [c0,b]
    rw [metricUnitBasis_apply,actualTangentFrame_on g (A.sourceChart a) z hsrc]
  have hc (j : Fin A.dimension) :
      c j = A.derivative a z (actualTangentFrame g (A.sourceChart a) z j) := by
    change (A.derivative a z).toLinearEquiv (c0 j) = _
    rw [hc0]
    rfl
  have hcorth (j k : Fin A.dimension) :
      g.tensor (A.targetChart a) (A.arrow a z) (c j) (c k) = if j = k then 1 else 0 := by
    rw [hc j,hc k,g.arrow_covariant a z hz]
    rw [actualTangentFrame_on g (A.sourceChart a) z hsrc,
      actualTangentFrame_on g (A.sourceChart a) z hsrc]
    exact metricUnitFrame_orthonormal (g.tensor (A.sourceChart a) z)
      (g.symmetric (A.sourceChart a) z hsrc) (g.positive (A.sourceChart a) z hsrc) b j k
  rw [nativeDivergenceContraction_apply,nativeDivergenceContraction_apply]
  rw [← trace_orthonormal A V g (A.targetChart a) (A.arrow a z) htgt c hcorth]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc]
  have ht := hT ![actualTangentFrame g (A.sourceChart a) z j,
    actualTangentFrame g (A.sourceChart a) z j,w 0]
  have hv : (fun k : Fin 3 => A.derivative a z
      (![actualTangentFrame g (A.sourceChart a) z j,
        actualTangentFrame g (A.sourceChart a) z j,w 0] k)) =
      ![A.derivative a z (actualTangentFrame g (A.sourceChart a) z j),
        A.derivative a z (actualTangentFrame g (A.sourceChart a) z j),
        A.derivative a z (w 0)] := by
    funext k
    fin_cases k <;> rfl
  simpa only [hv] using ht

/- Full overlap covariance of the same normalized native adjoint. -/
theorem normalizedAdjoint_arrow_two (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (s : A.Model → V (A.sourceChart a) × NativeAlternating A.dimension 2 (V (A.sourceChart a)))
    (t : A.Model → V (A.targetChart a) × NativeAlternating A.dimension 2 (V (A.targetChart a)))
    (hs : ContDiffOn ℝ ∞ s (A.domain (A.sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t (A.domain (A.targetChart a)))
    (hscalar : ∀ y ∈ A.arrowDomain a, (t (A.arrow a y)).1 = B.transition a y (s y).1)
    (hform : ∀ y ∈ A.arrowDomain a, ∀ b : Fin 2 → A.Model,
      (t (A.arrow a y)).2 (fun j => A.derivative a y (b j)) =
        B.transition a y ((s y).2 b))
    (hC : ∀ w v, B.transition a z (C (A.sourceChart a) z w v) =
      fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) z w v +
        C (A.targetChart a) (A.arrow a z) (A.derivative a z w) (B.transition a z v))
    (w : Fin 1 → A.Model) :
    nativeNormalizedAdjoint g (actualConnection A V g C) (A.targetChart a) t (A.arrow a z)
        (fun j => A.derivative a z (w j)) =
      B.transition a z
        (nativeNormalizedAdjoint g (actualConnection A V g C) (A.sourceChart a) s z w) := by
  let s0 := fun y => normalizedScalarLift (A:=A) (V:=V) (A.sourceChart a) (s y)
  let t0 := fun y => normalizedScalarLift (A:=A) (V:=V) (A.targetChart a) (t y)
  let s2 := fun y => normalizedFormLift (A:=A) (V:=V) (A.sourceChart a) (s y)
  let t2 := fun y => normalizedFormLift (A:=A) (V:=V) (A.targetChart a) (t y)
  have hs0 : ContDiffOn ℝ ∞ s0 (A.domain (A.sourceChart a)) :=
    (normalizedScalarLift (A:=A) (V:=V) (A.sourceChart a)).contDiff.comp_contDiffOn hs
  have ht0 : ContDiffOn ℝ ∞ t0 (A.domain (A.targetChart a)) :=
    (normalizedScalarLift (A:=A) (V:=V) (A.targetChart a)).contDiff.comp_contDiffOn ht
  have hs2 : ContDiffOn ℝ ∞ s2 (A.domain (A.sourceChart a)) :=
    (normalizedFormLift (A:=A) (V:=V) (A.sourceChart a)).contDiff.comp_contDiffOn hs
  have ht2 : ContDiffOn ℝ ∞ t2 (A.domain (A.targetChart a)) :=
    (normalizedFormLift (A:=A) (V:=V) (A.targetChart a)).contDiff.comp_contDiffOn ht
  have h0 := P026NativeTensorOperator.operator_arrow_forward A g V B C a z hz s0 t0 hs0 ht0
    (by
      intro y hy b
      change -(t (A.arrow a y)).1 = B.transition a y (-(s y).1)
      rw [hscalar y hy,map_neg]) hC w
  have h2 := fun b => P026NativeTensorOperator.operator_arrow_forward A g V B C a z hz
    s2 t2 hs2 ht2 (by
      intro y hy v
      change Real.sqrt 2 • (t (A.arrow a y)).2 (fun j => A.derivative a y (v j)) =
        B.transition a y (Real.sqrt 2 • (s y).2 v)
      rw [hform y hy,map_smul]) hC b
  have hd := divergence_arrow_true_slots A V B g a z hz
    (P026NativeTensorOperator.operator A g V C (A.sourceChart a) s2 z)
    (P026NativeTensorOperator.operator A g V C (A.targetChart a) t2 (A.arrow a z)) h2 w
  unfold nativeNormalizedAdjoint
  rw [covariant_is_operator,covariant_is_operator,covariant_is_operator,covariant_is_operator]
  change -(P026NativeTensorOperator.operator A g V C (A.targetChart a) t0 (A.arrow a z)
        (fun j => A.derivative a z (w j))) -
      nativeDivergenceContraction g (A.targetChart a) (A.arrow a z)
        (P026NativeTensorOperator.operator A g V C (A.targetChart a) t2 (A.arrow a z))
        (fun j => A.derivative a z (w j)) =
    B.transition a z (-(P026NativeTensorOperator.operator A g V C (A.sourceChart a) s0 z w) -
      nativeDivergenceContraction g (A.sourceChart a) z
        (P026NativeTensorOperator.operator A g V C (A.sourceChart a) s2 z) w)
  rw [h0,hd,map_sub,map_neg]

section Core
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2)
  (R1 : NativeOrderedTensorData A V B 1) (H : NativeHodgeTwoData A V)
  (hCs : ∀ i, ContDiffOn ℝ ∞ (C i) (A.domain i))
  (hCa : ∀ (a : A.Arrow) (z : A.Model), z ∈ A.arrowDomain a →
    ∀ w v, B.transition a z (C (A.sourceChart a) z w v) =
      fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) z w v +
        C (A.targetChart a) (A.arrow a z) (A.derivative a z w) (B.transition a z v))
  (hCd : ∀ (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model), z ∈ A.domain i →
    ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v))

/- Literal scalar and self-dual two-form field of the original target core. -/
def targetField (a : ActualNativeCores.Target A V B Ra H R0) (i : A.Chart)
    (z : A.Model) : V i × NativeAlternating A.dimension 2 (V i) :=
  ((a.1.val i z) Fin.elim0,a.2.val.val i z)

theorem targetField_smooth (a : ActualNativeCores.Target A V B Ra H R0) (i : A.Chart) :
    ContDiffOn ℝ ∞ (targetField A V B R0 Ra H a i) (A.domain i) :=
  ((orderedEvaluation (Fin.elim0 : Fin 0 → A.Model)).contDiff.comp_contDiffOn
    (a.1.property.1 i)).prodMk (a.2.val.property.1 i)

include B hCs in
theorem normalizedAdjoint_smooth (i : A.Chart)
    (t : A.Model → V i × NativeAlternating A.dimension 2 (V i))
    (ht : ContDiffOn ℝ ∞ t (A.domain i)) :
    ContDiffOn ℝ ∞ (nativeNormalizedAdjoint g (actualConnection A V g C) i t) (A.domain i) := by
  have h0 := P026NativeTensorOperator.operator_smooth A g V C i (hCs i)
    (fun z => normalizedScalarLift (A:=A) (V:=V) i (t z))
    ((normalizedScalarLift (A:=A) (V:=V) i).contDiff.comp_contDiffOn ht)
  have h2 := P026NativeTensorOperator.operator_smooth A g V C i (hCs i)
    (fun z => normalizedFormLift (A:=A) (V:=V) i (t z))
    ((normalizedFormLift (A:=A) (V:=V) i).contDiff.comp_contDiffOn ht)
  have hd := nativeDivergenceContraction_smooth B g i
  change ContDiffOn ℝ ∞ (fun z =>
    -orderedCovariantTensor (actualConnection A V g C) i
      (fun y => normalizedScalarLift (A:=A) (V:=V) i (t y)) z -
    nativeDivergenceContraction g i z
      (orderedCovariantTensor (actualConnection A V g C) i
        (fun y => normalizedFormLift (A:=A) (V:=V) i (t y)) z)) (A.domain i)
  simpa only [covariant_is_operator] using h0.neg.sub (hd.clm_apply h2)

include B in
theorem normalizedAdjoint_germ_zero (i : A.Chart)
    (t : A.Model → V i × NativeAlternating A.dimension 2 (V i)) (z : A.Model)
    (ht : DifferentiableAt ℝ t z) (hzero : t =ᶠ[𝓝 z] (fun _ => 0)) :
    nativeNormalizedAdjoint g (actualConnection A V g C) i t z = 0 := by
  rw [nativeNormalizedAdjoint_firstJet B g (actualConnection A V g C) i t z ht,
    hzero.fderiv_eq,hzero.eq_of_nhds]
  simp only [fderiv_const_apply,map_zero,zero_add,add_zero]

include B in
theorem normalizedAdjoint_add (i : A.Chart)
    (s t : A.Model → V i × NativeAlternating A.dimension 2 (V i)) (z : A.Model)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    nativeNormalizedAdjoint g (actualConnection A V g C) i (s+t) z =
      nativeNormalizedAdjoint g (actualConnection A V g C) i s z +
        nativeNormalizedAdjoint g (actualConnection A V g C) i t z := by
  rw [nativeNormalizedAdjoint_firstJet B g (actualConnection A V g C) i (s+t) z (hs.add ht),
    nativeNormalizedAdjoint_firstJet B g (actualConnection A V g C) i s z hs,
    nativeNormalizedAdjoint_firstJet B g (actualConnection A V g C) i t z ht]
  simp only [fderiv_add hs ht,Pi.add_apply,map_add]
  abel

include B in
theorem normalizedAdjoint_smul (i : A.Chart) (c : ℝ)
    (s : A.Model → V i × NativeAlternating A.dimension 2 (V i)) (z : A.Model)
    (hs : DifferentiableAt ℝ s z) :
    nativeNormalizedAdjoint g (actualConnection A V g C) i (c • s) z =
      c • nativeNormalizedAdjoint g (actualConnection A V g C) i s z := by
  rw [nativeNormalizedAdjoint_firstJet B g (actualConnection A V g C) i (c • s) z (hs.const_smul c),
    nativeNormalizedAdjoint_firstJet B g (actualConnection A V g C) i s z hs]
  rw [show fderiv ℝ (c • s) = c • fderiv ℝ s from fderiv_const_smul_field (𝕜:=ℝ) (f:=s) c]
  simp only [Pi.smul_apply,map_smul,smul_add]

/- A pointwise germ identity for the same local native adjoint. -/
theorem normalizedAdjoint_congr_germ (i : A.Chart)
    (s t : A.Model → V i × NativeAlternating A.dimension 2 (V i)) (z : A.Model)
    (h : s =ᶠ[𝓝 z] t) :
    nativeNormalizedAdjoint g (actualConnection A V g C) i s z =
      nativeNormalizedAdjoint g (actualConnection A V g C) i t z := by
  have h0 : (fun y => normalizedScalarLift (A:=A) (V:=V) i (s y)) =ᶠ[𝓝 z]
      (fun y => normalizedScalarLift (A:=A) (V:=V) i (t y)) :=
    h.mono (fun _ hh => congrArg (normalizedScalarLift (A:=A) (V:=V) i) hh)
  have h2 : (fun y => normalizedFormLift (A:=A) (V:=V) i (s y)) =ᶠ[𝓝 z]
      (fun y => normalizedFormLift (A:=A) (V:=V) i (t y)) :=
    h.mono (fun _ hh => congrArg (normalizedFormLift (A:=A) (V:=V) i) hh)
  have hd0 := orderedCovariantTensor_congr_germ (actualConnection A V g C) i _ _ z h0.eq_of_nhds h0
  have hd2 := orderedCovariantTensor_congr_germ (actualConnection A V g C) i _ _ z h2.eq_of_nhds h2
  exact congrArg₂ HSub.hSub (congrArg Neg.neg hd0)
    (congrArg (nativeDivergenceContraction g i z) hd2)

/- This algebraic domain keeps the actual smooth local target fields.
It is used only to commute the proved operator with literal finite sums. -/
def smoothTargetFields (i : A.Chart) :
    Submodule ℝ (A.Model → V i × NativeAlternating A.dimension 2 (V i)) where
  carrier := {f | ContDiffOn ℝ ∞ f (A.domain i)}
  zero_mem' := contDiffOn_const
  add_mem' hs ht := hs.add ht
  smul_mem' c s hs := hs.const_smul c

def adjointAtLinear (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    smoothTargetFields A V i →ₗ[ℝ] NativeOrdered A.dimension 1 (V i) where
  toFun s := nativeNormalizedAdjoint g (actualConnection A V g C) i s.val z
  map_add' := by
    intro s t
    exact normalizedAdjoint_add A V B g C i s.val t.val z
      ((s.property.contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
      ((t.property.contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
  map_smul' := by
    intro c s
    exact normalizedAdjoint_smul A V B g C i c s.val z
      ((s.property.contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))

private def localAdjoint (a : ActualNativeCores.Target A V B Ra H R0)
    (i : A.Chart) (z : A.Model) : NativeOrdered A.dimension 1 (V i) := by
  classical
  exact if z ∈ A.domain i then
    nativeNormalizedAdjoint g (actualConnection A V g C) i (targetField A V B R0 Ra H a i) z
    else 0

private theorem localAdjoint_readback (a : ActualNativeCores.Target A V B Ra H R0)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    localAdjoint A V B g C R0 Ra H a i z =
      nativeNormalizedAdjoint g (actualConnection A V g C) i
        (targetField A V B R0 Ra H a i) z := by
  classical
  simp only [localAdjoint,hz,if_pos]

include hCs in
private theorem localAdjoint_smooth (a : ActualNativeCores.Target A V B Ra H R0) :
    NativeCompactCore.Smooth A (fun i => NativeOrdered A.dimension 1 (V i))
      (localAdjoint A V B g C R0 Ra H a) := by
  intro i
  exact (normalizedAdjoint_smooth A V B g C hCs i (targetField A V B R0 Ra H a i)
    (targetField_smooth A V B R0 Ra H a i)).congr
      (fun z hz => localAdjoint_readback A V B g C R0 Ra H a i z hz)

include AL hCa hCd in
private theorem localAdjoint_compatible (a : ActualNativeCores.Target A V B Ra H R0) :
    NativeCompactCore.Compatible A (fun i => NativeOrdered A.dimension 1 (V i))
      R1.toNativeLinearTransport (localAdjoint A V B g C R0 Ra H a) := by
  constructor
  · intro i k z hz
    rw [localAdjoint_readback A V B g C R0 Ra H a i _ (A.deck_mem i k z hz),
      localAdjoint_readback A V B g C R0 Ra H a i z hz]
    ext w
    rw [R1.deck_apply i k z hz]
    have h := normalizedAdjoint_deck_two A AL V B g C i k z hz
      (targetField A V B R0 Ra H a i) (targetField A V B R0 Ra H a i)
      (targetField_smooth A V B R0 Ra H a i) (targetField_smooth A V B R0 Ra H a i)
      (by
        intro y hy
        change (a.1.val i (A.deck i k y)) Fin.elim0 = B.deck i k ((a.1.val i y) Fin.elim0)
        rw [a.1.property.2.1.1 i k y hy,R0.deck_apply i k y hy]
        apply congrArg (B.deck i k)
        apply congrArg (a.1.val i y)
        exact Subsingleton.elim _ _)
      (by
        intro y hy b
        change (a.2.val.val i (A.deck i k y)) (fun j => A.deckDerivative i k y (b j)) =
          B.deck i k ((a.2.val.val i y) b)
        rw [a.2.val.property.2.1.1 i k y hy,Ra.deck_apply i k y hy]
        simp only [ContinuousLinearEquiv.symm_apply_apply])
      (hCd i k z hz) (fun j => (A.deckDerivative i k z).symm (w j))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  · intro ar z hz
    rw [localAdjoint_readback A V B g C R0 Ra H a _ _ (A.arrow_mem ar z hz),
      localAdjoint_readback A V B g C R0 Ra H a _ z (A.arrowDomain_subset ar hz)]
    ext w
    rw [R1.overlap_apply ar z hz]
    have h := normalizedAdjoint_arrow_two A V B g C ar z hz
      (targetField A V B R0 Ra H a (A.sourceChart ar))
      (targetField A V B R0 Ra H a (A.targetChart ar))
      (targetField_smooth A V B R0 Ra H a (A.sourceChart ar))
      (targetField_smooth A V B R0 Ra H a (A.targetChart ar))
      (by
        intro y hy
        change (a.1.val (A.targetChart ar) (A.arrow ar y)) Fin.elim0 =
          B.transition ar y ((a.1.val (A.sourceChart ar) y) Fin.elim0)
        rw [a.1.property.2.1.2 ar y hy,R0.overlap_apply ar y hy]
        apply congrArg (B.transition ar y)
        apply congrArg (a.1.val (A.sourceChart ar) y)
        exact Subsingleton.elim _ _)
      (by
        intro y hy b
        change (a.2.val.val (A.targetChart ar) (A.arrow ar y)) (fun j => A.derivative ar y (b j)) =
          B.transition ar y ((a.2.val.val (A.sourceChart ar) y) b)
        rw [a.2.val.property.2.1.2 ar y hy,Ra.overlap_apply ar y hy]
        simp only [ContinuousLinearEquiv.symm_apply_apply])
      (hCa ar z hz) (fun j => (A.derivative ar z).symm (w j))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

private theorem localAdjoint_compact (a : ActualNativeCores.Target A V B Ra H R0) :
    NativeCompactCore.CompactlySupported A (fun i => NativeOrdered A.dimension 1 (V i))
      (localAdjoint A V B g C R0 Ra H a) := by
  obtain ⟨K0,hK0,h0⟩ := a.1.property.2.2.1
  obtain ⟨K2,hK2,h2⟩ := a.2.val.property.2.2.1
  refine ⟨K0 ∪ K2,hK0.union hK2,?_⟩
  intro i z hz hzK
  have hp : ContinuousAt (A.projection i) z :=
    (A.projection_continuous i z hz).continuousAt ((A.domain_open i).mem_nhds hz)
  have he : ∀ᶠ y in 𝓝 z, A.projection i y ∈ (K0 ∪ K2)ᶜ :=
    hp.eventually ((hK0.union hK2).isClosed.isOpen_compl.eventually_mem hzK)
  have ho : targetField A V B R0 Ra H a i =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [(A.domain_open i).eventually_mem hz,he] with y hy hyK
    apply Prod.ext
    · change (a.1.val i y) Fin.elim0 = 0
      rw [h0 i y hy (fun h => hyK (Or.inl h))]
      rfl
    · exact h2 i y hy (fun h => hyK (Or.inr h))
  rw [localAdjoint_readback A V B g C R0 Ra H a i z hz]
  exact normalizedAdjoint_germ_zero A V B g C i (targetField A V B R0 Ra H a i) z
    (((targetField_smooth A V B R0 Ra H a i).contDiffAt
      ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)) ho

private def adjointOnCore (a : ActualNativeCores.Target A V B Ra H R0) :
    ActualNativeCores.Source A V B R1 := by
  refine ⟨localAdjoint A V B g C R0 Ra H a,
    localAdjoint_smooth A V B g C R0 Ra H hCs a,
    localAdjoint_compatible A AL V B g C R0 Ra R1 H hCa hCd a,
    localAdjoint_compact A V B g C R0 Ra H a,?_⟩
  intro i z hz
  classical
  simp [localAdjoint,hz]

/- Actual target-core to source-core adjoint with proved smoothness, full
native overlap/deck covariance, common compact support and linearity. -/
def coreAdjoint : ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ]
    ActualNativeCores.Source A V B R1 where
  toFun := adjointOnCore A AL V B g C R0 Ra R1 H hCs hCa hCd
  map_add' := by
    intro a b
    apply NativeCompactCore.ext_on
    intro i z hz
    change localAdjoint A V B g C R0 Ra H (a+b) i z =
      localAdjoint A V B g C R0 Ra H a i z + localAdjoint A V B g C R0 Ra H b i z
    rw [localAdjoint_readback A V B g C R0 Ra H (a+b) i z hz,
      localAdjoint_readback A V B g C R0 Ra H a i z hz,
      localAdjoint_readback A V B g C R0 Ra H b i z hz]
    have ha := ((targetField_smooth A V B R0 Ra H a i).contDiffAt
      ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
    have hb := ((targetField_smooth A V B R0 Ra H b i).contDiffAt
      ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
    exact normalizedAdjoint_add A V B g C i (targetField A V B R0 Ra H a i)
      (targetField A V B R0 Ra H b i) z ha hb
  map_smul' := by
    intro c a
    apply NativeCompactCore.ext_on
    intro i z hz
    change localAdjoint A V B g C R0 Ra H (c • a) i z =
      c • localAdjoint A V B g C R0 Ra H a i z
    rw [localAdjoint_readback A V B g C R0 Ra H (c • a) i z hz,
      localAdjoint_readback A V B g C R0 Ra H a i z hz]
    exact normalizedAdjoint_smul A V B g C i c (targetField A V B R0 Ra H a i) z
      (((targetField_smooth A V B R0 Ra H a i).contDiffAt
        ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))

theorem coreAdjoint_readback (a : ActualNativeCores.Target A V B Ra H R0)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    (coreAdjoint A AL V B g C R0 Ra R1 H hCs hCa hCd a).val i z =
      nativeNormalizedAdjoint g (actualConnection A V g C) i
        (fun y => ((a.1.val i y) Fin.elim0,a.2.val.val i y)) z := by
  have h := localAdjoint_readback A V B g C R0 Ra H a i z hz
  unfold targetField at h
  exact h


variable (R2 : NativeOrderedTensorData A V B 2)

/- The adjoint preserves precisely the original fixed-chart compact stage,
including the global projection support condition needed for packet uniqueness. -/
include hCs hCa hCd AL in
theorem coreAdjoint_preservesStage (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (a : P038.TargetChartCore.Stage R0 Ra R2 H i K) :
    coreAdjoint A AL V B g C R0 Ra R1 H hCs hCa hCd a.val ∈
      P038.RawChartCore.Stage R1 i K := by
  constructor
  · intro z hzK
    by_cases hz : z ∈ A.domain i
    · rw [coreAdjoint_readback A AL V B g C R0 Ra R1 H hCs hCa hCd a.val i z hz]
      have he : targetField A V B R0 Ra H a.val i =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hzK] with y hy
        have hh := P038.TargetChartCore.nativeField_zero_outside R0 Ra R2 H i K a y hy
        apply Prod.ext
        · change (a.val.1.val i y) Fin.elim0 = 0
          rw [show a.val.1.val i y = 0 from congrArg Prod.fst hh]
          rfl
        · change a.val.2.val.val i y = 0
          exact congrArg Prod.snd hh
      exact normalizedAdjoint_germ_zero A V B g C i (targetField A V B R0 Ra H a.val i) z
        (((targetField_smooth A V B R0 Ra H a.val i).contDiffAt
          ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)) he
    · exact (coreAdjoint A AL V B g C R0 Ra R1 H hCs hCa hCd a.val).property.2.2.2 i z hz
  · intro j z hz hzP
    rw [coreAdjoint_readback A AL V B g C R0 Ra R1 H hCs hCa hCd a.val j z hz]
    let P := A.projection i '' K
    have hP : IsCompact P := hK.image_of_continuousOn ((A.projection_continuous i).mono hKU)
    have hp : ContinuousAt (A.projection j) z :=
      (A.projection_continuous j z hz).continuousAt ((A.domain_open j).mem_nhds hz)
    have he : ∀ᶠ y in 𝓝 z, A.projection j y ∈ Pᶜ :=
      hp.eventually (hP.isClosed.isOpen_compl.eventually_mem hzP)
    have ho : targetField A V B R0 Ra H a.val j =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [(A.domain_open j).eventually_mem hz,he] with y hy hyP
      apply Prod.ext
      · change (a.val.1.val j y) Fin.elim0 = 0
        rw [a.property.1.2 j y hy hyP]
        rfl
      · apply ContinuousAlternatingMap.ext
        intro w
        have hh := congrArg (fun T : NativeOrdered A.dimension 2 (V j) => T w)
          (a.property.2.2 j y hy hyP)
        exact hh
    exact normalizedAdjoint_germ_zero A V B g C j (targetField A V B R0 Ra H a.val j) z
      (((targetField_smooth A V B R0 Ra H a.val j).contDiffAt
        ((A.domain_open j).mem_nhds hz)).differentiableAt (by simp)) ho

def stageAdjoint (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    P038.TargetChartCore.Stage R0 Ra R2 H i K →ₗ[ℝ] P038.RawChartCore.Stage R1 i K where
  toFun a := ⟨coreAdjoint A AL V B g C R0 Ra R1 H hCs hCa hCd a.val,
    coreAdjoint_preservesStage A AL V B g C R0 Ra R1 H hCs hCa hCd R2 i K hK hKU a⟩
  map_add' a b := Subtype.ext (map_add
    (coreAdjoint A AL V B g C R0 Ra R1 H hCs hCa hCd) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul
    (coreAdjoint A AL V B g C R0 Ra R1 H hCs hCa hCd) c a.val)

@[simp] theorem stageAdjoint_val (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (a : P038.TargetChartCore.Stage R0 Ra R2 H i K) :
    (stageAdjoint A AL V B g C R0 Ra R1 H hCs hCa hCd R2 i K hK hKU a).val =
      coreAdjoint A AL V B g C R0 Ra R1 H hCs hCa hCd a.val := rfl

end Core

end P053.DeckConnection
