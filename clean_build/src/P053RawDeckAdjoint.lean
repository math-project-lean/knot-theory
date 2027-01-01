import P053RawDeckDerivative
import P053DeckConnectionNaturality

/-! The same original normalized adjoint on actual native cores, derived
from metric deck isometries without an oriented atlas-laws record. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P026LC P026TensorAllSlots NativeFiniteJets P038Geometry
namespace P053.RawDeckConnection
open P053.DeckConnection
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A)
  (C : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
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
  have h0 := P053.RawDeckConnection.derivative_deck_two A V B g C i k z hz s0 t0 hs0 ht0
    (by
      intro y hy b
      change -(t (A.deck i k y)).1 = B.deck i k (-(s y).1)
      rw [hscalar y hy,map_neg]) hC a
  have h2 := fun b => P053.RawDeckConnection.derivative_deck_two A V B g C i k z hz s2 t2 hs2 ht2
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

include hCa hCd in
private theorem localAdjoint_compatible (a : ActualNativeCores.Target A V B Ra H R0) :
    NativeCompactCore.Compatible A (fun i => NativeOrdered A.dimension 1 (V i))
      R1.toNativeLinearTransport (localAdjoint A V B g C R0 Ra H a) := by
  constructor
  · intro i k z hz
    rw [localAdjoint_readback A V B g C R0 Ra H a i _ (A.deck_mem i k z hz),
      localAdjoint_readback A V B g C R0 Ra H a i z hz]
    ext w
    rw [R1.deck_apply i k z hz]
    have h := normalizedAdjoint_deck_two A V B g C i k z hz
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
    localAdjoint_compatible A V B g C R0 Ra R1 H hCa hCd a,
    localAdjoint_compact A V B g C R0 Ra H a,?_⟩
  intro i z hz
  classical
  simp [localAdjoint,hz]

/- Actual target-core to source-core adjoint with proved smoothness, full
native overlap/deck covariance, common compact support and linearity. -/
def coreAdjoint : ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ]
    ActualNativeCores.Source A V B R1 where
  toFun := adjointOnCore A V B g C R0 Ra R1 H hCs hCa hCd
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
    (coreAdjoint A V B g C R0 Ra R1 H hCs hCa hCd a).val i z =
      nativeNormalizedAdjoint g (actualConnection A V g C) i
        (fun y => ((a.1.val i y) Fin.elim0,a.2.val.val i y)) z := by
  have h := localAdjoint_readback A V B g C R0 Ra H a i z hz
  unfold targetField at h
  exact h


variable (R2 : NativeOrderedTensorData A V B 2)

/- The adjoint preserves precisely the original fixed-chart compact stage,
including the global projection support condition needed for packet uniqueness. -/
include hCs hCa hCd in
theorem coreAdjoint_preservesStage (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (a : P038.TargetChartCore.Stage R0 Ra R2 H i K) :
    coreAdjoint A V B g C R0 Ra R1 H hCs hCa hCd a.val ∈
      P038.RawChartCore.Stage R1 i K := by
  constructor
  · intro z hzK
    by_cases hz : z ∈ A.domain i
    · rw [coreAdjoint_readback A V B g C R0 Ra R1 H hCs hCa hCd a.val i z hz]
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
    · exact (coreAdjoint A V B g C R0 Ra R1 H hCs hCa hCd a.val).property.2.2.2 i z hz
  · intro j z hz hzP
    rw [coreAdjoint_readback A V B g C R0 Ra R1 H hCs hCa hCd a.val j z hz]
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
  toFun a := ⟨coreAdjoint A V B g C R0 Ra R1 H hCs hCa hCd a.val,
    coreAdjoint_preservesStage A V B g C R0 Ra R1 H hCs hCa hCd R2 i K hK hKU a⟩
  map_add' a b := Subtype.ext (map_add
    (coreAdjoint A V B g C R0 Ra R1 H hCs hCa hCd) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul
    (coreAdjoint A V B g C R0 Ra R1 H hCs hCa hCd) c a.val)

@[simp] theorem stageAdjoint_val (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (a : P038.TargetChartCore.Stage R0 Ra R2 H i K) :
    (stageAdjoint A V B g C R0 Ra R1 H hCs hCa hCd R2 i K hK hKU a).val =
      coreAdjoint A V B g C R0 Ra R1 H hCs hCa hCd a.val := rfl

end Core
end P053.RawDeckConnection

#print axioms P053.RawDeckConnection.coreAdjoint
#print axioms P053.RawDeckConnection.coreAdjoint_readback
#print axioms P053.RawDeckConnection.stageAdjoint
