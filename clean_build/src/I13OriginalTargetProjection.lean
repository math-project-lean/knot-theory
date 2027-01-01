import I13OriginalGaugeTrace
import I13OriginalAlternation

/-! The original full-native compact ordered two-tensor core is projected
to the literal scalar plus alternating self-dual target core. All smooth,
support, zero-extension and transition/deck obligations are proved here.
The scalar is the negative actual metric trace and the SD slot is the exact
unaveraged alternation followed by the same Hodge projection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff BigOperators

namespace KnotHolonomy.P007I13.TargetProjection
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactCore NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OriginalAlternation

universe u v

/-- Constant zero-slot tensor, retaining the original scalar tensor type. -/
def scalarTensorLinear (d : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    W →ₗ[ℝ] NativeOrdered d 0 W where
  toFun z := {
    toMultilinearMap := {
      toFun := fun _ => z
      map_update_add' := by intro _ _ i; exact Fin.elim0 i
      map_update_smul' := by intro _ _ i; exact Fin.elim0 i }
    cont := continuous_const }
  map_add' a b := by ext z; rfl
  map_smul' r a := by ext z; rfl

@[simp] theorem scalarTensorLinear_apply (d : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] (z : W) (a : Fin 0 → NativeE d) :
    scalarTensorLinear d W z a = z := rfl

variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (g : NativeMetricData A) (R0 : NativeOrderedTensorData A V B 0)
  (R2 : NativeOrderedTensorData A V B 2) (Ra : NativeAlternatingTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (HL : NativeHodgeTwoLaws A V B Ra H)

local notation "OrderedCore" => Core A (fun i => NativeOrdered A.dimension 2 (V i)) R2.toNativeLinearTransport

def scalarCore (s : OrderedCore) : ActualNativeCores.Scalar A V B R0 := by
  refine ⟨fun i x => scalarTensorLinear A.dimension (V i) (-metricTrace g i x (s.val i x)),
    ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
    exact (LinearMap.toContinuousLinearMap (scalarTensorLinear A.dimension (V i))).contDiff.comp_contDiffOn
      (metricTrace_smooth g i (s.val i) (s.property.1 i)).neg
  · intro i d x hx
    ext a
    change -metricTrace g i (A.deck i d x) (s.val i (A.deck i d x)) =
      (R0.toNativeLinearTransport.deck i d x
        (scalarTensorLinear A.dimension (V i) (-metricTrace g i x (s.val i x)))) a
    rw [s.property.2.1.1 i d x hx, metricTrace_deck g R2 i d x hx,
      R0.deck_apply i d x hx]
    change -(B.deck i d) (metricTrace g i x (s.val i x)) =
      (B.deck i d) (-metricTrace g i x (s.val i x))
    rw [map_neg]
  · intro a x hx
    ext z
    change -metricTrace g (A.targetChart a) (A.arrow a x)
        (s.val (A.targetChart a) (A.arrow a x)) =
      (R0.toNativeLinearTransport.overlap a x
        (scalarTensorLinear A.dimension (V (A.sourceChart a))
          (-metricTrace g (A.sourceChart a) x (s.val (A.sourceChart a) x)))) z
    rw [s.property.2.1.2 a x hx, metricTrace_overlap g R2 a x hx,
      R0.overlap_apply a x hx]
    change -(B.transition a x) (metricTrace g (A.sourceChart a) x (s.val (A.sourceChart a) x)) =
      (B.transition a x) (-metricTrace g (A.sourceChart a) x (s.val (A.sourceChart a) x))
    rw [map_neg]
  · obtain ⟨K, hK, hs⟩ := s.property.2.2.1
    refine ⟨K, hK, ?_⟩
    intro i x hx hnot
    dsimp only
    rw [hs i x hx hnot]
    simp [metricTrace, frameTrace]
  · intro i x hx
    dsimp only
    rw [s.property.2.2.2 i x hx]
    simp [metricTrace, frameTrace]

def alternatingCore (s : OrderedCore) : ActualNativeCores.TwoForm A V B Ra := by
  refine ⟨fun i x => nativeSelfDualProjection A V H i x
      (realAlternationLinear A.dimension 2 (V i) (s.val i x)),
    ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    exact selfDualAlternation_smooth (B := B) H i (s.val i) (s.property.1 i)
  · intro i d x hx
    dsimp only
    rw [s.property.2.1.1 i d x hx]
    exact selfDualAlternation_deck R2 Ra H HL i d x hx (s.val i x)
  · intro a x hx
    dsimp only
    rw [s.property.2.1.2 a x hx]
    exact selfDualAlternation_overlap R2 Ra H HL a x hx (s.val (A.sourceChart a) x)
  · obtain ⟨K, hK, hs⟩ := s.property.2.2.1
    refine ⟨K, hK, ?_⟩
    intro i x hx hnot
    dsimp only
    rw [hs i x hx hnot]
    simp [nativeSelfDualProjection]
  · intro i x hx
    dsimp only
    rw [s.property.2.2.2 i x hx]
    simp [nativeSelfDualProjection]

def selfDualCore (s : OrderedCore) : ActualNativeCores.SelfDual A V B Ra H :=
  ⟨alternatingCore R2 Ra H HL s, fun i x hx =>
    nativeSelfDualProjection_fixed A V H i x hx _⟩

def targetProjection : OrderedCore →ₗ[ℝ] ActualNativeCores.Target A V B Ra H R0 where
  toFun s := (scalarCore g R0 R2 s, selfDualCore R2 Ra H HL s)
  map_add' s t := by
    apply Prod.ext
    · apply NativeCompactCore.ext
      intro i x
      change scalarTensorLinear A.dimension (V i) (-metricTrace g i x (s.val i x + t.val i x)) =
        scalarTensorLinear A.dimension (V i) (-metricTrace g i x (s.val i x)) +
          scalarTensorLinear A.dimension (V i) (-metricTrace g i x (t.val i x))
      simp [metricTrace, frameTrace, Finset.sum_add_distrib, map_add, add_comm]
    · apply Subtype.ext
      apply NativeCompactCore.ext
      intro i x
      change nativeSelfDualProjectionCLM A V H i x
          (realAlternationLinear A.dimension 2 (V i) (s.val i x + t.val i x)) =
        nativeSelfDualProjectionCLM A V H i x (realAlternationLinear A.dimension 2 (V i) (s.val i x)) +
          nativeSelfDualProjectionCLM A V H i x (realAlternationLinear A.dimension 2 (V i) (t.val i x))
      simp only [map_add]
  map_smul' r s := by
    apply Prod.ext
    · apply NativeCompactCore.ext
      intro i x
      change scalarTensorLinear A.dimension (V i) (-metricTrace g i x (r • s.val i x)) =
        r • scalarTensorLinear A.dimension (V i) (-metricTrace g i x (s.val i x))
      simp [metricTrace, frameTrace, Finset.smul_sum]
    · apply Subtype.ext
      apply NativeCompactCore.ext
      intro i x
      change nativeSelfDualProjectionCLM A V H i x
          (realAlternationLinear A.dimension 2 (V i) (r • s.val i x)) =
        r • nativeSelfDualProjectionCLM A V H i x
          (realAlternationLinear A.dimension 2 (V i) (s.val i x))
      simp only [map_smul]

theorem targetProjection_scalar (s : OrderedCore) (i : A.Chart) (x : A.Model)
    (a : Fin 0 → A.Model) :
    ((targetProjection g R0 R2 Ra H HL s).1.val i x) a =
      -metricTrace g i x (s.val i x) := rfl

theorem targetProjection_sd (s : OrderedCore) (i : A.Chart) (x : A.Model) :
    (targetProjection g R0 R2 Ra H HL s).2.val.val i x =
      nativeSelfDualProjection A V H i x
        (realAlternationLinear A.dimension 2 (V i) (s.val i x)) := rfl

theorem targetProjection_chart (s : OrderedCore) (i : A.Chart) (x : A.Model) :
    (((targetProjection g R0 R2 Ra H HL s).1.val i x) Fin.elim0,
      (targetProjection g R0 R2 Ra H HL s).2.val.val i x) =
        gaugeTraceSD g H i x (s.val i x) := rfl

theorem targetProjection_fixed (s : OrderedCore) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) :
    H.star i x ((targetProjection g R0 R2 Ra H HL s).2.val.val i x) =
      (targetProjection g R0 R2 Ra H HL s).2.val.val i x :=
  (targetProjection g R0 R2 Ra H HL s).2.property i x hx

theorem targetProjection_deck (s : OrderedCore) (i : A.Chart) (d : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    ((targetProjection g R0 R2 Ra H HL s).1.val i (A.deck i d x) =
      R0.toNativeLinearTransport.deck i d x ((targetProjection g R0 R2 Ra H HL s).1.val i x)) ∧
    ((targetProjection g R0 R2 Ra H HL s).2.val.val i (A.deck i d x) =
      Ra.toNativeLinearTransport.deck i d x ((targetProjection g R0 R2 Ra H HL s).2.val.val i x)) :=
  ⟨(targetProjection g R0 R2 Ra H HL s).1.property.2.1.1 i d x hx,
    (targetProjection g R0 R2 Ra H HL s).2.val.property.2.1.1 i d x hx⟩

theorem targetProjection_overlap (s : OrderedCore) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) :
    ((targetProjection g R0 R2 Ra H HL s).1.val (A.targetChart a) (A.arrow a x) =
      R0.toNativeLinearTransport.overlap a x
        ((targetProjection g R0 R2 Ra H HL s).1.val (A.sourceChart a) x)) ∧
    ((targetProjection g R0 R2 Ra H HL s).2.val.val (A.targetChart a) (A.arrow a x) =
      Ra.toNativeLinearTransport.overlap a x
        ((targetProjection g R0 R2 Ra H HL s).2.val.val (A.sourceChart a) x)) :=
  ⟨(targetProjection g R0 R2 Ra H HL s).1.property.2.1.2 a x hx,
    (targetProjection g R0 R2 Ra H HL s).2.val.property.2.1.2 a x hx⟩

#print axioms scalarCore
#print axioms alternatingCore
#print axioms targetProjection
#print axioms targetProjection_chart
#print axioms targetProjection_deck
#print axioms targetProjection_overlap
end KnotHolonomy.P007I13.TargetProjection
