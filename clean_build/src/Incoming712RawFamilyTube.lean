import OriginalIncomingPhysicalAvoidance
import RelativeCompactTube
import Reparam710LengthEquality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

def rawPieceCutoff (c : ℝ→AxisNormalBox) : ℝ→AxisNormalBox := c ∘ Real.smoothTransition

theorem rawPieceCutoff_global (c : ℝ→AxisNormalBox)
    (sc : ∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 c t) :
    ContDiff ℝ 1 (rawPieceCutoff c) := by
  have raw : ContDiffOn ℝ 1 c (Icc (0:ℝ) 1) := fun t ht=>(sc t ht).contDiffWithinAt
  have sm : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiffOn_univ.mp (raw.comp sm.contDiffOn
    (fun t _=>⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩))

theorem normalOffset_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : AxisNormalBox →L[ℝ] E) (s : ℝ) (w : AxisNormalPlane) :
    normalOffset F (s • w)=s • normalOffset F w := by
  simpa only [normalOffset,Prod.smul_mk,smul_zero] using (map_smul F s ((0:AxisNormalPlane),w))

theorem rawFiniteFamily_uniformTube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : AxisNormalBox →L[ℝ] E) (V : Set E) (ov : IsOpen V)
    (m : ℕ) (c : Fin m → ℝ→AxisNormalBox)
    (sc : ∀ i,ContinuousOn (c i) (Icc (0:ℝ) 1))
    (inside : ∀ i t,t∈Icc (0:ℝ) 1→F (c i t)∈V)
    (p q : AxisNormalBox) (hp : F p∈V) (hq : F q∈V) :
    ∃ R : ℝ,0<R ∧ ∀ w∈Metric.ball (0:AxisNormalPlane) R,
      (∀ i t,F (rawPieceCutoff (c i) t)+normalOffset F w∈V) ∧
      (∀ t,connectorCutoffCoordinate (F p) (normalOffset F) w t∈V) ∧
      (∀ t,connectorCutoffCoordinate (F q) (normalOffset F) w t∈V) := by
  let J := Icc (0:ℝ) 1
  let K := (⋃ i : Fin m,(fun t=>F (c i t)) '' J) ∪ ({F p} ∪ {F q})
  have kc : IsCompact K :=
    (isCompact_iUnion (fun i=>isCompact_Icc.image_of_continuousOn (F.continuous.comp_continuousOn (sc i)))).union
      (isCompact_singleton.union isCompact_singleton)
  have kv : K⊆V := by
    intro z hz
    rcases hz with hz|hz
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      obtain ⟨t,ht,rfl⟩ := hi
      exact inside i t ht
    · rcases hz with hz|hz
      · simpa only [mem_singleton_iff.mp hz] using hp
      · simpa only [mem_singleton_iff.mp hz] using hq
  obtain ⟨R,hr,near⟩ := relativeCompactNormalTube F (K:=K) (V:=V) (R:=univ) (T:=V)
    kc ov kv (subset_univ _) (fun z hz=>hz.1) (fun _ _ _=>mem_univ _)
  have pk : F p∈K := Or.inr (Or.inl (mem_singleton _))
  have qk : F q∈K := Or.inr (Or.inr (mem_singleton _))
  refine ⟨R,hr,?_⟩
  intro w hw
  have scaled (t : ℝ) : Real.smoothTransition t • w∈Metric.ball (0:AxisNormalPlane) R := by
    apply Metric.mem_ball.mpr
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg w) (Real.smoothTransition.le_one t)).trans_lt
      (by simpa only [Metric.mem_ball,dist_zero_right] using hw)
  refine ⟨?_,?_,?_⟩
  · intro i t
    apply near w hw
    apply Or.inl
    exact mem_iUnion.mpr ⟨i,⟨Real.smoothTransition t,
      ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩,rfl⟩⟩
  · intro t
    simpa only [connectorCutoffCoordinate,normalOffset_smul] using near _ (scaled t) _ pk
  · intro t
    simpa only [connectorCutoffCoordinate,normalOffset_smul] using near _ (scaled t) _ qk
#print axioms rawPieceCutoff_global
#print axioms normalOffset_smul
#print axioms rawFiniteFamily_uniformTube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
