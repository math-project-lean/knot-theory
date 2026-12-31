import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCollarAvoidance

/-! # Literal inclusions of smaller collar times, with their actual smooth structure -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def collarTimeInclusion (η δ : ℝ) (h : η ≤ δ) (t : CollarTime η) : CollarTime δ :=
  ⟨t.val, t.property.1, t.property.2.trans_le h⟩

@[simp] theorem collarTimeInclusion_value (η δ : ℝ) (h : η ≤ δ) (t : CollarTime η) :
    (collarTimeInclusion η δ h t : ℝ) = (t : ℝ) := rfl

def smallerCollarTimeOpen (η δ : ℝ) : TopologicalSpace.Opens (CollarTime δ) :=
  ⟨{t | (t : ℝ) < η}, isOpen_lt continuous_subtype_val continuous_const⟩

def collarTimeRestrictionHomeomorph (η δ : ℝ) (h : η ≤ δ) :
    CollarTime η ≃ₜ smallerCollarTimeOpen η δ where
  toFun t := ⟨collarTimeInclusion η δ h t, t.property.2⟩
  invFun t := ⟨t.val.val, t.val.property.1, t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem collarTimeInclusion_isOpenEmbedding (η δ : ℝ) (h : η ≤ δ) :
    IsOpenEmbedding (collarTimeInclusion η δ h) :=
  (smallerCollarTimeOpen η δ).isOpen.isOpenEmbedding_subtypeVal.comp
    (collarTimeRestrictionHomeomorph η δ h).isOpenEmbedding

theorem collarTimeInclusion_smooth (η δ : ℝ) [Fact (0 < η)] [Fact (0 < δ)] (h : η ≤ δ) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (collarTimeInclusion η δ h) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (collarTime_value_isImmersionOfComplement δ)]
  exact ⟨(collarTimeInclusion_isOpenEmbedding η δ h).continuous, collarTime_value_smooth η⟩

/-- The restriction changes neither the real time nor its direction. -/
def globalCollarTimeInclusion (d : ImmersedDisk K) :
    CollarTime (globalCollarWidth d) → CollarTime (uniformCollarWidth d) :=
  collarTimeInclusion _ _ (globalCollarWidth_properties d).2.1.le

theorem globalCollarTimeInclusion_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (globalCollarTimeInclusion d) :=
  collarTimeInclusion_smooth _ _ _

theorem globalCollarTimeInclusion_isOpenEmbedding (d : ImmersedDisk K) :
    IsOpenEmbedding (globalCollarTimeInclusion d) := collarTimeInclusion_isOpenEmbedding _ _ _

end KnotHolonomy.Dots.Development.ImmersedCobordism
