import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleOpenSubsetTopology
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

abbrev BoundedHalfProduct (Y : Type*) (ε : ℝ) := Y × ↥(Set.Ico 0 ε)
def boundedHalfBoundary (Y : Type*) (ε : ℝ) : Set (BoundedHalfProduct Y ε) := {z | z.2.val = 0}
def halfTimeOpen (Y : Type*) (ε : ℝ) : Set (HalfProduct Y) := {z | z.2.val < ε}

theorem halfTimeOpen_isOpen (Y : Type*) [TopologicalSpace Y] (ε : ℝ) : IsOpen (halfTimeOpen Y ε) :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

def boundedHalfHomeomorph (Y : Type*) [TopologicalSpace Y] (ε : ℝ) :
    BoundedHalfProduct Y ε ≃ₜ ↥(halfTimeOpen Y ε) where
  toFun z := ⟨(z.1,⟨z.2.val,z.2.property.1⟩),z.2.property.2⟩
  invFun z := (z.val.1,⟨z.val.2.val,⟨z.val.2.property,z.property⟩⟩)
  left_inv z := by cases z; rfl
  right_inv z := by apply Subtype.ext; rfl
  continuous_toFun :=
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _
  continuous_invFun :=
    continuous_subtype_val.fst.prodMk
      ((continuous_subtype_val.comp continuous_subtype_val.snd).subtype_mk _)

def boundedDoubleToHalf (Y : Type*) [TopologicalSpace Y] (ε : ℝ) :
    Double (boundedHalfBoundary Y ε) → Double (halfBoundary Y) :=
  doubleSubsetMap (halfBoundary Y) (halfTimeOpen Y ε) ∘
    mapHomeomorph (boundedHalfBoundary Y ε) (subsetBoundary (halfBoundary Y) (halfTimeOpen Y ε))
      (boundedHalfHomeomorph Y ε) (fun _ => Iff.rfl)

def boundedSeamForward (Y : Type*) [TopologicalSpace Y] (ε : ℝ) :
    Double (boundedHalfBoundary Y ε) → Y × ℝ :=
  halfSeamForward ∘ boundedDoubleToHalf Y ε

theorem boundedSeamForward_inclusion (Y : Type*) [TopologicalSpace Y] (ε : ℝ)
    (side : Bool) (y : Y) (t : ↥(Set.Ico 0 ε)) :
    boundedSeamForward Y ε (inclusion (boundedHalfBoundary Y ε) side (y,t)) =
      (y,signedNormal side t.val) := rfl

theorem boundedSeamForward_continuous (Y : Type*) [TopologicalSpace Y] (ε : ℝ) :
    Continuous (boundedSeamForward Y ε) :=
  halfSeamForward_continuous.comp
    ((map_continuous (subsetBoundary (halfBoundary Y) (halfTimeOpen Y ε))
      (halfBoundary Y) Subtype.val (fun _ h => h) continuous_subtype_val).comp
      (mapHomeomorph (boundedHalfBoundary Y ε) (subsetBoundary (halfBoundary Y) (halfTimeOpen Y ε))
        (boundedHalfHomeomorph Y ε) (fun _ => Iff.rfl)).continuous)

theorem boundedSeamForward_injective (Y : Type*) [TopologicalSpace Y] (ε : ℝ) :
    Injective (boundedSeamForward Y ε) :=
  (halfSeamHomeomorph Y).injective.comp
    ((doubleSubsetMap_injective (halfBoundary Y) (halfTimeOpen Y ε)).comp
      (mapHomeomorph (boundedHalfBoundary Y ε) (subsetBoundary (halfBoundary Y) (halfTimeOpen Y ε))
        (boundedHalfHomeomorph Y ε) (fun _ => Iff.rfl)).injective)

theorem boundedSeamForward_isOpenMap (Y : Type*) [TopologicalSpace Y] (ε : ℝ) :
    IsOpenMap (boundedSeamForward Y ε) :=
  (halfSeamHomeomorph Y).isOpenMap.comp
    ((doubleSubsetMap_isOpenMap (halfBoundary Y) (halfTimeOpen Y ε) (halfTimeOpen_isOpen Y ε)).comp
      (mapHomeomorph (boundedHalfBoundary Y ε) (subsetBoundary (halfBoundary Y) (halfTimeOpen Y ε))
        (boundedHalfHomeomorph Y ε) (fun _ => Iff.rfl)).isOpenMap)

#print axioms boundedHalfHomeomorph
#print axioms boundedSeamForward_inclusion
#print axioms boundedSeamForward_continuous
#print axioms boundedSeamForward_injective
#print axioms boundedSeamForward_isOpenMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
