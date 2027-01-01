import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def subsetBoundary {F : Type*} (B U : Set F) : Set U := {u | u.val ∈ B}

def doubleSubsetMap {F : Type*} (B U : Set F) : Double (subsetBoundary B U) → Double B :=
  map (subsetBoundary B U) B Subtype.val (fun _ h => h)

theorem doubleSubsetMap_injective {F : Type*} (B U : Set F) : Injective (doubleSubsetMap B U) :=
  map_injective (subsetBoundary B U) B Subtype.val (fun _ h => h) Subtype.val_injective (fun _ h => h)

theorem doubleSubsetMap_range {F : Type*} (B U : Set F) :
    range (doubleSubsetMap B U) = projection B ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨s,u,rfl⟩ := every_point_on_original_copy (subsetBoundary B U) w
    exact u.property
  · intro hz
    obtain ⟨s,y,rfl⟩ := every_point_on_original_copy B z
    exact ⟨inclusion (subsetBoundary B U) s ⟨y,hz⟩,rfl⟩

def doubleSubsetPairInclusion {F : Type*} (U : Set F) (z : Bool × U) : Bool × F := (z.1,z.2.val)

/-- Exact saturation identity: quotient opens from the actual open subset
have precisely the original representative preimage, including the seam. -/
theorem doubleSubsetMap_preimage_image {F : Type*} (B U : Set F)
    (V : Set (Double (subsetBoundary B U))) :
    (Quotient.mk (doubleSetoid B)) ⁻¹' (doubleSubsetMap B U '' V) =
      doubleSubsetPairInclusion U '' ((Quotient.mk (doubleSetoid (subsetBoundary B U))) ⁻¹' V) := by
  ext z
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨s,u,rfl⟩ := every_point_on_original_copy (subsetBoundary B U) w
    have hh : inclusion B s u.val = inclusion B z.1 z.2 := he
    have hzU : z.2 ∈ U := ((inclusion_eq_iff B s z.1 u.val z.2).mp hh).1 ▸ u.property
    refine ⟨(z.1,⟨z.2,hzU⟩),?_,rfl⟩
    have hsame : inclusion (subsetBoundary B U) z.1 ⟨z.2,hzU⟩ =
        inclusion (subsetBoundary B U) s u := by
      apply doubleSubsetMap_injective B U
      exact hh.symm
    change inclusion (subsetBoundary B U) z.1 ⟨z.2,hzU⟩ ∈ V
    rw [hsame]
    exact hw
  · rintro ⟨w,hw,rfl⟩
    exact ⟨Quotient.mk (doubleSetoid (subsetBoundary B U)) w,hw,rfl⟩

#print axioms doubleSubsetMap_injective
#print axioms doubleSubsetMap_range
#print axioms doubleSubsetMap_preimage_image
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
