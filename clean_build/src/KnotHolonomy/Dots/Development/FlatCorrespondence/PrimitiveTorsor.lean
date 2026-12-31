import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalPoincare
import Mathlib.Topology.Covering.Basic

/-!
# The discrete affine bundle of local primitive corrections

This construction uses the existing native vector-bundle core and actual local
primitive functions. Affine overlap maps are computed, with their cocycle laws
proved algebraically. The local-constancy inputs remain explicit until supplied
by the local primitive comparison; they are not a global exactness certificate.
The discrete topology lives on a new tagged fiber, never on the original normed fiber.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Bundle Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- A separately tagged discrete copy used only for the primitive torsor covering. -/
@[ext] structure DiscretePrimitiveFiber (F : Type*) where
  value : F

instance {F : Type*} : TopologicalSpace (DiscretePrimitiveFiber F) := ⊥
instance {F : Type*} : DiscreteTopology (DiscretePrimitiveFiber F) := ⟨rfl⟩

variable {X F ι : Type*} [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Z : VectorBundleCore ℝ X F ι) (q : ι → X → F)

/-- Actual difference between two local primitives in the destination fiber coordinate. -/
def primitiveShift (i j : ι) (x : X) : F :=
  q j x - Z.coordChange i j x (q i x)

/-- Constants correcting the local primitives transform by this actual affine map. -/
def primitiveAffineChange (i j : ι) (x : X) (v : DiscretePrimitiveFiber F) :
    DiscretePrimitiveFiber F :=
  ⟨Z.coordChange i j x v.value - primitiveShift Z q i j x⟩

@[simp] theorem primitiveAffineChange_self (i : ι) {x : X} (hx : x ∈ Z.baseSet i)
    (v : DiscretePrimitiveFiber F) : primitiveAffineChange Z q i i x v = v := by
  cases v
  simp [primitiveAffineChange, primitiveShift, Z.coordChange_self i x hx]

/-- The affine cocycle law is derived from actual primitive differences and the
already proved linear transition cocycle. -/
theorem primitiveAffineChange_comp (i j k : ι) {x : X}
    (hx : x ∈ Z.baseSet i ∩ Z.baseSet j ∩ Z.baseSet k) (v : DiscretePrimitiveFiber F) :
    primitiveAffineChange Z q j k x (primitiveAffineChange Z q i j x v) =
      primitiveAffineChange Z q i k x v := by
  apply DiscretePrimitiveFiber.ext
  simp only [primitiveAffineChange, primitiveShift, map_sub]
  rw [Z.coordChange_comp i j k x hx, Z.coordChange_comp i j k x hx]
  abel

/-- A genuine native affine bundle from the proved constant linear overlaps and
constant primitive differences. The latter is an explicit remaining application input. -/
def primitiveTorsorCore
    (hlinear : ∀ i j, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x.val))
    (hshift : ∀ i j, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q i j x.val)) :
    FiberBundleCore ι X (DiscretePrimitiveFiber F) where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange := primitiveAffineChange Z q
  coordChange_self i x hx v := primitiveAffineChange_self Z q i hx v
  coordChange_comp i j k x hx v := primitiveAffineChange_comp Z q i j k hx v
  continuousOn_coordChange i j := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let S := (Z.baseSet i ∩ Z.baseSet j) ×ˢ (univ : Set (DiscretePrimitiveFiber F))
    have hl : IsLocallyConstant
        (fun z : S => Z.coordChange i j z.val.1) :=
      (hlinear i j).comp_continuous
        (continuous_fst.comp continuous_subtype_val |>.subtype_mk (fun z => z.property.1))
    have hs : IsLocallyConstant
        (fun z : S => primitiveShift Z q i j z.val.1) :=
      (hshift i j).comp_continuous
        (continuous_fst.comp continuous_subtype_val |>.subtype_mk (fun z => z.property.1))
    have hv : IsLocallyConstant (fun z : S => z.val.2) :=
      (IsLocallyConstant.of_discrete (id : DiscretePrimitiveFiber F → DiscretePrimitiveFiber F)).comp_continuous
        (continuous_snd.comp continuous_subtype_val)
    exact (((hl.prodMk hs).prodMk hv).comp
      (fun z : ((F →L[ℝ] F) × F) × DiscretePrimitiveFiber F =>
        (⟨z.1.1 z.2.value - z.1.2⟩ : DiscretePrimitiveFiber F))).continuous

/-- The actual primitive-correction bundle is an actual covering map. -/
theorem primitiveTorsor_isCoveringMap
    (hlinear : ∀ i j, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x.val))
    (hshift : ∀ i j, IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q i j x.val)) :
    IsCoveringMap (primitiveTorsorCore Z q hlinear hshift).proj :=
  FiberBundle.isCoveringMap

end KnotHolonomy.Dots.Development.FlatCorrespondence
