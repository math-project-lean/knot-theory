import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26PhysicalGenerator
import Mathlib.Data.ZMod.Basic
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open Geometry.GG16 Geometry.GG17
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)



theorem originalFiniteIsometry_lower_nat (m : ℕ) (c : ℂ) :
    originalFiniteIsometry E C (m : ZMod nu) (originalNativeLowerRoot c) =
      originalNativeLowerRoot ((lowerGeneratorCharacter omega)^m*c) := by
  induction m with
  | zero => simp [originalFiniteIsometry_zero]
  | succ m ih =>
    have hm : ((m+1 : ℕ) : ZMod nu) = 1+(m : ZMod nu) := by push_cast; ring
    rw [hm,originalFiniteIsometry_add,ih,originalFiniteIsometry_generator,
      actual_generator_originalLowerRoot]
    congr 1
    ring

theorem originalFiniteIsometry_Cartan_nat (m : ℕ) :
    originalFiniteIsometry E C (m : ZMod nu) originalNativeH = originalNativeH := by
  induction m with
  | zero => simp [originalFiniteIsometry_zero]
  | succ m ih =>
    have hm : ((m+1 : ℕ) : ZMod nu) = 1+(m : ZMod nu) := by push_cast; ring
    rw [hm,originalFiniteIsometry_add,ih,originalFiniteIsometry_generator]
    exact actual_generator_fixes_originalH E C

theorem originalFiniteIsometry_lower (k : ZMod nu) (c : ℂ) :
    originalFiniteIsometry E C k (originalNativeLowerRoot c) =
      originalNativeLowerRoot ((lowerGeneratorCharacter omega)^k.val*c) := by
  letI : NeZero nu := ⟨Nat.ne_of_gt C.positive_order⟩
  have h := originalFiniteIsometry_lower_nat E C k.val c
  simpa only [ZMod.natCast_zmod_val] using h

theorem originalFiniteIsometry_Cartan (k : ZMod nu) :
    originalFiniteIsometry E C k originalNativeH = originalNativeH := by
  letI : NeZero nu := ⟨Nat.ne_of_gt C.positive_order⟩
  have h := originalFiniteIsometry_Cartan_nat E C k.val
  simpa only [ZMod.natCast_zmod_val] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_lower
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_Cartan
