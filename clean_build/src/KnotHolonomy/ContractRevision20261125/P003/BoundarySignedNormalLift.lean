import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootLift
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalReflection
import KnotHolonomy.FullContracts20261013.ASDGeometry

/-! Full-axis lift algebra for both components of the actual O(2) normal action.
The original radius-preserving n-cover and original four coordinate slots are
used literally. A geometric transition is instantiated only after deriving its
rotation/reflection form from the actual end metric. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundarySignedNormalLift
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SingularAnalysis.CompatibleCover SingularAnalysis.NormalCone ReferenceConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open BoundaryLocalRootLift BoundaryNormalReflection

def signedNormalMap (reverse : Bool) (c : Circle) (z : E2) : E2 :=
  if reverse then normalRotation c (normalConjugation z) else normalRotation c z

theorem signedNormalMap_norm (reverse : Bool) (c : Circle) (z : E2) :
    ‖signedNormalMap reverse c z‖ = ‖z‖ := by
  cases reverse <;> simp [signedNormalMap,normalRotation_norm]

@[simp] theorem signedNormalMap_zero (reverse : Bool) (c : Circle) :
    signedNormalMap reverse c 0 = 0 := by
  cases reverse <;> simp [signedNormalMap]

theorem signedNormalMap_cover (n : ℕ) (reverse : Bool) (c : Circle) (z : E2) :
    coverMap n (signedNormalMap reverse c z) =
      signedNormalMap reverse (c^n) (coverMap n z) := by
  cases reverse <;>
    simp only [signedNormalMap,Bool.false_eq_true,ite_false,ite_true,
      coverMap_rotation,coverMap_normalConjugation]

theorem signedLocalRoot_cover {n : ℕ} (hn : n ≠ 0) (reverse : Bool)
    (c₀ c : Circle) (z : E2) :
    coverMap n (signedNormalMap reverse (localRoot n c₀ c) z) =
      signedNormalMap reverse c (coverMap n z) := by
  rw [signedNormalMap_cover,localRoot_pow hn]

theorem signedNormalMap_deck (reverse : Bool) (c k : Circle) (z : E2) :
    signedNormalMap reverse c (normalRotation k z) =
      normalRotation (if reverse then k⁻¹ else k) (signedNormalMap reverse c z) := by
  cases reverse with
  | false =>
    simp only [signedNormalMap,Bool.false_eq_true,ite_false]
    rw [←normalRotation_mul,←normalRotation_mul,mul_comm c k]
  | true =>
    simp only [signedNormalMap,ite_true]
    rw [normalConjugation_rotation,←normalRotation_mul,←normalRotation_mul,mul_comm c k⁻¹]

/-- Original tangential slots followed by original two normal slots. -/
def assemble (b : Model 4) (z : E2) : Model 4 :=
  ASDGeometry.tangentialProjection b + ASDGeometry.normalInclusion z

theorem normalProjection_assemble (b : Model 4) (z : E2) :
    ASDGeometry.normalProjection (assemble b z) = z := by
  ext i
  fin_cases i <;>
    simp [assemble,ASDGeometry.tangentialProjection,ASDGeometry.normalProjection,
      ASDGeometry.normalInclusion,innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]

theorem tangentialProjection_assemble (b : Model 4) (z : E2) :
    ASDGeometry.tangentialProjection (assemble b z) = ASDGeometry.tangentialProjection b := by
  ext i
  fin_cases i <;>
    simp [assemble,ASDGeometry.tangentialProjection,ASDGeometry.normalInclusion,
      innerSL_apply_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]

theorem normalUniformizingCoordinates_assemble (n : ℕ) (b : Model 4) (z : E2) :
    ASDGeometry.normalUniformizingCoordinates n (assemble b z) =
      assemble b (coverMap n z) := by
  rw [ASDGeometry.normalUniformizingCoordinates,normalProjection_assemble,
    tangentialProjection_assemble]
  rfl

theorem signedLocalRoot_four_square {n : ℕ} (hn : n ≠ 0) (reverse : Bool)
    (b : Model 4) (c₀ c : Circle) (z : E2) :
    ASDGeometry.normalUniformizingCoordinates n
      (assemble b (signedNormalMap reverse (localRoot n c₀ c) z)) =
      assemble b (signedNormalMap reverse c (coverMap n z)) := by
  rw [normalUniformizingCoordinates_assemble,signedLocalRoot_cover hn]

section Parameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem signedLocalRoot_contMDiffAt (n : ℕ) (reverse : Bool)
    {c : M → Circle} {z : M → E2} {x : M}
    (hc : ContMDiffAt I (𝓡 1) ∞ c x)
    (hz : ContMDiffAt I 𝓘(ℝ,E2) ∞ z x) :
    ContMDiffAt I 𝓘(ℝ,E2) ∞
      (fun y => signedNormalMap reverse (localRoot n (c x) (c y)) (z y)) x := by
  cases reverse with
  | false => exact rotationLift_contMDiffAt I n hc hz
  | true =>
    have hz' : ContMDiffAt I 𝓘(ℝ,E2) ∞ (fun y => normalConjugation (z y)) x :=
      normalConjugation_contDiff.contMDiff.contMDiffAt.comp x hz
    exact rotationLift_contMDiffAt I n hc hz'

theorem signedLocalRoot_four_contMDiffAt (n : ℕ) (reverse : Bool)
    {b : M → Model 4} {c : M → Circle} {z : M → E2} {x : M}
    (hb : ContMDiffAt I 𝓘(ℝ,Model 4) ∞ b x)
    (hc : ContMDiffAt I (𝓡 1) ∞ c x)
    (hz : ContMDiffAt I 𝓘(ℝ,E2) ∞ z x) :
    ContMDiffAt I 𝓘(ℝ,Model 4) ∞
      (fun y => assemble (b y) (signedNormalMap reverse (localRoot n (c x) (c y)) (z y))) x := by
  exact (ASDGeometry.tangentialProjection.contDiff.contMDiff.contMDiffAt.comp x hb).add
    (ASDGeometry.normalInclusion.contDiff.contMDiff.contMDiffAt.comp x
      (signedLocalRoot_contMDiffAt I n reverse hc hz))

end Parameter

#print axioms signedLocalRoot_four_square
#print axioms signedLocalRoot_four_contMDiffAt

end KnotHolonomy.ContractRevision20261125.P003.BoundarySignedNormalLift
