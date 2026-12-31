import ActualTranEqualBoxAmbient12.Core
import KnotHolonomy.Geometry.OrthogonalDiskTransport

/-! The literal four-space reflection is exactly the previously fixed sphere
mirror. No new quotient convention or orientation assumption is introduced. -/
noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace ActualMirrorSignedDisk12
open KnotHolonomy.Geometry KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open OrthogonalDiskTransport
open OrthogonalKnotTransport (sphereDiffeomorph transportRepresentative knotMap knotMap_mk)
open ActualTranEqualBoxAmbient12

/-- The existing literal E4 reflection, not a competing mirror definition. -/
def reflection : E4 ≃ₗᵢ[ℝ] E4 :=
  KnotHolonomy.Family.TwoTermRationalNumerator.ambientPlaneMirror

@[simp] theorem reflection_apply (x : E4) :
    reflection x=WithLp.toLp 2 ![x 0,x 1,x 2,-x 3] :=
  KnotHolonomy.Family.TwoTermRationalNumerator.ambientPlaneMirror_apply x

@[simp] theorem reflection_twice (x : E4) : reflection (reflection x)=x := by
  simp only [reflection_apply]
  ext j
  fin_cases j <;> simp

theorem reflection_symm_eq : reflection.symm=reflection := by
  apply LinearIsometryEquiv.ext
  intro x
  apply reflection.injective
  exact (reflection.apply_symm_apply x).trans (reflection_twice x).symm

/-- Actual standard ordered ambient coordinate matrix. -/
theorem reflection_coordinate_matrix :
    ambientCoordinateMatrix reflection=Matrix.diagonal (![1,1,1,-1] : Fin 4→ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ambientCoordinateMatrix,reflection_apply,PiLp.single_apply,Matrix.diagonal]

/-- Actual derivative determinant of the literal E4 reflection. -/
theorem reflection_determinant : ambientDeterminant reflection= -1 := by
  rw [ambientDeterminant_coordinateMatrix,reflection_coordinate_matrix,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

/-- The fixed S3 mirror is exactly the restriction of this E4 reflection. -/
theorem reflection_sphere_exact : sphereDiffeomorph reflection=
    KnotHolonomy.Family.TwoTermRationalNumerator.spherePlaneMirror := rfl

theorem reflection_representative_exact (K : Representative) :
    transportRepresentative reflection K=mirrorRepresentative K := rfl

/-- The orthogonal transport quotient and the fixed actual mirror quotient coincide. -/
theorem reflection_knot_exact (k : Knot) : knotMap reflection k=mirrorKnot k := by
  obtain ⟨K,rfl⟩ := mk_surjective k
  rw [knotMap_mk,mirrorKnot_mk,reflection_representative_exact]

@[simp] theorem mirror_ambientKnot (K : Representative) (z : Circle) :
    ambientKnot (mirrorRepresentative K) z=reflection (ambientKnot K z) := rfl

/-- Every actual collared disk field is supplied by the fixed orthogonal construction.
The cast only changes the boundary representative to the exactly fixed mirror. -/
def reflectedDisk {K : Representative} (D : ImmersedDisk K) :
    ImmersedDisk (mirrorRepresentative K) :=
  castDisk (reflection_representative_exact K) (transportDisk reflection D)

@[simp] theorem reflectedDisk_map {K : Representative} (D : ImmersedDisk K) :
    (reflectedDisk D).map=reflection ∘ D.map := by
  rw [reflectedDisk,castDisk_map,transportDisk_map]

/-- The same actual collar width and whole radial collar survive reflection. -/
theorem reflectedDisk_collarWidth {K : Representative} (D : ImmersedDisk K) :
    (reflectedDisk D).collarWidth=D.collarWidth := by
  unfold reflectedDisk
  generalize reflection_representative_exact K=h
  cases h
  rfl

theorem reflectedDisk_collar {K : Representative} (D : ImmersedDisk K)
    (r : ℝ) (hr : r∈Icc (1-D.collarWidth) 1) (z : Circle) :
    (reflectedDisk D).map (r • circlePoint z)=
      r • ambientKnot (mirrorRepresentative K) z := by
  rw [reflectedDisk_map,comp_apply,D.collar_eq r hr z,mirror_ambientKnot]
  exact reflection.map_smul r _

/-- Actual oriented double-sheet determinant reverses on every source pair. -/
theorem reflectedDisk_determinant {K : Representative} (D : ImmersedDisk K) (p q : E2) :
    doublePointDeterminant (reflectedDisk D).map p q= -doublePointDeterminant D.map p q := by
  rw [reflectedDisk_map,doublePointDeterminant_transport reflection D.map D.smooth p q,
    reflection_determinant,neg_one_mul]

/-- Actual double images are transported by the literal injective reflection. -/
theorem reflectedDisk_doubleImages {K : Representative} (D : ImmersedDisk K) :
    doubleImages (reflectedDisk D).map=reflection '' doubleImages D.map := by
  rw [reflectedDisk_map,doubleImages_transport]

@[simp] theorem reflectedDisk_total {K : Representative} (D : ImmersedDisk K) :
    totalDoublePointCount (reflectedDisk D)=totalDoublePointCount D := by
  rw [reflectedDisk,totalDoublePointCount_castDisk,totalDoublePointCount_transportDisk]

end ActualMirrorSignedDisk12
