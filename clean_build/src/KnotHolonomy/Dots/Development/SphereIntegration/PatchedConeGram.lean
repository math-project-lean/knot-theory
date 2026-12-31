import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeMetric
import KnotHolonomy.Dots.Development.SphereIntegration.FrameTransition
import KnotHolonomy.Dots.Development.SphereIntegration.FrameRegularity
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The actual patched native pairing in a genuine smooth round-orthonormal
frame. Positivity of its Gram matrix and inverse follows from the constructed
metric; no invertibility or density certificate is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Right additivity is derived from actual symmetry and left additivity. -/
theorem patchedConeInner_add_right (K : Representative) (nu : ℝ) (p : Complement K)
    (u v w : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p u (v + w) = patchedConeInner K nu p u v + patchedConeInner K nu p u w := by
  rw [patchedConeInner_symmetric K nu p u (v + w), patchedConeInner_add_left,
    patchedConeInner_symmetric K nu p v u, patchedConeInner_symmetric K nu p w u]

theorem patchedConeInner_smul_right (K : Representative) (nu c : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p u (c • v) = c * patchedConeInner K nu p u v := by
  rw [patchedConeInner_symmetric K nu p u (c • v), patchedConeInner_smul_left,
    patchedConeInner_symmetric K nu p v u]

/-- The actual tensor transported to an explicitly Euclidean source. The
native model tangent norm remains unchanged. -/
def patchedConeRoundBilin (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    LinearMap.BilinForm ℝ E3 :=
  LinearMap.mk₂ ℝ (fun u v => patchedConeInner K nu p
    (complementEuclideanRoundFrame K z₀ p u) (complementEuclideanRoundFrame K z₀ p v))
    (by intro u v w; rw [map_add, patchedConeInner_add_left])
    (by intro c u v; rw [map_smul, patchedConeInner_smul_left]; rfl)
    (by intro u v w; rw [map_add, patchedConeInner_add_right])
    (by intro c u v; rw [map_smul, patchedConeInner_smul_right]; rfl)

@[simp] theorem patchedConeRoundBilin_apply (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (u v : E3) :
    patchedConeRoundBilin K nu z₀ p u v = patchedConeInner K nu p
      (complementEuclideanRoundFrame K z₀ p u) (complementEuclideanRoundFrame K z₀ p v) := rfl

theorem patchedConeRoundBilin_isSymm (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    (patchedConeRoundBilin K nu z₀ p).IsSymm := by
  apply LinearMap.BilinForm.isSymm_def.mpr
  intro u v
  exact patchedConeInner_symmetric K nu p _ _

def patchedConeGram (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    Matrix (Fin 3) (Fin 3) ℝ := (patchedConeRoundBilin K nu z₀ p).toMatrix roundSourceBasis.toBasis

@[simp] theorem patchedConeGram_apply (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (i j : Fin 3) :
    patchedConeGram K nu z₀ p i j = patchedConeInner K nu p
      (complementRoundFrame K z₀ p (Pi.single i 1))
      (complementRoundFrame K z₀ p (Pi.single j 1)) := by
  simp only [patchedConeGram, LinearMap.BilinForm.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    patchedConeRoundBilin_apply, complementEuclideanRoundFrame_basis]

/-- Genuine positive definiteness of the actual patched metric Gram matrix. -/
theorem patchedConeGram_posDef (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) : (patchedConeGram K nu z₀ p).PosDef := by
  apply ((patchedConeRoundBilin K nu z₀ p).posDef_toQuadraticMap_iff_matrix
    roundSourceBasis.toBasis (patchedConeRoundBilin_isSymm K nu z₀ p)).mp
  intro u hu
  apply patchedConeInner_self_pos K hnu p
  intro h
  exact hu ((complementEuclideanRoundFrame K z₀ p).injective (h.trans (map_zero _).symm))

theorem patchedConeGram_det_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) : 0 < (patchedConeGram K nu z₀ p).det :=
  (patchedConeGram_posDef K hnu z₀ p).det_pos

theorem patchedConeGram_inverse_posDef (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) : (patchedConeGram K nu z₀ p)⁻¹.PosDef :=
  (patchedConeGram_posDef K hnu z₀ p).inv

end KnotHolonomy.Dots.Development.SphereIntegration
