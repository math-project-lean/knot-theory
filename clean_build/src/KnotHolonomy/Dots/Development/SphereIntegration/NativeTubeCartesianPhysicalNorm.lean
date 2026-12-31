import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianHodge
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianCoefficients
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeOneFormInner

/-! Actual four coefficient functions and their genuine physical 0+1 norm on the cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- Ordinary real Hilbert norm identity for the proved positive two-dimensional rotation. -/
theorem hilbertRotation_norm_sq (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (u v : HilbertSU2) :
    ‖c • u - s • v‖ ^ 2 + ‖s • u + c • v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
  nlinarith only [congrArg (fun t : ℝ => t * (‖u‖ ^ 2 + ‖v‖ ^ 2)) h]

/-- Literal four Cartesian coefficient functions, without a new normed carrier or norm instance. -/
def nativeTubeCoveredPairCoefficients (K : Representative) (n : ℕ) (x : nativeTubeSourceOpen K)
    (u : HilbertSU2 × (TangentSpace (𝓡 3) (nativeTubeCoveredParam K n x) →L[ℝ] HilbertSU2)) :
    Fin 4 → HilbertSU2 :=
  ![u.1, u.2 (nativeTubeCoveredCartesianFrame K n x 0),
    u.2 (nativeTubeCoveredCartesianFrame K n x 1), u.2 (nativeTubeCoveredCartesianFrame K n x 2)]

/-- Direct identification with the smooth scalar and one-form coefficient functions used by the actual operator rows. -/
theorem nativeTubeCoveredPairCoefficients_section (K : Representative) (n : ℕ)
    (σ : Complement K → HilbertSU2)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredPairCoefficients K n x (σ (nativeTubeCoveredParam K n x), α (nativeTubeCoveredParam K n x)) =
      ![σ (nativeTubeCoveredParam K n x), nativeTubeCoveredCartesianCoefficient K n α 0 x,
        nativeTubeCoveredCartesianCoefficient K n α 1 x, nativeTubeCoveredCartesianCoefficient K n α 2 x] := rfl

/-- Exact physical gauge-plus-cotangent norm; both the true source speed and actual target metric are retained. -/
theorem nativeTubeCoveredPairCoefficients_norm_sq (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K)
    (u : HilbertSU2 × (TangentSpace (𝓡 3) (nativeTubeCoveredParam K n x) →L[ℝ] HilbertSU2)) :
    (∑ i : Fin 4, ‖nativeTubeCoveredPairCoefficients K n x u i‖ ^ 2) =
      ‖u.1‖ ^ 2 + nativeConeOneFormInner K (n : ℝ) z₀ (nativeTubeCoveredParam K n x) u.2 u.2 := by
  let e : Fin 3 → TangentSpace (𝓡 3) (nativeTubeCoveredParam K n x) :=
    fun j => nativeTubeConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) j
  have hnu : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hy : ‖(nativeTubeSourceCover K n x).1.2‖ ≤ innerRadius K := by
    change ‖NormalCone.coverMap n x.1.2‖ ≤ _
    rw [NormalCone.coverMap_norm]
    exact hx
  have h0 : nativeTubeCoveredCartesianFrame K n x 0 = e 0 :=
    nativeTubeCoveredParam_frame K hn x 0
  have h1 : nativeTubeCoveredCartesianFrame K n x 1 =
      nativeTubeRotation K 0 x • e 1 -
      nativeTubeRotation K 1 x • e 2 := by
    unfold nativeTubeCoveredCartesianFrame
    rw [nativeTubeCartesianFrame_one, map_sub, map_smul, map_smul,
      nativeTubeCoveredParam_frame K hn, nativeTubeCoveredParam_frame K hn]
  have h2 : nativeTubeCoveredCartesianFrame K n x 2 =
      nativeTubeRotation K 1 x • e 1 +
      nativeTubeRotation K 0 x • e 2 := by
    unfold nativeTubeCoveredCartesianFrame
    rw [nativeTubeCartesianFrame_two, map_add, map_smul, map_smul,
      nativeTubeCoveredParam_frame K hn, nativeTubeCoveredParam_frame K hn]
  have hi := nativeConeOneFormInner_nativeTubeParam K hnu z₀ (nativeTubeSourceCover K n x) hy u.2 u.2
  change nativeConeOneFormInner K (n : ℝ) z₀ (nativeTubeCoveredParam K n x) u.2 u.2 =
    ∑ j : Fin 3, ⟪u.2 (e j), u.2 (e j)⟫_ℝ at hi
  rw [hi]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, nativeTubeCoveredPairCoefficients,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, real_inner_self_eq_norm_sq, h0, h1, h2,
    map_sub, map_add, map_smul]
  have hr := hilbertRotation_norm_sq (nativeTubeRotation K 0 x) (nativeTubeRotation K 1 x)
    (nativeTubeRotation_sq K x)
    (u.2 (e 1))
    (u.2 (e 2))
  nlinarith only [hr]

end KnotHolonomy.Dots.Development.SphereIntegration
