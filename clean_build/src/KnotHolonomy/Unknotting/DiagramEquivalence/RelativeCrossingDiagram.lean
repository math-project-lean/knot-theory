import KnotHolonomy.Unknotting.DiagramEquivalence.CrossingProjection
import KnotHolonomy.Unknotting.DiagramEquivalence.FinitePerturbation
import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricSard
import KnotHolonomy.Unknotting.DiagramEquivalence.ProjectionDiagram
import KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCrossingStability
import KnotHolonomy.Unknotting.DiagramEquivalence.ProtectedCrossingArcs
import KnotHolonomy.Unknotting.DiagramEquivalence.IsotopyExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.Unknotting.DiagramEquivalence.LocalMotionExtension
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartDiffeotopy

/-!
# Relative perturbations preserving a crossing germ

The finite-dimensional perturbation is multiplied by the square of an actual
smooth cutoff. It vanishes identically on protected source neighborhoods and
preserves the complete local event germ there. Away from the zero set, explicit
interpolation and angular-jet right inverses provide genuine parameter variation.
The analytic normalization in CrossingProjection is not used as a free ambient
coordinate change: orientation-preserving realization remains a separate step.
-/

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCrossingDiagram

open FinitePerturbation

/-- A genuine smooth cutoff with exactly the prescribed protected closed zero set. -/
theorem exists_protecting_cutoff (S : Set Circle) (hS : IsClosed S) :
    ∃ χ : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z, χ z = 0 ↔ z ∈ S) := by
  obtain ⟨χ, hχ, hrange, hzero, -⟩ :=
    exists_contMDiff_zero_iff_one_iff_of_isClosed (I := 𝓡 1) (n := (⊤ : ℕ∞))
      hS (isClosed_empty : IsClosed (∅ : Set Circle)) (disjoint_empty S)
  exact ⟨χ, hχ, fun z => hrange ⟨z, rfl⟩, fun z => (hzero z).symm⟩

/-- A scalar polynomial coefficient representing a constant real value. -/
def constantCoefficient (r : ℝ) : Coeff := Pi.single 0 (r : ℂ)

@[simp] theorem eval_constantCoefficient (r : ℝ) (z : Circle) :
    eval (constantCoefficient r) z = r := by
  simp [eval_eq_sum, constantCoefficient, Fin.sum_univ_succ]

@[simp] theorem angularDerivative_constantCoefficient (r : ℝ) (z : Circle) :
    angularDerivativeCLM z (constantCoefficient r) = 0 := by
  simp [angularDerivativeCLM, constantCoefficient, Fin.sum_univ_succ]

/-- Prescribe an angular derivative while setting the value to zero at the same point. -/
def zeroValueAngularCoefficient (z : Circle) (r : ℝ) : Coeff :=
  angularCoefficient z r - constantCoefficient (eval (angularCoefficient z r) z)

@[simp] theorem eval_zeroValueAngularCoefficient (z : Circle) (r : ℝ) :
    eval (zeroValueAngularCoefficient z r) z = 0 := by
  change evalCLM z (angularCoefficient z r - constantCoefficient _) = 0
  rw [map_sub]
  change eval (angularCoefficient z r) z - eval (constantCoefficient _) z = 0
  rw [eval_constantCoefficient, sub_self]

@[simp] theorem angularDerivative_zeroValueAngularCoefficient (z : Circle) (r : ℝ) :
    angularDerivativeCLM z (zeroValueAngularCoefficient z r) = r := by
  simp [zeroValueAngularCoefficient]

/-- The cutoff-weighted scalar perturbation. Squaring ensures its first derivative also vanishes at every zero. -/
def scalarPerturbation (χ : Circle → ℝ) (a : Coeff) (z : Circle) : ℝ :=
  (χ z) ^ 2 * eval a z

/-- The cutoff-weighted spatial perturbation, on the same 24-real-dimensional coefficient space. -/
def vectorPerturbation (χ : Circle → ℝ) (a : VectorCoeff) (z : Circle) : Space :=
  (χ z) ^ 2 • vectorEval a z

def vectorPerturbationCLM (χ : Circle → ℝ) (z : Circle) : VectorCoeff →L[ℝ] Space :=
  (χ z) ^ 2 • vectorEvalCLM z

@[simp] theorem vectorPerturbationCLM_apply (χ : Circle → ℝ) (z : Circle) (a : VectorCoeff) :
    vectorPerturbationCLM χ z a = vectorPerturbation χ a z := rfl

theorem vectorPerturbation_contMDiff (χ : Circle → ℝ)
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) :
    ContMDiff (𝓘(ℝ, VectorCoeff).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun p : VectorCoeff × Circle => vectorPerturbation χ p.1 p.2) :=
  ((hχ.comp contMDiff_snd).pow 2).smul vectorEval_contMDiff

/-- The actual angular derivative of the chosen cutoff. -/
def cutoffAngularDerivative (χ : Circle → ℝ) (z : Circle) : ℝ :=
  deriv (fun s : ℝ => χ (z * Circle.exp s)) 0

theorem hasDerivAt_cutoff_angular (χ : Circle → ℝ)
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) (z : Circle) :
    HasDerivAt (fun s : ℝ => χ (z * Circle.exp s)) (cutoffAngularDerivative χ z) 0 :=
  ((hχ.comp (contMDiff_const.mul contMDiff_circleExp)).contDiff.differentiable (by simp) 0).hasDerivAt

/-- The exact coefficient-linear angular derivative of the scalar weighted perturbation. -/
def scalarAngularCLM (χ : Circle → ℝ) (z : Circle) : Coeff →L[ℝ] ℝ :=
  (χ z) ^ 2 • angularDerivativeCLM z +
    (2 * χ z * cutoffAngularDerivative χ z) • evalCLM z

theorem hasDerivAt_scalarPerturbation (χ : Circle → ℝ)
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) (a : Coeff) (z : Circle) :
    HasDerivAt (fun s : ℝ => scalarPerturbation χ a (z * Circle.exp s))
      (scalarAngularCLM χ z a) 0 := by
  have hd := ((hasDerivAt_cutoff_angular χ hχ z).pow 2).mul (hasDerivAt_eval_angular a z)
  convert hd using 1
  · rfl
  · simp only [scalarAngularCLM, FinitePerturbation.eval, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, Circle.exp_zero, mul_one, Pi.pow_apply]
    norm_num
    ring

/-- Away from the protected zero set, every actual scalar angular variation is available. -/
theorem scalarAngularCLM_surjective (χ : Circle → ℝ) (z : Circle) (hz : χ z ≠ 0) :
    Surjective (scalarAngularCLM χ z) := by
  intro r
  refine ⟨zeroValueAngularCoefficient z (r / (χ z) ^ 2), ?_⟩
  simp only [scalarAngularCLM, _root_.add_apply, _root_.smul_apply,
    angularDerivative_zeroValueAngularCoefficient]
  change (χ z) ^ 2 * (r / (χ z) ^ 2) +
    (2 * χ z * cutoffAngularDerivative χ z) * eval (zeroValueAngularCoefficient z (r / (χ z) ^ 2)) z = r
  rw [eval_zeroValueAngularCoefficient]
  field_simp [hz]
  ring

/-- The exact spatial angular-variation map. -/
def vectorAngularCLM (χ : Circle → ℝ) (z : Circle) : VectorCoeff →L[ℝ] Space :=
  ContinuousLinearMap.pi (fun i => (scalarAngularCLM χ z).comp (ContinuousLinearMap.proj i))

theorem hasDerivAt_vectorPerturbation (χ : Circle → ℝ)
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) (a : VectorCoeff) (z : Circle) :
    HasDerivAt (fun s : ℝ => vectorPerturbation χ a (z * Circle.exp s))
      (vectorAngularCLM χ z a) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  exact hasDerivAt_scalarPerturbation χ hχ (a i) z

theorem vectorAngularCLM_surjective (χ : Circle → ℝ) (z : Circle) (hz : χ z ≠ 0) :
    Surjective (vectorAngularCLM χ z) := by
  intro v
  choose a ha using fun i : Fin 3 => scalarAngularCLM_surjective χ z hz (v i)
  refine ⟨a, ?_⟩
  ext i
  exact ha i

@[simp] theorem vectorPerturbation_eq_zero (χ : Circle → ℝ) (a : VectorCoeff)
    {z : Circle} (hz : χ z = 0) : vectorPerturbation χ a z = 0 := by simp [vectorPerturbation, hz]

@[simp] theorem vectorAngularCLM_eq_zero (χ : Circle → ℝ) {z : Circle} (hz : χ z = 0) :
    vectorAngularCLM χ z = 0 := by
  ext a i
  simp [vectorAngularCLM, scalarAngularCLM, hz]

/-- Arbitrary vector values at at most four distinct unprotected nodes are realized. -/
theorem exists_vectorPerturbation_interpolate {n : ℕ} (χ : Circle → ℝ) (nodes : Fin n → Circle)
    (hn : n ≤ 4) (hi : Injective nodes) (v : Fin n → Space)
    (hzero : ∀ i, χ (nodes i) = 0 → v i = 0) :
    ∃ a : VectorCoeff, ∀ i, vectorPerturbation χ a (nodes i) = v i := by
  obtain ⟨a, ha⟩ := indexedVectorEvalCLM_surjective nodes hn hi
    (fun i => ((χ (nodes i)) ^ 2)⁻¹ • v i)
  refine ⟨a, fun i => ?_⟩
  have he := congrFun ha i
  change vectorEval a (nodes i) = _ at he
  rw [vectorPerturbation, he, smul_smul]
  by_cases hz : χ (nodes i) = 0
  · simp [hz, hzero i hz]
  · rw [mul_inv_cancel₀ (pow_ne_zero 2 hz), one_smul]

/-- Perturb an actual spatial movie with one time-independent, germ-preserving coefficient vector. -/
def movie (F : ℝ × Circle → Space) (χ : Circle → ℝ) (a : VectorCoeff) (p : ℝ × Circle) : Space :=
  F p + vectorPerturbation χ a p.2

@[simp] theorem movie_eq_of_cutoff_zero (F : ℝ × Circle → Space) (χ : Circle → ℝ)
    (a : VectorCoeff) {t : ℝ} {z : Circle} (hz : χ z = 0) : movie F χ a (t, z) = F (t, z) := by
  simp [movie, vectorPerturbation_eq_zero χ a hz]

/-- The whole original time/source germ is exactly unchanged inside the protected set's interior. -/
theorem movie_eventuallyEq (F : ℝ × Circle → Space) (χ : Circle → ℝ) (a : VectorCoeff)
    {S : Set Circle} (hzero : ∀ z ∈ S, χ z = 0) {t : ℝ} {z : Circle} (hz : z ∈ interior S) :
    movie F χ a =ᶠ[𝓝 (t, z)] F := by
  have hs : S ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hs] with p hp
  exact movie_eq_of_cutoff_zero F χ a (hzero p.2 hp)


/-- An elementary shear, joined explicitly to the identity by scaling its two coefficients. -/
def shearMap (a b : ℝ) (x : Space) : Space := ![x 0 + a * x 2, x 1 + b * x 2, x 2]

@[simp] theorem shearMap_zero (x : Space) : shearMap 0 0 x = x := by
  ext i
  fin_cases i <;> simp [shearMap]

/-- The actual smooth time-preserving total shear and its explicit inverse. -/
def shearTotalDiffeomorph (a b : ℝ) : (ℝ × Space) ≃ₘ[ℝ] (ℝ × Space) where
  toFun p := (p.1, shearMap (p.1 * a) (p.1 * b) p.2)
  invFun p := (p.1, shearMap (-(p.1 * a)) (-(p.1 * b)) p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> simp [shearMap]
  right_inv p := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> simp [shearMap]
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply contDiff_fst.prodMk
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [shearMap] <;> fun_prop
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply contDiff_fst.prodMk
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [shearMap] <;> fun_prop

/-- On any compact set, the shear path is realized by an actual compactly supported ambient motion. -/
theorem exists_compact_shear_motion (a b : ℝ) (K : Set Space) (hK : IsCompact K) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Space) ∞ Space, ∃ L : Set Space,
      IsCompact L ∧ (∀ t : unitInterval, ∀ x ∉ L, Φ (t, x) = x) ∧
      ∀ t : unitInterval, ∀ x ∈ K, Φ (t, x) = shearMap ((t : ℝ) * a) ((t : ℝ) * b) x := by
  let A := (shearTotalDiffeomorph a b).toHomeomorph.toOpenPartialHomeomorph
  have hA : ContDiffOn ℝ ∞ A A.source := (shearTotalDiffeomorph a b).contMDiff.contDiff.contDiffOn
  have hAi : ContDiffOn ℝ ∞ A.symm A.target :=
    (shearTotalDiffeomorph a b).symm.contMDiff.contDiff.contDiffOn
  obtain ⟨Φ, L, hL, hfix, hmove⟩ := LocalMotionExtension.exists_localMotion_diffeotopy
    A hA hAi (fun _ _ => rfl) K hK (by intro p hp; trivial)
  refine ⟨Φ, L, hL, hfix, ?_⟩
  intro t x hx
  have hm := hmove t x hx
  change Φ (t, shearMap (0 * a) (0 * b) x) = shearMap ((t : ℝ) * a) ((t : ℝ) * b) x at hm
  simpa only [zero_mul, shearMap_zero] using hm

/-- The compact shear is an actual ambient S3 motion in the fixed north chart; no mirror identification occurs. -/
theorem exists_sphere_shear_motion (a b : ℝ) (K : Set Space) (hK : IsCompact K) :
    ∃ Ψ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3,
      ∀ t : unitInterval, ∀ x ∈ K,
        Ψ (t, SphereChart.embedding x) =
          SphereChart.embedding (shearMap ((t : ℝ) * a) ((t : ℝ) * b) x) := by
  obtain ⟨Φ, L, hL, hfix, hmove⟩ := exists_compact_shear_motion a b K hK
  refine ⟨chartDiffeotopy SphereChart.northPole Φ L hL hfix, ?_⟩
  intro t x hx
  change chartDiffeotopy SphereChart.northPole Φ L hL hfix
    (t, SphereChart.embeddingAt SphereChart.northPole x) = _
  rw [chartDiffeotopy_apply_embedding, hmove t x hx]
  rfl

private theorem planar_independent_of_minor_ne_zero (u v : PlanarLift.Plane)
    (hminor : u 0 * v 1 - u 1 * v 0 ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Fin.sum_univ_succ] at h0 h1
  have hc0 : c 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
    linear_combination v 1 * h0 - v 0 * h1
  have hc1 : c 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
    linear_combination u 0 * h1 - u 1 * h0
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hminor
  · exact (mul_eq_zero.mp hc1).resolve_right hminor

/-- A determinant-one shear can always make an independent pair have independent planar projections.
The selected coordinate change has the actual ambient isotopy constructed above. -/
theorem exists_shear_transverse_projection (u v : Space) (h : LinearIndependent ℝ ![u, v]) :
    ∃ a b : ℝ, LinearIndependent ℝ ![PlanarLift.projection (shearMap a b u),
      PlanarLift.projection (shearMap a b v)] := by
  classical
  let m : ℝ → ℝ → ℝ := fun a b =>
    (u 0 + a * u 2) * (v 1 + b * v 2) - (u 1 + b * u 2) * (v 0 + a * v 2)
  have hgood (a b : ℝ) (hm : m a b ≠ 0) :
      LinearIndependent ℝ ![PlanarLift.projection (shearMap a b u), PlanarLift.projection (shearMap a b v)] := by
    apply planar_independent_of_minor_ne_zero
    exact hm
  by_cases h00 : m 0 0 ≠ 0
  · exact ⟨0, 0, hgood 0 0 h00⟩
  by_cases h10 : m 1 0 ≠ 0
  · exact ⟨1, 0, hgood 1 0 h10⟩
  by_cases h01 : m 0 1 ≠ 0
  · exact ⟨0, 1, hgood 0 1 h01⟩
  have hxy : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [m] using not_ne_iff.mp h00
  have hxz : u 0 * v 2 - u 2 * v 0 = 0 := by
    have hh := not_ne_iff.mp h01
    dsimp [m] at hh
    nlinarith
  have hzy : u 2 * v 1 - u 1 * v 2 = 0 := by
    have hh := not_ne_iff.mp h10
    dsimp [m] at hh
    nlinarith
  have hu : u ≠ 0 := by simpa using h.ne_zero (0 : Fin 2)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, u i ≠ 0 := by
    by_contra! hn
    exact hu (funext hn)
  have hrel : v i • u + (-(u i)) • v = 0 := by
    ext j
    fin_cases i <;> fin_cases j
    · change v 0 * u 0 + -(u 0) * v 0 = 0
      ring
    · change v 0 * u 1 + -(u 0) * v 1 = 0
      nlinarith [hxy]
    · change v 0 * u 2 + -(u 0) * v 2 = 0
      nlinarith [hxz]
    · change v 1 * u 0 + -(u 1) * v 0 = 0
      nlinarith [hxy]
    · change v 1 * u 1 + -(u 1) * v 1 = 0
      ring
    · change v 1 * u 2 + -(u 1) * v 2 = 0
      nlinarith [hzy]
    · change v 2 * u 0 + -(u 2) * v 0 = 0
      nlinarith [hxz]
    · change v 2 * u 1 + -(u 2) * v 1 = 0
      nlinarith [hzy]
    · change v 2 * u 2 + -(u 2) * v 2 = 0
      ring
  have hz := (h.eq_zero_of_pair hrel).2
  exact False.elim (hi (neg_eq_zero.mp hz))


/-- The coefficient variation of one actual weighted spatial pair difference. -/
def pairVariation (χ : Circle → ℝ) (x y : Circle) : VectorCoeff →L[ℝ] Space :=
  vectorPerturbationCLM χ x - vectorPerturbationCLM χ y

/-- One unprotected endpoint suffices to vary a pair difference arbitrarily. -/
theorem pairVariation_surjective (χ : Circle → ℝ) {x y : Circle} (hxy : x ≠ y)
    (hfree : χ x ≠ 0 ∨ χ y ≠ 0) : Surjective (pairVariation χ x y) := by
  have hi : Injective (![x, y] : Fin 2 → Circle) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  intro v
  rcases hfree with hx | hy
  · obtain ⟨a, ha⟩ := exists_vectorPerturbation_interpolate χ ![x, y] (by decide) hi ![v, 0]
      (by intro i hz; fin_cases i; exact (hx hz).elim; rfl)
    refine ⟨a, ?_⟩
    change vectorPerturbation χ a x - vectorPerturbation χ a y = v
    have hax := ha 0
    have hay := ha 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hax hay
    rw [hax, hay]
    simp
  · obtain ⟨a, ha⟩ := exists_vectorPerturbation_interpolate χ ![x, y] (by decide) hi ![0, -v]
      (by intro i hz; fin_cases i; rfl; exact (hy hz).elim)
    refine ⟨a, ?_⟩
    change vectorPerturbation χ a x - vectorPerturbation χ a y = v
    have hax := ha 0
    have hay := ha 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hax hay
    rw [hax, hay]
    simp

/-- Coefficient variation of two differences detecting a triple point. -/
def tripleVariation (χ : Circle → ℝ) (nodes : Fin 3 → Circle) :
    VectorCoeff →L[ℝ] (Space × Space) :=
  (vectorPerturbationCLM χ (nodes 0) - vectorPerturbationCLM χ (nodes 1)).prod
    (vectorPerturbationCLM χ (nodes 0) - vectorPerturbationCLM χ (nodes 2))

/-- Two unprotected nodes suffice for parameter-only control of a triple test. -/
theorem tripleVariation_surjective_of_two_free (χ : Circle → ℝ) (nodes : Fin 3 → Circle)
    (hi : Injective nodes)
    (hfree : (χ (nodes 1) ≠ 0 ∧ χ (nodes 2) ≠ 0) ∨
      (χ (nodes 0) ≠ 0 ∧ χ (nodes 2) ≠ 0) ∨ (χ (nodes 0) ≠ 0 ∧ χ (nodes 1) ≠ 0)) :
    Surjective (tripleVariation χ nodes) := by
  intro v
  rcases hfree with h12 | h02 | h01
  · obtain ⟨a, ha⟩ := exists_vectorPerturbation_interpolate χ nodes (by decide) hi ![0, -v.1, -v.2]
      (by intro i hz; fin_cases i; rfl; exact (h12.1 hz).elim; exact (h12.2 hz).elim)
    refine ⟨a, ?_⟩
    change (vectorPerturbation χ a (nodes 0) - vectorPerturbation χ a (nodes 1),
      vectorPerturbation χ a (nodes 0) - vectorPerturbation χ a (nodes 2)) = v
    simp [ha]
  · obtain ⟨a, ha⟩ := exists_vectorPerturbation_interpolate χ nodes (by decide) hi ![v.1, 0, v.1 - v.2]
      (by intro i hz; fin_cases i; exact (h02.1 hz).elim; rfl; exact (h02.2 hz).elim)
    refine ⟨a, ?_⟩
    change (vectorPerturbation χ a (nodes 0) - vectorPerturbation χ a (nodes 1),
      vectorPerturbation χ a (nodes 0) - vectorPerturbation χ a (nodes 2)) = v
    simp [ha]
  · obtain ⟨a, ha⟩ := exists_vectorPerturbation_interpolate χ nodes (by decide) hi ![v.2, v.2 - v.1, 0]
      (by intro i hz; fin_cases i; exact (h01.1 hz).elim; exact (h01.2 hz).elim; rfl)
    refine ⟨a, ?_⟩
    change (vectorPerturbation χ a (nodes 0) - vectorPerturbation χ a (nodes 1),
      vectorPerturbation χ a (nodes 0) - vectorPerturbation χ a (nodes 2)) = v
    simp [ha]

/-- The genuinely needed mixed-triple linear algebra: two protected transverse source
branches and one free parameter node together give a surjective total derivative. -/
theorem mixed_triple_surjective
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (D : (P × (Fin 3 → ℝ)) →L[ℝ] (PlanarLift.Plane × PlanarLift.Plane))
    (u v : PlanarLift.Plane) (huv : LinearIndependent ℝ ![u, v])
    (hparam : ∀ w : PlanarLift.Plane, ∃ a : P, D (a, 0) = (0, w))
    (hfirst : D (0, ![1, 0, 0]) = (u, u))
    (hsecond : D (0, ![0, 1, 0]) = (-v, 0)) : Surjective D := by
  have hlin := (DiagramStability.pairLinear_injective_iff u v).mpr huv
  have hsurj : Surjective (DiagramStability.pairLinear u v) :=
    LinearMap.injective_iff_surjective.mp hlin
  intro w
  obtain ⟨q, hq⟩ := hsurj w.1
  obtain ⟨a, ha⟩ := hparam (w.2 - q 0 • u)
  refine ⟨(a, ![q 0, q 1, 0]), ?_⟩
  have hdecomp : (a, (![q 0, q 1, 0] : Fin 3 → ℝ)) =
      (a, 0) + q 0 • ((0 : P), (![1, 0, 0] : Fin 3 → ℝ)) +
        q 1 • ((0 : P), (![0, 1, 0] : Fin 3 → ℝ)) := by
    apply Prod.ext
    · simp
    · ext i
      fin_cases i <;> simp
  rw [hdecomp, map_add, map_add, map_smul, map_smul, ha, hfirst, hsecond]
  apply Prod.ext
  · simpa [DiagramStability.pairLinear_apply, sub_eq_add_neg] using hq
  · simp


abbrev Plane := PlanarLift.Plane
abbrev SpatialCurve := Circle → Space

def curve (f : SpatialCurve) (χ : Circle → ℝ) (a : VectorCoeff) (z : Circle) : Space :=
  f z + vectorPerturbation χ a z

def planeCurve (f : SpatialCurve) (χ : Circle → ℝ) (a : VectorCoeff) (z : Circle) : Plane :=
  PlanarLift.projection (curve f χ a z)

theorem curve_contMDiff (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) :
    ContMDiff (𝓘(ℝ, VectorCoeff).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun p : VectorCoeff × Circle => curve f χ p.1 p.2) :=
  (hf.comp contMDiff_snd).add (vectorPerturbation_contMDiff χ hχ)

def full (f : SpatialCurve) (χ : Circle → ℝ) (p : VectorCoeff × ℝ) : Plane :=
  planeCurve f χ p.1 (Circle.exp p.2)

theorem full_contDiff (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) :
    ContDiff ℝ ∞ (full f χ) := by
  have hh := PlanarLift.projection.contMDiff.comp (curve_contMDiff f χ hf hχ)
  exact (hh.comp ((ContinuousLinearMap.fst ℝ VectorCoeff ℝ).contMDiff.prodMk
    (contMDiff_circleExp.comp (ContinuousLinearMap.snd ℝ VectorCoeff ℝ).contMDiff))).contDiff

def velocity (f : SpatialCurve) (χ : Circle → ℝ) (p : VectorCoeff × ℝ) : Plane :=
  fderiv ℝ (full f χ) p (0, 1)

theorem velocity_contDiff (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) :
    ContDiff ℝ ∞ (velocity f χ) :=
  ((full_contDiff f χ hf hχ).fderiv_right (by simp)).clm_apply contDiff_const

theorem hasDerivAt_planeCurve_exp (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (a : VectorCoeff) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => planeCurve f χ a (Circle.exp s)) (velocity f χ (a, θ)) θ :=
  ((full_contDiff f χ hf hχ).differentiable (by simp) (a, θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ a).prodMk (hasDerivAt_id θ))

private theorem vectorPerturbation_exp_deriv (χ : Circle → ℝ)
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) (a : VectorCoeff) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => vectorPerturbation χ a (Circle.exp s))
      (vectorAngularCLM χ (Circle.exp θ) a) θ := by
  have hlocal : HasDerivAt (fun s : ℝ => vectorPerturbation χ a (Circle.exp θ * Circle.exp s))
      (vectorAngularCLM χ (Circle.exp θ) a) (θ - θ) := by
    simpa using hasDerivAt_vectorPerturbation χ hχ a (Circle.exp θ)
  have hi : HasDerivAt (fun s : ℝ => s - θ) 1 θ := by simpa using (hasDerivAt_id θ).sub_const θ
  have hh := hlocal.scomp (h := fun s : ℝ => s - θ) θ hi
  convert! hh using 1
  · funext s
    dsimp only [Function.comp_def]
    rw [← Circle.exp_add]
    congr 2
    ring
  · simp

/-- The weighted angular velocity is affine in coefficients, with its actual cutoff derivative included. -/
theorem velocity_eq (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (a : VectorCoeff) (θ : ℝ) :
    velocity f χ (a, θ) = angularTangent (fun z => PlanarLift.projection (f z)) (Circle.exp θ) +
      PlanarLift.projection (vectorAngularCLM χ (Circle.exp θ) a) := by
  have hb : HasDerivAt (fun s : ℝ => PlanarLift.projection (f (Circle.exp s)))
      (angularTangent (fun z => PlanarLift.projection (f z)) (Circle.exp θ)) θ := by
    simpa only [one_mul, Function.comp_def] using DiagramStability.shifted_angular_hasDerivAt
      (PlanarLift.projection.contMDiff.comp hf) 1 θ
  have hh := hb.add (PlanarLift.projection.hasFDerivAt.comp_hasDerivAt θ
    (vectorPerturbation_exp_deriv χ hχ a θ))
  apply (hasDerivAt_planeCurve_exp f χ hf hχ a θ).unique
  simpa only [planeCurve, curve, map_add, Function.comp_def, Pi.add_apply] using! hh

def pairTest (f : SpatialCurve) (χ : Circle → ℝ) (p : VectorCoeff × (ℝ × ℝ)) : Plane :=
  planeCurve f χ p.1 (Circle.exp p.2.1) - planeCurve f χ p.1 (Circle.exp p.2.2)

def tripleTest (f : SpatialCurve) (χ : Circle → ℝ) (p : VectorCoeff × (Fin 3 → ℝ)) : Plane × Plane :=
  (planeCurve f χ p.1 (Circle.exp (p.2 0)) - planeCurve f χ p.1 (Circle.exp (p.2 1)),
    planeCurve f χ p.1 (Circle.exp (p.2 0)) - planeCurve f χ p.1 (Circle.exp (p.2 2)))

theorem pairTest_contDiff (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) :
    ContDiff ℝ ∞ (pairTest f χ) :=
  ((full_contDiff f χ hf hχ).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
    ((full_contDiff f χ hf hχ).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))

theorem tripleTest_contDiff (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) :
    ContDiff ℝ ∞ (tripleTest f χ) := by
  have hn (i : Fin 3) : ContDiff ℝ ∞
      (fun p : VectorCoeff × (Fin 3 → ℝ) => planeCurve f χ p.1 (Circle.exp (p.2 i))) :=
    (full_contDiff f χ hf hχ).comp
      (contDiff_fst.prodMk ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  exact ((hn 0).sub (hn 1)).prodMk ((hn 0).sub (hn 2))

/-- Actual geometric good behavior is required only on the protected zero set. -/
structure ProtectedGood (f : SpatialCurve) (χ : Circle → ℝ) : Prop where
  regular : ∀ z, χ z = 0 → angularTangent (fun w => PlanarLift.projection (f w)) z ≠ 0
  transverse : ∀ x y, x ≠ y → χ x = 0 → χ y = 0 →
    PlanarLift.projection (f x) = PlanarLift.projection (f y) →
    LinearIndependent ℝ ![angularTangent (fun w => PlanarLift.projection (f w)) x,
      angularTangent (fun w => PlanarLift.projection (f w)) y]
  noTriple : ∀ x y z, χ x = 0 → χ y = 0 → χ z = 0 →
    PlanarLift.projection (f x) = PlanarLift.projection (f y) →
    PlanarLift.projection (f x) = PlanarLift.projection (f z) → x = y ∨ x = z ∨ y = z


private theorem projection_surjective : Surjective PlanarLift.projection := by
  intro y
  refine ⟨![y 0, y 1, 0], ?_⟩
  ext i
  fin_cases i <;> rfl

def projectionPair : (Space × Space) →L[ℝ] (Plane × Plane) :=
  PlanarLift.projection.prodMap PlanarLift.projection

private theorem projectionPair_surjective : Surjective projectionPair := by
  intro y
  obtain ⟨x, hx⟩ := projection_surjective y.1
  obtain ⟨z, hz⟩ := projection_surjective y.2
  exact ⟨(x, z), Prod.ext hx hz⟩

private theorem affine_parameter_hasFDerivAt
    {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : VectorCoeff × X → Y) (x : X) (b : Y) (L : VectorCoeff →L[ℝ] Y)
    (hform : ∀ a, F (a, x) = b + L a) (a : VectorCoeff) :
    HasFDerivAt (fun q => F (q, x)) L a := by
  have hd : HasFDerivAt (fun q : VectorCoeff => b + L q) L a := by
    simpa only [Pi.add_apply, zero_add] using! (hasFDerivAt_const b a).add L.hasFDerivAt
  simpa only [← hform] using hd

theorem velocity_parameter_surjective (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (a : VectorCoeff) (θ : ℝ) (hz : χ (Circle.exp θ) ≠ 0) :
    Surjective (fderiv ℝ (fun q => velocity f χ (q, θ)) a) := by
  rw [(affine_parameter_hasFDerivAt (velocity f χ) θ _
    (PlanarLift.projection.comp (vectorAngularCLM χ (Circle.exp θ)))
    (fun q => velocity_eq f χ hf hχ q θ) a).fderiv]
  exact projection_surjective.comp (vectorAngularCLM_surjective χ (Circle.exp θ) hz)

theorem pairTest_parameter_hasFDerivAt (f : SpatialCurve) (χ : Circle → ℝ)
    (a : VectorCoeff) (x : ℝ × ℝ) :
    HasFDerivAt (fun q => pairTest f χ (q, x))
      (PlanarLift.projection.comp (pairVariation χ (Circle.exp x.1) (Circle.exp x.2))) a := by
  apply affine_parameter_hasFDerivAt _ x
    (PlanarLift.projection (f (Circle.exp x.1) - f (Circle.exp x.2)))
  intro q
  simp only [pairTest, planeCurve, curve, pairVariation, ContinuousLinearMap.comp_apply,
    _root_.sub_apply, vectorPerturbationCLM_apply, map_sub, map_add]
  abel

theorem tripleTest_parameter_hasFDerivAt (f : SpatialCurve) (χ : Circle → ℝ)
    (a : VectorCoeff) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun q => tripleTest f χ (q, x))
      (projectionPair.comp (tripleVariation χ (fun i => Circle.exp (x i)))) a := by
  apply affine_parameter_hasFDerivAt _ x
    (PlanarLift.projection (f (Circle.exp (x 0)) - f (Circle.exp (x 1))),
      PlanarLift.projection (f (Circle.exp (x 0)) - f (Circle.exp (x 2))))
  intro q
  apply Prod.ext <;>
    simp only [tripleTest, planeCurve, curve, tripleVariation, projectionPair,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      ContinuousLinearMap.prod_apply, _root_.sub_apply, vectorPerturbationCLM_apply,
      map_sub, map_add, Prod.fst_add, Prod.snd_add] <;> abel

/-- The actual differential of a planar pair in its two angle parameters. -/
def pairSourceLinear (u v : Plane) : (ℝ × ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

private theorem pairSourceLinear_surjective (u v : Plane) (h : LinearIndependent ℝ ![u, v]) :
    Surjective (pairSourceLinear u v) := by
  have hs : Surjective (DiagramStability.pairLinear u v) :=
    LinearMap.injective_iff_surjective.mp ((DiagramStability.pairLinear_injective_iff u v).mpr h)
  intro y
  obtain ⟨q, hq⟩ := hs y
  exact ⟨(q 0, q 1), hq⟩

theorem pairTest_source_hasFDerivAt (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (a : VectorCoeff) (x : ℝ × ℝ) :
    HasFDerivAt (fun y => pairTest f χ (a, y))
      (pairSourceLinear (velocity f χ (a, x.1)) (velocity f χ (a, x.2))) x := by
  have h0 := (hasDerivAt_planeCurve_exp f χ hf hχ a x.1).hasFDerivAt.comp x hasFDerivAt_fst
  have h1 := (hasDerivAt_planeCurve_exp f χ hf hχ a x.2).hasFDerivAt.comp x hasFDerivAt_snd
  convert! h0.sub h1 using 1

/-- The actual differential of a planar triple in its three angle parameters. -/
def tripleSourceLinear (v : Fin 3 → Plane) : (Fin 3 → ℝ) →L[ℝ] (Plane × Plane) :=
  (((ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (v 0)) -
      (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (v 1)).prod
    (((ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (v 0)) -
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (v 2))

@[simp] theorem tripleSourceLinear_apply (v : Fin 3 → Plane) (x : Fin 3 → ℝ) :
    tripleSourceLinear v x = (x 0 • v 0 - x 1 • v 1, x 0 • v 0 - x 2 • v 2) := rfl
theorem tripleTest_source_hasFDerivAt (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (a : VectorCoeff) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y => tripleTest f χ (a, y))
      (tripleSourceLinear (fun i => velocity f χ (a, x i))) x := by
  have hd (i : Fin 3) := (hasDerivAt_planeCurve_exp f χ hf hχ a (x i)).hasFDerivAt.comp x
    (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  convert! ((hd 0).sub (hd 1)).prodMk ((hd 0).sub (hd 2)) using 1

private theorem total_surjective_of_parameter_surjective
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : VectorCoeff × X → Y) (hF : ContDiff ℝ ∞ F) (a : VectorCoeff) (x : X)
    (hp : Surjective (fderiv ℝ (fun q => F (q, x)) a)) : Surjective (fderiv ℝ F (a, x)) := by
  have hd := (hF.differentiable (by simp) (a, x)).hasFDerivAt.comp a
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) a x)
  dsimp only [Function.comp_def] at hd
  rw [hd.fderiv] at hp
  intro y
  obtain ⟨v, hv⟩ := hp y
  exact ⟨(v, 0), hv⟩


/-- A free third node supplies arbitrary variation in the second triple equation while
leaving the first two node values zero, including when both are protected. -/
theorem tripleVariation_free_last (χ : Circle → ℝ) (nodes : Fin 3 → Circle)
    (hi : Injective nodes) (hfree : χ (nodes 2) ≠ 0) (v : Space) :
    ∃ a : VectorCoeff, tripleVariation χ nodes a = (0, v) := by
  obtain ⟨a, ha⟩ := exists_vectorPerturbation_interpolate χ nodes (by decide) hi ![0, 0, -v]
    (by intro i hz; fin_cases i; rfl; rfl; exact (hfree hz).elim)
  refine ⟨a, ?_⟩
  change (vectorPerturbation χ a (nodes 0) - vectorPerturbation χ a (nodes 1),
    vectorPerturbation χ a (nodes 0) - vectorPerturbation χ a (nodes 2)) = (0, v)
  simp [ha]

theorem tripleTest_total_surjective (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (hprotected : ProtectedGood f χ) (a : VectorCoeff) (x : Fin 3 → ℝ)
    (hi : Injective (fun i => Circle.exp (x i))) (hfree : χ (Circle.exp (x 2)) ≠ 0)
    (hzero : tripleTest f χ (a, x) = 0) :
    Surjective (fderiv ℝ (tripleTest f χ) (a, x)) := by
  have htotal := tripleTest_contDiff f χ hf hχ
  have hparameter := tripleTest_parameter_hasFDerivAt f χ a x
  by_cases h0 : χ (Circle.exp (x 0)) = 0
  · by_cases h1 : χ (Circle.exp (x 1)) = 0
    · let D := fderiv ℝ (tripleTest f χ) (a, x)
      let u := angularTangent (fun z => PlanarLift.projection (f z)) (Circle.exp (x 0))
      let v := angularTangent (fun z => PlanarLift.projection (f z)) (Circle.exp (x 1))
      have huv : LinearIndependent ℝ ![u, v] := by
        apply hprotected.transverse _ _ (fun he => (by norm_num : (0 : Fin 3) ≠ 1) (hi he)) h0 h1
        apply sub_eq_zero.mp
        simpa [tripleTest, planeCurve, curve, vectorPerturbation, h0, h1] using congrArg Prod.fst hzero
      have hv0 : velocity f χ (a, x 0) = u := by
        rw [velocity_eq f χ hf hχ]
        simp [u, vectorAngularCLM_eq_zero χ h0]
      have hv1 : velocity f χ (a, x 1) = v := by
        rw [velocity_eq f χ hf hχ]
        simp [v, vectorAngularCLM_eq_zero χ h1]
      have hpar : D.comp (ContinuousLinearMap.inl ℝ VectorCoeff (Fin 3 → ℝ)) =
          projectionPair.comp (tripleVariation χ (fun i => Circle.exp (x i))) := by
        have hh : HasFDerivAt (fun q => tripleTest f χ (q, x))
            (D.comp (ContinuousLinearMap.inl ℝ VectorCoeff (Fin 3 → ℝ))) a := by
          simpa only [Function.comp_def] using
            ((htotal.differentiable (by simp) (a, x)).hasFDerivAt.comp a
              (hasFDerivAt_prodMk_left (𝕜 := ℝ) a x))
        exact hh.unique hparameter
      have hsource : D.comp (ContinuousLinearMap.inr ℝ VectorCoeff (Fin 3 → ℝ)) =
          tripleSourceLinear (fun i => velocity f χ (a, x i)) := by
        have hh : HasFDerivAt (fun y => tripleTest f χ (a, y))
            (D.comp (ContinuousLinearMap.inr ℝ VectorCoeff (Fin 3 → ℝ))) x := by
          simpa only [Function.comp_def] using
            ((htotal.differentiable (by simp) (a, x)).hasFDerivAt.comp x
              (hasFDerivAt_prodMk_right (𝕜 := ℝ) a x))
        exact hh.unique (tripleTest_source_hasFDerivAt f χ hf hχ a x)
      apply mixed_triple_surjective D u v huv
      · intro w
        obtain ⟨w', hw'⟩ := projection_surjective w
        obtain ⟨b, hb⟩ := tripleVariation_free_last χ (fun i => Circle.exp (x i)) hi hfree w'
        refine ⟨b, ?_⟩
        have hh := congrArg (fun T : VectorCoeff →L[ℝ] (Plane × Plane) => T b) hpar
        change D (b, 0) = projectionPair (tripleVariation χ (fun i => Circle.exp (x i)) b) at hh
        rw [hb] at hh
        simpa [projectionPair, hw'] using hh
      · have hh := congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] (Plane × Plane) => T ![1, 0, 0]) hsource
        simpa [tripleSourceLinear_apply, hv0] using hh
      · have hh := congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] (Plane × Plane) => T ![0, 1, 0]) hsource
        simpa [tripleSourceLinear_apply, hv1] using hh
    · apply total_surjective_of_parameter_surjective _ htotal a x
      rw [hparameter.fderiv]
      exact projectionPair_surjective.comp (tripleVariation_surjective_of_two_free χ _ hi (Or.inl ⟨h1, hfree⟩))
  · apply total_surjective_of_parameter_surjective _ htotal a x
    rw [hparameter.fderiv]
    exact projectionPair_surjective.comp
      (tripleVariation_surjective_of_two_free χ _ hi (Or.inr (Or.inl ⟨h0, hfree⟩)))

/-- Relative Sard only needs angular regularization off the protected set. -/
def regularDomain (χ : Circle → ℝ) : Set ℝ := {θ | χ (Circle.exp θ) ≠ 0}

def pairDomain (χ : Circle → ℝ) : Set (ℝ × ℝ) :=
  {x | Circle.exp x.1 ≠ Circle.exp x.2 ∧ (χ (Circle.exp x.1) ≠ 0 ∨ χ (Circle.exp x.2) ≠ 0)}

/-- Any triple with a free node can be reordered to put that node last. -/
def tripleDomain (χ : Circle → ℝ) : Set (Fin 3 → ℝ) :=
  {x | Injective (fun i => Circle.exp (x i)) ∧ χ (Circle.exp (x 2)) ≠ 0}

def badParameters {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : VectorCoeff × X → Y) (U : Set X) : Set VectorCoeff :=
  Prod.fst '' {w : VectorCoeff × X | w.2 ∈ U ∧ F w = 0 ∧
    ¬ Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)}

def badUnion (f : SpatialCurve) (χ : Circle → ℝ) : Set VectorCoeff :=
  badParameters (velocity f χ) (regularDomain χ) ∪
    (badParameters (pairTest f χ) (pairDomain χ) ∪ badParameters (tripleTest f χ) (tripleDomain χ))

/-- The exceptional relative parameters are genuinely Haar-null, including mixed triples
of two protected transverse branches and one unprotected branch. -/
theorem badUnion_null (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (hprotected : ProtectedGood f χ) : (addHaar : Measure VectorCoeff) (badUnion f χ) = 0 := by
  apply measure_union_null
  · apply addHaar_bad_parameters_eq_zero (ν := (addHaar : Measure VectorCoeff))
      (velocity_contDiff f χ hf hχ)
    intro w hw hz
    exact total_surjective_of_parameter_surjective _ (velocity_contDiff f χ hf hχ) w.1 w.2
      (velocity_parameter_surjective f χ hf hχ w.1 w.2 hw)
  · apply measure_union_null
    · apply addHaar_bad_parameters_eq_zero (ν := (addHaar : Measure VectorCoeff))
        (pairTest_contDiff f χ hf hχ)
      intro w hw hz
      apply total_surjective_of_parameter_surjective _ (pairTest_contDiff f χ hf hχ) w.1 w.2
      rw [(pairTest_parameter_hasFDerivAt f χ w.1 w.2).fderiv]
      exact projection_surjective.comp (pairVariation_surjective χ hw.1 hw.2)
    · apply addHaar_bad_parameters_eq_zero (ν := (addHaar : Measure VectorCoeff))
        (tripleTest_contDiff f χ hf hχ)
      intro w hw hz
      exact tripleTest_total_surjective f χ hf hχ hprotected w.1 w.2 hw.1 hw.2 hz


/-- The actual full planar genericity conclusions for a weighted perturbation. -/
def GoodPlane (f : SpatialCurve) (χ : Circle → ℝ) (a : VectorCoeff) : Prop :=
  (∀ θ, velocity f χ (a, θ) ≠ 0) ∧
  (∀ x : ℝ × ℝ, Circle.exp x.1 ≠ Circle.exp x.2 → pairTest f χ (a, x) = 0 →
    Surjective (fderiv ℝ (fun y => pairTest f χ (a, y)) x)) ∧
  (∀ x : Fin 3 → ℝ, Injective (fun i => Circle.exp (x i)) → tripleTest f χ (a, x) ≠ 0)

private theorem not_surjective_of_finrank_lt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (h : Module.finrank ℝ X < Module.finrank ℝ Y) (L : X →L[ℝ] Y) : ¬ Surjective L := by
  intro hs
  exact (not_le_of_gt h) (LinearMap.finrank_le_finrank_of_surjective (f := L.toLinearMap) hs)

/-- Outside the proved null set, protected local geometry and remote Sard conclusions combine
to give actual planar regularity, transverse double points and no triple point globally. -/
theorem goodPlane_of_not_badUnion (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (hprotected : ProtectedGood f χ) {a : VectorCoeff} (ha : a ∉ badUnion f χ) :
    GoodPlane f χ a := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ hz
    by_cases hfree : χ (Circle.exp θ) = 0
    · apply hprotected.regular (Circle.exp θ) hfree
      simpa [velocity_eq f χ hf hχ a θ, vectorAngularCLM_eq_zero χ hfree] using hz
    · apply ha
      exact Or.inl ⟨(a, θ), ⟨hfree, hz,
        not_surjective_of_finrank_lt (by norm_num [Plane, PlanarLift.Plane]) _⟩, rfl⟩
  · intro x hxy hz
    by_cases h0 : χ (Circle.exp x.1) = 0
    · by_cases h1 : χ (Circle.exp x.2) = 0
      · have huv : LinearIndependent ℝ
            ![angularTangent (fun z => PlanarLift.projection (f z)) (Circle.exp x.1),
              angularTangent (fun z => PlanarLift.projection (f z)) (Circle.exp x.2)] := by
          apply hprotected.transverse _ _ hxy h0 h1
          apply sub_eq_zero.mp
          simpa [pairTest, planeCurve, curve, vectorPerturbation, h0, h1] using hz
        rw [(pairTest_source_hasFDerivAt f χ hf hχ a x).fderiv]
        apply pairSourceLinear_surjective
        simpa [velocity_eq f χ hf hχ, vectorAngularCLM_eq_zero χ h0, vectorAngularCLM_eq_zero χ h1] using huv
      · by_contra hn
        exact ha (Or.inr (Or.inl ⟨(a, x), ⟨⟨hxy, Or.inr h1⟩, hz, hn⟩, rfl⟩))
    · by_contra hn
      exact ha (Or.inr (Or.inl ⟨(a, x), ⟨⟨hxy, Or.inl h0⟩, hz, hn⟩, rfl⟩))
  · intro x hi hz
    have hcommon (i : Fin 3) :
        planeCurve f χ a (Circle.exp (x i)) = planeCurve f χ a (Circle.exp (x 0)) := by
      fin_cases i
      · rfl
      · exact (sub_eq_zero.mp (congrArg Prod.fst hz)).symm
      · exact (sub_eq_zero.mp (congrArg Prod.snd hz)).symm
    by_cases hall : ∀ i : Fin 3, χ (Circle.exp (x i)) = 0
    · have h01 : PlanarLift.projection (f (Circle.exp (x 0))) = PlanarLift.projection (f (Circle.exp (x 1))) := by
        simpa [planeCurve, curve, vectorPerturbation, hall] using (hcommon 1).symm
      have h02 : PlanarLift.projection (f (Circle.exp (x 0))) = PlanarLift.projection (f (Circle.exp (x 2))) := by
        simpa [planeCurve, curve, vectorPerturbation, hall] using (hcommon 2).symm
      rcases hprotected.noTriple _ _ _ (hall 0) (hall 1) (hall 2) h01 h02 with hh | hh | hh
      · have := hi hh
        norm_num at this
      · have := hi hh
        norm_num at this
      · have := hi hh
        norm_num at this
    · obtain ⟨i, hiFree⟩ := not_forall.mp hall
      let σ := Equiv.swap i (2 : Fin 3)
      let y : Fin 3 → ℝ := fun j => x (σ j)
      have hy : Injective (fun j => Circle.exp (y j)) := hi.comp σ.injective
      have hyFree : χ (Circle.exp (y 2)) ≠ 0 := by simpa [y, σ] using hiFree
      have hyZero : tripleTest f χ (a, y) = 0 := by
        apply Prod.ext
        · change planeCurve f χ a (Circle.exp (x (σ 0))) - planeCurve f χ a (Circle.exp (x (σ 1))) = 0
          rw [hcommon (σ 0), hcommon (σ 1), sub_self]
        · change planeCurve f χ a (Circle.exp (x (σ 0))) - planeCurve f χ a (Circle.exp (x (σ 2))) = 0
          rw [hcommon (σ 0), hcommon (σ 2), sub_self]
      apply ha
      exact Or.inr (Or.inr ⟨(a, y), ⟨⟨hy, hyFree⟩, hyZero,
        not_surjective_of_finrank_lt (by norm_num [Plane, PlanarLift.Plane, Module.finrank_prod]) _⟩, rfl⟩)

/-- Good relative parameters are dense because the full exceptional union is Haar-null. -/
theorem dense_goodPlane (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (hprotected : ProtectedGood f χ) : Dense {a : VectorCoeff | GoodPlane f χ a} := by
  have hd : Dense (badUnion f χ)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null (badUnion_null f χ hf hχ hprotected))
  exact hd.mono (fun a ha => goodPlane_of_not_badUnion f χ hf hχ hprotected ha)

theorem planeCurve_contMDiff (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (a : VectorCoeff) : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (planeCurve f χ a) :=
  PlanarLift.projection.contMDiff.comp ((curve_contMDiff f χ hf hχ).comp (contMDiff_const.prodMk contMDiff_id))

/-- Actual angular tangents are the velocities used in the Sard tests. -/
theorem velocity_eq_angularTangent (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (a : VectorCoeff) (θ : ℝ) :
    velocity f χ (a, θ) = angularTangent (planeCurve f χ a) (Circle.exp θ) := by
  apply (hasDerivAt_planeCurve_exp f χ hf hχ a θ).unique
  simpa only [one_mul] using DiagramStability.shifted_angular_hasDerivAt (planeCurve_contMDiff f χ hf hχ a) 1 θ

/-- The relative genericity theorem supplies exactly the actual regular-projection package
used to build a central crossing diagram. -/
theorem goodPlane_regularProjection (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    {a : VectorCoeff} (ha : GoodPlane f χ a) : ProjectionDiagram.Regular (planeCurve f χ a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [← velocity_eq_angularTangent f χ hf hχ a θ]
    exact ha.1 θ
  · apply FiniteDiagramCrossings.angularTangent_transverse (planeCurve_contMDiff f χ hf hχ a)
    intro x hxy hz
    exact ha.2.1 x hxy hz
  · intro x y z hxy hxz
    by_cases h1 : x = y
    · exact Or.inl h1
    by_cases h2 : x = z
    · exact Or.inr (Or.inl h2)
    by_cases h3 : y = z
    · exact Or.inr (Or.inr h3)
    exfalso
    let nodes : Fin 3 → Circle := ![x, y, z]
    have hi : Injective nodes := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [nodes]
    choose θ hθ using fun i => Circle.exp_surjective (nodes i)
    apply ha.2.2 θ (by simpa only [hθ] using hi)
    apply Prod.ext
    · change planeCurve f χ a (Circle.exp (θ 0)) - planeCurve f χ a (Circle.exp (θ 1)) = 0
      rw [hθ 0, hθ 1]
      exact sub_eq_zero.mpr hxy
    · change planeCurve f χ a (Circle.exp (θ 0)) - planeCurve f χ a (Circle.exp (θ 2)) = 0
      rw [hθ 0, hθ 2]
      exact sub_eq_zero.mpr hxz

/-- Arbitrarily small finite coefficients genericize the whole central projection while
preserving the protected event germs exactly. -/
theorem exists_small_regular_projection (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (hprotected : ProtectedGood f χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : VectorCoeff, ‖a‖ < ε ∧ ProjectionDiagram.Regular (planeCurve f χ a) := by
  obtain ⟨a, ha, hasmall⟩ := (dense_goodPlane f χ hf hχ hprotected).exists_dist_lt 0 hε
  exact ⟨a, by simpa using hasmall, goodPlane_regularProjection f χ hf hχ ha⟩


@[simp] theorem curve_zero (f : SpatialCurve) (χ : Circle → ℝ) : curve f χ 0 = f := by
  funext z
  simp [curve, vectorPerturbation, ← vectorEvalCLM_apply]

@[simp] theorem curve_eq_of_cutoff_zero (f : SpatialCurve) (χ : Circle → ℝ)
    (a : VectorCoeff) {z : Circle} (hz : χ z = 0) : curve f χ a z = f z := by
  simp [curve, vectorPerturbation_eq_zero χ a hz]

/-- Protected source germs plus actual compact collision localization prevent any new physical
central collision. No embedding is assumed at the event slice. -/
theorem eventually_same_physical_double_pair (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) f z)
    {p q : Circle} (hpq : p ≠ q) (hp : χ =ᶠ[𝓝 p] (fun _ => 0)) (hq : χ =ᶠ[𝓝 q] (fun _ => 0))
    (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) :
    ∀ᶠ a in 𝓝 (0 : VectorCoeff),
      (∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (curve f χ a) z) ∧
      curve f χ a p = curve f χ a q ∧
      (∀ x y, x ≠ y → curve f χ a x = curve f χ a y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
  obtain ⟨U, hUzero, hU, hpU⟩ := mem_nhds_iff.mp hp
  obtain ⟨V, hVzero, hV, hqV⟩ := mem_nhds_iff.mp hq
  let W := U ∪ V
  have hW : IsOpen W := hU.union hV
  have hWzero : ∀ z ∈ W, χ z = 0 := fun z hz => hz.elim (hUzero ·) (hVzero ·)
  have hpW : p ∈ W := Or.inl hpU
  have hqW : q ∈ W := Or.inr hqV
  have hbase : ∀ x y, x ≠ y → curve f χ 0 x = curve f χ 0 y → (x, y) ∈ W ×ˢ W := by
    intro x y hxy heq
    have heq' : f x = f y := by simpa using heq
    rcases honly x y hxy heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hpW, hqW⟩
    · exact ⟨hqW, hpW⟩
  have hbaseReg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (curve f χ 0) z := by
    simpa using hreg
  have hs := RelativeCrossingStability.eventually_regular_and_collisions_mem
    (curve_contMDiff f χ hf hχ) hbaseReg (hW.prod hW) hbase
  filter_upwards [hs] with a ha
  refine ⟨ha.1, ?_, ?_⟩
  · rw [curve_eq_of_cutoff_zero f χ a hp.eq_of_nhds,
      curve_eq_of_cutoff_zero f χ a hq.eq_of_nhds]
    exact hvalue
  · intro x y hxy heq
    have hxyW := ha.2 x y hxy heq
    apply honly x y hxy
    simpa only [curve_eq_of_cutoff_zero f χ a (hWzero x hxyW.1),
      curve_eq_of_cutoff_zero f χ a (hWzero y hxyW.2)] using heq

/-- Arbitrarily small actual relative coefficients simultaneously genericize the full central
projection and preserve the original unique physical crossing and differential immersion. -/
theorem exists_small_generic_center (f : SpatialCurve) (χ : Circle → ℝ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) f z)
    {p q : Circle} (hpq : p ≠ q) (hp : χ =ᶠ[𝓝 p] (fun _ => 0)) (hq : χ =ᶠ[𝓝 q] (fun _ => 0))
    (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hprotected : ProtectedGood f χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : VectorCoeff, ‖a‖ < ε ∧ ProjectionDiagram.Regular (planeCurve f χ a) ∧
      (∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (curve f χ a) z) ∧
      curve f χ a p = curve f χ a q ∧
      (∀ x y, x ≠ y → curve f χ a x = curve f χ a y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (eventually_same_physical_double_pair f χ hf hχ hreg hpq hp hq hvalue honly)
  obtain ⟨a, ha, hregular⟩ := exists_small_regular_projection f χ hf hχ hprotected (lt_min hε hr)
  have hs := hball (show a ∈ Metric.ball (0 : VectorCoeff) r from by
    simpa using lt_of_lt_of_le ha (min_le_right ε r))
  exact ⟨a, lt_of_lt_of_le ha (min_le_left ε r), hregular, hs.1, hs.2.1, hs.2.2⟩


/-- The shear as a genuine continuous linear equivalence, for exact event-derivative transport. -/
def shearCLE (a b : ℝ) : Space ≃L[ℝ] Space where
  toFun := shearMap a b
  invFun := shearMap (-a) (-b)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [shearMap] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [shearMap] <;> ring
  left_inv x := by
    ext i
    fin_cases i <;> simp [shearMap]
  right_inv x := by
    ext i
    fin_cases i <;> simp [shearMap]
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [shearMap] <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [shearMap] <;> fun_prop

@[simp] theorem shearCLE_apply (a b : ℝ) (x : Space) : shearCLE a b x = shearMap a b x := rfl

@[simp] theorem shearMap_height (a b : ℝ) (x : Space) : shearMap a b x 2 = x 2 := rfl


/-- From the actual central crossing and its transverse projected event tangents, construct
both the protected cutoff and arbitrarily small full genericization preserving the physical event.
No protected-region genericity condition is assumed in this final theorem. -/
theorem exists_small_generic_center_from_transverse_pair (f : SpatialCurve)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) f z)
    {p q : Circle} (hpq : p ≠ q) (hvalue : f p = f q)
    (honly : ∀ x y, x ≠ y → f x = f y → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (htransverse : LinearIndependent ℝ ![angularTangent (fun z => PlanarLift.projection (f z)) p,
      angularTangent (fun z => PlanarLift.projection (f z)) q]) {ε : ℝ} (hε : 0 < ε) :
    ∃ (χ : Circle → ℝ) (a : VectorCoeff), ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ ∧
      (χ =ᶠ[𝓝 p] (fun _ => 0)) ∧ (χ =ᶠ[𝓝 q] (fun _ => 0)) ∧ ‖a‖ < ε ∧
      ProjectionDiagram.Regular (planeCurve f χ a) ∧
      (∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (curve f χ a) z) ∧
      curve f χ a p = curve f χ a q ∧
      (∀ x y, x ≠ y → curve f χ a x = curve f χ a y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
  have hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (fun z => PlanarLift.projection (f z)) :=
    PlanarLift.projection.contMDiff.comp hf
  obtain ⟨χ, hχ, hp, hq, -, -, hregular, hpair, htriple⟩ :=
    ProtectedCrossingArcs.exists_protected_cutoff hγ hpq htransverse
  have hprotected : ProtectedGood f χ := ⟨hregular, hpair, htriple⟩
  obtain ⟨a, ha, hplane, hspace, hval, hcoll⟩ :=
    exists_small_generic_center f χ hf hχ hreg hpq hp hq hvalue honly hprotected hε
  exact ⟨χ, a, hχ, hp, hq, ha, hplane, hspace, hval, hcoll⟩


/-- Coefficient and time jointly parameterize the actual protected movie. -/
def parametricMovie (F : ℝ × Circle → Space) (χ : Circle → ℝ)
    (p : (VectorCoeff × ℝ) × Circle) : Space := movie F χ p.1.1 (p.1.2, p.2)

theorem parametricMovie_contMDiff (F : ℝ × Circle → Space) (χ : Circle → ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) :
    ContMDiff (𝓘(ℝ, VectorCoeff × ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (parametricMovie F χ) := by
  have ha : ContMDiff (𝓘(ℝ, VectorCoeff × ℝ).prod (𝓡 1)) 𝓘(ℝ, VectorCoeff) ∞
      (fun p : (VectorCoeff × ℝ) × Circle => p.1.1) :=
    (ContinuousLinearMap.fst ℝ VectorCoeff ℝ).contMDiff.comp contMDiff_fst
  have ht : ContMDiff (𝓘(ℝ, VectorCoeff × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : (VectorCoeff × ℝ) × Circle => p.1.2) :=
    (ContinuousLinearMap.snd ℝ VectorCoeff ℝ).contMDiff.comp contMDiff_fst
  exact (hF.comp (ht.prodMk contMDiff_snd)).add
    ((vectorPerturbation_contMDiff χ hχ).comp (ha.prodMk contMDiff_snd))

/-- In one common coefficient/time neighborhood, the original embedding slices remain
embeddings: every possible new collision is forced into the unchanged protected germs. -/
theorem eventually_movie_embeddings_off_event (F : ℝ × Circle → Space) (χ : Circle → ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun w => F (0, w)) z)
    {p q : Circle} (hp : χ =ᶠ[𝓝 p] (fun _ => 0)) (hq : χ =ᶠ[𝓝 q] (fun _ => 0))
    (honly : ∀ x y, x ≠ y → F (0, x) = F (0, y) → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hoff : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → Injective (fun z => F (t, z))) :
    ∀ᶠ u in 𝓝 ((0, 0) : VectorCoeff × ℝ), u.2 ≠ 0 →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => movie F χ u.1 (u.2, z)) := by
  obtain ⟨U, hUzero, hU, hpU⟩ := mem_nhds_iff.mp hp
  obtain ⟨V, hVzero, hV, hqV⟩ := mem_nhds_iff.mp hq
  let W := U ∪ V
  have hW : IsOpen W := hU.union hV
  have hWzero : ∀ z ∈ W, χ z = 0 := fun z hz => hz.elim (hUzero ·) (hVzero ·)
  have hpW : p ∈ W := Or.inl hpU
  have hqW : q ∈ W := Or.inr hqV
  have hM := parametricMovie_contMDiff F χ hF hχ
  have hbaseReg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space)
      (fun w => parametricMovie F χ ((0, 0), w)) z := by
    simpa [parametricMovie, movie, vectorPerturbation, ← vectorEvalCLM_apply] using hreg
  have hbase : ∀ x y, x ≠ y →
      parametricMovie F χ ((0, 0), x) = parametricMovie F χ ((0, 0), y) → (x, y) ∈ W ×ˢ W := by
    intro x y hxy heq
    have hh : F (0, x) = F (0, y) := by
      simpa [parametricMovie, movie, vectorPerturbation, ← vectorEvalCLM_apply] using heq
    rcases honly x y hxy hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hpW, hqW⟩
    · exact ⟨hqW, hpW⟩
  have hs := RelativeCrossingStability.eventually_regular_and_collisions_mem hM hbaseReg (hW.prod hW) hbase
  have htime : ∀ᶠ u : VectorCoeff × ℝ in 𝓝 (0, 0), u.2 ∈ Ioo (-1 : ℝ) 1 :=
    continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hs, htime] with u hu htu
  intro hne
  have hi : Injective (fun z => movie F χ u.1 (u.2, z)) := by
    intro x y heq
    by_cases hxy : x = y
    · exact hxy
    have hxyW := hu.2 x y hxy heq
    apply hoff u.2 ⟨htu.1.le, htu.2.le⟩ hne
    simpa only [movie_eq_of_cutoff_zero F χ u.1 (hWzero x hxyW.1),
      movie_eq_of_cutoff_zero F χ u.1 (hWzero y hxyW.2)] using heq
  have hslice : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => movie F χ u.1 (u.2, z)) :=
    hM.comp (contMDiff_const.prodMk contMDiff_id)
  exact ⟨circle_isImmersion_of_isDiffImmersionAt hslice hu.1,
    (hslice.continuous.isClosedEmbedding hi).isEmbedding⟩

/-- One actual radius controls the whole radial coefficient path at every sufficiently small
nonzero time. This supplies genuine embedding paths from the original to perturbed slices. -/
theorem exists_radius_radial_movie_embeddings (F : ℝ × Circle → Space) (χ : Circle → ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun w => F (0, w)) z)
    {p q : Circle} (hp : χ =ᶠ[𝓝 p] (fun _ => 0)) (hq : χ =ᶠ[𝓝 q] (fun _ => 0))
    (honly : ∀ x y, x ≠ y → F (0, x) = F (0, y) → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hoff : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → Injective (fun z => F (t, z))) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : VectorCoeff, ‖a‖ < r → ∀ t : ℝ, |t| < r → t ≠ 0 →
      ∀ s ∈ Icc (0 : ℝ) 1,
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => movie F χ (s • a) (t, z)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (eventually_movie_embeddings_off_event F χ hF hχ hreg hp hq honly hoff)
  refine ⟨r, hr, ?_⟩
  intro a ha t ht hne s hs
  have hsa : ‖s • a‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg a) hs.2) ha
  have hmem : ((s • a), t) ∈ Metric.ball ((0 : VectorCoeff), (0 : ℝ)) r := by
    change dist ((s • a), t) ((0 : VectorCoeff), (0 : ℝ)) < r
    simpa only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, max_lt_iff] using And.intro hsa ht
  exact hball hmem hne


/-- The actual radial coefficient embedding path extends to an actual S3 ambient motion
between the original and genericized slice, in the fixed canonical chart. -/
theorem exists_sphere_radial_motion (F : ℝ × Circle → Space) (χ : Circle → ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) (a : VectorCoeff) (t : ℝ)
    (hemb : ∀ s ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => movie F χ (s • a) (t, z))) :
    ∃ Ψ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3,
      ∀ z, Ψ.final (SphereChart.embedding (F (t, z))) =
        SphereChart.embedding (movie F χ a (t, z)) := by
  let G : ℝ × Circle → Space := fun p => movie F χ (p.1 • a) (t, p.2)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ G := by
    have ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, VectorCoeff) ∞
        (fun p : ℝ × Circle => p.1 • a) := contMDiff_fst.smul contMDiff_const
    exact (parametricMovie_contMDiff F χ hF hχ).comp
      ((ha.prodMk_space contMDiff_const).prodMk contMDiff_snd)
  obtain ⟨Φ, L, hL, hfix, hmove⟩ := exists_circle_endpoint_diffeotopy G hG hemb
  have hG0 (z : Circle) : G (0, z) = F (t, z) := by
    simp [G, movie, vectorPerturbation, ← vectorEvalCLM_apply]
  have hG1 (z : Circle) : G (1, z) = movie F χ a (t, z) := by simp [G]
  have hmove' (z : Circle) : Φ.final (F (t, z)) = movie F χ a (t, z) := by
    simpa only [hG0, hG1] using hmove z
  refine ⟨chartDiffeotopy SphereChart.northPole Φ L hL hfix, ?_⟩
  intro z
  change chartDiffeotopy SphereChart.northPole Φ L hL hfix
    (1, SphereChart.embeddingAt SphereChart.northPole (F (t, z))) = _
  rw [chartDiffeotopy_apply_embedding]
  change SphereChart.embedding (Φ.final (F (t, z))) = _
  rw [hmove' z]


/-- A source cutoff germ equal to zero preserves the complete original time/source germ at every time. -/
theorem movie_eventuallyEq_of_cutoff_germ (F : ℝ × Circle → Space) (χ : Circle → ℝ)
    (a : VectorCoeff) {z : Circle} (hz : χ =ᶠ[𝓝 z] (fun _ => 0)) (t : ℝ) :
    movie F χ a =ᶠ[𝓝 (t, z)] F := by
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hz] with p hp
  exact movie_eq_of_cutoff_zero F χ a hp

/-- All actual data produced by relative central genericization, including a common radius
for genuine radial embedding paths back to the original nearby nonzero-time slices. -/
structure GenericizedMovieData (F : ℝ × Circle → Space) (p q : Circle) where
  cutoff : Circle → ℝ
  coefficient : VectorCoeff
  radius : ℝ
  cutoff_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ cutoff
  cutoff_first : cutoff =ᶠ[𝓝 p] (fun _ => 0)
  cutoff_second : cutoff =ᶠ[𝓝 q] (fun _ => 0)
  radius_pos : 0 < radius
  coefficient_lt : ‖coefficient‖ < radius
  projection_regular : ProjectionDiagram.Regular (planeCurve (fun z => F (0, z)) cutoff coefficient)
  space_regular : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (curve (fun w => F (0, w)) cutoff coefficient) z
  event_equal : curve (fun z => F (0, z)) cutoff coefficient p = curve (fun z => F (0, z)) cutoff coefficient q
  only_double_pair : ∀ x y, x ≠ y →
    curve (fun z => F (0, z)) cutoff coefficient x = curve (fun z => F (0, z)) cutoff coefficient y →
      (x = p ∧ y = q) ∨ (x = q ∧ y = p)
  radial_embedding : ∀ t : ℝ, |t| < radius → t ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => movie F cutoff (s • coefficient) (t, z))

/-- Construct the full relative genericized center and its actual nearby endpoint motions
from spatial movie data, without assuming any global diagram or protected genericity. -/
theorem exists_movie_genericization (F : ℝ × Circle → Space)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun w => F (0, w)) z)
    {p q : Circle} (hpq : p ≠ q) (hvalue : F (0, p) = F (0, q))
    (honly : ∀ x y, x ≠ y → F (0, x) = F (0, y) → (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hoff : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 → Injective (fun z => F (t, z)))
    (htransverse : LinearIndependent ℝ
      ![angularTangent (fun z => PlanarLift.projection (F (0, z))) p,
        angularTangent (fun z => PlanarLift.projection (F (0, z))) q])
    {ε : ℝ} (hε : 0 < ε) : ∃ d : GenericizedMovieData F p q, ‖d.coefficient‖ < ε := by
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => F (0, z)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (fun z => PlanarLift.projection (F (0, z))) :=
    PlanarLift.projection.contMDiff.comp hf
  obtain ⟨χ, hχ, hp, hq, -, -, hregular, hpair, htriple⟩ :=
    ProtectedCrossingArcs.exists_protected_cutoff hγ hpq htransverse
  have hprotected : ProtectedGood (fun z => F (0, z)) χ := ⟨hregular, hpair, htriple⟩
  obtain ⟨r, hr, hradial⟩ := exists_radius_radial_movie_embeddings F χ hF hχ hreg hp hq honly hoff
  obtain ⟨a, ha, hplane, hspace, hval, hcoll⟩ :=
    exists_small_generic_center (fun z => F (0, z)) χ hf hχ hreg hpq hp hq hvalue honly
      hprotected (lt_min hε hr)
  refine ⟨{
    cutoff := χ
    coefficient := a
    radius := r
    cutoff_smooth := hχ
    cutoff_first := hp
    cutoff_second := hq
    radius_pos := hr
    coefficient_lt := lt_of_lt_of_le ha (min_le_right ε r)
    projection_regular := hplane
    space_regular := hspace
    event_equal := hval
    only_double_pair := hcoll
    radial_embedding := fun t ht hn => hradial a (lt_of_lt_of_le ha (min_le_right ε r)) t ht hn },
    lt_of_lt_of_le ha (min_le_left ε r)⟩

/-- The constructed genericization preserves the original nearby knot through a genuine
canonical-chart S3 ambient diffeotopy at every sufficiently small nonzero time. -/
theorem GenericizedMovieData.sphere_radial_motion {F : ℝ × Circle → Space} {p q : Circle}
    (d : GenericizedMovieData F p q)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    {t : ℝ} (ht : |t| < d.radius) (hne : t ≠ 0) :
    ∃ Ψ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3,
      ∀ z, Ψ.final (SphereChart.embedding (F (t, z))) =
        SphereChart.embedding (movie F d.cutoff d.coefficient (t, z)) :=
  exists_sphere_radial_motion F d.cutoff hF d.cutoff_smooth d.coefficient t (d.radial_embedding t ht hne)

end KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCrossingDiagram



















