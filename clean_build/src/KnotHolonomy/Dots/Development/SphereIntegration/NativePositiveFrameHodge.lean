import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeOne
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Positive orthonormal frame independence of the actual native Hodge rows. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold
open scoped Manifold ContDiff Matrix
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Nonzero actual volume proves that the three native vectors span the genuine tangent space. -/
def nativePositiveFrameBasis (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (e : Fin 3 → TangentSpace (𝓡 3) p) (he : patchedConeVolumeForm K nu z₀ p e = 1) :
    Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p) :=
  basisOfLinearIndependentOfCardEqFinrank (by
    by_contra hd
    have hz := (patchedConeVolumeForm K nu z₀ p).toAlternatingMap.map_linearDependent e hd
    change patchedConeVolumeForm K nu z₀ p e = 0 at hz
    rw [he] at hz
    exact one_ne_zero hz) (by
      change Fintype.card (Fin 3) = finrank ℝ (EuclideanSpace ℝ (Fin 3))
      simp)

@[simp] theorem nativePositiveFrameBasis_apply (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (e : Fin 3 → TangentSpace (𝓡 3) p)
    (he : patchedConeVolumeForm K nu z₀ p e = 1) (i : Fin 3) :
    nativePositiveFrameBasis K nu z₀ p e he i = e i := by
  simp [nativePositiveFrameBasis]

/-- Positive cyclic cross products in any genuine cone-orthonormal, volume-one native basis. -/
theorem patchedConeCross_positiveBasis (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p))
    (horth : ∀ i j, patchedConeInner K nu p (e i) (e j) = if i = j then 1 else 0)
    (hvol : patchedConeVolumeForm K nu z₀ p e = 1) (i : Fin 3) :
    patchedConeCross K nu z₀ p (e (coneHodgeFirst i)) (e (coneHodgeSecond i)) = e i := by
  have heq : (patchedConeVolumeForm K nu z₀ p).toAlternatingMap = e.det := by
    have hv : (patchedConeVolumeForm K nu z₀ p).toAlternatingMap e = 1 := hvol
    simpa only [hv, one_smul] using (patchedConeVolumeForm K nu z₀ p).toAlternatingMap.eq_smul_basis_det e
  have hpair (j : Fin 3) :
      patchedConeInner K nu p
        (patchedConeCross K nu z₀ p (e (coneHodgeFirst i)) (e (coneHodgeSecond i))) (e j) =
      patchedConeInner K nu p (e i) (e j) := by
    rw [patchedConeCross_pairing K hnu, horth]
    change (patchedConeVolumeForm K nu z₀ p).toAlternatingMap
      ![e (coneHodgeFirst i), e (coneHodgeSecond i), e j] = _
    rw [heq, Basis.det_apply, Matrix.det_fin_three]
    fin_cases i <;> fin_cases j <;> simp [Basis.toMatrix_apply, coneHodgeFirst, coneHodgeSecond]
  apply patchedConeFlat_injective K hnu z₀ p
  ext u
  rw [← e.sum_repr u]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [patchedConeFlat_apply, patchedConeFlat_apply, hpair]

/-- The actual native star evaluates in positive cyclic rows in every positive orthonormal basis. -/
theorem patchedConeHodgeTwo_positiveBasis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (p : Complement K)
    (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p))
    (horth : ∀ i j, patchedConeInner K nu p (e i) (e j) = if i = j then 1 else 0)
    (hvol : patchedConeVolumeForm K nu z₀ p e = 1)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (hW : ∀ u, W u u = 0) (i : Fin 3) :
    patchedConeHodgeTwo K nu z₀ p W (e i) = W (e (coneHodgeFirst i)) (e (coneHodgeSecond i)) := by
  rw [← patchedConeCross_positiveBasis K hnu z₀ p e horth hvol i,
    patchedConeHodgeTwo_cross K hnu z₀ p W hW]

end KnotHolonomy.Dots.Development.SphereIntegration
