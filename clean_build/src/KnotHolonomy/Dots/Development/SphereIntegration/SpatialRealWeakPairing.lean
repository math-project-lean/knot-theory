import KnotHolonomy.Dots.Development.EuclideanDirac.DistributionProductRule

/-! Actual real physical weak pairings and their genuine L2/Schwartz integrability. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv InnerProductSpace
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian EuclideanDirac

theorem spatialRealSchwartz_integrable (psi : 𝓢(Spatial, ℝ))
    (U : Lp RealForm 2 (volume : Measure Spatial)) :
    Integrable (fun x => psi x • U x) :=
  memLp_one_iff_integrable.mp ((psi.memLp 2 volume).smul (Lp.memLp U))

/-- The physical real embedding commutes with the actual L2 distribution pairing on real tests. -/
theorem spatialRealEmbedding_distribution_apply (psi : 𝓢(Spatial, ℝ))
    (U : Lp RealForm 2 (volume : Measure Spatial)) :
    (realEmbedding.toContinuousLinearMap.compLp U : 𝓢'(Spatial, ComplexForm)) (realSchwartz psi) =
      realEmbedding (∫ x : Spatial, psi x • U x) := by
  rw [Lp.toTemperedDistribution_apply]
  change (∫ x : Spatial, (realSchwartz psi) x • (realEmbedding.toContinuousLinearMap.compLp U) x) =
    realEmbedding.toContinuousLinearMap (∫ x : Spatial, psi x • U x)
  rw [← realEmbedding.toContinuousLinearMap.integral_comp_comm (spatialRealSchwartz_integrable psi U)]
  apply integral_congr_ae
  filter_upwards [realEmbedding.toContinuousLinearMap.coeFn_compLp U] with x hx
  rw [hx, map_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (psi x) (realEmbedding (U x))).symm

/-- The positive physical weak sign is the actual skew-Clifford sign. -/
theorem spatialRealClifford_pairing (a : Fin 3 → ℝ) (u v : RealForm) :
    ⟪u, ∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (a j • v)⟫_ℝ =
      -⟪v, ∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (a j • u)⟫_ℝ := by
  rw [inner_sum, inner_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, real_inner_smul_right, real_inner_smul_right]
  have h := clifford_skew (EuclideanSpace.basisFun (Fin 3) ℝ j) u v
  rw [real_inner_comm] at h
  change a j * ⟪u, cliffordVector (EuclideanSpace.basisFun (Fin 3) ℝ j) v⟫_ℝ = _
  simp only [clifford_apply]
  rw [h]
  ring

/-- Every scalar/vector weak pairing determines the genuine vector-valued integral identity. -/
theorem spatialRealWeakPairing_vector (psi : 𝓢(Spatial, ℝ))
    (U G : Lp RealForm 2 (volume : Measure Spatial))
    (hweak : ∀ v : RealForm,
      (∫ x : Spatial, ⟪G x, psi x • v⟫_ℝ) =
      ∫ x : Spatial, ⟪U x, ∑ j : Fin 3,
        clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
          ((fderiv ℝ psi x (EuclideanSpace.basisFun (Fin 3) ℝ j)) • v)⟫_ℝ) :
    (∫ x : Spatial, psi x • G x) =
      -∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (∫ x : Spatial, (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} psi : 𝓢(Spatial, ℝ)) x • U x) := by
  let d (j : Fin 3) := (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} psi : 𝓢(Spatial, ℝ))
  have hi (j : Fin 3) : Integrable (fun x : Spatial =>
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (d j x • U x)) :=
    (clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)).integrable_comp
      (spatialRealSchwartz_integrable (d j) U)
  have hs : Integrable (fun x : Spatial => ∑ j : Fin 3,
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (d j x • U x)) :=
    integrable_finsetSum _ (fun j _ => hi j)
  have he : (∫ x : Spatial, ∑ j : Fin 3,
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (d j x • U x)) =
      ∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (∫ x : Spatial, d j x • U x) := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    apply Finset.sum_congr rfl
    intro j _
    exact (clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)).integral_comp_comm
      (spatialRealSchwartz_integrable (d j) U)
  rw [← he]
  apply ext_inner_left ℝ
  intro v
  rw [← integral_inner (spatialRealSchwartz_integrable psi G) v, inner_neg_right,
    ← integral_inner hs v, ← integral_neg]
  calc
    _ = ∫ x : Spatial, ⟪G x, psi x • v⟫_ℝ := by
      congr 1
      funext x
      simp only [real_inner_smul_right, real_inner_smul_left, real_inner_comm]
    _ = _ := hweak v
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      simpa only [d, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
        spatialRealClifford_pairing
          (fun j => fderiv ℝ psi x (EuclideanSpace.basisFun (Fin 3) ℝ j)) (U x) v

end KnotHolonomy.Dots.Development.SphereIntegration
