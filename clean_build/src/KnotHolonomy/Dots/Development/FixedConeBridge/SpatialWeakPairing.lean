import KnotHolonomy.Dots.Development.EuclideanDirac.DistributionProductRule

/-! From the actual real compact-test equation for the physical spatial Dirac
matrix to its localized tempered-distribution equation. This is a Euclidean
bridge; native maximal-domain admission is supplied by NativeArclengthWeak.
It does not assert essential self-adjointness or an all-real common cone domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv InnerProductSpace ContDiff
namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

abbrev RealSpatialL2 := Lp RealForm 2 (volume : Measure Spatial)

/-- The literal real compact-test weak equation, with the original physical
positive-divergence principal matrix and ordinary Cartesian volume. -/
def SpatialWeakPairing (Ω : Set Spatial) (U G : RealSpatialL2) : Prop :=
  ∀ (phi : Spatial → RealForm), ContDiff ℝ ∞ phi → HasCompactSupport phi →
    tsupport phi ⊆ Ω →
    (∫ v, ⟪G v, phi v⟫_ℝ) =
    ∫ v, ⟪U v, ∑ j : Fin 3,
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (fderiv ℝ phi v (EuclideanSpace.basisFun (Fin 3) ℝ j))⟫_ℝ

/-- The actual coefficient isometry, applied to the genuine L² class. -/
def complexifyRealL2 : RealSpatialL2 →L[ℝ] SpatialL2 :=
  realEmbedding.toContinuousLinearMap.compLpL 2 volume

@[simp] theorem complexifyRealL2_ae (U : RealSpatialL2) :
    complexifyRealL2 U =ᵐ[volume] fun x => realEmbedding (U x) :=
  realEmbedding.toContinuousLinearMap.coeFn_compLpL U

private theorem real_pairing_flip (w u : RealForm) (a : Fin 3 → ℝ) :
    ⟪u, ∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (a j • w)⟫_ℝ =
    ⟪w, -(∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) (a j • u))⟫_ℝ := by
  simp only [map_smul, inner_sum, real_inner_smul_right, inner_neg_right]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h := clifford_skew (EuclideanSpace.basisFun (Fin 3) ℝ j) u w
  rw [real_inner_comm] at h
  simp only [clifford_apply]
  rw [h]
  ring

private theorem real_integral_inner (w : RealForm) {F : Spatial → RealForm}
    (hF : Integrable F) :
    (∫ x, ⟪w, F x⟫_ℝ) = ⟪w, ∫ x, F x⟫_ℝ :=
  (innerSL ℝ w).integral_comp_comm hF

private theorem real_integral_inner_neg (w : RealForm) {F : Spatial → RealForm}
    (hF : Integrable F) :
    (∫ x, ⟪w, -(F x)⟫_ℝ) = ⟪w, -(∫ x, F x)⟫_ℝ := by
  simpa only [Pi.neg_apply, integral_neg] using! (real_integral_inner w hF.neg)

private theorem clifford_integral (xi : Spatial) {F : Spatial → RealForm}
    (hF : Integrable F) :
    (∫ x, clifford xi (F x)) = clifford xi (∫ x, F x) :=
  (clifford xi).integral_comp_comm hF

/-- Keep the Bochner interchange generic, before instantiating Schwartz and Lp coercions. -/
private theorem sum_clm_integral
    (C : Fin 3 → RealForm →L[ℝ] RealForm)
    (F : Fin 3 → Spatial → RealForm) (hF : ∀ j, Integrable (F j)) :
    (∫ x, ∑ j : Fin 3, C j (F j x)) =
      ∑ j : Fin 3, C j (∫ x, F j x) :=
  (integral_finsetSum Finset.univ (fun j _ => (C j).integrable_comp (hF j))).trans
    (Finset.sum_congr rfl (fun j _ => (C j).integral_comp_comm (hF j)))

/-- A real compact scalar test yields a vector-valued weak identity.
All Bochner integrability comes from the actual L² fields and Schwartz tests. -/
theorem real_scalar_weak_identity (Ω : Set Spatial) (U G : RealSpatialL2)
    (hw : SpatialWeakPairing Ω U G) (f : 𝓢(Spatial, ℝ))
    (hc : HasCompactSupport (f : Spatial → ℝ)) (hs : tsupport f ⊆ Ω) :
    (∫ x, f x • G x) =
      -(∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
        (∫ x, (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} f) x • U x)) := by
  let e : Fin 3 → Spatial := EuclideanSpace.basisFun (Fin 3) ℝ
  let d : Fin 3 → 𝓢(Spatial, ℝ) := fun j => ∂_{e j} f
  let C : Fin 3 → RealForm →L[ℝ] RealForm := fun j => clifford (e j)
  let F : Fin 3 → Spatial → RealForm := fun j x => d j x • U x
  let S : Spatial → RealForm := fun x => f x • G x
  let Q : Spatial → RealForm := fun x => ∑ j : Fin 3, C j (F j x)
  let R : RealForm := ∑ j : Fin 3, C j (∫ x, F j x)
  change (∫ x, S x) = -R
  have hi : Integrable S :=
    memLp_one_iff_integrable.mp ((f.memLp 2 volume).smul (Lp.memLp G))
  have hj (j : Fin 3) : Integrable (F j) :=
    memLp_one_iff_integrable.mp (((d j).memLp 2 volume).smul (Lp.memLp U))
  have hC (j : Fin 3) : Integrable (fun x => C j (F j x)) :=
    (C j).integrable_comp (hj j)
  have hsum : Integrable Q := integrable_finsetSum _ (fun j _ => hC j)
  have hsumInt : (∫ x, Q x) = R := by
    simpa only [] using! (sum_clm_integral C F hj)
  apply ext_inner_left ℝ
  intro w
  let phi : Spatial → RealForm := fun x => f x • w
  have htest := hw phi (by dsimp [phi]; fun_prop) hc.smul_right
    ((tsupport_smul_subset_left f (fun _ => w)).trans hs)
  have hd (x : Spatial) (j : Fin 3) :
      fderiv ℝ phi x (e j) = d j x • w := by
    change fderiv ℝ (fun y => f y • w) x (e j) = d j x • w
    rw [fderiv_smul_const f.differentiableAt]
    rfl
  have hleft : (∫ x, ⟪G x, phi x⟫_ℝ) = ⟪w, ∫ x, S x⟫_ℝ := by
    calc
      _ = ∫ x, ⟪w, S x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [] with x
        change ⟪G x, f x • w⟫_ℝ = ⟪w, f x • G x⟫_ℝ
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
      _ = _ := real_integral_inner w hi
  have hflip : (∫ x, ⟪U x, ∑ j : Fin 3, C j (fderiv ℝ phi x (e j))⟫_ℝ) =
      ∫ x, ⟪w, -(Q x)⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [hd]
    exact real_pairing_flip w (U x) (fun j => d j x)
  have hpost : (∫ x, ⟪w, -(Q x)⟫_ℝ) = ⟪w, -(∫ x, Q x)⟫_ℝ := by
    simpa only [] using! (real_integral_inner_neg w (F := Q) hsum)
  have hout : ⟪w, -(∫ x, Q x)⟫_ℝ = ⟪w, -R⟫_ℝ := by
    simpa only [] using! (congrArg (fun z : RealForm => ⟪w,-z⟫_ℝ) hsumInt)
  exact hleft.symm.trans (htest.trans (hflip.trans (hpost.trans hout)))

end KnotHolonomy.Dots.Development.FixedConeBridge
