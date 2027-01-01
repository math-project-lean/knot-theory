import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14UniformODE

/- Actual original B binding of the fixed-interval smooth endpoint. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance uniformReverseFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance uniformReverseFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance uniformReverseFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance uniformReverseFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem native_basis_norm_le (k : Fin 4) : ‖EuclideanSpace.basisFun (Fin 4) ℝ k‖ ≤ nativeClockSize := by
  have h := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    norm_nonneg (EuclideanSpace.basisFun (Fin 4) ℝ i)) (Finset.mem_univ k)
  unfold nativeClockSize
  linarith

theorem coordinatePath_dist_le (z b : Model 4) (k : Fin 4) {δ t : ℝ}
    (hδ : 0 ≤ δ) (hb : dist b z ≤ δ*nativeClockSize) (ht : |t| ≤ δ) :
    dist (coordinatePath b k t) z ≤ 2*δ*nativeClockSize := by
  have hpath : dist (coordinatePath b k t) b = |t| * ‖EuclideanSpace.basisFun (Fin 4) ℝ k‖ := by
    simp only [coordinatePath,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have hm := mul_le_mul ht (native_basis_norm_le k) (norm_nonneg _) hδ
  have htri := dist_triangle (coordinatePath b k t) b z
  rw [hpath] at htri
  nlinarith

theorem uniformEndpoint_reverse (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1) (k : Fin 4)
    (hK : Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k)
    (hM : ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    (b : Model 4) (hb : dist b z ≤ δ*nativeClockSize) (t : ℝ) (ht : |t| ≤ δ) :
    (scaledEndpoint S hS p k (coordinatePath b k t,-t)).comp (scaledEndpoint S hS p k (b,t)) =
        ContinuousLinearMap.id ℝ AdjointModel ∧
    (scaledEndpoint S hS p k (b,t)).comp (scaledEndpoint S hS p k (coordinatePath b k t,-t)) =
        ContinuousLinearMap.id ℝ AdjointModel := by
  have hb2 : dist b z ≤ 2*δ*nativeClockSize := by nlinarith [mul_nonneg hδ.le nativeClockSize_pos.le]
  have htd : |t| < 2*δ := by linarith
  have htI : t ∈ Ioo (-2*δ) (2*δ) := by
    have hh := abs_lt.mp htd
    exact ⟨by linarith [hh.1],hh.2⟩
  have hF := uniformEndpoint_ODE S hS p z M hr hδ hgeo hPic hVol k hK hM b hb2
  let Q : AdjointModel ≃L[ℝ] AdjointModel :=
    (LinearEquiv.ofBijective (scaledEndpoint S hS p k (b,t)).toLinearMap (hF t htI).2.2).toContinuousLinearEquiv
  have hQt : Q.toContinuousLinearMap = scaledEndpoint S hS p k (b,t) := by
    apply ContinuousLinearMap.ext; intro v; rfl
  have hb' := coordinatePath_dist_le z b k hδ.le hb ht
  have htneg : |-t| ≤ 2*δ := by rw [abs_neg]; linarith
  have hbt := uniformStage_parameter_mem z (coordinatePath b k t) hr hδ hgeo hb' htneg
  have hsmall : ‖scaledCoefficientProfile S hS p k (coordinatePath b k t,-t)‖ < 1 :=
    (uniformScaledProfile_bound S hS p z hr M k hK hM hbt).trans_lt
      ((mul_le_mul_of_nonneg_right htneg M.property).trans_lt hVol)
  have hI : Icc (0:ℝ) 1 ⊆ Ioo (-1:ℝ) 2 := by intro s hs; constructor <;> linarith [hs.1,hs.2]
  have hbox := uniformScaledBox_domain S p z hr k hK
  have hf : ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun u => scaledEndpoint S hS p k (b,u))
        (coordinateOperator S hS p k (b,t+(-t)*s)
          (scaledEndpoint S hS p k (b,t+(-t)*s))) (t+(-t)*s) := by
    intro s hs
    have ha : |t+(-t)*s| ≤ |t| := by
      rw [show t+(-t)*s = t*(1-s) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (mul_le_mul_of_nonneg_left (show 1-s ≤ 1 by linarith [hs.1]) (abs_nonneg t)).trans_eq (mul_one _)
    have hu := abs_lt.mp (ha.trans_lt htd)
    exact (hF (t+(-t)*s) ⟨by linarith [hu.1],hu.2⟩).2.1
  have hrev := reverseEndpoint_eq_inverse_of_actual_curve S hS p k hI hbox b t hbt hsmall
    (fun u => scaledEndpoint S hS p k (b,u)) (scaledEndpoint_zero S hS p k b) Q hQt hf
  rw [hrev,←hQt]
  constructor
  · apply ContinuousLinearMap.ext; intro v; exact Q.symm_apply_apply v
  · apply ContinuousLinearMap.ext; intro v; exact Q.apply_symm_apply v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinatePath_dist_le
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformEndpoint_reverse
