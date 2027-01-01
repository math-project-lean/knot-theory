import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01FullCapDeckContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapCyclicCover
open SourceCapFullDiskTransition SourceActualCapPositiveDeck SourceFiniteFourier
open SourceNativeAngleCoverDeck SourceActualCapNativeCoverTransition
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualFullCapNegativeDeck (n : ℕ) : CapFilledCarrier x d n → CapFilledCarrier x d n :=
  Sum.map (capPositiveDeck x d n).symm id

theorem actualFullCapNegative_positive (n : ℕ) (e : CapFilledCarrier x d n) :
    actualFullCapNegativeDeck x d n (capFilledPositiveDeck x d n e)=e := by
  cases e with
  | inl a => exact congrArg Sum.inl ((capPositiveDeck x d n).symm_apply_apply a)
  | inr p => rfl

theorem actualFullCapPositive_negative (n : ℕ) (e : CapFilledCarrier x d n) :
    capFilledPositiveDeck x d n (actualFullCapNegativeDeck x d n e)=e := by
  cases e with
  | inl a => exact congrArg Sum.inl ((capPositiveDeck x d n).apply_symm_apply a)
  | inr p => rfl

theorem actualPositiveRoot_inverse_norm (n : ℕ) : ‖(deckRoot n)⁻¹‖=1 := by
  rw [norm_inv,positiveDeckRoot_norm,inv_one]

def actualNativeFullNegativeRotation (n : ℕ) (r : ℝ) :=
  nativeFullDiskRotation (deckRoot n)⁻¹ (actualPositiveRoot_inverse_norm n) r

theorem actualNativeFullNegativeRotation_continuous (n : ℕ) (r : ℝ) :
    Continuous (actualNativeFullNegativeRotation n r) :=
  (Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_const.mul (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      continuous_subtype_val))).subtype_mk _

theorem actualNativeFullPositive_negative (n : ℕ) (r : ℝ) (v : ball (0:E2) r) :
    nativeFullDiskPositiveDeck n r (actualNativeFullNegativeRotation n r v)=v := by
  apply Subtype.ext
  have hn : deckRoot n≠0 := by
    intro h
    have hh := positiveDeckRoot_norm n
    rw [h,norm_zero] at hh
    exact zero_ne_one hh
  exact nativeNormalRotation_inverse_right _ hn v.val

theorem actualFullCapNegativeDeck_chart (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (q : CapFullChartDomain x d p) :
    actualFullCapNegativeDeck x d n (capFullChartMap x d n p q)=
      capFullChartMap x d n p
        (q.1,actualNativeFullNegativeRotation n (capLocalNativeRadius x d) q.2) := by
  apply (Function.LeftInverse.injective (actualFullCapNegative_positive x d n))
  rw [actualFullCapPositive_negative,capFilledPositiveDeck_chart x d n hn,
    actualNativeFullPositive_negative]

theorem actualFullCapNegativeDeck_continuous (n : ℕ) (hn : 0<n) :
    Continuous (actualFullCapNegativeDeck x d n) := by
  apply (continuous_from_capFilled_iff x d n _).mpr
  constructor
  · exact (capCoverInclusion_continuous x d n).comp (capPositiveDeck x d n).symm.continuous
  · intro p
    have he : actualFullCapNegativeDeck x d n ∘ capFullChartMap x d n p =
        capFullChartMap x d n p ∘ (fun q : CapFullChartDomain x d p =>
          (q.1,actualNativeFullNegativeRotation n (capLocalNativeRadius x d) q.2)) :=
      funext (actualFullCapNegativeDeck_chart x d n hn p)
    rw [he]
    exact (capFullChartMap_continuous x d n p).comp
      (continuous_fst.prodMk ((actualNativeFullNegativeRotation_continuous n
        (capLocalNativeRadius x d)).comp continuous_snd))

def actualFullCapPositiveDeckHomeomorph (n : ℕ) (hn : 0<n) :
    CapFilledCarrier x d n ≃ₜ CapFilledCarrier x d n where
  toFun := capFilledPositiveDeck x d n
  invFun := actualFullCapNegativeDeck x d n
  left_inv := actualFullCapNegative_positive x d n
  right_inv := actualFullCapPositive_negative x d n
  continuous_toFun := actualFullCapPositiveDeck_continuous x d n hn
  continuous_invFun := actualFullCapNegativeDeck_continuous x d n hn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualFullCapNegativeDeck_chart
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualFullCapPositiveDeckHomeomorph
