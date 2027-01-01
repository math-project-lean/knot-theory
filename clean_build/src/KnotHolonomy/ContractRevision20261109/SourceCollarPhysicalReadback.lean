import KnotHolonomy.ContractRevision20261109.SourceCollarJetReadback

/-!
Literal rough tensor readback of the completed geometric collar transport.
Every physical representative is covered. The original unweighted jet map
is unchanged. With two given nonzero physical weights its readback contains
the exact weight ratio; only an explicitly verified matching removes it.
No cap metric/gauge/weight matching is claimed here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceCollarPhysicalReadback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev LocalMetricCoordinates
open SourceCollarCovariantTransport SourceCollarCoreNorm SourceCollarCoreLimit
open SourceCollarSupportedCore SourceCollarSmoothTransport SourceCollarCompletion
open SourcePointTensorCoefficients SourceCollarCoefficientTransport SourceCollarJetReadback

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]
  [SecondCountableTopology M] [SecondCountableTopology N] [T2Space M] [T2Space N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  (F H : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)]
  [∀ y, InnerProductSpace ℝ (W y)]
  [TopologicalSpace (TotalSpace H W)] [FiberBundle H W] [VectorBundle ℝ H W]
  [ContMDiffVectorBundle ∞ H W (𝓡 4)]
  (f : M → N) (U : Set M) (Q : Set N)
  (L : ∀ x, W (f x) ≃ₗᵢ[ℝ] V x) (p : ℕ)
  (hPullback : SmoothSupportedPullback F H f U Q L p)
  (g : SmoothMetric (n := 4) M) (h : SmoothMetric (n := 4) N)
  {r s : ℕ} (b : Module.Basis (Fin r) ℝ F) (c : Module.Basis (Fin s) ℝ H)
  (A : CovariantDerivative (𝓡 4) F V) (B : CovariantDerivative (𝓡 4) H W)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hB : CovariantDerivative.ContMDiffCovariantDerivative B ∞)
  (mu : Measure M) (nu : Measure N)
  (hU : IsOpen U) (hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U)
  (hi : ∀ x ∈ U, (mfderiv (𝓡 4) (𝓡 4) f x).IsInvertible)
  (hmetric : ∀ x ∈ U, ∀ v w, g.tensor x v w =
    h.tensor (f x) (mfderiv (𝓡 4) (𝓡 4) f x v)
      (mfderiv (𝓡 4) (𝓡 4) f x w))
  (hconnection : ConnectionPreservingOn F H A B f U
    (fun x => (L x).toContinuousLinearEquiv.toContinuousLinearMap))
  (hmeasure : MeasurePreserving f (mu.restrict U) (nu.restrict Q))
  (G0 : Matrix (Fin r) (Fin r) ℝ)
  (hG : ∀ a x (hx : x ∈ nativeTensorChartBase (n := 4) F (V := V) a),
    basisFiberGram (fixedFiberBasis F b a x hx) = G0)
  (k : ℕ)

local notation "CoreM" => SmoothFiniteNormCore F g A b mu (fun _ => 1) p k
local notation "CoreN" => SmoothFiniteNormCore H h B c nu (fun _ => 1) p k
local notation "JM" => jetLpMap F g A b mu (fun _ => 1) p k
local notation "JN" => jetLpMap H h B c nu (fun _ => 1) p k
local notation "XM" => SupportedJetModule F g A b hA mu p k U
local notation "XN" => SupportedJetModule H h B c hB nu p k Q
local notation "trCore" => selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu
  hU hf hi hmetric hconnection hmeasure G0 hG k

local notation "tr" => supportedTransportMap F H f U Q L p hPullback g h b c A B hA hB
  mu nu hU hf hi hmetric hconnection hmeasure G0 hG k

/-- The actual pullback, extended by zero outside the receiving collar. -/
def roughPullback (a : Tensor (n := 4) (V := W) p) : Tensor (n := 4) (V := V) p := by
  classical
  exact fun x => if x∈U then
    pointPullback x (f x) p (mfderiv (𝓡 4) (𝓡 4) f x)
      (L x).toContinuousLinearEquiv.toContinuousLinearMap (a (f x)) else 0

theorem roughPullback_of_mem (a : Tensor (n := 4) (V := W) p) (x : M) (hx : x∈U) :
    roughPullback f U L p a x =
      pointPullback x (f x) p (mfderiv (𝓡 4) (𝓡 4) f x)
        (L x).toContinuousLinearEquiv.toContinuousLinearMap (a (f x)) := by
  simp only [roughPullback,if_pos hx]

theorem roughPullback_of_not_mem (a : Tensor (n := 4) (V := W) p) (x : M) (hx : x∉U) :
    roughPullback f U L p a x = 0 := by
  simp only [roughPullback,if_neg hx]

/-- Any actual unweighted input representative gives the same output
representative in the original receiving coefficient system. -/
theorem supportedTransportMap_physical (u : XN)
    (a : Tensor (n := 4) (V := W) p)
    (ha : ∀ᵐ y ∂nu, pointCoefficients H h c y p (a y) = u.val 0 y) :
    ∀ᵐ x ∂mu, pointCoefficients F g b x p (roughPullback f U L p a x) =
      (tr u).val 0 x := by
  have hc := supportedTransportMap_coefficient F H f U Q L p hPullback
    g h b c A B hA hB mu nu hU hf hi hmetric hconnection hmeasure G0 hG k u 0
  have hp := hmeasure.quasiMeasurePreserving.ae (ae_restrict_of_ae ha)
  have hc' := (ae_restrict_iff' hU.measurableSet).mp hc
  have hp' := (ae_restrict_iff' hU.measurableSet).mp hp
  have hz := supportedTransportMap_zero_outside F H f U Q L p hPullback
    g h b c A B hA hB mu nu hU hf hi hmetric hconnection hmeasure G0 hG k u 0
  filter_upwards [hc',hp',hz] with x hcx hpx hzx
  by_cases hx : x∈U
  · rw [roughPullback_of_mem f U L p a x hx]
    rw [← coefficientPullback_coefficients F H g h b c x (f x) p
      (mfderiv (𝓡 4) (𝓡 4) f x) (L x).toContinuousLinearEquiv.toContinuousLinearMap]
    rw [hpx hx]
    exact (hcx hx).symm
  · rw [roughPullback_of_not_mem f U L p a x hx,hzx hx]
    exact (pointCoefficientsLinear F g b x p).map_zero

/-- The exact output physical tensor for two given weights. In particular
this is not the uncorrected physical pullback unless the weights match. -/
def weightedRoughPullback (weightM : M → ℝ) (weightN : N → ℝ)
    (a : Tensor (n := 4) (V := W) p) : Tensor (n := 4) (V := V) p :=
  fun x => weightM x • roughPullback f U L p (fun y => (weightN y)⁻¹ • a y) x

theorem supportedTransportMap_weighted_physical
    (weightM : M → ℝ) (weightN : N → ℝ)
    (hweightN : ∀ᵐ y ∂nu, weightN y≠0) (u : XN)
    (a : Tensor (n := 4) (V := W) p)
    (ha : ∀ᵐ y ∂nu, pointCoefficients H h c y p (a y) = weightN y • u.val 0 y) :
    ∀ᵐ x ∂mu,
      pointCoefficients F g b x p (weightedRoughPullback f U L p weightM weightN a x) =
        weightM x • (tr u).val 0 x := by
  have hau : ∀ᵐ y ∂nu,
      pointCoefficients H h c y p ((weightN y)⁻¹ • a y) = u.val 0 y := by
    filter_upwards [ha,hweightN] with y hay hny
    rw [pointCoefficients_smul,hay,smul_smul,inv_mul_cancel₀ hny,one_smul]
  have hu := supportedTransportMap_physical F H f U Q L p hPullback
    g h b c A B hA hB mu nu hU hf hi hmetric hconnection hmeasure G0 hG k
    u (fun y => (weightN y)⁻¹ • a y) hau
  filter_upwards [hu] with x hx
  change pointCoefficients F g b x p
    (weightM x • roughPullback f U L p (fun y => (weightN y)⁻¹ • a y) x) = _
  rw [pointCoefficients_smul,hx]

theorem weightedRoughPullback_eq_of_matching
    (weightM : M → ℝ) (weightN : N → ℝ)
    (hweightN : ∀ x∈U, weightN (f x)≠0)
    (hmatch : ∀ x∈U, weightM x=weightN (f x))
    (a : Tensor (n := 4) (V := W) p) :
    weightedRoughPullback f U L p weightM weightN a = roughPullback f U L p a := by
  funext x
  change weightM x • roughPullback f U L p (fun y => (weightN y)⁻¹ • a y) x = _
  by_cases hx : x∈U
  · rw [roughPullback_of_mem f U L p _ x hx,roughPullback_of_mem f U L p a x hx]
    change weightM x • (pointPullbackLinear x (f x) p
      (mfderiv (𝓡 4) (𝓡 4) f x) (L x).toContinuousLinearEquiv.toContinuousLinearMap)
      ((weightN (f x))⁻¹ • a (f x)) = _
    rw [map_smul,hmatch x hx,smul_smul,mul_inv_cancel₀ (hweightN x hx),one_smul]
    rfl
  · rw [roughPullback_of_not_mem f U L p _ x hx,
      roughPullback_of_not_mem f U L p a x hx,smul_zero]

/-- Exact matched-weight readback, conditional only on the actual geometric
weight matching; this premise is not a new assumption of modified03.06. -/
theorem supportedTransportMap_matching_weight_physical
    (weightM : M → ℝ) (weightN : N → ℝ)
    (hweightN : ∀ y,weightN y≠0) (hmatch : ∀ x∈U,weightM x=weightN (f x))
    (u : XN) (a : Tensor (n := 4) (V := W) p)
    (ha : ∀ᵐ y ∂nu,pointCoefficients H h c y p (a y)=weightN y • u.val 0 y) :
    ∀ᵐ x ∂mu,pointCoefficients F g b x p (roughPullback f U L p a x)=
      weightM x • (tr u).val 0 x := by
  have hh := supportedTransportMap_weighted_physical F H f U Q L p hPullback
    g h b c A B hA hB mu nu hU hf hi hmetric hconnection hmeasure G0 hG k
    weightM weightN (Eventually.of_forall hweightN) u a ha
  rw [weightedRoughPullback_eq_of_matching f U L p weightM weightN
    (fun x _ => hweightN (f x)) hmatch a] at hh
  exact hh

end KnotHolonomy.ContractRevision20261109.SourceCollarPhysicalReadback
