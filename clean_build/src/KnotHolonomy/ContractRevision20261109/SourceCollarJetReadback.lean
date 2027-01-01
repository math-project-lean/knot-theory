import KnotHolonomy.ContractRevision20261109.SourceCollarCompletion
import KnotHolonomy.ContractRevision20261109.SourceCollarCoefficientTransport
import KnotHolonomy.ContractRevision20261109.SourceCrossMeasureLimit
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
Every finite jet of the completed supported transport is the literal actual
pullback of the corresponding input jet, in the two actual metric frames.
A common subsequence is chosen only inside the proof. The conclusion holds
for the same completed element and its canonical Lp representatives.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceCollarJetReadback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev LocalMetricCoordinates
open SourceCollarCovariantTransport SourceCollarCoreNorm SourceCollarCoreLimit
open SourceCollarSupportedCore SourceCollarSmoothTransport SourceCollarCompletion
open SourcePointTensorCoefficients SourceCollarCoefficientTransport SourceCrossMeasureLimit

section CoreConvergence
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (mu : Measure M) (p k : ℕ)

theorem coreJet_coefficient_tendsto
    (a : ℕ → SmoothFiniteNormCore F g A b mu (fun _ => 1) p k)
    (v : JetL2 (n := n) (r := r) mu p k)
    (h : Tendsto (fun i => jetLpMap F g A b mu (fun _ => 1) p k (a i))
      atTop (𝓝 v)) (j : Fin (k+1)) :
    Tendsto (fun i => eLpNorm
      (weightedJet F g A b (fun _ => 1) (a i).val j.val - (v j : M → _)) 2 mu)
      atTop (𝓝 0) := by
  have hj := ((PiLp.continuous_apply 2 _ j).tendsto v).comp h
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun i => jetLpMap F g A b mu (fun _ => 1) p k (a i) j) (v j)).mp hj
  apply hl.congr
  intro i
  apply eLpNorm_congr_ae
  exact ((a i).property.2 j).coeFn_toLp.sub Filter.EventuallyEq.rfl
end CoreConvergence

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

include hA hB hU hf hi hmetric hconnection in
theorem smoothJet_coefficient_pullback
    (P : Tensor (n := 4) (V := V) p) (T : Tensor (n := 4) (V := W) p)
    (hP : SmoothTensor F P) (hT : SmoothTensor H T)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P x v = L x (T (f x) (fun l => mfderiv (𝓡 4) (𝓡 4) f x (v l))))
    (j : ℕ) (x : M) (hx : x∈U) :
    weightedJet F g A b (fun _ => 1) P j x =
      coefficientPullback F H g h b c x (f x) (tensorRank p j)
        (mfderiv (𝓡 4) (𝓡 4) f x)
        (L x).toContinuousLinearEquiv.toContinuousLinearMap
        (weightedJet H h B c (fun _ => 1) T j (f x)) := by
  let JP := (nativeSmoothTensorJet F b g A hA P hP j).val
  let JT := (nativeSmoothTensorJet H c h B hB T hT j).val
  have ht : JP x = pointPullback x (f x) (tensorRank p j)
      (mfderiv (𝓡 4) (𝓡 4) f x)
      (L x).toContinuousLinearEquiv.toContinuousLinearMap (JT (f x)) := by
    ext v
    exact smoothTensorJet_pullback F H g h A B f U
      (fun x => (L x).toContinuousLinearEquiv.toContinuousLinearMap)
      hU hf hi hmetric hconnection b c hA hB P T hP hT heq j x hx v
  have hc := (coefficients_pullback_iff F H g h b c x (f x) (tensorRank p j)
    (mfderiv (𝓡 4) (𝓡 4) f x)
    (L x).toContinuousLinearEquiv.toContinuousLinearMap (JP x) (JT (f x))).mpr ht
  rw [pointCoefficients_weightedTensor_one,pointCoefficients_weightedTensor_one] at hc
  rw [weightedJet_eq_nativeSmoothTensorJet F g A b hA (fun _ => 1) P hP j,
    weightedJet_eq_nativeSmoothTensorJet H h B c hB (fun _ => 1) T hT j]
  exact hc

theorem supportedTransportMap_coefficient (u : XN) (j : Fin (k+1)) :
    ∀ᵐ x ∂mu.restrict U,
      (supportedTransportMap F H f U Q L p hPullback g h b c A B hA hB mu nu
        hU hf hi hmetric hconnection hmeasure G0 hG k u).val j x =
      coefficientPullback F H g h b c x (f x) (tensorRank p j.val)
        (mfderiv (𝓡 4) (𝓡 4) f x)
        (L x).toContinuousLinearEquiv.toContinuousLinearMap (u.val j (f x)) := by
  obtain ⟨T,hz,ht⟩ := supported_core_sequence H h B c hB nu p k Q u
  have hw := transportCompletion_sequence F H f U Q L p hPullback g h b c A B hA hB
    mu nu hU hf hi hmetric hconnection hmeasure G0 hG k u T hz ht
  have htj := coreJet_coefficient_tendsto H h B c nu p k T u.val ht j
  have hwj := coreJet_coefficient_tendsto F g A b mu p k
    (fun i => trCore (T i) (hz i)) _ hw j
  apply continuous_pullback_of_L2_limits mu nu f U Q hmeasure.quasiMeasurePreserving
    (fun x => coefficientPullback F H g h b c x (f x) (tensorRank p j.val)
      (mfderiv (𝓡 4) (𝓡 4) f x) (L x).toContinuousLinearEquiv.toContinuousLinearMap)
    (fun x => (coefficientPullback F H g h b c x (f x) (tensorRank p j.val)
      (mfderiv (𝓡 4) (𝓡 4) f x) (L x).toContinuousLinearEquiv.toContinuousLinearMap).continuous)
    (fun i => weightedJet H h B c (fun _ => 1) (T i).val j.val)
    (fun i => weightedJet F g A b (fun _ => 1) (trCore (T i) (hz i)).val j.val)
    (u.val j) _ htj hwj
  intro i
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  exact smoothJet_coefficient_pullback F H f U L p g h b c A B hA hB hU hf hi
    hmetric hconnection (trCore (T i) (hz i)).val (T i).val
    (trCore (T i) (hz i)).property.1 (T i).property.1
    (selectedCore_value F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (T i) (hz i)) j.val x hx

theorem supportedTransportMap_all_coefficients (u : XN) :
    ∀ᵐ x ∂mu.restrict U, ∀ j : Fin (k+1),
      (supportedTransportMap F H f U Q L p hPullback g h b c A B hA hB mu nu
        hU hf hi hmetric hconnection hmeasure G0 hG k u).val j x =
      coefficientPullback F H g h b c x (f x) (tensorRank p j.val)
        (mfderiv (𝓡 4) (𝓡 4) f x)
        (L x).toContinuousLinearEquiv.toContinuousLinearMap (u.val j (f x)) :=
  ae_all_iff.mpr (fun j => supportedTransportMap_coefficient F H f U Q L p hPullback
    g h b c A B hA hB mu nu hU hf hi hmetric hconnection hmeasure G0 hG k u j)

theorem supportedTransportMap_zero_outside (u : XN) (j : Fin (k+1)) :
    ∀ᵐ x ∂mu, x∉U →
      (supportedTransportMap F H f U Q L p hPullback g h b c A B hA hB mu nu
        hU hf hi hmetric hconnection hmeasure G0 hG k u).val j x = 0 := by
  obtain ⟨T,hz,ht⟩ := supported_core_sequence H h B c hB nu p k Q u
  have hw := transportCompletion_sequence F H f U Q L p hPullback g h b c A B hA hB
    mu nu hU hf hi hmetric hconnection hmeasure G0 hG k u T hz ht
  have hwj := coreJet_coefficient_tendsto F g A b mu p k
    (fun i => trCore (T i) (hz i)) _ hw j
  apply zero_outside_of_L2_limit mu U
    (fun i => weightedJet F g A b (fun _ => 1) (trCore (T i) (hz i)).val j.val) _ hwj
  intro i
  apply Eventually.of_forall
  intro x hx
  exact originalJet_zero_outside F g b A hA (trCore (T i) (hz i)).val
    (trCore (T i) (hz i)).property.1 U
    (selectedCore_zero F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (T i) (hz i)) j.val x hx

end KnotHolonomy.ContractRevision20261109.SourceCollarJetReadback
