import KnotHolonomy.ContractRevision20261109.SourceCollarCoreLimit
import KnotHolonomy.ContractRevision20261109.SourceCollarSupportedCore

/-!
Geometric smooth pullback data select an actual supported tensor.  Its
uniqueness, linearity, every finite L2 jet, and common norm bound are proved.
The smooth pullback datum must ultimately be constructed from the two
actual full collar charts and bundle maps; it is not a new original Input
assumption and no cap instance is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceCollarSmoothTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev LocalMetricCoordinates
open SourceCollarCovariantTransport SourceCollarCoreNorm SourceCollarCoreLimit
open SourceCollarSupportedCore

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

/-- The geometric smooth zero-extension of a supported tensor under the
given actual collar and bundle maps.  No norm or derivative family occurs. -/
def SmoothSupportedPullback : Prop :=
  ∀ T : Tensor (n := 4) (V := W) p, SmoothTensor H T → ZeroOutsideGerms T Q →
    ∃ P : Tensor (n := 4) (V := V) p, SmoothTensor F P ∧ ZeroOutsideGerms P U ∧
      ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
        P x v = L x (T (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j)))

theorem tensor_unique
    (P P' : Tensor (n := 4) (V := V) p) (T : Tensor (n := 4) (V := W) p)
    (hz : ZeroOutsideGerms P U) (hz' : ZeroOutsideGerms P' U)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P x v = L x (T (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (heq' : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P' x v = L x (T (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j)))) : P = P' := by
  funext x
  by_cases hx : x ∈ U
  · ext v
    exact (heq x hx v).trans (heq' x hx v).symm
  · obtain ⟨O,hO,hxO,hPO⟩ := hz x hx
    obtain ⟨O',hO',hxO',hPO'⟩ := hz' x hx
    exact (hPO x hxO).trans (hPO' x hxO').symm

variable (hPullback : SmoothSupportedPullback F H f U Q L p)

def selectedTensor (T : Tensor (n := 4) (V := W) p)
    (hT : SmoothTensor H T) (hz : ZeroOutsideGerms T Q) : Tensor (n := 4) (V := V) p :=
  (hPullback T hT hz).choose

theorem selectedTensor_smooth (T : Tensor (n := 4) (V := W) p)
    (hT : SmoothTensor H T) (hz : ZeroOutsideGerms T Q) :
    SmoothTensor F (selectedTensor F H f U Q L p hPullback T hT hz) :=
  (hPullback T hT hz).choose_spec.1

theorem selectedTensor_zero (T : Tensor (n := 4) (V := W) p)
    (hT : SmoothTensor H T) (hz : ZeroOutsideGerms T Q) :
    ZeroOutsideGerms (selectedTensor F H f U Q L p hPullback T hT hz) U :=
  (hPullback T hT hz).choose_spec.2.1

theorem selectedTensor_value (T : Tensor (n := 4) (V := W) p)
    (hT : SmoothTensor H T) (hz : ZeroOutsideGerms T Q) :
    ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      selectedTensor F H f U Q L p hPullback T hT hz x v =
        L x (T (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))) :=
  (hPullback T hT hz).choose_spec.2.2

variable (g : SmoothMetric (n := 4) M) (h : SmoothMetric (n := 4) N)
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

def selectedCore (T : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (hz : ZeroOutsideGerms T.val Q) : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k :=
  collarCore F H g h b c A B hA hB mu nu f U Q L hU hf hi hmetric hconnection hmeasure G0 hG
    T (selectedTensor F H f U Q L p hPullback T.val T.property.1 hz)
    (selectedTensor_smooth F H f U Q L p hPullback T.val T.property.1 hz)
    (selectedTensor_value F H f U Q L p hPullback T.val T.property.1 hz)
    (selectedTensor_zero F H f U Q L p hPullback T.val T.property.1 hz)

theorem selectedCore_zero (T : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (hz : ZeroOutsideGerms T.val Q) :
    ZeroOutsideGerms (selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k T hz).val U :=
  selectedTensor_zero F H f U Q L p hPullback T.val T.property.1 hz

theorem selectedCore_value (T : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (hz : ZeroOutsideGerms T.val Q) :
    ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      (selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu hU hf hi hmetric
        hconnection hmeasure G0 hG k T hz).val x v =
        L x (T.val (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))) :=
  selectedTensor_value F H f U Q L p hPullback T.val T.property.1 hz

theorem selectedCore_add
    (T0 T1 : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (hz0 : ZeroOutsideGerms T0.val Q) (hz1 : ZeroOutsideGerms T1.val Q) :
    selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu hU hf hi hmetric
      hconnection hmeasure G0 hG k (actualCoreAdd H h B c hB nu p k T0 T1)
      (add_germs H h B c hB nu p k Q T0 T1 hz0 hz1) =
    actualCoreAdd F g A b hA mu p k
      (selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu hU hf hi hmetric
        hconnection hmeasure G0 hG k T0 hz0)
      (selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu hU hf hi hmetric
        hconnection hmeasure G0 hG k T1 hz1) := by
  let P0 := selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu hU hf hi
    hmetric hconnection hmeasure G0 hG k T0 hz0
  let P1 := selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu hU hf hi
    hmetric hconnection hmeasure G0 hG k T1 hz1
  apply Subtype.ext
  apply tensor_unique f U L p _ _ (actualCoreAdd H h B c hB nu p k T0 T1).val
  · exact selectedTensor_zero F H f U Q L p hPullback
      (actualCoreAdd H h B c hB nu p k T0 T1).val
      (actualCoreAdd H h B c hB nu p k T0 T1).property.1
      (add_germs H h B c hB nu p k Q T0 T1 hz0 hz1)
  · exact add_germs F g A b hA mu p k U P0 P1
      (selectedCore_zero F H f U Q L p hPullback g h b c A B hA hB mu nu
        hU hf hi hmetric hconnection hmeasure G0 hG k T0 hz0)
      (selectedCore_zero F H f U Q L p hPullback g h b c A B hA hB mu nu
        hU hf hi hmetric hconnection hmeasure G0 hG k T1 hz1)
  · exact selectedTensor_value F H f U Q L p hPullback
      (actualCoreAdd H h B c hB nu p k T0 T1).val
      (actualCoreAdd H h B c hB nu p k T0 T1).property.1
      (add_germs H h B c hB nu p k Q T0 T1 hz0 hz1)
  · intro x hx v
    change P0.val x v+P1.val x v=L x (T0.val (f x) _+T1.val (f x) _)
    rw [selectedCore_value F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k T0 hz0 x hx,
      selectedCore_value F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k T1 hz1 x hx,map_add]

theorem selectedCore_smul (a : ℝ)
    (T : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (hz : ZeroOutsideGerms T.val Q) :
    selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu hU hf hi hmetric
      hconnection hmeasure G0 hG k (actualCoreSmul H h B c hB nu p k a T)
      (smul_germs H h B c hB nu p k Q a T hz) =
    actualCoreSmul F g A b hA mu p k a
      (selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu hU hf hi hmetric
        hconnection hmeasure G0 hG k T hz) := by
  let P := selectedCore F H f U Q L p hPullback g h b c A B hA hB mu nu hU hf hi
    hmetric hconnection hmeasure G0 hG k T hz
  apply Subtype.ext
  apply tensor_unique f U L p _ _ (actualCoreSmul H h B c hB nu p k a T).val
  · exact selectedTensor_zero F H f U Q L p hPullback
      (actualCoreSmul H h B c hB nu p k a T).val
      (actualCoreSmul H h B c hB nu p k a T).property.1
      (smul_germs H h B c hB nu p k Q a T hz)
  · exact smul_germs F g A b hA mu p k U a P
      (selectedCore_zero F H f U Q L p hPullback g h b c A B hA hB mu nu
        hU hf hi hmetric hconnection hmeasure G0 hG k T hz)
  · exact selectedTensor_value F H f U Q L p hPullback
      (actualCoreSmul H h B c hB nu p k a T).val
      (actualCoreSmul H h B c hB nu p k a T).property.1
      (smul_germs H h B c hB nu p k Q a T hz)
  · intro x hx v
    change a • P.val x v=L x (a • T.val (f x) _)
    rw [selectedCore_value F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k T hz x hx,map_smul]

end KnotHolonomy.ContractRevision20261109.SourceCollarSmoothTransport
