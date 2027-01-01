import KnotHolonomy.ContractRevision20261109.SourceCollarSmoothTransport

/-!
Bounded local transport on the literal supported smooth-core jet closures.
Every bound and every limit is derived from the fixed geometric data and
actual physical tensor pullback.  The geometric smooth-pullback premise is
still to be instantiated for the cap.  These complement smooth-core closures
are not silently identified with the full-axis original orbifold domains.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceCollarCompletion
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev LocalMetricCoordinates
open SourceCollarCovariantTransport SourceCollarCoreNorm SourceCollarCoreLimit
open SourceCollarSupportedCore SourceCollarSmoothTransport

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

theorem transportSequence_limit (u : XN) (T : ℕ → CoreN)
    (hz : ∀ i,ZeroOutsideGerms (T i).val Q)
    (ht : Tendsto (fun i => JN (T i)) atTop (𝓝 u.val)) :
    ∃ w : XM, Tendsto (fun i => JM (trCore (T i) (hz i))) atTop (𝓝 w.val) ∧ ‖w‖ ≤ ‖u‖ := by
  let P := fun i => selectedTensor F H f U Q L p hPullback (T i).val (T i).property.1 (hz i)
  obtain ⟨v,hv,hn⟩ := collarSmoothSequence_limit F H g h b c A B hA hB mu nu f U Q L
    hU hf hi hmetric hconnection hmeasure G0 hG p k T P
    (fun i => selectedTensor_smooth F H f U Q L p hPullback _ _ _)
    (fun i => selectedTensor_value F H f U Q L p hPullback (T i).val (T i).property.1 (hz i))
    (fun i => selectedTensor_zero F H f U Q L p hPullback _ _ _) u.val ht
  have hm : v.val ∈ supportedJetSubmodule F g A b hA mu p k U := by
    apply isClosed_closure.mem_of_tendsto hv
    apply Eventually.of_forall
    intro i
    apply subset_closure
    exact ⟨trCore (T i) (hz i),selectedCore_zero F H f U Q L p hPullback g h b c A B
      hA hB mu nu hU hf hi hmetric hconnection hmeasure G0 hG k (T i) (hz i),rfl⟩
  exact ⟨⟨v.val,hm⟩,hv,hn⟩

theorem transportSequence_same_limit (u : XN) (w w' : XM)
    (T T' : ℕ → CoreN)
    (hz : ∀ i,ZeroOutsideGerms (T i).val Q) (hz' : ∀ i,ZeroOutsideGerms (T' i).val Q)
    (ht : Tendsto (fun i => JN (T i)) atTop (𝓝 u.val))
    (ht' : Tendsto (fun i => JN (T' i)) atTop (𝓝 u.val))
    (hw : Tendsto (fun i => JM (trCore (T i) (hz i))) atTop (𝓝 w.val))
    (hw' : Tendsto (fun i => JM (trCore (T' i) (hz' i))) atTop (𝓝 w'.val)) : w = w' := by
  apply Subtype.ext
  exact collarCoreSequence_same_limit F H g h b c A B hA hB mu nu f U Q L
    hU hf hi hmetric hconnection hmeasure G0 hG p k
    (fun i => trCore (T i) (hz i)) (fun i => trCore (T' i) (hz' i)) T T'
    (fun i => selectedCore_value F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (T i) (hz i))
    (fun i => selectedCore_value F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (T' i) (hz' i))
    (fun i => selectedCore_zero F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (T i) (hz i))
    (fun i => selectedCore_zero F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (T' i) (hz' i))
    u.val w.val w'.val ht ht' hw hw'

theorem transportCompletion_exists (u : XN) :
    ∃ w : XM, (∀ (T : ℕ → CoreN) (hz : ∀ i,ZeroOutsideGerms (T i).val Q),
      Tendsto (fun i => JN (T i)) atTop (𝓝 u.val) →
      Tendsto (fun i => JM (trCore (T i) (hz i))) atTop (𝓝 w.val)) ∧ ‖w‖ ≤ ‖u‖ := by
  obtain ⟨T,hz,ht⟩ := supported_core_sequence H h B c hB nu p k Q u
  obtain ⟨w,hw,hn⟩ := transportSequence_limit F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k u T hz ht
  refine ⟨w,?_,hn⟩
  intro S hS hs
  obtain ⟨w',hw',_⟩ := transportSequence_limit F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k u S hS hs
  have he := transportSequence_same_limit F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k u w' w S T hS hz hs ht hw' hw
  rwa [he] at hw'

def transportCompletion (u : XN) : XM :=
  (transportCompletion_exists F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k u).choose

theorem transportCompletion_sequence (u : XN) (T : ℕ → CoreN)
    (hz : ∀ i,ZeroOutsideGerms (T i).val Q)
    (ht : Tendsto (fun i => JN (T i)) atTop (𝓝 u.val)) :
    Tendsto (fun i => JM (trCore (T i) (hz i))) atTop
      (𝓝 (transportCompletion F H f U Q L p hPullback g h b c A B hA hB mu nu
        hU hf hi hmetric hconnection hmeasure G0 hG k u).val) :=
  (transportCompletion_exists F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k u).choose_spec.1 T hz ht

theorem transportCompletion_norm_le (u : XN) :
    ‖transportCompletion F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k u‖ ≤ ‖u‖ :=
  (transportCompletion_exists F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k u).choose_spec.2

theorem transportCompletion_add (u v : XN) :
    transportCompletion F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (u+v) =
    transportCompletion F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k u +
    transportCompletion F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k v := by
  obtain ⟨T,hT,ht⟩ := supported_core_sequence H h B c hB nu p k Q u
  obtain ⟨S,hS,hs⟩ := supported_core_sequence H h B c hB nu p k Q v
  let C := fun i => actualCoreAdd H h B c hB nu p k (T i) (S i)
  have hC : ∀ i,ZeroOutsideGerms (C i).val Q :=
    fun i => add_germs H h B c hB nu p k Q (T i) (S i) (hT i) (hS i)
  have hc : Tendsto (fun i => JN (C i)) atTop (𝓝 (u+v).val) := by
    simpa only [C,actualCoreAdd_jetLp,Submodule.coe_add] using ht.add hs
  have hw := (transportCompletion_sequence F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k u T hT ht).add
    (transportCompletion_sequence F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k v S hS hs)
  have he : (fun i => JM (trCore (C i) (hC i))) =
      fun i => JM (trCore (T i) (hT i)) + JM (trCore (S i) (hS i)) := by
    funext i
    rw [selectedCore_add,actualCoreAdd_jetLp]
  rw [← he] at hw
  apply Subtype.ext
  exact tendsto_nhds_unique
    (transportCompletion_sequence F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (u+v) C hC hc) hw

theorem transportCompletion_smul (a : ℝ) (u : XN) :
    transportCompletion F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (a • u) =
    a • transportCompletion F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k u := by
  obtain ⟨T,hT,ht⟩ := supported_core_sequence H h B c hB nu p k Q u
  let C := fun i => actualCoreSmul H h B c hB nu p k a (T i)
  have hC : ∀ i,ZeroOutsideGerms (C i).val Q :=
    fun i => smul_germs H h B c hB nu p k Q a (T i) (hT i)
  have hc : Tendsto (fun i => JN (C i)) atTop (𝓝 (a • u).val) := by
    simpa only [C,actualCoreSmul_jetLp,Submodule.coe_smul] using ht.const_smul a
  have hw := (transportCompletion_sequence F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k u T hT ht).const_smul a
  have he : (fun i => JM (trCore (C i) (hC i))) =
      fun i => a • JM (trCore (T i) (hT i)) := by
    funext i
    rw [selectedCore_smul,actualCoreSmul_jetLp]
  rw [← he] at hw
  apply Subtype.ext
  exact tendsto_nhds_unique
    (transportCompletion_sequence F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k (a • u) C hC hc) hw

/-- The bounded map is constructed from the geometric tensor transport,
with constant one independent of all completed inputs. -/
def supportedTransportMap : XN →L[ℝ] XM :=
  ({ toFun := transportCompletion F H f U Q L p hPullback g h b c A B hA hB mu nu
       hU hf hi hmetric hconnection hmeasure G0 hG k
     map_add' := transportCompletion_add F H f U Q L p hPullback g h b c A B hA hB mu nu
       hU hf hi hmetric hconnection hmeasure G0 hG k
     map_smul' := transportCompletion_smul F H f U Q L p hPullback g h b c A B hA hB mu nu
       hU hf hi hmetric hconnection hmeasure G0 hG k } : XN →ₗ[ℝ] XM).mkContinuous
    1 (fun u => by
      change ‖transportCompletion F H f U Q L p hPullback g h b c A B hA hB mu nu
        hU hf hi hmetric hconnection hmeasure G0 hG k u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using
        (transportCompletion_norm_le F H f U Q L p hPullback
          g h b c A B hA hB mu nu hU hf hi hmetric hconnection hmeasure G0 hG k u))

theorem supportedTransportMap_core (T : CoreN) (hz : ZeroOutsideGerms T.val Q) :
    (supportedTransportMap F H f U Q L p hPullback g h b c A B hA hB mu nu
      hU hf hi hmetric hconnection hmeasure G0 hG k
      ⟨JN T,subset_closure ⟨T,hz,rfl⟩⟩).val = JM (trCore T hz) := by
  have hh := transportCompletion_sequence F H f U Q L p hPullback g h b c A B hA hB mu nu
    hU hf hi hmetric hconnection hmeasure G0 hG k
    ⟨JN T,subset_closure ⟨T,hz,rfl⟩⟩ (fun _ => T) (fun _ => hz) tendsto_const_nhds
  exact tendsto_nhds_unique hh tendsto_const_nhds

end KnotHolonomy.ContractRevision20261109.SourceCollarCompletion
