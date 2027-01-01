import KnotHolonomy.ContractRevision20261109.SourceCollarJetNorm
import KnotHolonomy.ContractRevision20261020.NativeOriginalTensorJetLocality
import KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability

/-!
Actual local core admission on different manifolds.  The finite L2 norms
are derived from the geometric transport and the actual restricted measures;
they are not premises.  A smooth transported tensor with zero germ outside
the collar is admitted with a uniform constant one at every fixed order.
Constructing that tensor and its full orbifold lift for the Seifert cap
remains a separate geometric obligation.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceCollarCoreNorm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev CanonicalMetricMeasurability LocalMetricCoordinates
open SourceCollarCovariantTransport SourceCollarJetNorm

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
  (g : SmoothMetric (n := 4) M) (h : SmoothMetric (n := 4) N)
  {r s : ℕ} (b : Module.Basis (Fin r) ℝ F) (c : Module.Basis (Fin s) ℝ H)
  (A : CovariantDerivative (𝓡 4) F V)
  (B : CovariantDerivative (𝓡 4) H W)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hB : CovariantDerivative.ContMDiffCovariantDerivative B ∞)

/-- Zero germs outside the actual collar are geometric support data, not
an assumption on higher derivatives. -/
def ZeroOutsideGerms {p : ℕ} (P : Tensor (n := 4) (V := V) p) (U : Set M) : Prop :=
  ∀ x ∉ U, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, P y = 0

include hA in
theorem originalJet_zero_outside {p : ℕ}
    (P : Tensor (n := 4) (V := V) p) (hP : SmoothTensor F P)
    (U : Set M) (hzero : ZeroOutsideGerms P U)
    (j : ℕ) (x : M) (hx : x ∉ U) :
    weightedJet F g A b (fun _ => 1) P j x = 0 := by
  obtain ⟨O,hO,hxO,hPO⟩ := hzero x hx
  apply norm_eq_zero.mp
  rw [weightedJet_norm_eq_original F g A b hA (fun _ => 1) P hP j x,
    KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus.weightedJet_zero_on_open
      F g A b hA P hP O hO hPO
      (fun _ => 1) j x hxO,norm_zero]

variable (mu : Measure M) (nu : Measure N)
  (f : M → N) (U : Set M) (Q : Set N)
  (L : ∀ x, W (f x) ≃ₗᵢ[ℝ] V x)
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

include hA hB hU hf hi hmetric hconnection hmeasure hG in
/-- Every actual original jet is L2, with its exact restricted-target norm.
No coefficient equality between the two Borel selectors is used. -/
theorem originalJet_local_L2 {p : ℕ}
    (P : Tensor (n := 4) (V := V) p) (T : Tensor (n := 4) (V := W) p)
    (hP : SmoothTensor F P) (hT : SmoothTensor H T)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P x v = L x (T (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (hzero : ZeroOutsideGerms P U) (j : ℕ)
    (hTlp : MemLp (weightedJet H h B c (fun _ => 1) T j) 2 nu) :
    MemLp (weightedJet F g A b (fun _ => 1) P j) 2 mu ∧
    eLpNorm (weightedJet F g A b (fun _ => 1) P j) 2 mu =
      eLpNorm (weightedJet H h B c (fun _ => 1) T j) 2 (nu.restrict Q) := by
  let Pc := weightedJet F g A b (fun _ => 1) P j
  let Tc := weightedJet H h B c (fun _ => 1) T j
  have hPm : AEStronglyMeasurable Pc mu :=
    (weightedJet_measurable_of_fixed_fiber_gram F g b A hA G0 hG
      (fun _ => 1) measurable_const P hP j).aestronglyMeasurable
  have hTr : MemLp Tc 2 (nu.restrict Q) := hTlp.mono_measure Measure.restrict_le_self
  have hTc : MemLp (Tc ∘ f) 2 (mu.restrict U) := hTr.comp_measurePreserving hmeasure
  have hs : Function.support Pc ⊆ U := by
    intro x hx
    by_contra hn
    exact hx (originalJet_zero_outside F g b A hA P hP U hzero j x hn)
  have he : eLpNorm Pc 2 mu = eLpNorm Tc 2 (nu.restrict Q) := by
    calc
      _ = eLpNorm Pc 2 (mu.restrict U) :=
        (eLpNorm_restrict_eq_of_support_subset hPm hs).symm
      _ = eLpNorm (Tc ∘ f) 2 (mu.restrict U) := by
        apply eLpNorm_congr_norm_ae hPm.restrict hTc.aestronglyMeasurable
        filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
        exact originalJetNorm_pullback F H g h b c A B hA hB f U L hU hf hi
          hmetric hconnection P T hP hT heq j x hx
      _ = _ := eLpNorm_comp_measurePreserving hTr.aestronglyMeasurable hmeasure
  refine ⟨?_,he⟩
  change eLpNorm Pc 2 mu < ⊤
  rw [he]
  exact hTr.eLpNorm_lt_top

include hA hB hU hf hi hmetric hconnection hmeasure hG in
/-- Core admission is supplied from smooth local geometric transport and
actual measure preservation.  All orders share the same transported tensor. -/
def collarCore {p k : ℕ}
    (T : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (P : Tensor (n := 4) (V := V) p) (hP : SmoothTensor F P)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P x v = L x (T.val (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (hzero : ZeroOutsideGerms P U) :
    SmoothFiniteNormCore F g A b mu (fun _ => 1) p k :=
  ⟨P,hP,fun j => (originalJet_local_L2 F H g h b c A B hA hB mu nu
    f U Q L hU hf hi hmetric hconnection hmeasure G0 hG P T.val hP T.property.1
    heq hzero j.val (T.property.2 j)).1⟩

include hA hB hU hf hi hmetric hconnection hmeasure hG in
/-- A single constant one controls the full finite original jet norm,
uniformly over all smooth input tensors admitted on the target. -/
theorem collarCore_norm_le {p k : ℕ}
    (T : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (P : Tensor (n := 4) (V := V) p) (hP : SmoothTensor F P)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P x v = L x (T.val (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (hzero : ZeroOutsideGerms P U) :
    ‖jetLpMap F g A b mu (fun _ => 1) p k
      (collarCore F H g h b c A B hA hB mu nu f U Q L hU hf hi hmetric hconnection
        hmeasure G0 hG T P hP heq hzero)‖ ≤
      ‖jetLpMap H h B c nu (fun _ => 1) p k T‖ := by
  let Pc := collarCore F H g h b c A B hA hB mu nu f U Q L hU hf hi hmetric
    hconnection hmeasure G0 hG T P hP heq hzero
  have hc (j : Fin (k+1)) :
      ‖jetLpMap F g A b mu (fun _ => 1) p k Pc j‖ ≤
        ‖jetLpMap H h B c nu (fun _ => 1) p k T j‖ := by
    have he : ‖jetLpMap F g A b mu (fun _ => 1) p k Pc j‖ₑ ≤
        ‖jetLpMap H h B c nu (fun _ => 1) p k T j‖ₑ := by
      change ‖(Pc.property.2 j).toLp _‖ₑ ≤ ‖(T.property.2 j).toLp _‖ₑ
      rw [Lp.enorm_toLp,Lp.enorm_toLp]
      change eLpNorm (weightedJet F g A b (fun _ => 1) P j.val) 2 mu ≤ _
      rw [(originalJet_local_L2 F H g h b c A B hA hB mu nu f U Q L hU hf hi
        hmetric hconnection hmeasure G0 hG P T.val hP T.property.1 heq hzero
        j.val (T.property.2 j)).2]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    simpa only [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using he
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hc j)

end KnotHolonomy.ContractRevision20261109.SourceCollarCoreNorm
