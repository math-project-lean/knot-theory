import KnotHolonomy.ContractRevision20261109.SourceCollarCoreAlgebra
import KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit

/-!
The actual local geometric core estimate controls differences and passes
to the genuine finite-jet closure on the receiving manifold.  The same
fixed local metric/connection/measure data work for every term of the core
sequence.  No bounded transport map or Cauchy estimate is an input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceCollarCoreLimit
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev CanonicalMetricMeasurability LocalMetricCoordinates
open SourceCollarCovariantTransport SourceCollarJetNorm SourceCollarCoreNorm
open SourceCollarCoreAlgebra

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
  (mu : Measure M) (nu : Measure N)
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
  (p k : ℕ)

include hA hB hU hf hi hmetric hconnection hmeasure hG in
theorem collarPair_norm_le
    (P : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k)
    (T : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P.val x v = L x (T.val (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (hzero : ZeroOutsideGerms P.val U) :
    ‖jetLpMap F g A b mu (fun _ => 1) p k P‖ ≤
      ‖jetLpMap H h B c nu (fun _ => 1) p k T‖ := by
  have he : collarCore F H g h b c A B hA hB mu nu f U Q L hU hf hi hmetric
      hconnection hmeasure G0 hG T P.val P.property.1 heq hzero = P := Subtype.ext rfl
  simpa only [he] using collarCore_norm_le F H g h b c A B hA hB mu nu f U Q L
    hU hf hi hmetric hconnection hmeasure G0 hG T P.val P.property.1 heq hzero

include hA hB hU hf hi hmetric hconnection hmeasure hG in
/-- The common constant one bounds differences of every two physical
core representatives, using the same actual geometric transport. -/
theorem collarPair_difference_le
    (P0 P1 : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k)
    (T0 T1 : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (h0 : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P0.val x v = L x (T0.val (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (h1 : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P1.val x v = L x (T1.val (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (hz0 : ZeroOutsideGerms P0.val U) (hz1 : ZeroOutsideGerms P1.val U) :
    ‖jetLpMap F g A b mu (fun _ => 1) p k P0 -
        jetLpMap F g A b mu (fun _ => 1) p k P1‖ ≤
      ‖jetLpMap H h B c nu (fun _ => 1) p k T0 -
        jetLpMap H h B c nu (fun _ => 1) p k T1‖ := by
  have heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      (actualCoreSub F g A b hA mu p k P0 P1).val x v =
        L x ((actualCoreSub H h B c hB nu p k T0 T1).val (f x)
          (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))) := by
    intro x hx v
    change P0.val x v - P1.val x v = L x (T0.val (f x) _ - T1.val (f x) _)
    rw [h0 x hx,h1 x hx,map_sub]
  have hz : ZeroOutsideGerms (actualCoreSub F g A b hA mu p k P0 P1).val U := by
    intro x hx
    obtain ⟨O0,ho0,hx0,hp0⟩ := hz0 x hx
    obtain ⟨O1,ho1,hx1,hp1⟩ := hz1 x hx
    refine ⟨O0 ∩ O1,ho0.inter ho1,⟨hx0,hx1⟩,?_⟩
    intro y hy
    change P0.val y-P1.val y=0
    rw [hp0 y hy.1,hp1 y hy.2,sub_self]
  have hbnd := collarPair_norm_le F H g h b c A B hA hB mu nu f U Q L hU hf hi
    hmetric hconnection hmeasure G0 hG p k
    (actualCoreSub F g A b hA mu p k P0 P1)
    (actualCoreSub H h B c hB nu p k T0 T1) heq hz
  simpa only [actualCoreSub_jetLp] using hbnd

include hA hB hU hf hi hmetric hconnection hmeasure hG in
theorem collarPair_difference_enorm_le
    (P0 P1 : SmoothFiniteNormCore F g A b mu (fun _ => 1) p k)
    (T0 T1 : SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (h0 : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P0.val x v = L x (T0.val (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (h1 : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P1.val x v = L x (T1.val (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (hz0 : ZeroOutsideGerms P0.val U) (hz1 : ZeroOutsideGerms P1.val U) :
    ‖jetLpMap F g A b mu (fun _ => 1) p k P0 -
        jetLpMap F g A b mu (fun _ => 1) p k P1‖ₑ ≤
      1 * ‖jetLpMap H h B c nu (fun _ => 1) p k T0 -
        jetLpMap H h B c nu (fun _ => 1) p k T1‖ₑ := by
  have hh := collarPair_difference_le F H g h b c A B hA hB mu nu f U Q L hU hf hi
    hmetric hconnection hmeasure G0 hG p k P0 P1 T0 T1 h0 h1 hz0 hz1
  simpa only [← ofReal_norm,one_mul] using ENNReal.ofReal_le_ofReal hh

include hA hB hU hf hi hmetric hconnection hmeasure hG in
/-- Same actual transported smooth tensors converge in the receiving
whole-jet closure.  Their finite L2 admission and common bound are supplied
internally from the geometric data above. -/
theorem collarSmoothSequence_limit
    (T : ℕ → SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (P : ℕ → Tensor (n := 4) (V := V) p)
    (hP : ∀ i, SmoothTensor F (P i))
    (heq : ∀ i, ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      P i x v = L x ((T i).val (f x) (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (hz : ∀ i, ZeroOutsideGerms (P i) U)
    (z : JetL2 (n := 4) (r := s) nu p k)
    (hlim : Tendsto (fun i => jetLpMap H h B c nu (fun _ => 1) p k (T i)) atTop (𝓝 z)) :
    ∃ w : SobolevJetClosure F g A b mu (fun _ => 1) p k,
      Tendsto (fun i => jetLpMap F g A b mu (fun _ => 1) p k
        (collarCore F H g h b c A B hA hB mu nu f U Q L hU hf hi hmetric hconnection
          hmeasure G0 hG (T i) (P i) (hP i) (heq i) (hz i))) atTop (𝓝 w.val) ∧
      ‖w.val‖ ≤ ‖z‖ := by
  let C := fun i => collarCore F H g h b c A B hA hB mu nu f U Q L hU hf hi
    hmetric hconnection hmeasure G0 hG (T i) (P i) (hP i) (heq i) (hz i)
  let a := fun i => jetLpMap H h B c nu (fun _ => 1) p k (T i)
  let q := fun i => jetLpMap F g A b mu (fun _ => 1) p k (C i)
  have hq : CauchySeq q := nativeLinearSequence_cauchy a q z hlim 1 (by norm_num)
    (fun i j => collarPair_difference_enorm_le F H g h b c A B hA hB mu nu f U Q L
      hU hf hi hmetric hconnection hmeasure G0 hG p k (C i) (C j) (T i) (T j)
      (heq i) (heq j) (hz i) (hz j))
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hq
  have hm : w ∈ closure (range (jetLpMap F g A b mu (fun _ => 1) p k)) := by
    apply isClosed_closure.mem_of_tendsto hw
    exact Eventually.of_forall (fun i => subset_closure (mem_range_self (C i)))
  refine ⟨⟨w,hm⟩,hw,?_⟩
  have hn : ‖w‖ₑ ≤ 1*‖z‖ₑ := nativeLinearSequence_limit_norm a q z w hlim hw 1
    (by norm_num) (fun i => by
      have hh := collarCore_norm_le F H g h b c A B hA hB mu nu f U Q L hU hf hi
        hmetric hconnection hmeasure G0 hG (T i) (P i) (hP i) (heq i) (hz i)
      simpa only [← ofReal_norm,one_mul] using ENNReal.ofReal_le_ofReal hh)
  simpa only [← ofReal_norm,one_mul,ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using hn

include hA hB hU hf hi hmetric hconnection hmeasure hG in
/-- Two physical core approximations to the same input have the same
receiving whole-jet limit.  This is proved with the common geometric bound,
without identifying arbitrary choices of core representatives. -/
theorem collarCoreSequence_same_limit
    (P0 P1 : ℕ → SmoothFiniteNormCore F g A b mu (fun _ => 1) p k)
    (T0 T1 : ℕ → SmoothFiniteNormCore H h B c nu (fun _ => 1) p k)
    (h0 : ∀ i, ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      (P0 i).val x v = L x ((T0 i).val (f x)
        (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (h1 : ∀ i, ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 4) x,
      (P1 i).val x v = L x ((T1 i).val (f x)
        (fun j => mfderiv (𝓡 4) (𝓡 4) f x (v j))))
    (hz0 : ∀ i, ZeroOutsideGerms (P0 i).val U)
    (hz1 : ∀ i, ZeroOutsideGerms (P1 i).val U)
    (z : JetL2 (n := 4) (r := s) nu p k)
    (w0 w1 : JetL2 (n := 4) (r := r) mu p k)
    (ht0 : Tendsto (fun i => jetLpMap H h B c nu (fun _ => 1) p k (T0 i)) atTop (𝓝 z))
    (ht1 : Tendsto (fun i => jetLpMap H h B c nu (fun _ => 1) p k (T1 i)) atTop (𝓝 z))
    (hp0 : Tendsto (fun i => jetLpMap F g A b mu (fun _ => 1) p k (P0 i)) atTop (𝓝 w0))
    (hp1 : Tendsto (fun i => jetLpMap F g A b mu (fun _ => 1) p k (P1 i)) atTop (𝓝 w1)) :
    w0 = w1 := by
  have ht : Tendsto (fun i => jetLpMap H h B c nu (fun _ => 1) p k (T0 i) -
      jetLpMap H h B c nu (fun _ => 1) p k (T1 i)) atTop (𝓝 0) := by
    simpa only [sub_self] using ht0.sub ht1
  have hbnd := nativeLinearSequence_limit_norm
    (fun i => jetLpMap H h B c nu (fun _ => 1) p k (T0 i) -
      jetLpMap H h B c nu (fun _ => 1) p k (T1 i))
    (fun i => jetLpMap F g A b mu (fun _ => 1) p k (P0 i) -
      jetLpMap F g A b mu (fun _ => 1) p k (P1 i))
    0 (w0-w1) ht (hp0.sub hp1) 1 (by norm_num)
    (fun i => collarPair_difference_enorm_le F H g h b c A B hA hB mu nu f U Q L
      hU hf hi hmetric hconnection hmeasure G0 hG p k (P0 i) (P1 i) (T0 i) (T1 i)
      (h0 i) (h1 i) (hz0 i) (hz1 i))
  simp only [enorm_zero,mul_zero] at hbnd
  exact sub_eq_zero.mp (enorm_eq_zero.mp (le_antisymm hbnd bot_le))

end KnotHolonomy.ContractRevision20261109.SourceCollarCoreLimit
