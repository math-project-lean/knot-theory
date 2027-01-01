import FourierDiffeoJetBound
import GeometryTensorJetEnergy

/-! Domain-local finite product estimates for the literal native finite-jet
energy. This is a draft until the strict main-lane result is PASS. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxErrors 5
open Set Function Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteJets

namespace P053.E28NativeCutoffEnergy

def productRowBudget (n : ℕ) (B : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * B

theorem productRowBudget_nonneg (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ productRowBudget n B := by
  unfold productRowBudget
  positivity

variable {d r t m : ℕ} {U K : Set (NativeE d)}
  (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
  (A : NativeE d → NativeE r →L[ℝ] NativeE t)
  (hA : ContDiffOn ℝ ∞ A U)

include hU hKU hA in
theorem local_product_derivative {B : ℝ} (hB : 0 ≤ B)
    (hAb : ∀ n ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ n A x‖ ≤ B)
    (f : NativeE d → NativeE r) (hf : ContDiffOn ℝ ∞ f U)
    (x : NativeE d) (hx : x ∈ K) (n : ℕ) (hn : n ≤ m) :
    ‖iteratedFDeriv ℝ n (fun y => A y (f y)) x‖ ≤
      productRowBudget n B * Real.sqrt (P038.OperatorJetEnergy.energy d r m f x) := by
  have hprod := norm_iteratedFDerivWithin_clm_apply hA hf hU.uniqueDiffOn
    (hKU hx) (by simp : (n : ℕ∞ω) ≤ ∞)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU (hKU hx)] at hprod
  refine hprod.trans ?_
  rw [productRowBudget, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hAj := hAb j (hjn.trans hn) x hx
  have hfj := P038.OperatorJetEnergy.derivative_le_sqrt_energy d r m f x
    (n-j) ((Nat.sub_le _ _).trans hn)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left hAj (Nat.cast_nonneg _)) hfj
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB)

include hU hK hKU hA in
/-- The coefficient budget is chosen once from its original finite jets.
The input field needs smoothness only on its original open chart. -/
theorem compact_local_product_energy : ∃ C : ℝ, 0 < C ∧
    ∀ f : NativeE d → NativeE r, ContDiffOn ℝ ∞ f U → ∀ x ∈ K,
      P038.OperatorJetEnergy.energy d t m (fun y => A y (f y)) x ≤
        C * P038.OperatorJetEnergy.energy d r m f x := by
  obtain ⟨B,hB,hAb⟩ := P038Geometry.smooth_compact_finiteJetBound hU hK hKU hA m
  let C : ℝ := ∑ n : Fin (m+1), (productRowBudget n.val B)^2
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨1+C,by linarith,?_⟩
  intro f hf x hx
  have hE := P038.OperatorJetEnergy.energy_nonneg d r m f x
  calc
    _ ≤ ∑ n : Fin (m+1), (productRowBudget n.val B)^2 *
        P038.OperatorJetEnergy.energy d r m f x := by
      apply Finset.sum_le_sum
      intro n hn
      have hb := local_product_derivative hU hKU A hA hB hAb f hf x hx
        n.val (Nat.le_of_lt_succ n.isLt)
      have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
      rwa [mul_pow,Real.sq_sqrt hE] at hs
    _ = C * P038.OperatorJetEnergy.energy d r m f x := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hE

include hU hK hKU hA in
theorem compact_local_flat_product_energy : ∃ C : ℝ, 0 < C ∧
    ∀ f : NativeE d → NativeE r, ContDiffOn ℝ ∞ f U → ∀ x ∈ K,
      P038.FlatJetEnergy.energy d t m (fun y => A y (f y)) x ≤
        C * P038.FlatJetEnergy.energy d r m f x := by
  obtain ⟨C,hC,hbound⟩ := compact_local_product_energy (m := m) hU hK hKU A hA
  let N : ℝ := 1 + Fintype.card (JetIndex d m)
  have hN : 0 < N := by dsimp [N]; positivity
  have hCard : (Fintype.card (JetIndex d m) : ℝ) ≤ N := by dsimp [N]; linarith
  refine ⟨N*C*P038.OperatorJetEnergy.energyConstant d r m,
    mul_pos (mul_pos hN hC) (P038.OperatorJetEnergy.energyConstant_pos d r m),?_⟩
  intro f hf x hx
  calc
    _ ≤ N * P038.OperatorJetEnergy.energy d t m (fun y => A y (f y)) x :=
      (P038.OperatorJetEnergy.flat_le_energy d t m _ x).trans
        (mul_le_mul_of_nonneg_right hCard (P038.OperatorJetEnergy.energy_nonneg d t m _ x))
    _ ≤ N * (C * P038.OperatorJetEnergy.energy d r m f x) :=
      mul_le_mul_of_nonneg_left (hbound f hf x hx) hN.le
    _ ≤ N * (C * (P038.OperatorJetEnergy.energyConstant d r m *
        P038.FlatJetEnergy.energy d r m f x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (P038.OperatorJetEnergy.energy_le_flat d r m f x) hC.le) hN.le
    _ = _ := by ring

section Native
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {Atl : NativeAtlasData M} {V : Atl.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (Adj : NativeAdjointData Atl V) (C : LocalConnectionCoefficients Atl V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (Atl.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (Atl.domain i))
  (g : NativeMetricData Atl) (i : Atl.Chart) (q m rank : ℕ)
  (Rq : NativeOrderedTensorData Atl V Adj q)
  (Q : Set Atl.Model) (hQ : IsCompact Q) (hQU : Q ⊆ Atl.domain i)
  (L : NativeOrdered Atl.dimension q (V i) ≃L[ℝ] NativeE rank)
  (χ : Atl.Model → ℝ) (hχ : ContDiffOn ℝ ∞ χ (Atl.domain i))

local notation "Core" => NativeCompactCore.Core Atl
  (fun j => NativeOrdered Atl.dimension q (V j)) Rq.toNativeLinearTransport

include hC hΓ hQ hQU hχ in
/-- A scalar cutoff acts with a finite bound on the original inverse-Gram
covariant energy. The only input relating the two native cores is the exact
local coefficient formula. No norm estimate is assumed. -/
theorem native_scalar_product_energy : ∃ B : ℝ, 0 < B ∧
    ∀ s t : Core,
      EqOn (L ∘ t.val i) (fun y => χ y • L (s.val i y)) (Atl.domain i) →
      ∀ x ∈ Q,
        nativeJetPairing C g t t m i x ≤ B * nativeJetPairing C g s s m i x := by
  obtain ⟨F,G,hF,hG,hcov⟩ := P038.CovariantEnergy.compact_two_sided
    Adj C hC hΓ g i q m Rq Q hQ hQU
  obtain ⟨J,K,hJ,hK,hfixed⟩ := P038.TensorJetEnergy.native_fixed_jet_two_sided
    Adj C i q Rq L
  let T : Atl.Model → NativeE rank →L[ℝ] NativeE rank :=
    fun y => χ y • ContinuousLinearMap.id ℝ (NativeE rank)
  have hT : ContDiffOn ℝ ∞ T (Atl.domain i) :=
    hχ.smul (contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : Atl.Model => ContinuousLinearMap.id ℝ (NativeE rank)) (Atl.domain i))
  obtain ⟨P,hP,hproduct⟩ := compact_local_flat_product_energy (m := m)
    (Atl.domain_open i) hQ hQU T hT
  refine ⟨G*K*P*J*F,mul_pos (mul_pos (mul_pos (mul_pos hG hK) hP) hJ) hF,?_⟩
  intro s t hread x hx
  have hsrc : ContDiffOn ℝ ∞ (L ∘ s.val i) (Atl.domain i) :=
    L.contDiff.comp_contDiffOn (NativeCompactCore.core_smooth s i)
  have hnear : (L ∘ t.val i) =ᶠ[𝓝 x] (fun y => χ y • L (s.val i y)) := by
    filter_upwards [(Atl.domain_open i).mem_nhds (hQU hx)] with y hy
    exact hread hy
  have heq : P038.FlatJetEnergy.energy Atl.dimension rank m (L ∘ t.val i) x =
      P038.FlatJetEnergy.energy Atl.dimension rank m (fun y => χ y • L (s.val i y)) x := by
    unfold P038.FlatJetEnergy.energy
    apply Finset.sum_congr rfl
    intro a ha
    rw [(hnear.iteratedFDeriv (𝕜 := ℝ) a.1.val).eq_of_nhds]
  have hm : P038.FlatJetEnergy.energy Atl.dimension rank m (L ∘ t.val i) x ≤
      P * P038.FlatJetEnergy.energy Atl.dimension rank m (L ∘ s.val i) x := by
    rw [heq]
    simpa only [T,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,Function.comp_apply]
      using hproduct (L ∘ s.val i) hsrc x hx
  calc
    _ ≤ G * P038.CovariantEnergy.ordinaryEnergy Adj C i q m Rq t x := (hcov t x hx).2
    _ ≤ G * (K * P038.FlatJetEnergy.energy Atl.dimension rank m (L ∘ t.val i) x) :=
      mul_le_mul_of_nonneg_left ((hfixed m t x (hQU hx)).2) hG.le
    _ ≤ G * (K * (P * P038.FlatJetEnergy.energy Atl.dimension rank m (L ∘ s.val i) x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hK.le) hG.le
    _ ≤ G * (K * (P * (J * P038.CovariantEnergy.ordinaryEnergy Adj C i q m Rq s x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((hfixed m s x (hQU hx)).1) hP.le) hK.le) hG.le
    _ ≤ G * (K * (P * (J * (F * nativeJetPairing C g s s m i x)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hcov s x hx).1) hJ.le) hP.le) hK.le) hG.le
    _ = _ := by ring

end Native


#print axioms compact_local_product_energy
#print axioms compact_local_flat_product_energy
#print axioms native_scalar_product_energy
end P053.E28NativeCutoffEnergy
end
