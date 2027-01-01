import P053OpenDomainSmoothPacket
import P053NativeCutoffWithin
import P053CrossAtlasTensorNaturality
import GeometryCovariantEnergy
import GeometryTensorJetEnergy

/-! The original compact-core jet bounds apply to every smooth local
tensor on an order-one product chart. A genuine compact native packet
agrees with the tensor on a neighborhood of the prescribed compact set;
all derivative orders therefore use the same original native energy. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
open Set Function Filter
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
namespace P053.LocalTensorJetEnergy
open P038NativePacket NativeCompactTestStages

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Adj : NativeAdjointData A (fun _ => V))
  (C : LocalConnectionCoefficients A (fun _ => V))
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (g : NativeMetricData A) (i : A.Chart) (q m rank : ℕ)
  (Rq : NativeOrderedTensorData A (fun _ => V) Adj q)
  (Q : Set A.Model) (hQ : IsCompact Q) (hQU : Q ⊆ A.domain i)
  (L : NativeOrdered A.dimension q V ≃L[ℝ] NativeE rank)

include hC hΓ hQ hQU in
/-- Both constants come from the unchanged finite-order native bounds.
They are chosen before, and independently of, the smooth tensor. -/
theorem compact_germ_two_sided : ∃ F G : ℝ, 0 < F ∧ 0 < G ∧
    ∀ (f : A.Model → NativeOrdered A.dimension q V)
      (s : NativeCompactCore.Core A (fun _ => NativeOrdered A.dimension q V)
        Rq.toNativeLinearTransport), ∀ z ∈ Q,
      s.val i =ᶠ[𝓝 z] f →
        P038.FlatJetEnergy.energy A.dimension rank m (L ∘ f) z ≤
          F * CrossAtlasTensorNaturality.finitePairing
            (C.christoffel i) (C.coefficient i) f f m z
            (Geometry.GG37.nativeMetricFrame A g i z) ∧
        CrossAtlasTensorNaturality.finitePairing
            (C.christoffel i) (C.coefficient i) f f m z
            (Geometry.GG37.nativeMetricFrame A g i z) ≤
          G * P038.FlatJetEnergy.energy A.dimension rank m (L ∘ f) z := by
  obtain ⟨F,G,hF,hG,hcov⟩ := P038.CovariantEnergy.compact_two_sided
    Adj C hC hΓ g i q m Rq Q hQ hQU
  obtain ⟨J,K,hJ,hK,hfixed⟩ := P038.TensorJetEnergy.native_fixed_jet_two_sided
    Adj C i q Rq L
  refine ⟨J*F,G*K,mul_pos hJ hF,mul_pos hG hK,?_⟩
  intro f s z hz he
  have heL : (L ∘ s.val i) =ᶠ[𝓝 z] (L ∘ f) :=
    he.mono (fun _ hy => congrArg L hy)
  have hflat : P038.FlatJetEnergy.energy A.dimension rank m (L ∘ s.val i) z =
      P038.FlatJetEnergy.energy A.dimension rank m (L ∘ f) z := by
    unfold P038.FlatJetEnergy.energy
    apply Finset.sum_congr rfl
    intro a _
    rw [(heL.iteratedFDeriv (𝕜 := ℝ) a.1.val).eq_of_nhds]
  have hjet : nativeJetPairing C g s s m i z =
      CrossAtlasTensorNaturality.finitePairing (C.christoffel i) (C.coefficient i)
        f f m z (Geometry.GG37.nativeMetricFrame A g i z) := by
    rw [CrossAtlasTensorNaturality.native_finite_pairing A C i g s s m z
      (Geometry.GG37.nativeMetricFrame A g i z)
      (Geometry.GG37.nativeMetricFrame_orthonormal A g i z (hQU hz))]
    exact CrossAtlasTensorNaturality.finite_pairing_congr_germ
      (C.christoffel i) (C.coefficient i) (s.val i) (s.val i) f f m z _ he he
  constructor
  · calc
      _ = P038.FlatJetEnergy.energy A.dimension rank m (L ∘ s.val i) z := hflat.symm
      _ ≤ J * P038.CovariantEnergy.ordinaryEnergy Adj C i q m Rq s z :=
        (hfixed m s z (hQU hz)).1
      _ ≤ J * (F * nativeJetPairing C g s s m i z) :=
        mul_le_mul_of_nonneg_left (hcov s z hz).1 hJ.le
      _ = _ := by rw [hjet]; ring
  · calc
      _ = nativeJetPairing C g s s m i z := hjet.symm
      _ ≤ G * P038.CovariantEnergy.ordinaryEnergy Adj C i q m Rq s z :=
        (hcov s z hz).2
      _ ≤ G * (K * P038.FlatJetEnergy.energy A.dimension rank m (L ∘ s.val i) z) :=
        mul_le_mul_of_nonneg_left (hfixed m s z (hQU hz)).2 hG.le
      _ = _ := by rw [hflat]; ring

variable
  (RL : GG29Construction.TransportLaws A AL
    (fun _ => NativeOrdered A.dimension q V) Rq.toNativeLinearTransport)
  (c : P038.Cutoffs.NativeCutoff A i Q) (horder : A.order i = 1)
  (U : Set A.Model) (hU : IsOpen U) (hcU : c.carrier ⊆ U)
  (synthesis : compactPackets A (fun _ => NativeOrdered A.dimension q V)
    Rq.toNativeLinearTransport i c.carrier →ₗ[ℝ]
      nativeChartStage Rq.toNativeLinearTransport i c.carrier)
  (hread : ∀ p, (synthesis p).val.val i = p.val)

include hC hΓ hQ hQU RL horder hU hcU hread in
theorem compact_local_two_sided : ∃ F G : ℝ, 0 < F ∧ 0 < G ∧
    ∀ f : A.Model → NativeOrdered A.dimension q V,
      ContDiffOn ℝ ∞ f U → ∀ z ∈ Q,
        P038.FlatJetEnergy.energy A.dimension rank m (L ∘ f) z ≤
          F * CrossAtlasTensorNaturality.finitePairing
            (C.christoffel i) (C.coefficient i) f f m z
            (Geometry.GG37.nativeMetricFrame A g i z) ∧
        CrossAtlasTensorNaturality.finitePairing
            (C.christoffel i) (C.coefficient i) f f m z
            (Geometry.GG37.nativeMetricFrame A g i z) ≤
          G * P038.FlatJetEnergy.energy A.dimension rank m (L ∘ f) z := by
  obtain ⟨F,G,hF,hG,hbound⟩ := compact_germ_two_sided A Adj C hC hΓ g i q m rank Rq Q hQ hQU L
  refine ⟨F,G,hF,hG,?_⟩
  intro f hf z hz
  let s := (OpenDomainSmoothPacket.extension A AL
    (fun _ => NativeOrdered A.dimension q V) Rq.toNativeLinearTransport RL
    c horder U hU hcU f hf synthesis).val
  apply hbound f s z hz
  exact OpenDomainSmoothPacket.extension_eventuallyEq A AL
    (fun _ => NativeOrdered A.dimension q V) Rq.toNativeLinearTransport RL
    c horder U hU hcU f hf synthesis hread z (by
      filter_upwards [c.open_plateau.mem_nhds (c.contains hz)] with y hy
      exact c.one y hy)

#print axioms compact_germ_two_sided
#print axioms compact_local_two_sided

include hC hΓ hQ hQU RL horder in
/-- The constants depend on the fixed compact chart profile, while the
actual open domain and the local tensor may vary. This is the quantifier
order needed for the original translated deep-end charts. -/
theorem compact_open_two_sided
    (make : ∀ (K' : Set A.Model), IsCompact K' → K' ⊆ A.domain i →
      compactPackets A (fun _ => NativeOrdered A.dimension q V)
        Rq.toNativeLinearTransport i K' →ₗ[ℝ]
          nativeChartStage Rq.toNativeLinearTransport i K')
    (hmake : ∀ K' hK' hK'U p, (make K' hK' hK'U p).val.val i = p.val) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧
      ∀ (U : Set A.Model), IsOpen U → U ⊆ A.domain i → Q ⊆ U →
        ∀ f : A.Model → NativeOrdered A.dimension q V,
          ContDiffOn ℝ ∞ f U → ∀ z ∈ Q,
            P038.FlatJetEnergy.energy A.dimension rank m (L ∘ f) z ≤
              F * CrossAtlasTensorNaturality.finitePairing
                (C.christoffel i) (C.coefficient i) f f m z
                (Geometry.GG37.nativeMetricFrame A g i z) ∧
            CrossAtlasTensorNaturality.finitePairing
                (C.christoffel i) (C.coefficient i) f f m z
                (Geometry.GG37.nativeMetricFrame A g i z) ≤
              G * P038.FlatJetEnergy.energy A.dimension rank m (L ∘ f) z := by
  obtain ⟨F,G,hF,hG,hbound⟩ := compact_germ_two_sided A Adj C hC hΓ g i q m rank Rq Q hQ hQU L
  refine ⟨F,G,hF,hG,?_⟩
  intro U hU hUi hQU' f hf z hz
  have hInv : ∀ k : ZMod (A.order i), ∀ y ∈ U, A.deck i k y ∈ U := by
    intro k y hy
    haveI : Subsingleton (ZMod (A.order i)) := by rw [horder]; infer_instance
    rw [show k = 0 from Subsingleton.elim _ _,A.deck_zero i y (hUi hy)]
    exact hy
  obtain ⟨c,hcU⟩ := NativeCutoffWithin.exists_cutoff A i U hU hUi hInv Q hQ hQU'
  let synthesis := make c.carrier c.compact_carrier c.carrier_subset
  let s := (OpenDomainSmoothPacket.extension A AL
    (fun _ => NativeOrdered A.dimension q V) Rq.toNativeLinearTransport RL
    c horder U hU hcU f hf synthesis).val
  apply hbound f s z hz
  exact OpenDomainSmoothPacket.extension_eventuallyEq A AL
    (fun _ => NativeOrdered A.dimension q V) Rq.toNativeLinearTransport RL
    c horder U hU hcU f hf synthesis
    (hmake c.carrier c.compact_carrier c.carrier_subset) z (by
      filter_upwards [c.open_plateau.mem_nhds (c.contains hz)] with y hy
      exact c.one y hy)

#print axioms compact_open_two_sided
end P053.LocalTensorJetEnergy
