import DR01ActualHomotopy
import DR01ActualCopyInverseSmooth

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01 GC02 GC03 GC04 GC05 GC06 GC07 GC12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Conjugation retains the given homotopy and its endpoint order. -/
def copyConjugateHomotopy {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    (E : A ≃ₜ Z) (b : Z)
    (H : (ContinuousMap.id Z).Homotopy (ContinuousMap.const Z b)) :
    (ContinuousMap.id A).Homotopy (ContinuousMap.const A (E.symm b)) where
  toFun q := E.symm (H (q.1, E q.2))
  continuous_toFun := E.symm.continuous.comp
    (H.continuous.comp (continuous_fst.prodMk (E.continuous.comp continuous_snd)))
  map_zero_left a := by
    change E.symm (H (0, E a)) = a
    exact (congrArg E.symm (H.map_zero_left (E a))).trans (E.symm_apply_apply a)
  map_one_left a := by
    change E.symm (H (1, E a)) = E.symm b
    exact congrArg E.symm (H.map_one_left (E a))

theorem actualDoubleAtlasClasses {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0 < n} (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) ∞
      (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧
    T2Space (ActualAuxiliaryDouble x d n hn) := by
  have h := W.certificate
  unfold ActualDoubleCertificate at h
  dsimp only at h
  obtain ⟨_, _, _, _, _, _, _, _, _, hA, _, hK, hT, _⟩ := h
  exact ⟨hA, hK, hT⟩

section ActualFilledFamily

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (W : GC01Data x d n hn)

local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "DM" => ActualAuxiliaryDouble x d n hn
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "ID" => 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)
local notation "V4" => Coord 4

/-- Ambient formula for the exact original GC12 path in the original filled
carrier. Only its values on `[0,1]` are used for the homotopy. -/
def actualFilledNormalArc :
    letI := W.atlas
    ∀ (G : FibreTensor (M := DM) ID) (e : OrdinaryChart (M := DM) ID 4)
    {z₀ : V4} {D₀ : GC03Data (nativeChartMatrix ID G e.chart)
      {z₀} e.chart.target e.chart.target} (_B₀ : GC05Data D₀)
    (_b : DM) (V : TopologicalSpace.Opens F), ℝ × V → F := by
  let := W.atlas
  intro G e z₀ D₀ B₀ b V
  exact fun q => projection B
    (originalNormalArc1106 ID G e B₀ (inclusion B true q.2.val) b q.1)

theorem actualFilledNormalArc_agrees :
    letI := W.atlas
    ∀ (G : FibreTensor (M := DM) ID) (e : OrdinaryChart (M := DM) ID 4)
    {z₀ : V4} {D₀ : GC03Data (nativeChartMatrix ID G e.chart)
      {z₀} e.chart.target e.chart.target} (B₀ : GC05Data D₀)
    (V : TopologicalSpace.Opens F) (S : Set DM) (E : V ≃ₜ ↥S)
    (_hE : ∀ y : V, (E y).val = inclusion B true y.val) (b : ↥S)
    (H : (ContinuousMap.id ↥S).Homotopy (ContinuousMap.const ↥S b))
    (_hH : ∀ q : unitInterval × ↥S,
      (H q).val = originalNormalArc1106 ID G e B₀ q.2.val b.val q.1.val)
    (q : unitInterval × V),
    actualFilledNormalArc x d n hn W G e B₀ b.val V (q.1.val, q.2) =
      (copyConjugateHomotopy E b H q).val := by
  let := W.atlas
  intro G e z₀ D₀ B₀ V S E hE b H hH q
  have hp := congrArg (projection B) (hE (E.symm (H (q.1, E q.2))))
  rw [E.apply_symm_apply, projection_inclusion] at hp
  change projection B
    (originalNormalArc1106 ID G e B₀ (inclusion B true q.2.val) b.val q.1.val) = _
  rw [← hE q.2, ← hH (q.1, E q.2)]
  exact hp

/-- Joint smoothness, including both interval endpoints, for the SAME GC12
path transported into the original filled manifold. The only carrier
identification supplied is the literal original-copy readback. -/
theorem actualFilledNormalArc_contMDiffOn :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := W.atlas
    letI : IsManifold ID ∞ DM := (actualDoubleAtlasClasses W).1
    letI : CompactSpace DM := (actualDoubleAtlasClasses W).2.1
    letI : T2Space DM := (actualDoubleAtlasClasses W).2.2
    ∀ (G : FibreTensor (M := DM) ID) (e : OrdinaryChart (M := DM) ID 4)
    (_sm : ChartSmoothTensorOn ID G univ)
    (_sym : ∀ q u v, G q u v = G q v u)
    (_pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    {z₀ : V4} {D₀ : GC03Data (nativeChartMatrix ID G e.chart)
      {z₀} e.chart.target e.chart.target} (B₀ : GC05Data D₀)
    {r w : ℝ} (_h₀ : StrongNormalBall B₀ e.chart.target z₀ r w)
    (_fit : pathBall (nativeChartMatrix ID G e.chart) e.chart.target z₀ r ⊆ e.chart.target)
    (V : TopologicalSpace.Opens F) (S : Set DM) (E : V ≃ₜ ↥S)
    (_hE : ∀ y : V, (E y).val = inclusion B true y.val) (b : ↥S)
    (_ball : S ⊆ e.chart.symm '' pathBall (nativeChartMatrix ID G e.chart) e.chart.target z₀ r)
    (H : (ContinuousMap.id ↥S).Homotopy (ContinuousMap.const ↥S b))
    (_hH : ∀ q : unitInterval × ↥S,
      (H q).val = originalNormalArc1106 ID G e B₀ q.2.val b.val q.1.val),
    ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞
      (actualFilledNormalArc x d n hn W G e B₀ b.val V)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let := W.atlas
  let : IsManifold ID ∞ DM := (actualDoubleAtlasClasses W).1
  let : CompactSpace DM := (actualDoubleAtlasClasses W).2.1
  let : T2Space DM := (actualDoubleAtlasClasses W).2.2
  intro G e sm sym pos z₀ D₀ B₀ r w h₀ fit V S E hE b ball H hH
  let raw : ℝ × V → DM := fun q =>
    originalNormalArc1106 ID G e B₀ (inclusion B true q.2.val) b.val q.1
  have sF (s : ↥S) : s.val ∈ range (inclusion B true) := by
    refine ⟨(E.symm s).val, ?_⟩
    exact (hE (E.symm s)).symm.trans (congrArg Subtype.val (E.apply_symm_apply s))
  have maps : MapsTo raw (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) (range (inclusion B true)) := by
    intro q hq
    let t : unitInterval := ⟨q.1, hq.1⟩
    change originalNormalArc1106 ID G e B₀ (inclusion B true q.2.val) b.val q.1 ∈ _
    rw [← hE q.2, ← hH (t, E q.2)]
    exact sF (H (t, E q.2))
  have hcopy : ContMDiff IF ID ∞ (fun y : V => inclusion B true y.val) :=
    (actualFirstCopy_contMDiff x d n hn W).comp contMDiff_subtype_val
  have hinsert : ContMDiff (𝓘(ℝ, ℝ).prod IF) (𝓘(ℝ, ℝ).prod ID) ∞
      (fun q : ℝ × V => (q.1, inclusion B true q.2.val)) :=
    contMDiff_id.prodMap hcopy
  intro q hq
  have hx : inclusion B true q.2.val ∈
      e.chart.symm '' pathBall (nativeChartMatrix ID G e.chart) e.chart.target z₀ r := by
    rw [← hE q.2]
    exact ball (E q.2).property
  have harc := originalNormalArc_joint_contMDiffAt_of_metric ID G e sm sym pos B₀ h₀ fit
    hx (ball b.property) hq.1
  have hraw : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod IF) ID ∞ raw
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) q :=
    (harc.comp q hinsert.contMDiffAt).contMDiffWithinAt
  exact (actualProjection_contMDiffOn_firstCopy x d n hn W (raw q) (maps hq)).comp q hraw maps

theorem actualFilledNormalArc_maps :
    letI := W.atlas
    ∀ (G : FibreTensor (M := DM) ID) (e : OrdinaryChart (M := DM) ID 4)
    {z₀ : V4} {D₀ : GC03Data (nativeChartMatrix ID G e.chart)
      {z₀} e.chart.target e.chart.target} (B₀ : GC05Data D₀)
    (V : TopologicalSpace.Opens F) (S : Set DM) (E : V ≃ₜ ↥S)
    (_hE : ∀ y : V, (E y).val = inclusion B true y.val) (b : ↥S)
    (H : (ContinuousMap.id ↥S).Homotopy (ContinuousMap.const ↥S b))
    (_hH : ∀ q : unitInterval × ↥S,
      (H q).val = originalNormalArc1106 ID G e B₀ q.2.val b.val q.1.val),
    MapsTo (actualFilledNormalArc x d n hn W G e B₀ b.val V)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V := by
  let := W.atlas
  intro G e z₀ D₀ B₀ V S E hE b H hH q hq
  let t : unitInterval := ⟨q.1, hq.1⟩
  rw [actualFilledNormalArc_agrees x d n hn W G e B₀ V S E hE b H hH (t, q.2)]
  exact (copyConjugateHomotopy E b H (t, q.2)).property

end ActualFilledFamily

#print axioms actualFilledNormalArc_agrees
#print axioms actualFilledNormalArc_contMDiffOn
#print axioms actualFilledNormalArc_maps

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
