import VerticalPart036
import TrivialKernel036
import FlatSourceRealize036
import IncomingPoint
import AddedFlat
import TestDensity036
import WeakClosure036
import FlatTwoForm036
import SignAt036
import PhysicalSeven
import FullGreen036
import ScalarCohomology036
import OutgoingCapGap
import RelativePoint
import OppositeExact036
import WeightedReading036
import ClosedIntersection036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart Knot036.Trivial Knot036.Clear Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P039OriginalChannelDensity P043ChannelMeasureTransport

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential

open OX07 SC24 SC22R1 SC25 Knot036.Forms Knot036.Pairing

open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram SourceMetricDensityPullback

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactSelectionBoundsAllInvariantTestForms

universe u

private theorem finite_pieces {M : Type} [TopologicalSpace M] [CompactSpace M]
    (N : NativeAtlasData M) :
    ∃ (s : Finset M) (I : s → N.Chart) (K : s → Set N.Model),
      (∀ j, IsCompact (K j)) ∧
      (∀ j, K j ⊆ N.domain (I j)) ∧
      (∀ p : M, ∃ j, p ∈ N.projection (I j) '' interior (K j)) := by
  classical
  have local_piece (p : M) :
      ∃ (i : N.Chart) (C : Set N.Model),
        IsCompact C ∧ C ⊆ N.domain i ∧ p ∈ N.projection i '' interior C := by
    obtain ⟨i, x, hx, he⟩ := N.covers p
    obtain ⟨C, hc, hi, hd⟩ := exists_compact_subset (N.domain_open i) hx
    exact ⟨i, C, hc, hd, x, hi, he⟩
  choose I K hK hd hp using local_piece
  let U (p : M) := N.projection (I p) '' interior (K p)
  have ho (p : M) : IsOpen (U p) :=
    N.projection_open (I p) _ isOpen_interior (interior_subset.trans (hd p))
  have cover : (univ : Set M) ⊆ ⋃ p, U p :=
    fun p _ => mem_iUnion.mpr ⟨p, hp p⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho cover
  refine ⟨s, (fun j => I j.val), (fun j => K j.val),
    (fun j => hK j.val), (fun j => hd j.val), ?_⟩
  intro p
  obtain ⟨q, hq, h⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨⟨q, hq⟩, h⟩

private theorem select_lifts {M : Type} [TopologicalSpace M]
    (N : NativeAtlasData M) (s : Finset M) (I : s → N.Chart)
    (K : s → Set N.Model) (hd : ∀ j, K j ⊆ N.domain (I j))
    (cover : ∀ p : M, ∃ j, p ∈ N.projection (I j) '' interior (K j)) :
    ∃ (a : M → s) (z : M → N.Model),
      (∀ p, z p ∈ K (a p)) ∧
      (∀ p, z p ∈ N.domain (I (a p)) ∧ N.projection (I (a p)) (z p) = p) := by
  have lift (p : M) :
      ∃ (j : s) (x : N.Model), x ∈ K j ∧ N.projection (I j) x = p := by
    obtain ⟨j, x, hx, he⟩ := cover p
    exact ⟨j, x, interior_subset hx, he⟩
  choose a z hz he using lift
  exact ⟨a, z, hz, fun p => ⟨hd _ (hz p), he p⟩⟩

private theorem sphere_lower_bound {M : Type} [TopologicalSpace M]
    (N : NativeAtlasData M) (g : NativeMetricData N) (i : N.Chart)
    (K : Set N.Model) (hc : IsCompact K) (hd : K ⊆ N.domain i) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : N.Model, ‖v‖ = 1 →
      c ≤ g.tensor i x v v := by
  let S : Set (N.Model × N.Model) := K ×ˢ Metric.sphere (0 : N.Model) 1
  let Q (t : N.Model × N.Model) := g.tensor i t.1 t.2 t.2
  have hs : IsCompact S := hc.prod (isCompact_sphere _ _)
  have hG : ContinuousOn (fun t : N.Model × N.Model => g.tensor i t.1) S :=
    (g.smooth i).continuousOn.comp continuous_fst.continuousOn (fun _ ht => hd ht.1)
  have hQ : ContinuousOn Q S :=
    (hG.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hpos (t : N.Model × N.Model) (ht : t ∈ S) : 0 < Q t := by
    apply g.positive i t.1 (hd ht.1)
    have ht' : ‖t.2‖ = 1 := by simpa [Metric.mem_sphere] using ht.2
    intro he
    simp [he] at ht'
  obtain ⟨c, hc₀, hmin⟩ := hs.exists_forall_le' hQ hpos
  refine ⟨c, hc₀, ?_⟩
  intro x hx v hv
  exact hmin (x, v) ⟨hx, by simpa [Metric.mem_sphere] using hv⟩

private theorem piece_bound {M : Type} [TopologicalSpace M]
    (N : NativeAtlasData M) (g : NativeMetricData N) (i : N.Chart)
    (K : Set N.Model) (hc : IsCompact K) (hd : K ⊆ N.domain i) :
    ∃ R : ℝ, ∀ x ∈ K, ∀ v : N.Model, g.tensor i x v v = 1 → ‖v‖ ≤ R := by
  obtain ⟨c, hc₀, hmin⟩ := sphere_lower_bound N g i K hc hd
  refine ⟨Real.sqrt c⁻¹, ?_⟩
  intro x hx v hv
  have hv₀ : v ≠ 0 := by
    intro he
    simp [he] at hv
  have hvpos := norm_pos_iff.mpr hv₀
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  have hq : g.tensor i x w w = (‖v‖ ^ 2)⁻¹ := by
    simp only [w, map_smul, smul_apply, smul_eq_mul, hv,
      mul_one]
    rw [← inv_pow, sq]
  have hle : c ≤ (‖v‖ ^ 2)⁻¹ := (hmin x hx w hw).trans_eq hq
  exact Real.le_sqrt_of_sq_le ((le_inv_comm₀ hc₀ (pow_pos hvpos 2)).mp hle)

private theorem bounded_selection :
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (N : NativeAtlasData M) (g : NativeMetricData N),
    ∃ (s : Finset M) (I : s → N.Chart) (K : s → Set N.Model)
      (a : M → s) (z : M → N.Model) (R : ℝ),
      (∀ j, IsCompact (K j)) ∧
      (∀ j, K j ⊆ N.domain (I j)) ∧
      (∀ p, z p ∈ K (a p)) ∧
      (∀ p, z p ∈ N.domain (I (a p)) ∧ N.projection (I (a p)) (z p) = p) ∧
      0 < R ∧
      (∀ j, ∀ x ∈ K j, ∀ v : N.Model, g.tensor (I j) x v v = 1 → ‖v‖ ≤ R) := by
  intro M _ _ _ N g
  obtain ⟨s, I, K, hc, hd, cover⟩ := finite_pieces N
  obtain ⟨a, z, hz, valid⟩ := select_lifts N s I K hd cover
  choose C hC using fun j => piece_bound N g (I j) (K j) (hc j) (hd j)
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨s, I, K, a, z, max 1 B, hc, hd, hz, valid,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro j x hx v hv
  exact (hC j x hx v hv).trans
    ((hB (mem_range_self j)).trans (le_max_right _ _))

private theorem coefficient_op_bound {M : Type} [TopologicalSpace M]
    (N : NativeAtlasData M) (s : Finset M) (I : s → N.Chart)
    (K : s → Set N.Model) (hc : ∀ j, IsCompact (K j))
    (hd : ∀ j, K j ⊆ N.domain (I j))
    (k : ℕ) (b : InvariantForm N k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∀ x ∈ K j, ‖b.coefficient (I j) x‖ ≤ B := by
  have piece (j : s) : ∃ C : ℝ, ∀ x ∈ K j, ‖b.coefficient (I j) x‖ ≤ C := by
    have hf : ContinuousOn (fun x => ‖b.coefficient (I j) x‖) (K j) :=
      ((b.smooth (I j)).continuousOn.mono (hd j)).norm
    obtain ⟨C, hC⟩ := (hc j).bddAbove_image hf
    exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
  choose C hC using piece
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro j x hx
  exact (hC j x hx).trans ((hB (mem_range_self j)).trans (le_max_right _ _))

private theorem all_unit_inputs {M : Type} [TopologicalSpace M]
    (N : NativeAtlasData M) (g : NativeMetricData N)
    (s : Finset M) (I : s → N.Chart) (K : s → Set N.Model)
    (hc : ∀ j, IsCompact (K j)) (hd : ∀ j, K j ⊆ N.domain (I j))
    (a : M → s) (z : M → N.Model) (hz : ∀ p, z p ∈ K (a p))
    (R : ℝ) (hR : 0 < R)
    (hunit : ∀ p, ∀ v : N.Model, g.tensor (I (a p)) (z p) v v = 1 → ‖v‖ ≤ R)
    (k : ℕ) (b : InvariantForm N k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ v : Fin k → N.Model,
      (∀ i, g.tensor (I (a p)) (z p) (v i) (v i) = 1) →
        ‖b.coefficient (I (a p)) (z p) v‖ ≤ C := by
  obtain ⟨B, hB, hcoeff⟩ := coefficient_op_bound N s I K hc hd k b
  refine ⟨B * R ^ k, mul_nonneg hB (pow_nonneg hR.le k), ?_⟩
  intro p v hv
  have hprod : (∏ i, ‖v i‖) ≤ R ^ k := by
    calc
      _ ≤ ∏ _i : Fin k, R :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hunit p _ (hv i))
      _ = R ^ k := by simp
  exact (ContinuousAlternatingMap.le_of_opNorm_le (hcoeff _ _ (hz p)) v).trans
    (mul_le_mul_of_nonneg_left hprod hB)

private theorem frame_gram {M : Type} [TopologicalSpace M]
    (N : NativeAtlasData M) (g : NativeMetricData N)
    (hdim : N.dimension = 4)
    (χ : M → N.Chart) (z : M → N.Model)
    (hz : ∀ p, z p ∈ N.domain (χ p)) :
    let F := fun (p : M) (i : Fin 4) =>
      Geometry.GG37.nativeMetricFrame N g (χ p) (z p) (Fin.cast hdim.symm i)
    ∀ p, ∀ i j : Fin 4, g.tensor (χ p) (z p) (F p i) (F p j) =
      if i = j then 1 else 0 := by
  intro F p i j
  have hinj : Function.Injective (Fin.cast hdim.symm) := by
    intro b c h
    exact Fin.ext (congrArg (fun v : Fin N.dimension => v.val) h)
  exact (Geometry.GG37.nativeMetricFrame_orthonormal N g (χ p) (z p)
    (hz p) (Fin.cast hdim.symm i) (Fin.cast hdim.symm j)).trans (by simp only [hinj.eq_iff])

private theorem one_form_sum {M : Type} [TopologicalSpace M]
    (N : NativeAtlasData M) (g : NativeMetricData N)
    (χ : M → N.Chart) (z : M → N.Model) (F : M → Fin 4 → N.Model)
    (hF : ∀ p, ∀ i, g.tensor (χ p) (z p) (F p i) (F p i) = 1)
    (a : InvariantForm N 1) (C : ℝ)
    (hC : ∀ p, ∀ v : Fin 1 → N.Model,
      (∀ i, g.tensor (χ p) (z p) (v i) (v i) = 1) →
        ‖a.coefficient (χ p) (z p) v‖ ≤ C) :
    ∀ p, (∑ i : Fin 4, ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤
      4 * C ^ 2 := by
  intro p
  calc
    _ ≤ ∑ _i : Fin 4, C ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hC p (fun _ => F p i) (fun _ => hF p i)) 2
    _ = 4 * C ^ 2 := by simp

theorem one_compact_selection_bounds_all_invariant_test_forms :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∃ (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model),
      (∀ p, z p ∈ CC.atlas.domain (χ p) ∧ CC.atlas.projection (χ p) (z p) = p) ∧
      (∃ (s : Finset CC.Base) (I : s → CC.atlas.Chart) (K : s → Set CC.atlas.Model)
        (a : CC.Base → s) (B : ℝ),
        (∀ j, IsCompact (K j)) ∧
        (∀ j, K j ⊆ CC.atlas.domain (I j)) ∧
        (∀ p, χ p = I (a p) ∧ z p ∈ K (a p)) ∧
        0 < B ∧
        (∀ j, ∀ y ∈ K j, ∀ v : CC.atlas.Model,
          CC.metric.tensor (I j) y v v = 1 → ‖v‖ ≤ B)) ∧
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p)
          (Fin.cast CC.dimension_four.symm i)
      (∀ p, ∀ i j : Fin 4, CC.metric.tensor (χ p) (z p) (F p i) (F p j) =
        if i = j then 1 else 0) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ p, ∀ i : Fin 4, ‖F p i‖ ≤ R) ∧
      (∀ k : ℕ, ∀ b : InvariantForm CC.atlas k, ∃ C : ℝ, 0 ≤ C ∧
        ∀ p, ∀ v : Fin k → CC.atlas.Model,
          (∀ i, CC.metric.tensor (χ p) (z p) (v i) (v i) = 1) →
            ‖b.coefficient (χ p) (z p) v‖ ≤ C) ∧
      (∀ a : InvariantForm CC.atlas 1, ∃ A : CC.Base → ℝ, Integrable A CC.measure ∧
        ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
          ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤ A p) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu CC
  let _ : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let _ : T2Space CC.Base := actualTwoCapAttachment_t2Space x d S.completion
  let _ : CompactSpace CC.Base := actualTwoCapAttachment_compactSpace x d S.completion
  obtain ⟨s, I, K, a, z, R, hc, hd, hz, valid, hpos, hb⟩ :=
    bounded_selection
      CC.Base CC.atlas CC.metric
  let χ (p : CC.Base) := I (a p)
  let F := fun (p : CC.Base) (i : Fin 4) =>
    Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p)
      (Fin.cast CC.dimension_four.symm i)
  have gram := frame_gram CC.atlas CC.metric CC.dimension_four χ z (fun p => (valid p).1)
  have hF (p : CC.Base) (i : Fin 4) :
      CC.metric.tensor (χ p) (z p) (F p i) (F p i) = 1 :=
    (gram p i i).trans (by simp)
  have hunit (p : CC.Base) (v : CC.atlas.Model) :
      CC.metric.tensor (χ p) (z p) v v = 1 → ‖v‖ ≤ R :=
    hb (a p) (z p) (hz p) v
  have hall := all_unit_inputs CC.atlas CC.metric s I K hc hd a z hz R hpos hunit
  refine ⟨χ, z, valid,
    ⟨s, I, K, a, R, hc, hd, fun p => ⟨rfl, hz p⟩, hpos, hb⟩,
    gram, ⟨R, hpos, fun p i => hunit p _ (hF p i)⟩, hall, ?_⟩
  intro b
  obtain ⟨C, _, hC⟩ := hall 1 b
  let A := fun _ : CC.Base => 4 * C ^ 2
  have hcont : Continuous A := continuous_const
  have hi : Integrable A CC.measure :=
    hcont.integrable_of_hasCompactSupport (isClosed_tsupport A).isCompact
  exact ⟨A, hi, Eventually.of_forall (one_form_sum CC.atlas CC.metric χ z F hF b C hC)⟩

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    ∃ (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model),
      (∀ p, z p ∈ CC.atlas.domain (χ p) ∧ CC.atlas.projection (χ p) (z p) = p) ∧
      (∃ (s : Finset CC.Base) (I : s → CC.atlas.Chart) (K : s → Set CC.atlas.Model)
        (a : CC.Base → s) (B : ℝ),
        (∀ j, IsCompact (K j)) ∧
        (∀ j, K j ⊆ CC.atlas.domain (I j)) ∧
        (∀ p, χ p = I (a p) ∧ z p ∈ K (a p)) ∧
        0 < B ∧
        (∀ j, ∀ y ∈ K j, ∀ v : CC.atlas.Model,
          CC.metric.tensor (I j) y v v = 1 → ‖v‖ ≤ B)) ∧
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p)
          (Fin.cast CC.dimension_four.symm i)
      (∀ p, ∀ i j : Fin 4, CC.metric.tensor (χ p) (z p) (F p i) (F p j) =
        if i = j then 1 else 0) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ p, ∀ i : Fin 4, ‖F p i‖ ≤ R) ∧
      (∀ k : ℕ, ∀ b : InvariantForm CC.atlas k, ∃ C : ℝ, 0 ≤ C ∧
        ∀ p, ∀ v : Fin k → CC.atlas.Model,
          (∀ i, CC.metric.tensor (χ p) (z p) (v i) (v i) = 1) →
            ‖b.coefficient (χ p) (z p) v‖ ≤ C) ∧
      (∀ a : InvariantForm CC.atlas 1, ∃ A : CC.Base → ℝ, Integrable A CC.measure ∧
        ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
          ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤ A p) := one_compact_selection_bounds_all_invariant_test_forms.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactSelectionBoundsAllInvariantTestForms
