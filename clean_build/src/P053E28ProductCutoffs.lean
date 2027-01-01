import P053E28ProductFrames
import P053E28Families
import P053E28WholeFamily

set_option quotPrecheck false
attribute [local instance] Classical.propDecidable

/-! Fixed original product profiles. The unchanged invariant square weight
is split into the original finite native chart factors, then into the two
actual orientation charts. A middle cutoff is chosen only once per finite
profile; every real chart translate keeps all three functions unchanged. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductCutoffs
open P038.Cutoffs P053E28 P053E28Refinement
open GG39bSquareCover GG39bNativeClosure GG39bFixedGrid

section FiniteProfileBudget
variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {κ : Type*} [Fintype κ] (chart : κ → (A).Chart) (K : κ → Set (A).Model)
  (c : ∀ a, NestedCutoffs A (chart a) (K a))

theorem finite_nested_single_bound (m j : ℕ) (hj : j ≤ m) (a : κ) (z : (A).Model) :
    ‖iteratedFDeriv ℝ j (c a).inner.value z‖ +
      ‖iteratedFDeriv ℝ j (c a).middle.value z‖ +
      ‖iteratedFDeriv ℝ j (c a).outer.value z‖ ≤ finiteCutoffJetBudget chart K c m := by
  apply (Finset.single_le_sum (s := Finset.univ)
    (f := fun b => ‖iteratedFDeriv ℝ j (c b).inner.value z‖ +
      ‖iteratedFDeriv ℝ j (c b).middle.value z‖ + ‖iteratedFDeriv ℝ j (c b).outer.value z‖)
    (fun b _ => add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (Finset.mem_univ a)).trans
  simpa only [sub_zero] using finite_nested_cutoff_jet_sum chart K c m j hj (fun _ => 0) z
#print axioms finite_nested_single_bound
end FiniteProfileBudget

section ProductProfile
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (L : X ≃L[ℝ] E × ℝ) (f η : E → ℝ)

theorem pulled_product_tsupport (b : ℝ → ℝ) :
    tsupport (fun z => f (L z).1 * b (L z).2) ⊆
      L ⁻¹' (tsupport f ×ˢ tsupport b) := by
  apply closure_minimal _ ((isClosed_closure.prod isClosed_closure).preimage L.continuous)
  intro z hz
  exact ⟨subset_tsupport f (fun h => hz (by simp [h])),
    subset_tsupport b (fun h => hz (by simp [h]))⟩

theorem product_guard_one_nhds
    (hη : ∀ᶠ z in 𝓝ˢ (tsupport f), η z = 1) :
    ∀ᶠ z in 𝓝ˢ (tsupport (fun w => f (L w).1 * bump (L w).2)),
      η (L z).1 * GG39bFixedGrid.guard (L z).2 = 1 := by
  rw [eventually_nhdsSet_iff_forall]
  intro z hz
  have hs := pulled_product_tsupport L f bump hz
  have hηz := hη.filter_mono (nhds_le_nhdsSet hs.1)
  have ht : ∀ᶠ t in 𝓝 (L z).2, GG39bFixedGrid.guard t = 1 := by
    have he : GG39bFixedGrid.translated 0 = GG39bFixedGrid.bump := by
      funext t
      simp only [GG39bFixedGrid.translated, sub_zero]
    have hz0 : (L z).2 ∈ tsupport (GG39bFixedGrid.translated 0) := by
      rw [he]
      exact hs.2
    have h0 := (GG39bFixedGrid.translatedGuard_one_nhdsSupport 0).filter_mono
      (nhds_le_nhdsSet hz0)
    simpa only [GG39bFixedGrid.translatedGuard,sub_zero] using h0
  have hc₁ : ContinuousAt (fun w : X => (L w).1) z := continuous_fst.comp L.continuous |>.continuousAt
  have hc₂ : ContinuousAt (fun w : X => (L w).2) z := continuous_snd.comp L.continuous |>.continuousAt
  filter_upwards [hc₁.eventually hηz,hc₂.eventually ht] with w hw₁ hw₂
  rw [hw₁,hw₂,one_mul]

end ProductProfile

theorem bump_range (t : ℝ) : 0 ≤ bump t ∧ bump t ≤ 1 := by
  have ha (r : ℝ) : 0 ≤ angle r ∧ angle r ≤ Real.pi / 2 := by
    unfold angle
    constructor
    · exact mul_nonneg (le_of_lt Real.pi_div_two_pos) (Real.smoothTransition.nonneg r)
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one r)
        (le_of_lt Real.pi_div_two_pos)
  have hs : 0 ≤ Real.sin (angle t) := Real.sin_nonneg_of_nonneg_of_le_pi (ha t).1
    ((ha t).2.trans (by linarith [Real.pi_pos]))
  have hc : 0 ≤ Real.cos (angle (t-1)) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [(ha (t-1)).1,Real.pi_pos],(ha (t-1)).2⟩
  constructor
  · exact mul_nonneg hs hc
  · change Real.sin (angle t) * Real.cos (angle (t-1)) ≤ 1
    exact mul_le_one₀ (Real.sin_le_one (angle t)) hc (Real.cos_le_one (angle (t-1)))

theorem guard_range (t : ℝ) : 0 ≤ GG39bFixedGrid.guard t ∧ GG39bFixedGrid.guard t ≤ 1 := by
  unfold GG39bFixedGrid.guard
  have ha := Real.smoothTransition.nonneg (t+2)
  have hb := Real.smoothTransition.nonneg (4-t)
  have hc := Real.smoothTransition.le_one (t+2)
  have hd := Real.smoothTransition.le_one (4-t)
  constructor
  · exact mul_nonneg ha hb
  · exact mul_le_one₀ hc hb hd

section GuardOverlap
variable {V Y : Type*} [Fintype V] [TopologicalSpace Y]
  (C : V × ℤ → Set Y) (time : Y → ℝ)

def guardBand (t : ℝ) : Finset ℤ := Finset.Icc (⌊t⌋-4) (⌊t⌋+2)

#check guardBand
#print axioms guardBand

set_option maxHeartbeats 60000 in
private theorem integer_interval_seven_card (a : ℤ) :
    (Finset.Icc (a-4) (a+2)).card = 7 := by
  calc
    (Finset.Icc (a-4) (a+2)).card = ((a+2)+1-(a-4)).toNat :=
      Int.card_Icc (a := a-4) (b := a+2)
    _ = (7 : ℤ).toNat := congrArg Int.toNat (by ring)
    _ = 7 := rfl

set_option maxHeartbeats 60000 in
theorem guardBand_card (t : ℝ) : (guardBand t).card = 7 :=
  integer_interval_seven_card (⌊t⌋ : ℤ)

#check guardBand_card
#print axioms guardBand_card

set_option maxHeartbeats 60000 in
theorem guardBand_mem (t : ℝ) (k : ℤ) (h : t ∈ Icc ((k:ℝ)-2) ((k:ℝ)+4)) :
    k ∈ guardBand t := by
  have hl : (((k-2 : ℤ) : ℝ)) ≤ t := by
    simpa only [Int.cast_sub, Int.cast_ofNat] using h.1
  have hu : t ≤ (((k+4 : ℤ) : ℝ)) := by
    simpa only [Int.cast_add, Int.cast_ofNat] using h.2
  have hlo : k-2 ≤ (⌊t⌋ : ℤ) := (Int.le_floor (a := t) (z := k-2)).mpr hl
  have hhi : (⌊t⌋ : ℤ) ≤ k+4 :=
    (Int.floor_mono hu).trans_eq (Int.floor_intCast (R := ℝ) (k+4))
  change k ∈ Finset.Icc ((⌊t⌋ : ℤ)-4) ((⌊t⌋ : ℤ)+2)
  exact Finset.mem_Icc.mpr
    ⟨(sub_le_iff_le_add).mpr hhi, (sub_le_iff_le_add).mp hlo⟩

#check guardBand_mem
#print axioms guardBand_mem

set_option maxHeartbeats 60000 in
theorem carrier_overlap
    (hband : ∀ v k p, p ∈ C (v,k) → time p ∈ Icc ((k:ℝ)-2) ((k:ℝ)+4))
    (p : Y) : {vk : V × ℤ | p ∈ C vk}.ncard ≤ Fintype.card V * 7 := by
  have hs : {vk : V × ℤ | p ∈ C vk} ⊆
      ↑((Finset.univ : Finset V).product (guardBand (time p))) := by
    rintro ⟨v,k⟩ hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ v,guardBand_mem _ _ (hband v k p hp)⟩
  exact (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans_eq (by
    rw [Set.ncard_coe_finset]
    exact (Finset.card_product (Finset.univ : Finset V) (guardBand (time p))).trans
      (by rw [Finset.card_univ,guardBand_card]))

#check carrier_overlap
#print axioms carrier_overlap

set_option maxHeartbeats 60000 in
theorem carrier_locallyFinite
    (hband : ∀ v k p, p ∈ C (v,k) → time p ∈ Icc ((k:ℝ)-2) ((k:ℝ)+4))
    (ht : Continuous time) : LocallyFinite C := by
  have hl : LocallyFinite (fun k : ℤ => Icc ((k:ℝ)-2) ((k:ℝ)+4)) := by
    apply locallyFinite_Icc_of_tendsto
    · simpa only [sub_eq_add_neg] using
        (Filter.tendsto_atTop_add_const_right Filter.atTop (-2:ℝ)
          (tendsto_intCast_atTop_atTop : Filter.Tendsto (fun k : ℤ => (k:ℝ)) Filter.atTop Filter.atTop))
    · exact Filter.tendsto_atBot_add_const_right Filter.atBot (4:ℝ)
        (tendsto_intCast_atBot_iff.mpr Filter.tendsto_id)
  intro p
  obtain ⟨N,hN,hfin⟩ := hl (time p)
  refine ⟨time ⁻¹' N,ht.continuousAt.preimage_mem_nhds hN,?_⟩
  apply ((Set.toFinite (univ : Set V)).prod hfin).subset
  rintro ⟨v,k⟩ ⟨q,hq,hqN⟩
  exact ⟨mem_univ _,⟨time q,hband v k q hq,hqN⟩⟩
#check carrier_overlap
#print axioms carrier_overlap
#check carrier_locallyFinite
#print axioms carrier_locallyFinite
end GuardOverlap

set_option maxHeartbeats 60000 in
theorem integer_guard_finite_or_high (low high t : ℝ) (k : ℤ)
    (hlo : low < t) (hhi : t ≤ (k : ℝ)+4) :
    k ∈ Finset.Icc (⌊low⌋-4) (⌈high⌉+2) ∨ high ≤ (k : ℝ)-2 := by
  have hu : t ≤ (((k+4 : ℤ) : ℝ)) := by
    simpa only [Int.cast_add,Int.cast_ofNat] using hhi
  have hlower : (⌊low⌋ : ℤ)-4 ≤ k := (sub_le_iff_le_add).mpr
    ((Int.floor_mono (hlo.le.trans hu)).trans_eq (Int.floor_intCast (R := ℝ) (k+4)))
  by_cases hk : k ≤ (⌈high⌉ : ℤ)+2
  · exact Or.inl (Finset.mem_Icc.mpr ⟨hlower,hk⟩)
  · right
    have hceil := Int.le_ceil high
    have hi : (⌈high⌉ : ℤ)+2 < k := lt_of_not_ge hk
    have hr : ((⌈high⌉ : ℤ) : ℝ)+2 < (k : ℝ) := by exact_mod_cast hi
    linarith

section CoordinateRange
variable {E F H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [Fintype ι]
  (e : ι → OpenPartialHomeomorph M F)
  (p : Data I M ι univ (fun i => (e i).source))

theorem coordinate_scalar_range (i : ι) (z : F) :
    0 ≤ coordinate (e i) (p.scalar i) z ∧ coordinate (e i) (p.scalar i) z ≤ 1 := by
  by_cases hz : z ∈ (e i).target
  · simp only [coordinate,if_pos hz]
    have hn := p.nonnegative i ((e i).symm z)
    have hsum := p.square_sum ((e i).symm z) (mem_univ _)
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => p.scalar j ((e i).symm z)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hsum] at hle
    exact ⟨hn,le_of_sq_le_sq (by simpa only [one_pow] using hle) zero_le_one⟩
  · simp [coordinate,hz]

theorem coordinate_guard_range (i : ι) (z : F) :
    0 ≤ coordinate (e i) (p.guard i) z ∧ coordinate (e i) (p.guard i) z ≤ 1 := by
  by_cases hz : z ∈ (e i).target
  · simpa only [coordinate,if_pos hz] using
      And.intro (p.guard_nonnegative i ((e i).symm z)) (p.guard_le_one i ((e i).symm z))
  · simp [coordinate,hz]
#print axioms coordinate_scalar_range
#print axioms coordinate_guard_range
end CoordinateRange

/-- Transfer the original guard plateau using its actual fields. The
manifold model of the boundary does not become a coordinate-output model. -/
theorem coordinate_guard_one_from_fields
    {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph M F) (f η : M → ℝ)
    (hc : HasCompactSupport f) (hsub : tsupport f ⊆ e.source)
    (hguard : ∀ᶠ y in 𝓝ˢ (tsupport f), η y = 1) :
    ∀ᶠ z in 𝓝ˢ (tsupport (coordinate e f)), coordinate e η z = 1 := by
  rw [eventually_nhdsSet_iff_forall]
  intro z hz
  obtain ⟨y,hy,hyz⟩ := coordinate_tsupport e f hc hsub hz
  have hyU := hsub hy
  have hzT : z ∈ e.target := hyz ▸ e.map_source hyU
  have hη : ∀ᶠ w in 𝓝 (e.symm z), η w = 1 := by
    have hi : e.symm z ∈ tsupport f := by
      rw [← hyz,e.left_inv hyU]
      exact hy
    exact hguard.filter_mono (nhds_le_nhdsSet hi)
  have he := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hzT)
  filter_upwards [he.eventually hη,e.open_target.mem_nhds hzT] with w hw ht
  simp only [coordinate,if_pos ht,hw]

#print axioms coordinate_guard_one_from_fields

open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative
open Geometry.GG41ProductMeasure
open P037OrientedCharts P037OriginalProduct P053E28ProductFrames

#check originalProductCoordinates


section Incoming
variable (n : ℕ) (hn : 0 < n)
local notation "Dₛ" => incomingData n hn
local notation "Cₛ" => incomingFixedBoundaryChart
local notation "Aₛ" => P037ProductOriented.incomingCylinderAtlas
local notation "Aᵣ" => incomingCylinderNativeAtlas
local notation "εₛ" => P037ProductCalibration.incomingCylinderSign

def incomingSpatial (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) : BoundaryCoord → ℝ :=
  coordinate (Cₛ ij.1) (if g then (Dₛ).guard ij else (Dₛ).scalar ij)

theorem incomingSpatial_compact (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) :
    HasCompactSupport (incomingSpatial n hn g ij) := by
  cases g
  · exact coordinate_compact _ _ (HasCompactSupport.of_compactSpace _) ((Dₛ).support_subordinate ij)
  · exact coordinate_compact _ _ (HasCompactSupport.of_compactSpace _) ((Dₛ).guard_support ij)

theorem incomingSpatial_smooth (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) :
    ContDiff ℝ ∞ (incomingSpatial n hn g ij) := by
  cases g
  · exact coordinate_smooth _ _ (HasCompactSupport.of_compactSpace _) ((Dₛ).support_subordinate ij)
      ((Dₛ).smooth ij) (incomingFixedBoundaryChart_native_smooth ij.1).2
  · exact coordinate_smooth _ _ (HasCompactSupport.of_compactSpace _) ((Dₛ).guard_support ij)
      ((Dₛ).guard_smooth ij) (incomingFixedBoundaryChart_native_smooth ij.1).2

theorem incomingSpatial_support (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) :
    tsupport (incomingSpatial n hn g ij) ⊆ (Cₛ ij.1).target := by
  cases g
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := coordinate_tsupport (Cₛ ij.1) ((Dₛ).scalar ij)
      (HasCompactSupport.of_compactSpace _) ((Dₛ).support_subordinate ij) hz
    exact (Cₛ ij.1).map_source ((Dₛ).support_subordinate ij hy)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := coordinate_tsupport (Cₛ ij.1) ((Dₛ).guard ij)
      (HasCompactSupport.of_compactSpace _) ((Dₛ).guard_support ij) hz
    exact (Cₛ ij.1).map_source ((Dₛ).guard_support ij hy)

theorem incomingSpatial_range (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) (z : BoundaryCoord) :
    0 ≤ incomingSpatial n hn g ij z ∧ incomingSpatial n hn g ij z ≤ 1 := by
  cases g
  · by_cases hz : z ∈ (Cₛ ij.1).target
    · change 0 ≤ coordinate (Cₛ ij.1) ((Dₛ).scalar ij) z ∧
        coordinate (Cₛ ij.1) ((Dₛ).scalar ij) z ≤ 1
      simpa only [coordinate,if_pos hz,incomingData] using
        And.intro ((Dₛ).nonnegative ij ((Cₛ ij.1).symm z))
          (data_scalar_le_one GG39bActualBoundary.incomingCover
            (GG39bInvariantBoundary.incomingCover n hn) ij ((Cₛ ij.1).symm z))
    · simp only [incomingSpatial,Bool.false_eq_true,ite_false,coordinate,if_neg hz,le_refl,zero_le_one,and_self]
  · by_cases hz : z ∈ (Cₛ ij.1).target
    · change 0 ≤ coordinate (Cₛ ij.1) ((Dₛ).guard ij) z ∧
        coordinate (Cₛ ij.1) ((Dₛ).guard ij) z ≤ 1
      simpa only [coordinate,if_pos hz] using
        And.intro ((Dₛ).guard_nonnegative ij ((Cₛ ij.1).symm z))
          ((Dₛ).guard_le_one ij ((Cₛ ij.1).symm z))
    · simp only [incomingSpatial,ite_true,coordinate,if_neg hz,le_refl,zero_le_one,and_self]

def incomingRawProfile (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) (z : E4) : ℝ :=
  if g then GG39bGuardEstimates.generator (incomingSpatial n hn true ij) (originalProductCoordinates z)
  else GG39bFixedGrid.chartGenerator (incomingSpatial n hn false ij) (originalProductCoordinates z)

theorem incomingRawProfile_compact (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) :
    HasCompactSupport (incomingRawProfile n hn g ij) := by
  cases g
  · exact (GG39bFixedGrid.chartGenerator_compact (incomingSpatial_compact n hn false ij)).comp_homeomorph
      originalProductCoordinates.toHomeomorph
  · exact (GG39bGuardEstimates.generator_compact (incomingSpatial_compact n hn true ij)).comp_homeomorph
      originalProductCoordinates.toHomeomorph

theorem incomingRawProfile_smooth (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) :
    ContDiff ℝ ∞ (incomingRawProfile n hn g ij) := by
  cases g
  · exact (GG39bFixedGrid.chartGenerator_smooth (incomingSpatial_smooth n hn false ij)).comp
      originalProductCoordinates.contDiff
  · exact (GG39bGuardEstimates.generator_smooth (incomingSpatial_smooth n hn true ij)).comp
      originalProductCoordinates.contDiff

theorem incomingRawProfile_support (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) :
    tsupport (incomingRawProfile n hn g ij) ⊆ (Aᵣ).domain (ij.1,0) := by
  intro z hz
  have hs : (originalProductCoordinates z).1 ∈ tsupport (incomingSpatial n hn g ij) := by
    cases g
    · exact (pulled_product_tsupport originalProductCoordinates (incomingSpatial n hn false ij) bump hz).1
    · exact (pulled_product_tsupport originalProductCoordinates (incomingSpatial n hn true ij) GG39bFixedGrid.guard hz).1
  exact ⟨mem_univ _,incomingSpatial_support n hn g ij hs,mem_univ _⟩

theorem incomingRawProfile_range (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) (z : E4) :
    0 ≤ incomingRawProfile n hn g ij z ∧ incomingRawProfile n hn g ij z ≤ 1 := by
  have hs := incomingSpatial_range n hn g ij (originalProductCoordinates z).1
  cases g
  · have ht := bump_range (originalProductCoordinates z).2
    change 0 ≤ _ * _ ∧ _ * _ ≤ 1
    exact ⟨mul_nonneg hs.1 ht.1,mul_le_one₀ hs.2 ht.1 ht.2⟩
  · have ht := guard_range (originalProductCoordinates z).2
    change 0 ≤ _ * _ ∧ _ * _ ≤ 1
    exact ⟨mul_nonneg hs.1 ht.1,mul_le_one₀ hs.2 ht.1 ht.2⟩

theorem incomingRawProfile_one (ij : IncomingChartIndex × IncomingChartIndex) :
    ∀ᶠ z in 𝓝ˢ (tsupport (incomingRawProfile n hn false ij)), incomingRawProfile n hn true ij z = 1 :=
  product_guard_one_nhds originalProductCoordinates
    (incomingSpatial n hn false ij) (incomingSpatial n hn true ij)
    (coordinate_guard_one_from_fields (Cₛ ij.1) ((Dₛ).scalar ij) ((Dₛ).guard ij)
      (HasCompactSupport.of_compactSpace _) ((Dₛ).support_subordinate ij) ((Dₛ).guard_one_nhds ij))

#print axioms incomingRawProfile_one

/-- Actual original sign refinement; both pieces add back to the same
original scalar square in raw coordinates. -/
def incomingProfile (g : Bool) (v : (IncomingChartIndex × IncomingChartIndex) × Bool) (z : E4) : ℝ :=
  signRestricted (εₛ (v.1.1,0)) (signValue v.2) (incomingRawProfile n hn g v.1)
    ((signEquiv (m := 4) v.2).symm z)

theorem incomingProfile_compact (g : Bool) (v : (IncomingChartIndex × IncomingChartIndex) × Bool) :
    HasCompactSupport (incomingProfile n hn g v) :=
  (signRestricted_compact _ _ _ (incomingRawProfile_compact n hn g v.1)).comp_homeomorph
    (signEquiv (m := 4) v.2).symm.toHomeomorph

theorem incomingProfile_smooth (g : Bool) (v : (IncomingChartIndex × IncomingChartIndex) × Bool) :
    ContDiff ℝ ∞ (incomingProfile n hn g v) :=
  (signRestricted_smooth _ _ _ (incomingRawProfile_support n hn g v.1)
    (P037ProductCalibration.incomingCylinder_locallyConstant (v.1.1,0)) (incomingRawProfile_smooth n hn g v.1)).comp
      (signEquiv (m := 4) v.2).symm.contDiff

theorem incomingProfile_support (g : Bool) (v : (IncomingChartIndex × IncomingChartIndex) × Bool) :
    tsupport (incomingProfile n hn g v) ⊆ (Aₛ).domain ((v.1.1,0),v.2) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := linear_profile_tsupport (signEquiv (m := 4) v.2)
    (signRestricted (εₛ (v.1.1,0)) (signValue v.2) (incomingRawProfile n hn g v.1))
    (signRestricted_compact _ _ _ (incomingRawProfile_compact n hn g v.1)) hz
  rw [P053E28ProductFrames.incoming_domain_readback]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨incomingRawProfile_support n hn g v.1 (signRestricted_tsupport _ _ _ hw),
    signRestricted_sign _ _ _ (incomingRawProfile_support n hn g v.1)
      (P037ProductCalibration.incomingCylinder_locallyConstant (v.1.1,0)) w hw⟩

theorem incomingProfile_range (g : Bool) (v : (IncomingChartIndex × IncomingChartIndex) × Bool) (z : E4) :
    0 ≤ incomingProfile n hn g v z ∧ incomingProfile n hn g v z ≤ 1 :=
  signRestricted_range _ _ _ (incomingRawProfile_range n hn g v.1) _

theorem incomingProfile_one (v : (IncomingChartIndex × IncomingChartIndex) × Bool) :
    ∀ᶠ z in 𝓝ˢ (tsupport (incomingProfile n hn false v)), incomingProfile n hn true v z = 1 :=
  linear_profile_one_nhds (signEquiv (m := 4) v.2)
    (signRestricted (εₛ (v.1.1,0)) (signValue v.2) (incomingRawProfile n hn false v.1))
    (signRestricted_compact _ _ _ (incomingRawProfile_compact n hn false v.1)) _
    (signRestricted_one_nhds _ _ _ (incomingRawProfile_support n hn false v.1)
      (P037ProductCalibration.incomingCylinder_locallyConstant (v.1.1,0)) _ (incomingRawProfile_one n hn v.1))

#print axioms incomingProfile_one

def incomingFixedNested (v : (IncomingChartIndex × IncomingChartIndex) × Bool) :
    NestedCutoffs Aₛ ((v.1.1,0),v.2) ∅ :=
  guardedNested (A := Aₛ) _ (incomingProfile n hn false v) (incomingProfile n hn true v)
    (incomingProfile_smooth n hn false v) (incomingProfile_smooth n hn true v)
    (incomingProfile_compact n hn false v) (incomingProfile_compact n hn true v)
    (incomingProfile_support n hn false v) (incomingProfile_support n hn true v)
    (incomingProfile_range n hn false v) (incomingProfile_range n hn true v)
    (incomingProfile_one n hn v) (fun _ _ _ => rfl)

theorem incomingFixedNested_readback (v : (IncomingChartIndex × IncomingChartIndex) × Bool) :
    (incomingFixedNested n hn v).inner.value = incomingProfile n hn false v ∧
    (incomingFixedNested n hn v).outer.value = incomingProfile n hn true v ∧
    (incomingFixedNested n hn v).outer.carrier = tsupport (incomingProfile n hn true v) :=
  guardedNested_readback (A := Aₛ) _ (incomingProfile n hn false v) (incomingProfile n hn true v)
    (incomingProfile_smooth n hn false v) (incomingProfile_smooth n hn true v)
    (incomingProfile_compact n hn false v) (incomingProfile_compact n hn true v)
    (incomingProfile_support n hn false v) (incomingProfile_support n hn true v)
    (incomingProfile_range n hn false v) (incomingProfile_range n hn true v)
    (incomingProfile_one n hn v) (fun _ _ _ => rfl)

/-- The infinite chart index does not occur in the one-time finite choice. -/
def incomingNested (v : (IncomingChartIndex × IncomingChartIndex) × Bool) (a : ℝ) :
    NestedCutoffs Aₛ ((v.1.1,a),v.2) ∅ :=
  rechartNested (incomingFixedNested n hn v) (P053E28ProductFrames.incoming_domain_translate v.1.1 0 a v.2)
    (fun _ _ _ => rfl)

theorem incomingNested_same_profiles (v : (IncomingChartIndex × IncomingChartIndex) × Bool) (a : ℝ) :
    (incomingNested n hn v a).inner.value = (incomingFixedNested n hn v).inner.value ∧
    (incomingNested n hn v a).middle.value = (incomingFixedNested n hn v).middle.value ∧
    (incomingNested n hn v a).outer.value = (incomingFixedNested n hn v).outer.value ∧
    (incomingNested n hn v a).outer.carrier = (incomingFixedNested n hn v).outer.carrier :=
  ⟨rfl,rfl,rfl,rfl⟩


/-- All actual grid translates use exactly the original finite profile in
their own shifted chart, with the original native spatial cutoff factor. -/
theorem incomingNested_inner_actual
    (v : (IncomingChartIndex × IncomingChartIndex) × Bool) (k : ℤ) (z : E4)
    (hz : z ∈ (Aₛ).domain ((v.1.1,-(k : ℝ)),v.2)) :
    (incomingNested n hn v (-(k : ℝ))).inner.value z =
      GG39bActualBoundary.incomingCover.scalar v.1.1 (((Aₛ).projection ((v.1.1,-(k : ℝ)),v.2) z).1) *
        GG39bInvariantBoundary.incomingScalar n hn v.1.2 k ((Aₛ).projection ((v.1.1,-(k : ℝ)),v.2) z) := by
  have hd := (P053E28ProductFrames.incoming_domain_readback v.1.1 (-(k : ℝ)) v.2 z).mp hz
  have hs : εₛ (v.1.1,0) ((signEquiv (m := 4) v.2).symm z) = signValue v.2 := hd.2
  have hsp : (originalProductCoordinates ((signEquiv (m := 4) v.2).symm z)).1 ∈
      (Cₛ v.1.1).target := hd.1.2.1
  change (incomingFixedNested n hn v).inner.value z = _
  rw [(incomingFixedNested_readback n hn v).1]
  simp only [incomingProfile,signRestricted,if_pos hs,incomingRawProfile,Bool.false_eq_true,
    ite_false,GG39bFixedGrid.chartGenerator,incomingSpatial,coordinate,if_pos hsp]
  change (_ * _) * bump _ = _ * (_ * bump (_ - (-(k : ℝ)) - (k : ℝ)))
  rw [sub_neg_eq_add,add_sub_cancel_right,mul_assoc]
  rfl

theorem incomingNested_guard_actual
    (v : (IncomingChartIndex × IncomingChartIndex) × Bool) (k : ℤ) (z : E4)
    (hz : z ∈ (Aₛ).domain ((v.1.1,-(k : ℝ)),v.2)) :
    (incomingNested n hn v (-(k : ℝ))).outer.value z =
      GG39bActualBoundary.incomingCover.guard v.1.1 (((Aₛ).projection ((v.1.1,-(k : ℝ)),v.2) z).1) *
        GG39bInvariantBoundary.incomingGuard n hn v.1.2 k ((Aₛ).projection ((v.1.1,-(k : ℝ)),v.2) z) := by
  have hd := (P053E28ProductFrames.incoming_domain_readback v.1.1 (-(k : ℝ)) v.2 z).mp hz
  have hs : εₛ (v.1.1,0) ((signEquiv (m := 4) v.2).symm z) = signValue v.2 := hd.2
  have hsp : (originalProductCoordinates ((signEquiv (m := 4) v.2).symm z)).1 ∈
      (Cₛ v.1.1).target := hd.1.2.1
  change (incomingFixedNested n hn v).outer.value z = _
  rw [(incomingFixedNested_readback n hn v).2.1]
  simp only [incomingProfile,signRestricted,if_pos hs,incomingRawProfile,ite_true,
    GG39bGuardEstimates.generator,incomingSpatial,coordinate,if_pos hsp]
  change (_ * _) * GG39bFixedGrid.guard _ = _ * (_ * GG39bFixedGrid.guard (_ - (-(k : ℝ)) - (k : ℝ)))
  rw [sub_neg_eq_add,add_sub_cancel_right,mul_assoc]
  rfl

def incomingCutoffBudget (m : ℕ) : ℝ :=
  finiteCutoffJetBudget (A := Aₛ) (fun v : (IncomingChartIndex × IncomingChartIndex) × Bool => ((v.1.1,0),v.2))
    (fun _ => ∅) (incomingFixedNested n hn) m

theorem incoming_all_translated_cutoff_jets (m j : ℕ) (hj : j ≤ m)
    (shift : (IncomingChartIndex × IncomingChartIndex) × Bool → ℝ) (z : E4) :
    (∑ v : (IncomingChartIndex × IncomingChartIndex) × Bool,
      (‖iteratedFDeriv ℝ j (incomingNested n hn v (shift v)).inner.value z‖ +
       ‖iteratedFDeriv ℝ j (incomingNested n hn v (shift v)).middle.value z‖ +
       ‖iteratedFDeriv ℝ j (incomingNested n hn v (shift v)).outer.value z‖)) ≤
        incomingCutoffBudget n hn m := by
  simpa only [incomingNested,incomingCutoffBudget,rechartNested_inner,
    rechartNested_middle,rechartNested_outer,sub_zero] using finite_nested_cutoff_jet_sum (A := Aₛ)
    (fun v : (IncomingChartIndex × IncomingChartIndex) × Bool => ((v.1.1,0),v.2)) (fun _ => ∅)
    (incomingFixedNested n hn) m j hj (fun _ => 0) z


/-- The actual enlarged support image of the SAME outer cutoff. -/
def incomingEnlarged (vk : ((IncomingChartIndex × IncomingChartIndex) × Bool) × ℤ) : Set (IncomingCylinder) :=
  (Aₛ).projection ((vk.1.1.1,-(vk.2 : ℝ)),vk.1.2) ''
    (incomingNested n hn vk.1 (-(vk.2 : ℝ))).outer.carrier

theorem incomingEnlarged_time (v : (IncomingChartIndex × IncomingChartIndex) × Bool) (k : ℤ)
    (p : IncomingCylinder) (hp : p ∈ incomingEnlarged n hn (v,k)) :
    p.2 ∈ Icc ((k:ℝ)-2) ((k:ℝ)+4) := by
  obtain ⟨z,hz,rfl⟩ := hp
  change z ∈ (incomingFixedNested n hn v).outer.carrier at hz
  rw [(incomingFixedNested_readback n hn v).2.2] at hz
  obtain ⟨w,hw,rfl⟩ := linear_profile_tsupport (signEquiv (m := 4) v.2)
    (signRestricted (εₛ (v.1.1,0)) (signValue v.2) (incomingRawProfile n hn true v.1))
    (signRestricted_compact _ _ _ (incomingRawProfile_compact n hn true v.1)) hz
  have hr := signRestricted_tsupport _ _ _ hw
  have hg := (pulled_product_tsupport originalProductCoordinates (incomingSpatial n hn true v.1) GG39bFixedGrid.guard hr).2
  have ht := guard_tsupport hg
  change (originalProductCoordinates ((signEquiv (m := 4) v.2).symm
    ((signEquiv (m := 4) v.2) w))).2 - (-(k:ℝ)) ∈ _
  rw [ContinuousLinearEquiv.symm_apply_apply,sub_neg_eq_add]
  constructor <;> linarith [ht.1,ht.2]

theorem incoming_enlarged_overlap (p : IncomingCylinder) :
    {vk : ((IncomingChartIndex × IncomingChartIndex) × Bool) × ℤ | p ∈ incomingEnlarged n hn vk}.ncard ≤
      Fintype.card ((IncomingChartIndex × IncomingChartIndex) × Bool) * 7 :=
  carrier_overlap (incomingEnlarged n hn) Prod.snd (incomingEnlarged_time n hn) p

theorem incoming_enlarged_locallyFinite : LocallyFinite (incomingEnlarged n hn) :=
  carrier_locallyFinite (incomingEnlarged n hn) Prod.snd (incomingEnlarged_time n hn) continuous_snd


/-- The original orientation supplier proves that the two actual sign
pieces recover the same raw local profile square. -/
theorem incoming_original_sign_square (ij : IncomingChartIndex × IncomingChartIndex) (z : E4) :
    incomingProfile n hn false (ij,true) (signEquiv (m := 4) true z)^2 +
      incomingProfile n hn false (ij,false) (signEquiv (m := 4) false z)^2 =
        incomingRawProfile n hn false ij z ^ 2 := by
  simp only [incomingProfile,ContinuousLinearEquiv.symm_apply_apply,signValue,ite_true,ite_false]
  exact signRestricted_square (εₛ (ij.1,0)) (incomingRawProfile n hn false ij) z
    (P037ProductCalibration.incomingCylinder_square (ij.1,0) z)

theorem incoming_original_native_smooth (ik : IncomingChartIndex × ℤ) (ia : (Aₛ).Chart) :
    ContDiffOn ℝ ∞ (fun z => GG39bCylinders.incomingField n hn false ik
      ((Aₛ).projection ia z)) ((Aₛ).domain ia) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (GG39bCylinders.incoming_smooth n hn false ik).comp_contMDiffOn
    (P037OrientedCharts.refinedChart SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData.sign
      P037ProductCalibration.incomingCylinderData.locally_constant ia).contMDiffOn_invFun

theorem incoming_refined_native_smooth (ijk : (IncomingChartIndex × IncomingChartIndex) × ℤ) (ia : (Aₛ).Chart) :
    ContDiffOn ℝ ∞ (fun z => GG39bProductTail.scalar (Dₛ) ijk.1 ijk.2
      ((Aₛ).projection ia z)) ((Aₛ).domain ia) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (GG39bProductTail.scalar_smooth (Dₛ) ijk.1 ijk.2).comp_contMDiffOn
    (P037OrientedCharts.refinedChart SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData.sign
      P037ProductCalibration.incomingCylinderData.locally_constant ia).contMDiffOn_invFun

section IncomingCoreReadback
universe v
variable (F : (Aₛ).Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport Aₛ F)

def incomingOriginalCut (ik : IncomingChartIndex × ℤ) :=
  nativeScalar Aₛ F R (GG39bCylinders.incomingField n hn false ik)
    (incoming_original_native_smooth n hn ik)

def incomingRefinedCut (ijk : (IncomingChartIndex × IncomingChartIndex) × ℤ) :=
  nativeScalar Aₛ F R (GG39bProductTail.scalar (Dₛ) ijk.1 ijk.2)
    (incoming_refined_native_smooth n hn ijk)

/-- Exact reconstruction of each unchanged original square-weight action
on the actual original positive native core. -/
theorem incoming_original_term_reconstruction (j : IncomingChartIndex) (k : ℤ)
    (u : NativeCompactCore.Core Aₛ F R) :
    ∑ i : IncomingChartIndex, incomingRefinedCut n hn F R ((i,j),k)
      (incomingRefinedCut n hn F R ((i,j),k) u) =
      incomingOriginalCut n hn F R (j,k) (incomingOriginalCut n hn F R (j,k) u) := by
  apply NativeCompactCore.ext
  intro ia z
  simp only [Submodule.coe_sum,Finset.sum_apply,incomingRefinedCut,incomingOriginalCut,
    nativeScalar_apply,smul_smul,← pow_two]
  rw [← Finset.sum_smul]
  congr 1
  exact incoming_original_square n hn j k ((Aₛ).projection ia z)

theorem incoming_original_term_distribution {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core Aₛ F R →ₗ[ℝ] G) (j : IncomingChartIndex) (k : ℤ)
    (u : NativeCompactCore.Core Aₛ F R) :
    ∑ i : IncomingChartIndex, T (incomingRefinedCut n hn F R ((i,j),k)
      (incomingRefinedCut n hn F R ((i,j),k) u)) =
      T (incomingOriginalCut n hn F R (j,k) (incomingOriginalCut n hn F R (j,k) u)) := by
  rw [← map_sum,incoming_original_term_reconstruction]

theorem incoming_original_distribution_reconstruction {G : Type*}
    [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core Aₛ F R →ₗ[ℝ] G)
    (u : NativeCompactCore.Core Aₛ F R) :
    ∃ J : Finset (IncomingChartIndex × ℤ), ∑ jk ∈ J,
      T (incomingOriginalCut n hn F R jk (incomingOriginalCut n hn F R jk u)) = T u :=
  native_locallyFinite_distribution Aₛ F R
    (GG39bCylinders.incomingField n hn false) (incoming_original_native_smooth n hn)
    (GG39bCylinders.incoming_locallyFinite n hn false)
    (P053E28ActualCylinder.incoming_partition_square n hn) T u
end IncomingCoreReadback

/-- Pointwise summation uses the original enlarged support overlap and
allows every chart to be evaluated at its own actual coordinates. -/
def incomingActive (p : IncomingCylinder) :
    Finset (((IncomingChartIndex × IncomingChartIndex) × Bool) × ℤ) :=
  ((incoming_enlarged_locallyFinite n hn).point_finite p).toFinset

theorem incomingActive_card (p : IncomingCylinder) :
    (incomingActive n hn p).card ≤ Fintype.card ((IncomingChartIndex × IncomingChartIndex) × Bool) * 7 := by
  have h := incoming_enlarged_overlap n hn p
  rw [Set.ncard_eq_toFinset_card _ ((incoming_enlarged_locallyFinite n hn).point_finite p)] at h
  exact h

theorem incoming_active_cutoff_jet_sum (m j : ℕ) (hj : j ≤ m)
    (p : IncomingCylinder)
    (z : (((IncomingChartIndex × IncomingChartIndex) × Bool) × ℤ) → E4) :
    (∑ vk ∈ incomingActive n hn p,
      (‖iteratedFDeriv ℝ j (incomingNested n hn vk.1 (-(vk.2 : ℝ))).inner.value (z vk)‖ +
       ‖iteratedFDeriv ℝ j (incomingNested n hn vk.1 (-(vk.2 : ℝ))).middle.value (z vk)‖ +
       ‖iteratedFDeriv ℝ j (incomingNested n hn vk.1 (-(vk.2 : ℝ))).outer.value (z vk)‖)) ≤
      ((Fintype.card ((IncomingChartIndex × IncomingChartIndex) × Bool) * 7 : ℕ) : ℝ) *
        incomingCutoffBudget n hn m := by
  apply finite_overlap_sum_bound _ _ _ _
    (finiteCutoffJetBudget_nonneg _ _ _ m) (incomingActive_card n hn p)
  intro vk _
  exact finite_nested_single_bound (A := Aₛ)
    (fun v : (IncomingChartIndex × IncomingChartIndex) × Bool => ((v.1.1,0),v.2))
    (fun _ => ∅) (incomingFixedNested n hn) m j hj vk.1 (z vk)

#print axioms incoming_original_term_reconstruction
#print axioms incoming_original_distribution_reconstruction
#print axioms incoming_active_cutoff_jet_sum
end Incoming


section Outgoing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local instance : CompactSpace (OutgoingBoundary x d n) := GG39bActualBoundary.outgoingCompact x d n (NeZero.pos n)
local notation "Dₛ" => outgoingData x d n hn
local notation "Cₛ" => outgoingFixedBoundaryChart x d n hn
local notation "Aₛ" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "Aᵣ" => outgoingCylinderNativeAtlas x d n hn
local notation "εₛ" => P037ProductCalibration.outgoingCylinderSign x d n hn

def outgoingSpatial (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) : BoundaryCoord → ℝ :=
  coordinate (Cₛ ij.1) (if g then (Dₛ).guard ij else (Dₛ).scalar ij)

theorem outgoingSpatial_compact (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    HasCompactSupport (outgoingSpatial x d n hn g ij) := by
  cases g
  · exact coordinate_compact _ _ (HasCompactSupport.of_compactSpace _) ((Dₛ).support_subordinate ij)
  · exact coordinate_compact _ _ (HasCompactSupport.of_compactSpace _) ((Dₛ).guard_support ij)

theorem outgoingSpatial_smooth (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    ContDiff ℝ ∞ (outgoingSpatial x d n hn g ij) := by
  cases g
  · exact coordinate_smooth _ _ (HasCompactSupport.of_compactSpace _) ((Dₛ).support_subordinate ij)
      ((Dₛ).smooth ij) (outgoingFixedBoundaryChart_native_smooth x d n hn ij.1).2
  · exact coordinate_smooth _ _ (HasCompactSupport.of_compactSpace _) ((Dₛ).guard_support ij)
      ((Dₛ).guard_smooth ij) (outgoingFixedBoundaryChart_native_smooth x d n hn ij.1).2

theorem outgoingSpatial_support (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    tsupport (outgoingSpatial x d n hn g ij) ⊆ (Cₛ ij.1).target := by
  cases g
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := coordinate_tsupport (Cₛ ij.1) ((Dₛ).scalar ij)
      (HasCompactSupport.of_compactSpace _) ((Dₛ).support_subordinate ij) hz
    exact (Cₛ ij.1).map_source ((Dₛ).support_subordinate ij hy)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := coordinate_tsupport (Cₛ ij.1) ((Dₛ).guard ij)
      (HasCompactSupport.of_compactSpace _) ((Dₛ).guard_support ij) hz
    exact (Cₛ ij.1).map_source ((Dₛ).guard_support ij hy)

theorem outgoingSpatial_range (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) (z : BoundaryCoord) :
    0 ≤ outgoingSpatial x d n hn g ij z ∧ outgoingSpatial x d n hn g ij z ≤ 1 := by
  cases g
  · by_cases hz : z ∈ (Cₛ ij.1).target
    · change 0 ≤ coordinate (Cₛ ij.1) ((Dₛ).scalar ij) z ∧
        coordinate (Cₛ ij.1) ((Dₛ).scalar ij) z ≤ 1
      simpa only [coordinate,if_pos hz,outgoingData] using
        And.intro ((Dₛ).nonnegative ij ((Cₛ ij.1).symm z))
          (data_scalar_le_one (GG39bActualBoundary.outgoingCover x d n hn)
            (GG39bInvariantBoundary.outgoingCover x d n hn) ij ((Cₛ ij.1).symm z))
    · simp only [outgoingSpatial,Bool.false_eq_true,ite_false,coordinate,if_neg hz,le_refl,zero_le_one,and_self]
  · by_cases hz : z ∈ (Cₛ ij.1).target
    · change 0 ≤ coordinate (Cₛ ij.1) ((Dₛ).guard ij) z ∧
        coordinate (Cₛ ij.1) ((Dₛ).guard ij) z ≤ 1
      simpa only [coordinate,if_pos hz] using
        And.intro ((Dₛ).guard_nonnegative ij ((Cₛ ij.1).symm z))
          ((Dₛ).guard_le_one ij ((Cₛ ij.1).symm z))
    · simp only [outgoingSpatial,ite_true,coordinate,if_neg hz,le_refl,zero_le_one,and_self]

def outgoingRawProfile (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) (z : E4) : ℝ :=
  if g then GG39bGuardEstimates.generator (outgoingSpatial x d n hn true ij) (originalProductCoordinates z)
  else GG39bFixedGrid.chartGenerator (outgoingSpatial x d n hn false ij) (originalProductCoordinates z)

theorem outgoingRawProfile_compact (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    HasCompactSupport (outgoingRawProfile x d n hn g ij) := by
  cases g
  · exact (GG39bFixedGrid.chartGenerator_compact (outgoingSpatial_compact x d n hn false ij)).comp_homeomorph
      originalProductCoordinates.toHomeomorph
  · exact (GG39bGuardEstimates.generator_compact (outgoingSpatial_compact x d n hn true ij)).comp_homeomorph
      originalProductCoordinates.toHomeomorph

theorem outgoingRawProfile_smooth (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    ContDiff ℝ ∞ (outgoingRawProfile x d n hn g ij) := by
  cases g
  · exact (GG39bFixedGrid.chartGenerator_smooth (outgoingSpatial_smooth x d n hn false ij)).comp
      originalProductCoordinates.contDiff
  · exact (GG39bGuardEstimates.generator_smooth (outgoingSpatial_smooth x d n hn true ij)).comp
      originalProductCoordinates.contDiff

theorem outgoingRawProfile_support (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    tsupport (outgoingRawProfile x d n hn g ij) ⊆ (Aᵣ).domain (ij.1,0) := by
  intro z hz
  have hs : (originalProductCoordinates z).1 ∈ tsupport (outgoingSpatial x d n hn g ij) := by
    cases g
    · exact (pulled_product_tsupport originalProductCoordinates (outgoingSpatial x d n hn false ij) bump hz).1
    · exact (pulled_product_tsupport originalProductCoordinates (outgoingSpatial x d n hn true ij) GG39bFixedGrid.guard hz).1
  exact ⟨mem_univ _,outgoingSpatial_support x d n hn g ij hs,mem_univ _⟩

theorem outgoingRawProfile_range (g : Bool) (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) (z : E4) :
    0 ≤ outgoingRawProfile x d n hn g ij z ∧ outgoingRawProfile x d n hn g ij z ≤ 1 := by
  have hs := outgoingSpatial_range x d n hn g ij (originalProductCoordinates z).1
  cases g
  · have ht := bump_range (originalProductCoordinates z).2
    change 0 ≤ _ * _ ∧ _ * _ ≤ 1
    exact ⟨mul_nonneg hs.1 ht.1,mul_le_one₀ hs.2 ht.1 ht.2⟩
  · have ht := guard_range (originalProductCoordinates z).2
    change 0 ≤ _ * _ ∧ _ * _ ≤ 1
    exact ⟨mul_nonneg hs.1 ht.1,mul_le_one₀ hs.2 ht.1 ht.2⟩

theorem outgoingRawProfile_one (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    ∀ᶠ z in 𝓝ˢ (tsupport (outgoingRawProfile x d n hn false ij)), outgoingRawProfile x d n hn true ij z = 1 :=
  product_guard_one_nhds originalProductCoordinates
    (outgoingSpatial x d n hn false ij) (outgoingSpatial x d n hn true ij)
    (coordinate_guard_one_from_fields (Cₛ ij.1) ((Dₛ).scalar ij) ((Dₛ).guard ij)
      (HasCompactSupport.of_compactSpace _) ((Dₛ).support_subordinate ij) ((Dₛ).guard_one_nhds ij))

#print axioms outgoingRawProfile_one

/-- Actual original sign refinement; both pieces add back to the same
original scalar square in raw coordinates. -/
def outgoingProfile (g : Bool) (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) (z : E4) : ℝ :=
  signRestricted (εₛ (v.1.1,0)) (signValue v.2) (outgoingRawProfile x d n hn g v.1)
    ((signEquiv (m := 4) v.2).symm z)

theorem outgoingProfile_compact (g : Bool) (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) :
    HasCompactSupport (outgoingProfile x d n hn g v) :=
  (signRestricted_compact _ _ _ (outgoingRawProfile_compact x d n hn g v.1)).comp_homeomorph
    (signEquiv (m := 4) v.2).symm.toHomeomorph

theorem outgoingProfile_smooth (g : Bool) (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) :
    ContDiff ℝ ∞ (outgoingProfile x d n hn g v) :=
  (signRestricted_smooth _ _ _ (outgoingRawProfile_support x d n hn g v.1)
    (P037ProductCalibration.outgoingCylinder_locallyConstant x d n hn (v.1.1,0)) (outgoingRawProfile_smooth x d n hn g v.1)).comp
      (signEquiv (m := 4) v.2).symm.contDiff

theorem outgoingProfile_support (g : Bool) (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) :
    tsupport (outgoingProfile x d n hn g v) ⊆ (Aₛ).domain ((v.1.1,0),v.2) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := linear_profile_tsupport (signEquiv (m := 4) v.2)
    (signRestricted (εₛ (v.1.1,0)) (signValue v.2) (outgoingRawProfile x d n hn g v.1))
    (signRestricted_compact _ _ _ (outgoingRawProfile_compact x d n hn g v.1)) hz
  rw [P053E28ProductFrames.outgoing_domain_readback x d n hn]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨outgoingRawProfile_support x d n hn g v.1 (signRestricted_tsupport _ _ _ hw),
    signRestricted_sign _ _ _ (outgoingRawProfile_support x d n hn g v.1)
      (P037ProductCalibration.outgoingCylinder_locallyConstant x d n hn (v.1.1,0)) w hw⟩

theorem outgoingProfile_range (g : Bool) (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) (z : E4) :
    0 ≤ outgoingProfile x d n hn g v z ∧ outgoingProfile x d n hn g v z ≤ 1 :=
  signRestricted_range _ _ _ (outgoingRawProfile_range x d n hn g v.1) _

theorem outgoingProfile_one (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) :
    ∀ᶠ z in 𝓝ˢ (tsupport (outgoingProfile x d n hn false v)), outgoingProfile x d n hn true v z = 1 :=
  linear_profile_one_nhds (signEquiv (m := 4) v.2)
    (signRestricted (εₛ (v.1.1,0)) (signValue v.2) (outgoingRawProfile x d n hn false v.1))
    (signRestricted_compact _ _ _ (outgoingRawProfile_compact x d n hn false v.1)) _
    (signRestricted_one_nhds _ _ _ (outgoingRawProfile_support x d n hn false v.1)
      (P037ProductCalibration.outgoingCylinder_locallyConstant x d n hn (v.1.1,0)) _ (outgoingRawProfile_one x d n hn v.1))

#print axioms outgoingProfile_one

def outgoingFixedNested (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) :
    NestedCutoffs Aₛ ((v.1.1,0),v.2) ∅ :=
  guardedNested (A := Aₛ) _ (outgoingProfile x d n hn false v) (outgoingProfile x d n hn true v)
    (outgoingProfile_smooth x d n hn false v) (outgoingProfile_smooth x d n hn true v)
    (outgoingProfile_compact x d n hn false v) (outgoingProfile_compact x d n hn true v)
    (outgoingProfile_support x d n hn false v) (outgoingProfile_support x d n hn true v)
    (outgoingProfile_range x d n hn false v) (outgoingProfile_range x d n hn true v)
    (outgoingProfile_one x d n hn v) (fun _ _ _ => rfl)

theorem outgoingFixedNested_readback (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) :
    (outgoingFixedNested x d n hn v).inner.value = outgoingProfile x d n hn false v ∧
    (outgoingFixedNested x d n hn v).outer.value = outgoingProfile x d n hn true v ∧
    (outgoingFixedNested x d n hn v).outer.carrier = tsupport (outgoingProfile x d n hn true v) :=
  guardedNested_readback (A := Aₛ) _ (outgoingProfile x d n hn false v) (outgoingProfile x d n hn true v)
    (outgoingProfile_smooth x d n hn false v) (outgoingProfile_smooth x d n hn true v)
    (outgoingProfile_compact x d n hn false v) (outgoingProfile_compact x d n hn true v)
    (outgoingProfile_support x d n hn false v) (outgoingProfile_support x d n hn true v)
    (outgoingProfile_range x d n hn false v) (outgoingProfile_range x d n hn true v)
    (outgoingProfile_one x d n hn v) (fun _ _ _ => rfl)

/-- The infinite chart index does not occur in the one-time finite choice. -/
def outgoingNested (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) (a : ℝ) :
    NestedCutoffs Aₛ ((v.1.1,a),v.2) ∅ :=
  rechartNested (outgoingFixedNested x d n hn v) (P053E28ProductFrames.outgoing_domain_translate x d n hn v.1.1 0 a v.2)
    (fun _ _ _ => rfl)

theorem outgoingNested_same_profiles (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) (a : ℝ) :
    (outgoingNested x d n hn v a).inner.value = (outgoingFixedNested x d n hn v).inner.value ∧
    (outgoingNested x d n hn v a).middle.value = (outgoingFixedNested x d n hn v).middle.value ∧
    (outgoingNested x d n hn v a).outer.value = (outgoingFixedNested x d n hn v).outer.value ∧
    (outgoingNested x d n hn v a).outer.carrier = (outgoingFixedNested x d n hn v).outer.carrier :=
  ⟨rfl,rfl,rfl,rfl⟩


/-- All actual grid translates use exactly the original finite profile in
their own shifted chart, with the original native spatial cutoff factor. -/
theorem outgoingNested_inner_actual
    (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) (k : ℤ) (z : E4)
    (hz : z ∈ (Aₛ).domain ((v.1.1,-(k : ℝ)),v.2)) :
    (outgoingNested x d n hn v (-(k : ℝ))).inner.value z =
      (GG39bActualBoundary.outgoingCover x d n hn).scalar v.1.1 (((Aₛ).projection ((v.1.1,-(k : ℝ)),v.2) z).1) *
        GG39bInvariantBoundary.outgoingScalar x d n hn v.1.2 k ((Aₛ).projection ((v.1.1,-(k : ℝ)),v.2) z) := by
  have hd := (P053E28ProductFrames.outgoing_domain_readback x d n hn v.1.1 (-(k : ℝ)) v.2 z).mp hz
  have hs : εₛ (v.1.1,0) ((signEquiv (m := 4) v.2).symm z) = signValue v.2 := hd.2
  have hsp : (originalProductCoordinates ((signEquiv (m := 4) v.2).symm z)).1 ∈
      (Cₛ v.1.1).target := hd.1.2.1
  change (outgoingFixedNested x d n hn v).inner.value z = _
  rw [(outgoingFixedNested_readback x d n hn v).1]
  simp only [outgoingProfile,signRestricted,if_pos hs,outgoingRawProfile,Bool.false_eq_true,
    ite_false,GG39bFixedGrid.chartGenerator,outgoingSpatial,coordinate,if_pos hsp]
  change (_ * _) * bump _ = _ * (_ * bump (_ - (-(k : ℝ)) - (k : ℝ)))
  rw [sub_neg_eq_add,add_sub_cancel_right,mul_assoc]
  rfl

theorem outgoingNested_guard_actual
    (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) (k : ℤ) (z : E4)
    (hz : z ∈ (Aₛ).domain ((v.1.1,-(k : ℝ)),v.2)) :
    (outgoingNested x d n hn v (-(k : ℝ))).outer.value z =
      (GG39bActualBoundary.outgoingCover x d n hn).guard v.1.1 (((Aₛ).projection ((v.1.1,-(k : ℝ)),v.2) z).1) *
        GG39bInvariantBoundary.outgoingGuard x d n hn v.1.2 k ((Aₛ).projection ((v.1.1,-(k : ℝ)),v.2) z) := by
  have hd := (P053E28ProductFrames.outgoing_domain_readback x d n hn v.1.1 (-(k : ℝ)) v.2 z).mp hz
  have hs : εₛ (v.1.1,0) ((signEquiv (m := 4) v.2).symm z) = signValue v.2 := hd.2
  have hsp : (originalProductCoordinates ((signEquiv (m := 4) v.2).symm z)).1 ∈
      (Cₛ v.1.1).target := hd.1.2.1
  change (outgoingFixedNested x d n hn v).outer.value z = _
  rw [(outgoingFixedNested_readback x d n hn v).2.1]
  simp only [outgoingProfile,signRestricted,if_pos hs,outgoingRawProfile,ite_true,
    GG39bGuardEstimates.generator,outgoingSpatial,coordinate,if_pos hsp]
  change (_ * _) * GG39bFixedGrid.guard _ = _ * (_ * GG39bFixedGrid.guard (_ - (-(k : ℝ)) - (k : ℝ)))
  rw [sub_neg_eq_add,add_sub_cancel_right,mul_assoc]
  rfl

def outgoingCutoffBudget (m : ℕ) : ℝ :=
  finiteCutoffJetBudget (A := Aₛ) (fun v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool => ((v.1.1,0),v.2))
    (fun _ => ∅) (outgoingFixedNested x d n hn) m

theorem outgoing_all_translated_cutoff_jets (m j : ℕ) (hj : j ≤ m)
    (shift : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool → ℝ) (z : E4) :
    (∑ v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool,
      (‖iteratedFDeriv ℝ j (outgoingNested x d n hn v (shift v)).inner.value z‖ +
       ‖iteratedFDeriv ℝ j (outgoingNested x d n hn v (shift v)).middle.value z‖ +
       ‖iteratedFDeriv ℝ j (outgoingNested x d n hn v (shift v)).outer.value z‖)) ≤
        outgoingCutoffBudget x d n hn m := by
  simpa only [outgoingNested,outgoingCutoffBudget,rechartNested_inner,
    rechartNested_middle,rechartNested_outer,sub_zero] using finite_nested_cutoff_jet_sum (A := Aₛ)
    (fun v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool => ((v.1.1,0),v.2)) (fun _ => ∅)
    (outgoingFixedNested x d n hn) m j hj (fun _ => 0) z


/-- The actual enlarged support image of the SAME outer cutoff. -/
def outgoingEnlarged (vk : ((OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) × ℤ) : Set (OutgoingCylinder x d n) :=
  (Aₛ).projection ((vk.1.1.1,-(vk.2 : ℝ)),vk.1.2) ''
    (outgoingNested x d n hn vk.1 (-(vk.2 : ℝ))).outer.carrier

theorem outgoingEnlarged_time (v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) (k : ℤ)
    (p : OutgoingCylinder x d n) (hp : p ∈ outgoingEnlarged x d n hn (v,k)) :
    p.2 ∈ Icc ((k:ℝ)-2) ((k:ℝ)+4) := by
  obtain ⟨z,hz,rfl⟩ := hp
  change z ∈ (outgoingFixedNested x d n hn v).outer.carrier at hz
  rw [(outgoingFixedNested_readback x d n hn v).2.2] at hz
  obtain ⟨w,hw,rfl⟩ := linear_profile_tsupport (signEquiv (m := 4) v.2)
    (signRestricted (εₛ (v.1.1,0)) (signValue v.2) (outgoingRawProfile x d n hn true v.1))
    (signRestricted_compact _ _ _ (outgoingRawProfile_compact x d n hn true v.1)) hz
  have hr := signRestricted_tsupport _ _ _ hw
  have hg := (pulled_product_tsupport originalProductCoordinates (outgoingSpatial x d n hn true v.1) GG39bFixedGrid.guard hr).2
  have ht := guard_tsupport hg
  change (originalProductCoordinates ((signEquiv (m := 4) v.2).symm
    ((signEquiv (m := 4) v.2) w))).2 - (-(k:ℝ)) ∈ _
  rw [ContinuousLinearEquiv.symm_apply_apply,sub_neg_eq_add]
  constructor <;> linarith [ht.1,ht.2]

theorem outgoing_enlarged_overlap (p : OutgoingCylinder x d n) :
    {vk : ((OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) × ℤ | p ∈ outgoingEnlarged x d n hn vk}.ncard ≤
      Fintype.card ((OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) * 7 :=
  carrier_overlap (outgoingEnlarged x d n hn) Prod.snd (outgoingEnlarged_time x d n hn) p

theorem outgoing_enlarged_locallyFinite : LocallyFinite (outgoingEnlarged x d n hn) :=
  carrier_locallyFinite (outgoingEnlarged x d n hn) Prod.snd (outgoingEnlarged_time x d n hn) continuous_snd


/-- The original orientation supplier proves that the two actual sign
pieces recover the same raw local profile square. -/
theorem outgoing_original_sign_square (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) (z : E4) :
    outgoingProfile x d n hn false (ij,true) (signEquiv (m := 4) true z)^2 +
      outgoingProfile x d n hn false (ij,false) (signEquiv (m := 4) false z)^2 =
        outgoingRawProfile x d n hn false ij z ^ 2 := by
  simp only [outgoingProfile,ContinuousLinearEquiv.symm_apply_apply,signValue,ite_true,ite_false]
  exact signRestricted_square (εₛ (ij.1,0)) (outgoingRawProfile x d n hn false ij) z
    (P037ProductCalibration.outgoingCylinder_square x d n hn (ij.1,0) z)

theorem outgoing_original_native_smooth (ik : OutgoingChartIndex x d n hn × ℤ) (ia : (Aₛ).Chart) :
    ContDiffOn ℝ ∞ (fun z => GG39bCylinders.outgoingField n hn x d false ik
      ((Aₛ).projection ia z)) ((Aₛ).domain ia) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (GG39bCylinders.outgoing_smooth n hn x d false ik).comp_contMDiffOn
    (P037OrientedCharts.refinedChart OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn).sign
      (P037ProductCalibration.outgoingCylinderData x d n hn).locally_constant ia).contMDiffOn_invFun

theorem outgoing_refined_native_smooth (ijk : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × ℤ) (ia : (Aₛ).Chart) :
    ContDiffOn ℝ ∞ (fun z => GG39bProductTail.scalar (Dₛ) ijk.1 ijk.2
      ((Aₛ).projection ia z)) ((Aₛ).domain ia) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (GG39bProductTail.scalar_smooth (Dₛ) ijk.1 ijk.2).comp_contMDiffOn
    (P037OrientedCharts.refinedChart OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (P037ProductCalibration.outgoingCylinderData x d n hn).sign
      (P037ProductCalibration.outgoingCylinderData x d n hn).locally_constant ia).contMDiffOn_invFun

section OutgoingCoreReadback
universe v
variable (F : (P037ProductOriented.outgoingCylinderAtlas x d n hn).Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport (P037ProductOriented.outgoingCylinderAtlas x d n hn) F)

def outgoingOriginalCut (ik : OutgoingChartIndex x d n hn × ℤ) :=
  nativeScalar Aₛ F R (GG39bCylinders.outgoingField n hn x d false ik)
    (outgoing_original_native_smooth x d n hn ik)

def outgoingRefinedCut (ijk : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × ℤ) :=
  nativeScalar Aₛ F R (GG39bProductTail.scalar (Dₛ) ijk.1 ijk.2)
    (outgoing_refined_native_smooth x d n hn ijk)

/-- Exact reconstruction of each unchanged original square-weight action
on the actual original positive native core. -/
theorem outgoing_original_term_reconstruction (j : OutgoingChartIndex x d n hn) (k : ℤ)
    (u : NativeCompactCore.Core Aₛ F R) :
    ∑ i : OutgoingChartIndex x d n hn, outgoingRefinedCut x d n hn F R ((i,j),k)
      (outgoingRefinedCut x d n hn F R ((i,j),k) u) =
      outgoingOriginalCut x d n hn F R (j,k) (outgoingOriginalCut x d n hn F R (j,k) u) := by
  apply NativeCompactCore.ext
  intro ia z
  simp only [Submodule.coe_sum,Finset.sum_apply,outgoingRefinedCut,outgoingOriginalCut,
    nativeScalar_apply,smul_smul,← pow_two]
  rw [← Finset.sum_smul]
  congr 1
  exact outgoing_original_square x d n hn j k ((Aₛ).projection ia z)

theorem outgoing_original_term_distribution {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core Aₛ F R →ₗ[ℝ] G) (j : OutgoingChartIndex x d n hn) (k : ℤ)
    (u : NativeCompactCore.Core Aₛ F R) :
    ∑ i : OutgoingChartIndex x d n hn, T (outgoingRefinedCut x d n hn F R ((i,j),k)
      (outgoingRefinedCut x d n hn F R ((i,j),k) u)) =
      T (outgoingOriginalCut x d n hn F R (j,k) (outgoingOriginalCut x d n hn F R (j,k) u)) := by
  rw [← map_sum,outgoing_original_term_reconstruction]

theorem outgoing_original_distribution_reconstruction {G : Type*}
    [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core Aₛ F R →ₗ[ℝ] G)
    (u : NativeCompactCore.Core Aₛ F R) :
    ∃ J : Finset (OutgoingChartIndex x d n hn × ℤ), ∑ jk ∈ J,
      T (outgoingOriginalCut x d n hn F R jk (outgoingOriginalCut x d n hn F R jk u)) = T u :=
  native_locallyFinite_distribution Aₛ F R
    (GG39bCylinders.outgoingField n hn x d false) (outgoing_original_native_smooth x d n hn)
    (GG39bCylinders.outgoing_locallyFinite n hn x d false)
    (P053E28ActualCylinder.outgoing_partition_square x d n hn) T u
end OutgoingCoreReadback

/-- Pointwise summation uses the original enlarged support overlap and
allows every chart to be evaluated at its own actual coordinates. -/
def outgoingActive (p : OutgoingCylinder x d n) :
    Finset (((OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) × ℤ) :=
  ((outgoing_enlarged_locallyFinite x d n hn).point_finite p).toFinset

theorem outgoingActive_card (p : OutgoingCylinder x d n) :
    (outgoingActive x d n hn p).card ≤ Fintype.card ((OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) * 7 := by
  have h := outgoing_enlarged_overlap x d n hn p
  rw [Set.ncard_eq_toFinset_card _ ((outgoing_enlarged_locallyFinite x d n hn).point_finite p)] at h
  exact h

theorem outgoing_active_cutoff_jet_sum (m j : ℕ) (hj : j ≤ m)
    (p : OutgoingCylinder x d n)
    (z : (((OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) × ℤ) → E4) :
    (∑ vk ∈ outgoingActive x d n hn p,
      (‖iteratedFDeriv ℝ j (outgoingNested x d n hn vk.1 (-(vk.2 : ℝ))).inner.value (z vk)‖ +
       ‖iteratedFDeriv ℝ j (outgoingNested x d n hn vk.1 (-(vk.2 : ℝ))).middle.value (z vk)‖ +
       ‖iteratedFDeriv ℝ j (outgoingNested x d n hn vk.1 (-(vk.2 : ℝ))).outer.value (z vk)‖)) ≤
      ((Fintype.card ((OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool) * 7 : ℕ) : ℝ) *
        outgoingCutoffBudget x d n hn m := by
  apply finite_overlap_sum_bound _ _ _ _
    (finiteCutoffJetBudget_nonneg _ _ _ m) (outgoingActive_card x d n hn p)
  intro vk _
  exact finite_nested_single_bound (A := Aₛ)
    (fun v : (OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) × Bool => ((v.1.1,0),v.2))
    (fun _ => ∅) (outgoingFixedNested x d n hn) m j hj vk.1 (z vk)

#print axioms outgoing_original_term_reconstruction
#print axioms outgoing_original_distribution_reconstruction
#print axioms outgoing_active_cutoff_jet_sum
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductCutoffs
end


/-! The unchanged original ambient family: high translates are literally
its fixed cylinder profiles; every remaining nonempty enlarged tail guard
belongs to one explicit finite index set. -/
noncomputable section
open Set Function Filter _root_.Topology
open scoped Topology BigOperators ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28OriginalWhole
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG41Original Geometry.GG41Product GG39bOriginalNative
open GG39bOriginalWhole GG39bOriginalTails GG39bFixedGrid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

/-- These are the original integer translations in the finite transition
band, including their unchanged original tail labels. -/
def transitionGrid : Finset ℤ :=
  Finset.Icc (⌊(sameBandLevels x d n S hn anchor B).low⌋ - 4)
    (⌈(sameBandLevels x d n S hn anchor B).high⌉ + 2)

def transitionIndices : Finset (TailIndex x d n hn × ℤ) :=
  Finset.univ.product (transitionGrid x d n S hn anchor B)

theorem original_guard_time (i : TailIndex x d n hn) (k : ℤ)
    (a : Completion.Ambient d.disk)
    (ha : a ∈ tsupport (tailLargerGuard x d n S hn anchor B i k)) :
    (sameBandLevels x d n S hn anchor B).low < actualAttachedTime d.disk a ∧
      (k : ℝ) - 2 ≤ actualAttachedTime d.disk a ∧
      actualAttachedTime d.disk a ≤ (k : ℝ) + 4 := by
  have hs := GG39bHeightGrid.guard_tsupport (actualAttachedTime d.disk)
    (actualAttachedTime_continuous d.disk) (baseGuard x d n S hn anchor B) i k ha
  have hb : a ∈ tsupport (GG39bOriginalTails.tailGuard x d n S hn anchor B) := by
    cases i with
    | inl i => exact (sideGuard_support x d n S hn anchor B
        (GG39bCoarseBoundary.incoming n hn) false i hs.1).1
    | inr i => exact (sideGuard_support x d n S hn anchor B
        (GG39bCoarseBoundary.outgoing n hn x d) true i hs.1).1
  exact ⟨tailGuard_far_support x d n S hn anchor B hb,
    translatedGuard_tsupport (k : ℝ) hs.2⟩

/-- Each nonempty original enlarged tail support is either in the fixed
finite transition set or lies entirely above the original same-band high
level. This includes all negative integer indices, without discarding any. -/
theorem original_guard_finite_or_high (i : TailIndex x d n hn) (k : ℤ)
    (h : (tsupport (tailLargerGuard x d n S hn anchor B i k)).Nonempty) :
    (i,k) ∈ transitionIndices x d n S hn anchor B ∨
      (sameBandLevels x d n S hn anchor B).high ≤ (k : ℝ) - 2 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨hlo,htlo,hthi⟩ := original_guard_time x d n S hn anchor B i k a ha
  rcases P053E28ProductCutoffs.integer_guard_finite_or_high
      (sameBandLevels x d n S hn anchor B).low (sameBandLevels x d n S hn anchor B).high
      (actualAttachedTime d.disk a) k hlo hthi with hk | hk
  · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_univ _,hk⟩)
  · exact Or.inr hk

theorem original_prefactors_one (a : Completion.Ambient d.disk)
    (ha : (sameBandLevels x d n S hn anchor B).high ≤ actualAttachedTime d.disk a) :
    tailWeight x d n S hn anchor B a = 1 ∧
      GG39bOriginalTails.tailGuard x d n S hn anchor B a = 1 := by
  have hw := tailWeight_one_far x d n S hn anchor B a ha
  have hs : a ∈ tsupport (tailWeight x d n S hn anchor B) := by
    apply subset_tsupport
    change tailWeight x d n S hn anchor B a ≠ 0
    rw [hw]
    exact one_ne_zero
  exact ⟨hw,((GG39bOriginalTails.tail_guard_one_nhds x d n S hn anchor B).filter_mono
    (nhds_le_nhdsSet hs)).self_of_nhds⟩

/-- The same original tail weight and its larger guard both equal one on
all supports in the high-translate branch, including the enlarged guard. -/
theorem original_high_prefactors (i : TailIndex x d n hn) (k : ℤ)
    (hk : (sameBandLevels x d n S hn anchor B).high ≤ (k : ℝ) - 2)
    (a : Completion.Ambient d.disk)
    (ha : a ∈ tsupport (tailLargerGuard x d n S hn anchor B i k)) :
    tailWeight x d n S hn anchor B a = 1 ∧
      GG39bOriginalTails.tailGuard x d n S hn anchor B a = 1 :=
  original_prefactors_one x d n S hn anchor B a
    (hk.trans (original_guard_time x d n S hn anchor B i k a ha).2.1)

/-- Actual unchanged ambient incoming scalar, evaluated by the original
posting and raw attached clock. The high condition comes from the actual
full enlarged support, rather than a new height function. -/
theorem incoming_high_scalar (j : IncomingChartIndex) (k : ℤ)
    (hk : (sameBandLevels x d n S hn anchor B).high ≤ (k : ℝ) - 2)
    (p : IncomingBoundary × Completion.PositiveTime)
    (hp : p.2.val ∈ tsupport (translatedGuard (k : ℝ))) :
    scalar x d n S hn anchor B (.inr (.inl j,k))
        (GG39bOriginalEnds.incomingPosting x d n p) =
      GG39bInvariantBoundary.incomingScalar n hn j k (p.1,p.2.val) := by
  exact incoming_tail_far x d n S hn anchor B j k p
    (hk.trans (translatedGuard_tsupport (k : ℝ) hp).1)

theorem outgoing_high_scalar (j : OutgoingChartIndex x d n hn) (k : ℤ)
    (hk : (sameBandLevels x d n S hn anchor B).high ≤ (k : ℝ) - 2)
    (p : OutgoingBoundary x d n × Completion.PositiveTime)
    (hp : p.2.val ∈ tsupport (translatedGuard (k : ℝ))) :
    scalar x d n S hn anchor B (.inr (.inr j,k))
        (GG39bOriginalEnds.outgoingPosting x d n p) =
      GG39bInvariantBoundary.outgoingScalar x d n hn j k (p.1,p.2.val) := by
  exact outgoing_tail_far x d n S hn anchor B j k p
    (hk.trans (translatedGuard_tsupport (k : ℝ) hp).1)

theorem incoming_high_guard (j : IncomingChartIndex) (k : ℤ)
    (hk : (sameBandLevels x d n S hn anchor B).high ≤ (k : ℝ) - 2)
    (p : IncomingBoundary × Completion.PositiveTime)
    (hp : p.2.val ∈ tsupport (translatedGuard (k : ℝ))) :
    largerGuard x d n S hn anchor B (.inr (.inl j,k))
        (GG39bOriginalEnds.incomingPosting x d n p) =
      GG39bInvariantBoundary.incomingGuard n hn j k (p.1,p.2.val) := by
  have ht := hk.trans (translatedGuard_tsupport (k : ℝ) hp).1
  have hg := (original_prefactors_one x d n S hn anchor B
    (GG39bOriginalEnds.incomingPosting x d n p)
    (by rwa [GG39bOriginalEnds.incoming_clock])).2
  change sideGuard x d n S hn anchor B (GG39bCoarseBoundary.incoming n hn) false j
      (GG39bOriginalEnds.incomingPosting x d n p) * translatedGuard (k : ℝ)
        (actualAttachedTime d.disk (GG39bOriginalEnds.incomingPosting x d n p)) = _
  rw [GG39bOriginalEnds.incoming_clock]
  unfold GG39bOriginalEnds.incomingPosting at hg ⊢
  rw [sideGuard_on_posting,GG39bCoarseBoundary.incoming_guard_readback,hg,one_mul]
  all_goals rfl

theorem outgoing_high_guard (j : OutgoingChartIndex x d n hn) (k : ℤ)
    (hk : (sameBandLevels x d n S hn anchor B).high ≤ (k : ℝ) - 2)
    (p : OutgoingBoundary x d n × Completion.PositiveTime)
    (hp : p.2.val ∈ tsupport (translatedGuard (k : ℝ))) :
    largerGuard x d n S hn anchor B (.inr (.inr j,k))
        (GG39bOriginalEnds.outgoingPosting x d n p) =
      GG39bInvariantBoundary.outgoingGuard x d n hn j k (p.1,p.2.val) := by
  have ht := hk.trans (translatedGuard_tsupport (k : ℝ) hp).1
  have hg := (original_prefactors_one x d n S hn anchor B
    (GG39bOriginalEnds.outgoingPosting x d n p)
    (by rwa [GG39bOriginalEnds.outgoing_clock])).2
  change sideGuard x d n S hn anchor B (GG39bCoarseBoundary.outgoing n hn x d) true j
      (GG39bOriginalEnds.outgoingPosting x d n p) * translatedGuard (k : ℝ)
        (actualAttachedTime d.disk (GG39bOriginalEnds.outgoingPosting x d n p)) = _
  rw [GG39bOriginalEnds.outgoing_clock]
  unfold GG39bOriginalEnds.outgoingPosting at hg ⊢
  rw [sideGuard_on_posting,GG39bCoarseBoundary.outgoing_guard_readback,hg,one_mul]
  all_goals rfl

/-- The finite transition contribution is the literal original family,
including its original guard; no replacement partition is inserted. -/
theorem transition_enlarged_compact (ik : TailIndex x d n hn × ℤ) :
    IsCompact (tsupport (largerGuard x d n S hn anchor B (.inr ik))) :=
  tail_guard_compact x d n S hn anchor B ik.1 ik.2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28OriginalWhole
end

