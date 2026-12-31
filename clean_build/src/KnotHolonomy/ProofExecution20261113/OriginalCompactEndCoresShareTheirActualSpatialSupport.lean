import KnotHolonomy.Dots.Development.ImmersedCobordism.SphereNormalization
import KnotHolonomy.ProofExecution20261113.OriginalFiniteTimeEndCoreSumsRecoverTheirActualSmoothSpatialForms

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ENNReal ContDiff Manifold BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalFiniteTimeEndCoreSumsRecoverTheirActualSmoothSpatialForms
open private finite_core value_sum smooth_sum from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteTimeEndCoreSumsRecoverTheirActualSmoothSpatialForms

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactEndCoresShareTheirActualSpatialSupport

variable {K : Representative} {ν : ℕ} {hn : (ν : ℝ) ≠ 0} {m : ℕ}

/-- Before pushing to the ambient sphere we keep the compact set inside
the open complement. This also controls closures taken in that topology. -/
private theorem spatial_union (b : Fin m → Core K ν hn)
    (hb : ∀ i, IsCompact (closure {q | (b i).val q ≠ 0})) :
    let C := ⋃ i, closure {q | (b i).val q ≠ 0}
    let D := (Subtype.val : Complement K → UnitS3) '' C
    IsCompact C ∧ IsCompact D ∧ Disjoint D (range K) ∧
    (∀ q : Complement K, q.val ∈ D ↔ q ∈ C) ∧
    (∀ q : Complement K, q ∉ C → ∀ i, (b i).val q = 0) ∧
    ∀ x ∈ range K, ∀ᶠ y in 𝓝 x, y ∉ D := by
  intro C D
  have hc : IsCompact C := isCompact_iUnion hb
  have hd : IsCompact D := hc.image continuous_subtype_val
  have hdis : Disjoint D (range K) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨q, _, rfl⟩ hq
    exact point_not_mem_image q hq
  refine ⟨hc, hd, hdis, ?_, ?_, ?_⟩
  · intro q
    constructor
    · rintro ⟨p, hp, he⟩
      exact (Subtype.ext he : p = q) ▸ hp
    · exact fun h => ⟨q, h, rfl⟩
  · intro q hq i
    by_contra hi
    exact hq (mem_iUnion.mpr ⟨i, subset_closure hi⟩)
  · intro x hx
    exact hd.isClosed.isOpen_compl.mem_nhds (fun h => Set.disjoint_left.mp hdis h hx)

/-- Graph membership, including the spatial jet, for arbitrary coefficients.
No differentiability in the parameter is needed to take a slice. -/
private theorem graph_slice (b : Fin m → Core K ν hn) (c : Fin m → ℝ)
    (C : Set (Complement K)) (hc : IsCompact C)
    (hzero : ∀ q : Complement K, q ∉ C → ∀ i, (b i).val q = 0) :
    let a : Covector K := fun q => ∑ i, c i • (b i).val q
    (∀ q ∉ C, a q = 0) ∧
    closure {q | a q ≠ 0} ⊆ C ∧
    IsCompact (closure {q | a q ≠ 0}) ∧
    (∀ q, valueRead K ν a q = ∑ i, c i • valueRead K ν (b i).val q) ∧
    (∀ q, jetRead K ν hn a q = ∑ i, c i • jetRead K ν hn (b i).val q) ∧
    ∃ d : Core K ν hn, d.val = a ∧
      graphRead K ν hn d = ∑ i, c i • graphRead K ν hn (b i) := by
  intro a
  have hz (q : Complement K) (hq : q ∉ C) : a q = 0 := by
    exact Finset.sum_eq_zero fun i _ => by rw [hzero q hq i, smul_zero]
  have hs : closure {q | a q ≠ 0} ⊆ C := by
    apply closure_minimal _ hc.isClosed
    intro q hq
    by_contra hout
    exact hq (hz q hout)
  obtain ⟨d, hd, hg, hj⟩ := finite_core K ν hn m b c Finset.univ
  have hda : d.val = a := by
    rw [hd]
    funext p
    rw [Finset.sum_apply]
    rfl
  refine ⟨hz, hs, hc.of_isClosed_subset isClosed_closure hs, ?_, ?_, d, hda, hg⟩
  · exact value_sum K ν hn m b (fun i _ => c i) 0
  · rw [← hda]
    exact hj

/-- A uniform spatial neighborhood works simultaneously for all time
profiles, their derivatives and their linear combinations. -/
private theorem common_zero (b : Fin m → Core K ν hn)
    (C : Set (Complement K)) (hc : IsCompact C)
    (hzero : ∀ q : Complement K, q ∉ C → ∀ i, (b i).val q = 0)
    (q : Complement K) (hq : q ∉ C) :
    ∀ᶠ p in 𝓝 q, ∀ c : Fin m → ℝ,
      let a : Covector K := fun y => ∑ i, c i • (b i).val y
      a p = 0 ∧ valueRead K ν a p = 0 := by
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hq] with p hp
  intro c a
  have ha : a p = 0 := (graph_slice b c C hc hzero).1 p hp
  refine ⟨ha, ?_⟩
  apply PiLp.ext
  intro j
  change a p (patchedConeFrame K (ν : ℝ) 1 p j) = (0 : ℝ)
  rw [ha]
  rfl

/-- Signed cutoff localization retains the product order used by the
cylinder. The closure includes the two boundary times. -/
private theorem strip_support (C : Set (Complement K)) (hc : IsCompact C)
    (A : ℝ → Covector K) (ha : ∀ t, ∀ q ∉ C, A t q = 0)
    (ρ : ℝ → ℝ) (hl : ∀ t ≤ (5 : ℝ) / 4, ρ t = 0)
    (hr : ∀ t ≥ (7 : ℝ) / 4, ρ t = 0) :
    let B := fun (t : ℝ) (q : Complement K) => -ρ t • A t q
    let R := C ×ˢ Icc (5 / 4 : ℝ) (7 / 4)
    let U := {p : Complement K × ℝ | B p.2 p.1 ≠ 0}
    (∀ t q, B t q ≠ 0 → q ∈ C ∧ t ∈ Ioo (5 / 4 : ℝ) (7 / 4)) ∧
    IsCompact R ∧ closure U ⊆ R ∧ IsCompact (closure U) ∧
    ∀ p : Complement K × ℝ, p ∉ R → ∀ᶠ y in 𝓝 p, B y.2 y.1 = 0 := by
  intro B R U
  have hactive (t : ℝ) (q : Complement K) (h : B t q ≠ 0) :
      q ∈ C ∧ t ∈ Ioo (5 / 4 : ℝ) (7 / 4) := by
    have ht : ρ t ≠ 0 := by
      intro he
      apply h
      simp [B, he]
    refine ⟨?_, lt_of_not_ge (fun he => ht (hl t he)),
      lt_of_not_ge (fun he => ht (hr t he))⟩
    by_contra hout
    exact h (by simp [B, ha t q hout])
  have hR : IsCompact R := hc.prod isCompact_Icc
  have hu : closure U ⊆ R := by
    apply closure_minimal _ hR.isClosed
    intro p hp
    obtain ⟨hq, hu, hv⟩ := hactive p.2 p.1 hp
    exact ⟨hq, hu.le, hv.le⟩
  refine ⟨hactive, hR, hu, hR.of_isClosed_subset isClosed_closure hu, ?_⟩
  intro p hp
  filter_upwards [hR.isClosed.isOpen_compl.mem_nhds hp] with y hy
  by_contra h
  exact hy (hu (subset_closure h))

/-- On every fixed tangent the time derivative vanishes off the very
same spatial and temporal rectangle. Differentiating at fixed base point
avoids any identification of tangent spaces at different points. -/
private theorem derivative_support (B : ℝ → Covector K)
    (R : Set (Complement K × ℝ)) (hr : IsCompact R)
    (hz : ∀ p : Complement K × ℝ, p ∉ R → ∀ᶠ y in 𝓝 p, B y.2 y.1 = 0) :
    let W := {p : Complement K × ℝ | ∃ v : TangentSpace (𝓡 3) p.1,
      deriv (fun t => B t p.1 v) p.2 ≠ 0}
    closure W ⊆ R ∧ IsCompact (closure W) ∧
    ∀ p : Complement K × ℝ, p ∉ R → ∀ᶠ y in 𝓝 p,
      ∀ v : TangentSpace (𝓡 3) y.1, HasDerivAt (fun t => B t y.1 v) 0 y.2 := by
  intro W
  have hd (p : Complement K × ℝ) (hp : p ∉ R) (v : TangentSpace (𝓡 3) p.1) :
      HasDerivAt (fun t => B t p.1 v) 0 p.2 := by
    have hc : Continuous (fun t : ℝ => (p.1, t)) := continuous_const.prodMk continuous_id
    have ht : Tendsto (fun t : ℝ => (p.1, t)) (𝓝 p.2) (𝓝 p) := hc.continuousAt
    apply (hasDerivAt_const p.2 (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [ht.eventually (hz p hp)] with t h
    change B t p.1 = 0 at h
    rw [h]
    rfl
  have hs : closure W ⊆ R := by
    apply closure_minimal _ hr.isClosed
    rintro p ⟨v, hv⟩
    by_contra hp
    exact hv (hd p hp v).deriv
  refine ⟨hs, hr.of_isClosed_subset isClosed_closure hs, ?_⟩
  intro p hp
  filter_upwards [hr.isClosed.isOpen_compl.mem_nhds hp] with y hy
  exact hd y hy

/-- Taking closure after inclusion into the *ambient* sphere cannot add
any points above the knot. This applies to every subset of the nonzero
locus, in particular to each component of a pulled back covector. -/
private theorem ambient_closure (C : Set (Complement K))
    (D : Set UnitS3) (hd : IsCompact D) (hdis : Disjoint D (range K))
    (hmem : ∀ q : Complement K, q.val ∈ D ↔ q ∈ C)
    (U : Set (Complement K × ℝ))
    (hu : closure U ⊆ C ×ˢ Icc (5 / 4 : ℝ) (7 / 4)) :
    let j := fun p : Complement K × ℝ => (p.1.val, p.2)
    let V := D ×ˢ Icc (5 / 4 : ℝ) (7 / 4)
    IsCompact V ∧ Disjoint V (range K ×ˢ (univ : Set ℝ)) ∧
    ∀ W ⊆ U, closure (j '' W) ⊆ V ∧ IsCompact (closure (j '' W)) ∧
      Disjoint (closure (j '' W)) (range K ×ˢ (univ : Set ℝ)) := by
  intro j V
  have hv : IsCompact V := hd.prod isCompact_Icc
  have hsep : Disjoint V (range K ×ˢ (univ : Set ℝ)) := by
    apply Set.disjoint_left.mpr
    intro p hp hk
    exact Set.disjoint_left.mp hdis hp.1 hk.1
  refine ⟨hv, hsep, ?_⟩
  intro W hw
  have hsub : closure (j '' W) ⊆ V := by
    apply closure_minimal _ hv.isClosed
    rintro _ ⟨p, hp, rfl⟩
    have h := hu (subset_closure (hw hp))
    exact ⟨(hmem p.1).mpr h.1, h.2⟩
  exact ⟨hsub, hv.of_isClosed_subset isClosed_closure hsub, hsep.mono_left hsub⟩

/-- The signed profile already localizes the time support, so the original
weights need only be smooth, with no support restriction. -/
private theorem signed_weights (w : Fin m → ℝ → ℝ)
    (ρ : ℝ → ℝ) (hl : ∀ t ≤ (5 : ℝ) / 4, ρ t = 0)
    (hr : ∀ t ≥ (7 : ℝ) / 4, ρ t = 0)
    (hd : ContDiff ℝ ∞ ρ) (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    let g := fun i t => -ρ t * w i t
    (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ Ioi 1) ∧
      (⋃ i, tsupport (g i)) ⊆ Icc (5 / 4 : ℝ) (7 / 4) := by
  intro g
  have hs (i : Fin m) : tsupport (g i) ⊆ Icc (5 / 4 : ℝ) (7 / 4) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    have hρ : ρ t ≠ 0 := by
      intro he
      exact ht (by simp [g, he])
    exact ⟨le_of_not_gt fun h => hρ (hl t h.le), le_of_not_gt fun h => hρ (hr t h.le)⟩
  refine ⟨?_, iUnion_subset hs⟩
  intro i
  refine ⟨hd.neg.mul (hw i), isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs i), ?_⟩
  intro t ht
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 5 / 4) (hs i ht).1

/-- The common compact carrier is fixed before any choice of time weights.
The signed time derivative profile acts on the actual covector field. -/
theorem compact_end_cores_share_their_actual_spatial_support :
  ∀ (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (m : ℕ) (b : Fin m → Core K ν hn)
    (_hb : ∀ i, IsCompact (closure {q | (b i).val q ≠ 0})),
  let C := ⋃ i, closure {q | (b i).val q ≠ 0}
  let D := (Subtype.val : Complement K → UnitS3) '' C
  IsCompact C ∧ IsCompact D ∧ Disjoint D (range K) ∧
  (∀ q : Complement K, q.val ∈ D ↔ q ∈ C) ∧
  (∀ x ∈ range K, ∀ᶠ y in 𝓝 x, y ∉ D) ∧
  (∀ q : Complement K, q.val ∉ D → ∀ᶠ p in 𝓝 q, ∀ c : Fin m → ℝ,
    let a : Covector K := fun y => ∑ i, c i • (b i).val y
    a p = 0 ∧ valueRead K ν a p = 0) ∧
  ∀ w : Fin m → ℝ → ℝ,
    let A := fun (t : ℝ) (q : Complement K) => ∑ i, w i t • (b i).val q
    let T := TangentBundle (𝓡 3) (Complement K)
    (∀ t q, A t q ≠ 0 → q.val ∈ D) ∧
    (∀ t, closure {q | A t q ≠ 0} ⊆ C ∧ IsCompact (closure {q | A t q ≠ 0})) ∧
    (∀ t q, valueRead K ν (A t) q = ∑ i, w i t • valueRead K ν (b i).val q) ∧
    (∀ t q, jetRead K ν hn (A t) q = ∑ i, w i t • jetRead K ν hn (b i).val q) ∧
    (∀ t, ∃ a : Core K ν hn, a.val = A t ∧
      graphRead K ν hn a = ∑ i, w i t • graphRead K ν hn (b i)) ∧
    ((∀ i, ContDiff ℝ ∞ (w i)) →
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 3).tangent) 𝓘(ℝ,ℝ) ∞
        (fun z : ℝ × T => A z.1 z.2.proj z.2.2)) ∧
    ∀ ρ : ℝ → ℝ, (∀ t ≤ (5 : ℝ) / 4, ρ t = 0) → (∀ t ≥ (7 : ℝ) / 4, ρ t = 0) →
      let B := fun (t : ℝ) (q : Complement K) => -ρ t • A t q
      let R := C ×ˢ Icc (5 / 4 : ℝ) (7 / 4)
      let U := {p : Complement K × ℝ | B p.2 p.1 ≠ 0}
      (∀ t q, B t q ≠ 0 → q.val ∈ D ∧ t ∈ Ioo (5 / 4 : ℝ) (7 / 4)) ∧
      IsCompact R ∧ closure U ⊆ R ∧ IsCompact (closure U) ∧
      (∀ p : Complement K × ℝ, p ∉ R → ∀ᶠ y in 𝓝 p, B y.2 y.1 = 0) ∧
      (let W := {p : Complement K × ℝ | ∃ v : TangentSpace (𝓡 3) p.1,
         deriv (fun t => B t p.1 v) p.2 ≠ 0}
       closure W ⊆ R ∧ IsCompact (closure W) ∧
       ∀ p : Complement K × ℝ, p ∉ R → ∀ᶠ y in 𝓝 p,
         ∀ v : TangentSpace (𝓡 3) y.1, HasDerivAt (fun t => B t y.1 v) 0 y.2) ∧
      (let j := fun p : Complement K × ℝ => (p.1.val, p.2)
       let V := D ×ˢ Icc (5 / 4 : ℝ) (7 / 4)
       IsCompact V ∧ Disjoint V (range K ×ˢ (univ : Set ℝ)) ∧
       ∀ W ⊆ U, closure (j '' W) ⊆ V ∧ IsCompact (closure (j '' W)) ∧
         Disjoint (closure (j '' W)) (range K ×ˢ (univ : Set ℝ))) ∧
      (∀ t, ∃ a : Core K ν hn, a.val = B t ∧
        graphRead K ν hn a = ∑ i, (-ρ t * w i t) • graphRead K ν hn (b i)) ∧
      (∀ t q, valueRead K ν (B t) q = ∑ i, (-ρ t * w i t) • valueRead K ν (b i).val q) ∧
      (∀ t q, jetRead K ν hn (B t) q = ∑ i, (-ρ t * w i t) • jetRead K ν hn (b i).val q) ∧
      (ContDiff ℝ ∞ ρ → (∀ i, ContDiff ℝ ∞ (w i)) →
        ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 3).tangent) 𝓘(ℝ,ℝ) ∞
          (fun z : ℝ × T => B z.1 z.2.proj z.2.2) ∧
        ∀ (q : Complement K) (v : TangentSpace (𝓡 3) q),
          ContDiff ℝ ∞ (fun t => B t q v) ∧ HasCompactSupport (fun t => B t q v) ∧
          tsupport (fun t => B t q v) ⊆ Icc (5 / 4 : ℝ) (7 / 4) ∧
          ∀ t, HasDerivAt (fun s => B s q v)
            (∑ i, deriv (fun s => -ρ s * w i s) t * (b i).val q v) t) := by
  intro K ν hn m b hb C D
  obtain ⟨hc, hd, hdis, hmem, hz, hnear⟩ := spatial_union b hb
  refine ⟨hc, hd, hdis, hmem, hnear, ?_, ?_⟩
  · intro q hq
    exact common_zero b C hc hz q (fun h => hq ((hmem q).mpr h))
  intro w A T
  have hslice := fun t : ℝ => graph_slice b (fun i => w i t) C hc hz
  have ha (t : ℝ) (q : Complement K) (hq : q ∉ C) : A t q = 0 :=
    (hslice t).1 q hq
  refine ⟨?_, ?_, ?_, ?_, ?_, smooth_sum K ν hn m b w, ?_⟩
  · intro t q h
    apply (hmem q).mpr
    by_contra hout
    exact h (ha t q hout)
  · intro t
    exact ⟨(hslice t).2.1, (hslice t).2.2.1⟩
  · exact fun t => (hslice t).2.2.2.1
  · exact fun t => (hslice t).2.2.2.2.1
  · exact fun t => (hslice t).2.2.2.2.2
  intro ρ hl hr B R U
  obtain ⟨hactive, hR, hsub, hu, hoff⟩ := strip_support C hc A ha ρ hl hr
  let g := fun (i : Fin m) (t : ℝ) => -ρ t * w i t
  let F := fun (t : ℝ) (q : Complement K) => ∑ i, g i t • (b i).val q
  have he : B = F := by
    funext t q
    change -ρ t • (∑ i, w i t • (b i).val q) = ∑ i, (-ρ t * w i t) • (b i).val q
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul (-ρ t) (w i t) ((b i).val q)).symm
  have hnew := fun t : ℝ => graph_slice b (fun i => g i t) C hc hz
  refine ⟨?_, hR, hsub, hu, hoff,
    derivative_support B R hR hoff, ambient_closure C D hd hdis hmem U hsub, ?_, ?_, ?_, ?_⟩
  · intro t q h
    exact ⟨(hmem q).mpr (hactive t q h).1, (hactive t q h).2⟩
  · rw [he]
    exact fun t => (hnew t).2.2.2.2.2
  · rw [he]
    exact fun t => (hnew t).2.2.2.1
  · rw [he]
    exact fun t => (hnew t).2.2.2.2.1
  · intro hρ hw
    obtain ⟨hg, htime⟩ := signed_weights w ρ hl hr hρ hw
    obtain ⟨_, _, _, _, hjoint, _, _, _, _, _, _, ht, _, _⟩ :=
      finite_time_end_core_sums_recover_their_actual_smooth_spatial_forms K ν hn m b g hg
    rw [he]
    refine ⟨hjoint, ?_⟩
    intro q v
    obtain ⟨hs, hk, hσ, hdv⟩ := ht q v
    exact ⟨hs, hk, hσ.trans htime, hdv⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompactEndCoresShareTheirActualSpatialSupport
