import Mathlib.Topology.Compactness.CountablyCompact
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceGivesItsActualEscapingSequenceAndEnergyRows
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient

noncomputable section
open Set Function Filter TopologicalSpace Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open scoped _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

open private original_config_sc from
  KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceGivesItsActualEscapingSequenceAndEnergyRows
open private quotEq from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalActualTraceLimitsAndClosedSaturatedReturnsGiveBothCompactQuotients

universe u v

section

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

/-- The sequence conclusion in UniversalTrace.lean, including the actual target and limit.
No assertion concerning the topology of a stronger space is built into this predicate. -/
private def HasActualTraceLimits (X : Set S.Configuration) : Prop :=
  ∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
  ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
    StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
    (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)

/-- For the sequence theorem with the original trace X, saturation is exactly B3038M.
In particular X is allowed to be empty. -/
private theorem lowQuotient
    (hG : S.GeometryConditions) (hM : Measured S) (X : Set S.Configuration)
    (hSat : ∀ x ∈ X, ∀ y, S.Equivalent x y → y ∈ X) (hseq : HasActualTraceLimits S X) :
    let R := fun a b : ↥X => S.Equivalent a.val b.val
    IsOpenQuotientMap (Quot.mk R) ∧ CompactSpace (Restricted S X) ∧
    T2Space (Restricted S X) ∧ SecondCountableTopology (Restricted S X) ∧
    IsClosedEmbedding (toAmbient S X) := by
  intro R
  obtain ⟨hDom, _, _, hOpen, hT, _, hSep⟩ :=
    the_same_original_gauge_graph_separates_every_restricted_quotient S hG hM
  have hr : Equivalence S.Equivalent := hDom.original_orbits
  obtain ⟨hcont, hinj⟩ := restricts S hr X
  let q := Quot.mk R
  have hq : IsOpenQuotientMap q := by
    refine ⟨fun z => Quot.exists_rep z, continuous_quot_mk, ?_⟩
    intro U hU
    obtain ⟨V, hV, hVU⟩ : ∃ V : Set S.Configuration, IsOpen V ∧
        (Subtype.val : ↥X → S.Configuration) ⁻¹' V = U := isOpen_induced_iff.mp hU
    have heq : q '' U = toAmbient S X ⁻¹' (Quot.mk S.Equivalent '' V) := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a.val, show a ∈ (Subtype.val : ↥X → S.Configuration) ⁻¹' V by
          rw [hVU]
          exact ha, rfl⟩
      · obtain ⟨a, rfl⟩ := Quot.exists_rep z
        rintro ⟨b, hb, he⟩
        have hab : S.Equivalent a.val b :=
          (quotEq hr).mp (show Quot.mk S.Equivalent a.val = Quot.mk S.Equivalent b from he.symm)
        let b' : ↥X := ⟨b, hSat _ a.property _ hab⟩
        refine ⟨b', ?_, hinj (show toAmbient S X (q b') = toAmbient S X (q a) from he)⟩
        rw [← hVU]
        exact hb
    rw [heq]
    exact (hOpen V hV).preimage hcont
  let _ : SecondCountableTopology S.Configuration := original_config_sc S hG
  let _ : SecondCountableTopology (Restricted S X) := hq.secondCountableTopology
  let _ : SeqCompactSpace (Restricted S X) := by
    constructor
    intro v _
    have hrep (n : ℕ) : ∃ a : ↥X, q a = v n := Quot.exists_rep (v n)
    choose y hy using hrep
    obtain ⟨φ, z, p, hφ, he, hz, hp, hlim⟩ := hseq (fun n => (y n).val) (fun n => (y n).property)
    let u : ℕ → ↥X := fun n => ⟨z n, hz n⟩
    let a : ↥X := ⟨p, hp⟩
    have hu : Tendsto u atTop (𝓝 a) := tendsto_subtype_rng.mpr hlim
    refine ⟨q a, mem_univ _, φ, hφ, ?_⟩
    have hfun : v ∘ φ = q ∘ u := by
      funext n
      exact (hy (φ n)).symm.trans (Quot.sound (show R (y (φ n)) (u n) from he n))
    rw [hfun]
    exact (hq.continuous.tendsto _).comp hu
  let _ : T2Space (Ambient S) := hT
  let _ : CompactSpace (Restricted S X) := LindelofSpace.compactSpace
  exact ⟨hq, inferInstance, hSep X, inferInstance, hcont.isClosedEmbedding hinj⟩

/-- Only closure under the given representative limits is needed for saturated
closed sets upstairs. A separate higher gauge action on all configurations,
an a priori high quotient topology, and continuity of high gauge arrows are
not hypotheses. Actual high arrows must still coincide with this relation
if that quotient is to be used later. -/
private theorem highQuotient
    (hG : S.GeometryConditions) (hM : Measured S) (X : Set S.Configuration)
    (hseq : HasActualTraceLimits S X)
    {Y : Type v} [TopologicalSpace Y] (i : Y → S.Configuration)
    (hi : Continuous i) (hmem : ∀ y, i y ∈ X)
    (hret : ∀ U : Set Y, IsClosed U →
      (∀ x ∈ U, ∀ y, S.Equivalent (i x) (i y) → y ∈ U) →
      ∀ u : ℕ → Y, (∀ n, u n ∈ U) →
      ∀ (z : ℕ → S.Configuration) (p : S.Configuration),
        (∀ n, S.Equivalent (i (u n)) (z n)) →
        (∀ n, z n ∈ X) → p ∈ X → Tendsto z atTop (𝓝 p) →
        ∃ y ∈ U, S.Equivalent (i y) p) :
    let R := fun a b : Y => S.Equivalent (i a) (i b)
    let j : Quot R → Ambient S :=
      Quot.lift (fun a => Quot.mk S.Equivalent (i a)) (fun _ _ h => Quot.sound h)
    IsClosedEmbedding j ∧ CompactSpace (Quot R) ∧ T2Space (Quot R) ∧
    SecondCountableTopology (Quot R) := by
  intro R j
  obtain ⟨hDom, _, _, hOpen, hT, _⟩ :=
    the_same_original_gauge_graph_separates_every_restricted_quotient S hG hM
  have hr : Equivalence S.Equivalent := hDom.original_orbits
  let q := Quot.mk R
  let proj : S.Configuration → Ambient S := Quot.mk S.Equivalent
  have hproj : IsOpenQuotientMap proj :=
    ⟨fun z => Quot.exists_rep z, continuous_quot_mk, hOpen⟩
  let _ : SecondCountableTopology S.Configuration := original_config_sc S hG
  let _ : T2Space (Ambient S) := hT
  let _ : SecondCountableTopology (Ambient S) := hproj.secondCountableTopology
  have hj : Continuous j := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    change Continuous (proj ∘ i)
    exact hproj.continuous.comp hi
  have hinj : Injective j := by
    intro u v he
    obtain ⟨a, rfl⟩ := Quot.exists_rep u
    obtain ⟨b, rfl⟩ := Quot.exists_rep v
    change proj (i a) = proj (i b) at he
    exact Quot.sound (show R a b from (quotEq hr).mp he)
  have hc (U : Set (Quot R)) (hU : IsClosed U) : IsCompact (j '' U) := by
    have hsq : IsSeqCompact (j '' U) := by
      intro w hw
      have hw' (n : ℕ) : ∃ y : Y, q y ∈ U ∧ proj (i y) = w n := by
        obtain ⟨v, hv, he⟩ := hw n
        obtain ⟨y, rfl⟩ := Quot.exists_rep v
        exact ⟨y, hv, he⟩
      choose y hy he using hw'
      obtain ⟨φ, z, p, hφ, hz, hzX, hp, hlim⟩ :=
        hseq (i ∘ y) (fun n => hmem (y n))
      have hV : IsClosed (q ⁻¹' U) := hU.preimage continuous_quot_mk
      have hsat : ∀ a ∈ q ⁻¹' U, ∀ b, S.Equivalent (i a) (i b) → b ∈ q ⁻¹' U := by
        intro a ha b hab
        have heq : q a = q b := Quot.sound (show R a b from hab)
        exact Eq.mp (congrArg (fun t => t ∈ U) heq) ha
      obtain ⟨a, ha, hap⟩ :=
        hret _ hV hsat (y ∘ φ) (fun n => hy (φ n)) z p hz hzX hp hlim
      refine ⟨proj p, ⟨q a, ha, Quot.sound hap⟩, φ, hφ, ?_⟩
      have hwz : w ∘ φ = proj ∘ z := by
        funext n
        exact (he (φ n)).symm.trans (Quot.sound (hz n))
      rw [hwz]
      exact (hproj.continuous.tendsto _).comp hlim
    exact hsq.isCountablyCompact.isCompact
  have hj' : IsClosedEmbedding j :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap hj hinj
      (fun U hU => (hc U hU).isClosed)
  exact ⟨hj', ⟨hj'.toIsEmbedding.isCompact_iff.mpr (hc univ isClosed_univ)⟩,
    hj'.toIsEmbedding.t2Space, hj'.toIsEmbedding.secondCountableTopology⟩

end

theorem the_same_actual_trace_limits_give_the_low_quotient_and_every_closed_saturated_return_quotient :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∀ X : Set S.Configuration,
    (∀ x ∈ X, ∀ y, S.Equivalent x y → y ∈ X) →
    (∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
      ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
        StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
        (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)) →
    (let R := fun a b : ↥X => S.Equivalent a.val b.val
     IsOpenQuotientMap (Quot.mk R) ∧ CompactSpace (Restricted S X) ∧
     T2Space (Restricted S X) ∧ SecondCountableTopology (Restricted S X) ∧
     IsClosedEmbedding (toAmbient S X)) ∧
    ∀ {Y : Type v} [TopologicalSpace Y] (i : Y → S.Configuration),
    Continuous i → (∀ y, i y ∈ X) →
    (∀ U : Set Y, IsClosed U →
      (∀ x ∈ U, ∀ y, S.Equivalent (i x) (i y) → y ∈ U) →
      ∀ u : ℕ → Y, (∀ n, u n ∈ U) →
      ∀ (z : ℕ → S.Configuration) (p : S.Configuration),
        (∀ n, S.Equivalent (i (u n)) (z n)) →
        (∀ n, z n ∈ X) → p ∈ X → Tendsto z atTop (𝓝 p) →
        ∃ y ∈ U, S.Equivalent (i y) p) →
    let R := fun a b : Y => S.Equivalent (i a) (i b)
    let j : Quot R → Ambient S :=
      Quot.lift (fun a => Quot.mk S.Equivalent (i a)) (fun _ _ h => Quot.sound h)
    IsClosedEmbedding j ∧ CompactSpace (Quot R) ∧ T2Space (Quot R) ∧
    SecondCountableTopology (Quot R) := by
  intro K disk ν omega S hG hM X hSat hseq
  refine ⟨lowQuotient S hG hM X hSat hseq, ?_⟩
  intro Y tY i hi hmem hret
  exact highQuotient S hG hM X hseq i hi hmem hret

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∀ X : Set S.Configuration,
    (∀ x ∈ X, ∀ y, S.Equivalent x y → y ∈ X) →
    (∀ y : ℕ → S.Configuration, (∀ j, y j ∈ X) →
      ∃ (φ : ℕ → ℕ) (z₀ : ℕ → S.Configuration) (zlim : S.Configuration),
        StrictMono φ ∧ (∀ n, S.Equivalent (y (φ n)) (z₀ n)) ∧
        (∀ n, z₀ n ∈ X) ∧ zlim ∈ X ∧ Tendsto z₀ atTop (𝓝 zlim)) →
    (let R := fun a b : ↥X => S.Equivalent a.val b.val
     IsOpenQuotientMap (Quot.mk R) ∧ CompactSpace (Restricted S X) ∧
     T2Space (Restricted S X) ∧ SecondCountableTopology (Restricted S X) ∧
     IsClosedEmbedding (toAmbient S X)) ∧
    ∀ {Y : Type v} [TopologicalSpace Y] (i : Y → S.Configuration),
    Continuous i → (∀ y, i y ∈ X) →
    (∀ U : Set Y, IsClosed U →
      (∀ x ∈ U, ∀ y, S.Equivalent (i x) (i y) → y ∈ U) →
      ∀ u : ℕ → Y, (∀ n, u n ∈ U) →
      ∀ (z : ℕ → S.Configuration) (p : S.Configuration),
        (∀ n, S.Equivalent (i (u n)) (z n)) →
        (∀ n, z n ∈ X) → p ∈ X → Tendsto z atTop (𝓝 p) →
        ∃ y ∈ U, S.Equivalent (i y) p) →
    let R := fun a b : Y => S.Equivalent (i a) (i b)
    let j : Quot R → Ambient S :=
      Quot.lift (fun a => Quot.mk S.Equivalent (i a)) (fun _ _ h => Quot.sound h)
    IsClosedEmbedding j ∧ CompactSpace (Quot R) ∧ T2Space (Quot R) ∧
    SecondCountableTopology (Quot R) := the_same_actual_trace_limits_give_the_low_quotient_and_every_closed_saturated_return_quotient.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalActualTraceLimitsAndClosedSaturatedReturnsGiveBothCompactQuotients
