import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open private actual_open_ends_disjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
set_option maxHeartbeats 550000000
set_option maxRecDepth 139000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenOneSidedUnitStripHasItsOwnActualPhysicalCutoffWithAllNativeJets

universe u

private theorem slotIntegral {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : Lp V 2 μ) :
    (∫ p, ‖a p‖ ^ 2 ∂μ) = ‖a‖ ^ 2 := by
  calc
    _ = ∫ p, inner ℝ (a p) (a p) ∂μ := by simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ a a := (L2.inner_def a a).symm
    _ = _ := real_inner_self_eq_norm_sq a

private theorem stripIntervals (t : ℕ) (ht : 2 ≤ t) :
    Ico (((t-0 : ℕ) : ℝ)) ((t+0+1 : ℕ) : ℝ) ⊆
      Icc ((3/2 : ℝ) + ((t-2 : ℕ) : ℝ)) (3 + ((t-2 : ℕ) : ℝ)) ∧
    Ioo ((5/4 : ℝ) + ((t-2 : ℕ) : ℝ)) (13/4 + ((t-2 : ℕ) : ℝ)) ⊆
      Ico ((t-1 : ℕ) : ℝ) ((t+1+1 : ℕ) : ℝ) := by
  have ht' : 1 ≤ t := le_trans (by decide : 1 ≤ (2 : ℕ)) ht
  simp only [Nat.sub_zero, Nat.add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_sub ht,
    Nat.cast_sub ht', Nat.cast_ofNat]
  constructor
  · rintro x ⟨hx,hy⟩
    constructor <;> linarith
  · rintro x ⟨hx,hy⟩
    constructor <;> linarith

private theorem endsHaveRegularPoints {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) :
    ∃ z : UnitS3 × Completion.PositiveTime,
      ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
  let x := Classical.choice (complement_nonempty (ASDGeometry.endKnot (K := K) e))
  let z : UnitS3 × Completion.PositiveTime := (x.val, ⟨2, by change (0 : ℝ) < 2; norm_num⟩)
  have h :
      ASDGeometry.openEndMap e ⁻¹' Set.range (Completion.surfaceMap disk) =
        {p | p.1 ∈ Set.range (ASDGeometry.endKnot (K := K) e)} := by
    cases e
    · simpa [ASDGeometry.openEndMap, ASDGeometry.endKnot] using G.innerOpenEnd_surface_preimage
    · simpa [ASDGeometry.openEndMap, ASDGeometry.endKnot] using G.outerOpenEnd_surface_preimage
  refine ⟨z, ?_⟩
  change z ∉ ASDGeometry.openEndMap e ⁻¹' Set.range (Completion.surfaceMap disk)
  rw [h]
  exact x.property

theorem one_real_end_and_one_uniform_plateau_preserve_the_whole_core_strip_and_control_every_native_slot :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let strip := fun (t l : ℕ) =>
      {p : P | ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    S.GeometryConditions → Measured S →
    (∀ r : ℝ, IsCompact {p : M | actualCompletedHeight disk p ≤ r}) ∧
    (∀ z, Integrable (F z) μ ∧ (∫ p, F z p ∂μ) = ‖z.val‖ ^ 2) ∧
    ∃ (side : P → Bool) (N : ℕ) (D : ℝ),
      2 ≤ N ∧ 0 < D ∧ MeasurableSet {p | side p = true} ∧
      (∀ (e : Bool) (t l : ℕ), N + l ≤ t →
        MeasurableSet (W e t l) ∧ W e t l = strip t l ∩ {p | side p = e} ∧
        W e t l = {p : P | ∃ z : UnitS3 × Completion.PositiveTime,
          Emap e z = p.val ∧ ((t-l : ℕ) : ℝ) ≤ z.2.val ∧ z.2.val < ((t+l+1 : ℕ) : ℝ)}) ∧
      ∀ (e : Bool) (t : ℕ), N + 1 ≤ t →
        ∃ η : M → ℝ,
          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ η ∧ HasCompactSupport η ∧
          (∀ p : P, p ∈ W e t 0 → η p.val = 1) ∧
          (∀ p : P, p ∉ W e t 1 → η p.val = 0) ∧
          ∀ (z : S.Configuration) (A : H), Phys z A →
            ∃ v : S.Configuration, Phys v (fun p => η p.val • A p) ∧
              (∀ j : Fin (k+1),
                ((v.val j : P → _) =ᵐ[μ.restrict (W e t 0)] ⇑(z.val j)) ∧
                ∀ᵐ p ∂μ, p ∉ W e t 1 → v.val j p = 0) ∧
              (∫ p in W e t 0, F z p ∂μ) ≤ ‖v.val‖ ^ 2 ∧
              ‖v.val‖ ^ 2 ≤ D * (∫ p in W e t 1, F z p ∂μ) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro M P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys h Emap W strip F hGeom hMeasured
  have hc := actualCompletedHeight_continuous disk
  have hh : Continuous h := hc.comp continuous_subtype_val
  have compact (r : ℝ) : IsCompact {p : M | actualCompletedHeight disk p ≤ r} := by
    have hR : 0 ≤ max (3 : ℝ) r := le_trans (by norm_num : (0 : ℝ) ≤ 3) (le_max_left _ _)
    refine (actualCompletedHeight_sublevel_isCompact disk _ hR).of_isClosed_subset
      (isClosed_le hc continuous_const) ?_
    intro p hp
    exact le_trans (show actualCompletedHeight disk p ≤ r from hp) (le_max_right 3 r)
  have hint (z : S.Configuration) (j : Fin (k+1)) :
      Integrable (fun p : P => ‖z.val j p‖ ^ 2) μ :=
    (Lp.memLp (z.val j)).norm.integrable_sq
  have hsum (z : S.Configuration) (U : Set P) :
      (∫ p in U, F z p ∂μ) = ∑ j, ∫ p in U, ‖z.val j p‖ ^ 2 ∂μ := by
    exact integral_finsetSum Finset.univ (fun j _ => (hint z j).integrableOn (s := U))
  have energy (z : S.Configuration) :
      Integrable (F z) μ ∧ (∫ p, F z p ∂μ) = ‖z.val‖ ^ 2 := by
    refine ⟨integrable_finsetSum Finset.univ (fun j _ => hint z j), ?_⟩
    calc
      _ = ∑ j, ∫ p, ‖z.val j p‖ ^ 2 ∂μ :=
        integral_finsetSum Finset.univ (fun j _ => hint z j)
      _ = ∑ j, ‖z.val j‖ ^ 2 :=
        Finset.sum_congr rfl (fun j _ => slotIntegral (z.val j))
      _ = _ := (PiLp.norm_sq_eq_of_L2 _ _).symm
  have nonneg (z : S.Configuration) : ∀ᵐ p ∂μ, 0 ≤ F z p :=
    Eventually.of_forall fun p => Finset.sum_nonneg fun j _ => sq_nonneg ‖z.val j p‖
  refine ⟨compact, energy, ?_⟩
  have emb (e : Bool) : Topology.IsOpenEmbedding (Emap e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have rangeOpen (e : Bool) : IsOpen {p : P | p.val ∈ Set.range (Emap e)} :=
    (emb e).isOpen_range.preimage continuous_subtype_val
  let side : P → Bool := fun p => if p.val ∈ Set.range (Emap true) then true else false
  have onSide (p : P) (e : Bool) (hp : p.val ∈ Set.range (Emap e)) :
      side p = e := by
    cases e
    · have hn : p.val ∉ Set.range (Emap true) :=
        Set.disjoint_left.mp (actual_open_ends_disjoint disk) hp
      exact ite_eq_right hn
    · exact ite_eq_left hp
  have hside : MeasurableSet {p | side p = true} := by
    have he : {p | side p = true} = {p : P | p.val ∈ Set.range (Emap true)} := by
      ext p
      simp [side]
    rw [he]
    exact (rangeOpen true).measurableSet
  obtain ⟨b,hb⟩ := (original_completion_compact_body_isCompact disk 2).bddAbove_image
    hc.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt b
  let N := max 2 n
  have hN : 2 ≤ N := le_max_left _ _
  have high (p : P) (hp : (N : ℝ) ≤ h p) : p.val ∈ Set.range (Emap (side p)) := by
    have hout : p.val ∉ originalCompletionCompactBody disk 2 := by
      intro hbody
      have hl : (n : ℝ) ≤ h p := le_trans (Nat.cast_le.mpr (le_max_right 2 n)) hp
      exact hn.not_ge (hl.trans (hb ⟨p.val,hbody,rfl⟩))
    obtain ⟨e,z,_,he⟩ := original_completion_outside_compact_body_on_original_open_end
      G 2 (by norm_num) p hout
    rw [onSide p e ⟨z,he⟩]
    exact ⟨z,he⟩
  have readTime (p : P) (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : Emap e z = p.val) : h p = z.2.val :=
    (congrArg (actualCompletedHeight disk) hz).symm.trans (actualCompletedHeight_openEnd disk e z)
  have timeStrip (e : Bool) (t l : ℕ) :
      W e t l = {p : P | ∃ z : UnitS3 × Completion.PositiveTime,
        Emap e z = p.val ∧ ((t-l : ℕ) : ℝ) ≤ z.2.val ∧ z.2.val < ((t+l+1 : ℕ) : ℝ)} := by
    ext p
    constructor
    · rintro ⟨⟨z,hz⟩,hlo,hhi⟩
      refine ⟨z,hz,?_⟩
      rw [← readTime p e z hz]
      exact ⟨hlo,hhi⟩
    · rintro ⟨z,hz,hlo,hhi⟩
      refine ⟨⟨z,hz⟩,?_⟩
      rw [readTime p e z hz]
      exact ⟨hlo,hhi⟩
  let region := fun e => {p : P | p.val ∈ Emap e ''
    {z : UnitS3 × Completion.PositiveTime | (1 : ℝ) < z.2.val}}
  have hopen (e : Bool) : IsOpen (region e) := by
    have ho : IsOpen {z : UnitS3 × Completion.PositiveTime | (1 : ℝ) < z.2.val} :=
      isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)
    exact ((emb e).isOpenMap _ ho).preimage continuous_subtype_val
  have hreg (e : Bool) (q : P) :
      q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q := by
    constructor
    · rintro ⟨z,ht,hz⟩
      have hn : Emap e z ∉ Set.range (Completion.surfaceMap disk) := by
        rw [hz]
        exact q.property
      exact ⟨z,hn,ht,Subtype.ext hz⟩
    · rintro ⟨z,_,ht,hz⟩
      exact ⟨z,ht,congrArg Subtype.val hz⟩
  obtain ⟨cover,η,hη,operators⟩ :=
    the_actual_end_plateau_multiplies_the_same_rank_one_native_connection_with_local_energy
      S hGeom region hopen hreg (endsHaveRegularPoints G)
      (fun a => (hMeasured.1 a).1) (fun a => (hMeasured.1 a).2.2.2)
  let X := originalNativeSobolevSubmodule S 1 k
  obtain ⟨C,Cut,hC,control⟩ := operators k X
    (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k)
  refine ⟨side,N,C ^ 2,hN,pow_pos hC _,hside,?_,?_⟩
  · intro e t l ht
    refine ⟨?_,?_,timeStrip e t l⟩
    · have hm : MeasurableSet (strip t l) := by
        change MeasurableSet (h ⁻¹' Ico ((t-l : ℕ) : ℝ) ((t+l+1 : ℕ) : ℝ))
        exact measurableSet_Ico.preimage hh.measurable
      exact (rangeOpen e).measurableSet.inter hm
    · ext p
      constructor
      · rintro ⟨hr,hl,hu⟩
        exact ⟨⟨hl,hu⟩,onSide p e hr⟩
      · rintro ⟨⟨hl,hu⟩,he⟩
        have hn' : N ≤ t-l := by omega
        have hr := high p (le_trans (Nat.cast_le.mpr hn') hl)
        change side p = e at he
        rw [he] at hr
        exact ⟨hr,hl,hu⟩
  intro e t ht
  let m := t-2
  let Awin := Emap e '' {z : UnitS3 × Completion.PositiveTime |
    z.2.val ∈ Icc ((3/2 : ℝ) + m) (3 + m)}
  let Bwin := Emap e '' {z : UnitS3 × Completion.PositiveTime |
    z.2.val ∈ Ioo ((5/4 : ℝ) + m) (13/4 + m)}
  let Kwin := Emap e '' {z : UnitS3 × Completion.PositiveTime |
    z.2.val ∈ Icc ((21/16 : ℝ) + m) (51/16 + m)}
  let Twin := Emap e '' {z : UnitS3 × Completion.PositiveTime |
    z.2.val ∈ Ioo ((23/16 : ℝ) + m) (49/16 + m)}
  obtain ⟨_,_,hAT,_,hKB⟩ := cover e m
  obtain ⟨hin,hout⟩ := stripIntervals t (by omega)
  have center : W e t 0 ⊆ {p : P | p.val ∈ Twin} := by
    intro p hp
    rw [timeStrip] at hp
    obtain ⟨z,hz,hl,hu⟩ := hp
    have ha : p.val ∈ Awin := ⟨z,hin ⟨hl,hu⟩,hz⟩
    exact hAT ha
  have larger : {p : P | p.val ∈ Bwin} ⊆ W e t 1 := by
    rintro p ⟨z,hz,he⟩
    rw [timeStrip]
    exact ⟨z,he,hout hz⟩
  have outside (p : P) (hp : p ∉ W e t 1) : p.val ∉ Kwin :=
    fun hk => hp (larger (hKB hk))
  obtain ⟨smooth,supp,_,_,_,hone,hzero⟩ := hη e m
  refine ⟨η e m,smooth,supp,fun p hp => hone _ (center hp),
    fun p hp => hzero _ (outside p hp),?_⟩
  intro z A hz
  let x : X := ⟨z.val,z.property⟩
  let v : S.Configuration := ⟨(Cut e m x).val,(Cut e m x).property⟩
  obtain ⟨_,vanish,agree,bound,_,physical⟩ := (control e m).2 x
  have same (j : Fin (k+1)) :
      ((v.val j : P → _) =ᵐ[μ.restrict (W e t 0)] ⇑(z.val j)) :=
    ae_mono (Measure.restrict_mono center le_rfl) (agree j)
  refine ⟨v,physical (fun _ => 1) A hz,?_,?_,?_⟩
  · intro j
    exact ⟨same j,(vanish j).mono fun p hvan hp => hvan (outside p hp)⟩
  · calc
      _ = ∫ p in W e t 0, F v p ∂μ := by
        rw [hsum,hsum]
        refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
        exact (same j).symm.mono fun p he => congrArg (fun a => ‖a‖ ^ 2) he
      _ ≤ ∫ p, F v p ∂μ := setIntegral_le_integral (energy v).1 (nonneg v)
      _ = _ := (energy v).2
  · have localEnergy : ‖v.val‖ ^ 2 ≤ C ^ 2 * ∫ p in {p : P | p.val ∈ Bwin}, F z p ∂μ := by
      rw [hsum]
      exact bound
    exact localEnergy.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (energy z).1.integrableOn (ae_restrict_of_ae (nonneg z))
        (Eventually.of_forall fun _ hp => larger hp)) (sq_nonneg C))

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenOneSidedUnitStripHasItsOwnActualPhysicalCutoffWithAllNativeJets
