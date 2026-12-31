import KnotHolonomy.ProofExecution20261113.OriginalTheChosenOneSidedUnitStripHasItsOwnActualPhysicalCutoffWithAllNativeJets
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalUnitStripControlsEveryWiderSlabOfTheActualLocalCauchySequence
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
open OriginalTheChosenOneSidedUnitStripHasItsOwnActualPhysicalCutoffWithAllNativeJets OriginalOnePhysicalUnitStripControlsEveryWiderSlabOfTheActualLocalCauchySequence

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingConnectionYieldsANormalizedNonzeroSingleEndProfile

universe u

private theorem normalizedHalf {b a c : ℝ}
    (hc : c ^ 2 * b = 1) (ha : b ≤ 2 * a) : 1 / 2 ≤ c ^ 2 * a := by
  have h := mul_le_mul_of_nonneg_left ha (sq_nonneg c)
  linarith only [hc,h]

private theorem normalizedUpper {b a c r : ℝ}
    (hc : c ^ 2 * b = 1) (ha : a ≤ r * b) : c ^ 2 * a ≤ r := by
  calc
    _ ≤ c ^ 2 * (r * b) := mul_le_mul_of_nonneg_left ha (sq_nonneg c)
    _ = r * (c ^ 2 * b) := by ring
    _ = r := by rw [hc,mul_one]

private theorem normalizedSmall {b a c : ℝ} {m i : ℕ}
    (hc : c ^ 2 * b = 1) (ha : ((m : ℝ) + 1) * a < b)
    (hmi : i ≤ m) : c ^ 2 * a < 1 / ((i : ℝ) + 1) := by
  have hp : 0 < c ^ 2 := by
    by_contra! hn
    rw [le_antisymm hn (sq_nonneg c),zero_mul] at hc
    exact zero_ne_one hc
  calc
    _ < 1 / ((m : ℝ) + 1) := by
      apply (lt_div_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mpr
      calc
        _ = c ^ 2 * (((m : ℝ) + 1) * a) := by ring
        _ < c ^ 2 * b := mul_lt_mul_of_pos_left ha hp
        _ = 1 := hc
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hmi) le_rfl)

private theorem scaledIntegralMono {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {f : P → ℝ} (hf : Integrable f μ) (hp : ∀ᵐ p ∂μ, 0 ≤ f p)
    (c : ℝ) {U V : Set P} (h : U ⊆ V) :
    c ^ 2 * (∫ p in U, f p ∂μ) ≤ c ^ 2 * (∫ p in V, f p ∂μ) :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_set hf.integrableOn
    (ae_restrict_of_ae hp) (Eventually.of_forall fun _ hU => h hU)) (sq_nonneg c)

private theorem scaleNative :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let _M := Completion.Ambient disk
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
    ∀ (z : S.Configuration) (A : H) (c : ℝ), Phys z A →
      ∃ v : S.Configuration, Phys v (fun p => c • A p) ∧
        (∀ j : Fin (k+1), ((v.val j : P → _) =ᵐ[μ] (fun p => c • z.val j p))) ∧
        ‖v.val‖ ^ 2 = c ^ 2 * ‖z.val‖ ^ 2 := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro _M P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys z A c hz
  let X := originalNativeSobolevSubmodule S 1 k
  have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  have hx : z.val ∈ X := by
    change z.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
    rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from hX]
    exact z.property
  let v : S.Configuration := ⟨c • z.val,X.smul_mem c hx⟩
  have slots (j : Fin (k+1)) : (v.val j : P → _) =ᵐ[μ] (fun p => c • z.val j p) := by
    change (((c • z.val) j) : P → _) =ᵐ[μ] _
    rw [PiLp.smul_apply]
    exact Lp.coeFn_smul c (z.val j)
  refine ⟨v,?_,slots,?_⟩
  · let g := S.metricData.metric
    change (fun p : P => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      g ASDDomains.coefficientBasis (fun _ => 1) A p) =ᵐ[μ]
      (fun p : P => (1 : ℝ) • z.val 0 p) at hz
    change (fun p : P => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      g ASDDomains.coefficientBasis (fun _ => 1) (fun q => c • A q) p) =ᵐ[μ]
      (fun p : P => (1 : ℝ) • v.val 0 p)
    filter_upwards [hz,slots 0] with p hread hzero
    simp only [one_smul] at hread ⊢
    rw [hzero,← hread]
    apply WithLp.ofLp_injective 2
    funext index
    simp only [CovariantWeakSobolev.weightedTensor, WithLp.ofLp_toLp, WithLp.ofLp_smul,
      Pi.smul_apply, smul_apply, one_mul, CovariantSobolev.metricFiberCoefficient,
      map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    funext i
    ring
  · change ‖c • z.val‖ ^ 2 = _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem the_fixed_true_end_has_a_nonzero_bounded_native_profile_with_polynomial_growth_and_vanishing_relative_energy :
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
    ∀ (u : ℕ → S.Configuration) (A : ℕ → H) (d : ℕ → P → ℝ),
      (∀ n, Phys (u n) (A n)) →
      (∀ n, Integrable (d n) μ ∧ ∀ᵐ p ∂μ, 0 ≤ d n p) →
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ n t, R ≤ t →
        (∫ p in {p | t ≤ h p}, d n p ∂μ) < ε) →
      (∀ (j : Fin (k+1)) (p₀ : M), ∃ U : Set M, IsOpen U ∧ p₀ ∈ U ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          eLpNorm (fun p => (u m).val j p - (u n).val j p) 2
            (μ.restrict ((Subtype.val : P → M) ⁻¹' U)) < ENNReal.ofReal ε) →
      (∃ (j : Fin (k+1)) (δ : ℝ), 0 < δ ∧ ∃ (φ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono φ ∧
        Tendsto R atTop atTop ∧ ∀ n, ENNReal.ofReal δ ≤
          eLpNorm ((u (φ n)).val j) 2 (μ.restrict {p | R n ≤ h p})) →
      ∃ (e : Bool) (σ t : ℕ → ℕ) (c : ℕ → ℝ) (C : ℝ)
          (η : ℕ → M → ℝ) (v : ℕ → S.Configuration),
        StrictMono σ ∧ StrictMono t ∧ 0 < C ∧
        (∀ i, 2*i + 3 ≤ t i ∧ 0 < c i ∧
          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (η i) ∧ HasCompactSupport (η i) ∧
          (∀ p : P, p ∈ W e (t i) 0 → η i p.val = 1) ∧
          (∀ p : P, p ∉ W e (t i) 1 → η i p.val = 0) ∧
          Phys (v i) (fun p => c i • η i p.val • A (σ i) p) ∧
          (∀ j : Fin (k+1),
            ((v i).val j : P → _) =ᵐ[μ.restrict (W e (t i) 0)]
              (fun p => c i • (u (σ i)).val j p) ∧
            ∀ᵐ p ∂μ, p ∉ W e (t i) 1 → (v i).val j p = 0) ∧
          1/2 ≤ ‖(v i).val‖ ^ 2 ∧ ‖(v i).val‖ ^ 2 ≤ C ∧
          (c i)^2 * (∫ p in strip (t i) 0, F (u (σ i)) p ∂μ) = 1 ∧
          1/2 ≤ (c i)^2 * (∫ p in W e (t i) 0, F (u (σ i)) p ∂μ) ∧
          (∀ l : ℕ, l ≤ i →
            (c i)^2 * (∫ p in strip (t i) l, F (u (σ i)) p ∂μ) ≤
              8 * ((l : ℝ) + 1) * ((l : ℝ) + 2) * (2*(l : ℝ) + 1)) ∧
          (c i)^2 * (∫ p in strip (t i) i, d (σ i) p ∂μ) < 1 / ((i : ℝ)+1)) ∧
        (∀ l : ℕ, Tendsto (fun i => (c i)^2 *
          (∫ p in W e (t i) l, d (σ i) p ∂μ)) atTop (𝓝 0)) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro M P
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys h Emap W strip F hGeom hMeasured u A d hA hd hu hc he
  obtain ⟨compact,energy,side,N,D,hN,hD,hside,windows,cuts⟩ :=
    one_real_end_and_one_uniform_plateau_preserve_the_whole_core_strip_and_control_every_native_slot
      S hGeom hMeasured
  let V := fun j : Fin (k+1) =>
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val
  let z : ℕ → ∀ j, Lp (V j) 2 μ := fun n j => (u n).val j
  have hq : @Measurable P M (borel P) (borel M) (Subtype.val : P → M) := by
    have hcont : Continuous (Subtype.val : P → M) := continuous_subtype_val
    exact hcont.borel_measurable
  obtain ⟨e,σ₀,t₀,hσ₀,ht₀,selected⟩ :=
    one_and_the_same_escaping_sample_has_small_relative_curvature_and_only_polynomial_growth_of_all_original_slots
      μ (Subtype.val : P → M) (actualCompletedHeight disk) hq
      (actualCompletedHeight_continuous disk).measurable compact V z d hd hu hc he side hside
  let r (i : ℕ) := i + N + 1
  have hr : StrictMono r := by
    intro i j hij
    unfold r
    omega
  let σ := σ₀ ∘ r
  let t := t₀ ∘ r
  have ht (i : ℕ) : 2 * r i + 2 ≤ t i := (selected (r i)).1
  have large (i : ℕ) : N + 1 ≤ t i ∧ 2 * i + 3 ≤ t i := by
    have hh := ht i
    unfold r at hh
    omega
  let B (i : ℕ) := ∫ p in strip (t i) 0, F (u (σ i)) p ∂μ
  let c (i : ℕ) := (Real.sqrt (B i))⁻¹
  have hB (i : ℕ) : 0 < B i := (selected (r i)).2.1
  have hpos (i : ℕ) : 0 < c i := inv_pos.mpr (Real.sqrt_pos.2 (hB i))
  have hnorm (i : ℕ) : (c i) ^ 2 * B i = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (hB i).le,inv_mul_cancel₀ (hB i).ne']
  have half (i : ℕ) :
      1/2 ≤ (c i) ^ 2 * (∫ p in W e (t i) 0, F (u (σ i)) p ∂μ) := by
    have hti := (large i).1
    have hw : W e (t i) 0 = strip (t i) 0 ∩ {p | side p = e} :=
      (windows e (t i) 0 (by omega)).2.1
    rw [hw]
    exact normalizedHalf (hnorm i) (selected (r i)).2.2.1
  have poly (i l : ℕ) (hl : l ≤ r i) :
      (c i) ^ 2 * (∫ p in strip (t i) l, F (u (σ i)) p ∂μ) ≤
        8 * ((l : ℝ) + 1) * ((l : ℝ) + 2) * (2*(l : ℝ) + 1) :=
    normalizedUpper (hnorm i) ((selected (r i)).2.2.2.2 l hl)
  have grow (i l L : ℕ) (hl : l ≤ L) : strip (t i) l ⊆ strip (t i) L := by
    intro p hp
    have hlo : t i - L ≤ t i - l := by omega
    have hhi : t i + l + 1 ≤ t i + L + 1 := by omega
    exact ⟨le_trans (Nat.cast_le.mpr hlo) hp.1,
      lt_of_lt_of_le hp.2 (Nat.cast_le.mpr hhi)⟩
  have sub (i l : ℕ) : W e (t i) l ⊆ strip (t i) l := fun _ hp => hp.2
  have small (i : ℕ) :
      (c i) ^ 2 * (∫ p in strip (t i) i, d (σ i) p ∂μ) < 1 / ((i : ℝ)+1) := by
    have hi : i ≤ r i := by unfold r; omega
    refine lt_of_le_of_lt (scaledIntegralMono (hd (σ i)).1 (hd (σ i)).2
      (c i) (grow i i (r i) hi)) ?_
    exact normalizedSmall (hnorm i) (selected (r i)).2.2.2.1 hi
  have decay (l : ℕ) :
      Tendsto (fun i => (c i)^2 * (∫ p in W e (t i) l, d (σ i) p ∂μ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact Eventually.of_forall fun i => mul_nonneg (sq_nonneg _)
        (integral_nonneg_of_ae (ae_restrict_of_ae (hd (σ i)).2))
    · filter_upwards [eventually_ge_atTop l] with i hi
      exact le_trans (scaledIntegralMono (hd (σ i)).1 (hd (σ i)).2 (c i)
        ((sub i l).trans (grow i l i hi))) (small i).le
  have wide (i : ℕ) :
      (c i) ^ 2 * (∫ p in W e (t i) 1, F (u (σ i)) p ∂μ) ≤ 144 := by
    have hp : ∀ᵐ p ∂μ, 0 ≤ F (u (σ i)) p :=
      Eventually.of_forall fun p => Finset.sum_nonneg fun j _ => sq_nonneg ‖(u (σ i)).val j p‖
    refine le_trans (scaledIntegralMono (energy (u (σ i))).1 hp (c i) (sub i 1)) ?_
    exact le_trans (poly i 1 (by unfold r; omega)) (by norm_num)
  choose η hη using fun i => cuts e (t i) (large i).1
  have build (i : ℕ) : ∃ v : S.Configuration,
      Phys v (fun p => c i • η i p.val • A (σ i) p) ∧
      (∀ j : Fin (k+1),
        (v.val j : P → _) =ᵐ[μ.restrict (W e (t i) 0)]
          (fun p => c i • (u (σ i)).val j p) ∧
        ∀ᵐ p ∂μ, p ∉ W e (t i) 1 → v.val j p = 0) ∧
      1/2 ≤ ‖v.val‖ ^ 2 ∧ ‖v.val‖ ^ 2 ≤ 144 * D := by
    obtain ⟨x,hx,hslots,hlo,hhi⟩ :=
      (hη i).2.2.2.2 (u (σ i)) (A (σ i)) (hA (σ i))
    obtain ⟨v,hv,hscale,hn⟩ := scaleNative S x
      (fun p => η i p.val • A (σ i) p) (c i) hx
    refine ⟨v,hv,?_,?_,?_⟩
    · intro j
      constructor
      · filter_upwards [ae_restrict_of_ae (hscale j), (hslots j).1] with p h₁ h₂
        exact h₁.trans (congrArg (c i • ·) h₂)
      · filter_upwards [hscale j,(hslots j).2] with p h₁ h₂
        intro hp
        exact h₁.trans (by rw [h₂ hp,smul_zero])
    · rw [hn]
      exact le_trans (half i) (mul_le_mul_of_nonneg_left hlo (sq_nonneg _))
    · rw [hn]
      calc
        _ ≤ (c i)^2 * (D * (∫ p in W e (t i) 1, F (u (σ i)) p ∂μ)) :=
          mul_le_mul_of_nonneg_left hhi (sq_nonneg _)
        _ = ((c i)^2 * (∫ p in W e (t i) 1, F (u (σ i)) p ∂μ)) * D := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (wide i) hD.le
  choose v hv using build
  refine ⟨e,σ,t,c,144 * D,η,v,hσ₀.comp hr,ht₀.comp hr,
    mul_pos (by norm_num) hD,?_,decay⟩
  intro i
  obtain ⟨hsmooth,hsupp,hone,hzero,_⟩ := hη i
  obtain ⟨hphys,hslots,hlo,hhi⟩ := hv i
  refine ⟨(large i).2,hpos i,hsmooth,hsupp,hone,hzero,hphys,hslots,
    hlo,hhi,hnorm i,half i,?_,small i⟩
  intro l hl
  exact poly i l (by unfold r; omega)

end KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingConnectionYieldsANormalizedNonzeroSingleEndProfile
