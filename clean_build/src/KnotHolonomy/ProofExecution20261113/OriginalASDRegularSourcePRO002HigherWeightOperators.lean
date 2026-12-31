import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderRestrictionCommutesWithTheActualNativeLinearization
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 5000000

section HigherWeightFragment1
/- Prepared after the frozen combined diagnostic; not yet submitted. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound

universe u v

theorem norm_same_real_list_sum_le_length_mul (xs : List ℝ) (B : ℝ)
    (h : ∀ a ∈ xs, ‖a‖ ≤ B) : ‖xs.sum‖ ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    calc
      ‖(a :: xs).sum‖ = ‖a + xs.sum‖ := rfl
      _ ≤ ‖a‖ + ‖xs.sum‖ := norm_add_le _ _
      _ ≤ B + xs.length * B := add_le_add ha hs
      _ = (a :: xs).length * B := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- The literal finite ordered-coordinate formula controls the unchanged
native Hilbert tuple norm. All constants remain independent of the input row. -/
theorem same_real_coordinate_list_formula_controls_the_actual_tuple_norm
    {ι : Type u} [Fintype ι] {A : Type v}
    (y : EuclideanSpace ℝ ι) (xs : List A) (f : ι → A → ℝ) (B : ℝ)
    (hRows : ∀ i, y i = (xs.map (f i)).sum)
    (hTerms : ∀ i a, a ∈ xs → ‖f i a‖ ≤ B) :
    ‖y‖ ≤ (Fintype.card ι : ℝ) * ((xs.length : ℝ) * B) := by
  classical
  refine (same_finite_native_tuple_norm_le_sum y).trans ?_
  calc
    ∑ i, ‖y i‖ ≤ ∑ _i : ι, (xs.length : ℝ) * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [hRows i]
      have h := norm_same_real_list_sum_le_length_mul (xs.map (f i)) B (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact hTerms i a ha)
      simpa only [List.length_map] using h
    _ = _ := by simp

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound

end HigherWeightFragment1

section HigherWeightFragment2
/- Actual all-order norm continuation; prepared without changing the frozen
OrderedScalar diagnostic or source. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound

/-- Uniform bounds for the actual normalized scalar coordinates control every
literal original product jet by the same finite family of source jet norms. -/
theorem same_literal_scalar_product_jets_have_the_actual_uniform_pointwise_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    ∀ (φ η : P → ℝ) (b : ASDAdjoint.CovariantTensor S.bundle 1)
      (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
      (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b) (k : ℕ),
      let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric φ hφ;
      ∀ C : ℝ, 0 ≤ C →
      (∀ n, n ≤ k → ∀ (q : P)
        (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
          ‖η q * Jφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))‖ ≤ C) →
      ∀ (j : Fin (k + 1)) (q : P),
        ‖η q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
          (fun z => φ z • b z) j q‖ ≤
        ((Fintype.card (CovariantSobolev.JetIndex (n := 4)
          (r := ASDDomains.coefficientDimension) 1 j.val) : ℝ) *
          (orderedParts (List.finRange j.val)).length * C) *
          ∑ l : Fin (k + 1), ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
            (fun _ => 1) b l q‖ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro φ η b hφ hb k Jφ C hC hCoeff j q
  let I := CovariantSobolev.JetIndex (n := 4)
    (r := ASDDomains.coefficientDimension) 1 j.val
  let xs := orderedParts (List.finRange j.val)
  let d (idx : I) (i : Fin j.val) :=
    idx.1 (Fin.cast (native_tensor_rank_eq 1 j.val).symm (Fin.castAdd 1 i))
  let w (idx : I) (i : Fin 1) :=
    idx.1 (Fin.cast (native_tensor_rank_eq 1 j.val).symm (Fin.natAdd j.val i))
  have hIdx (idx : I) : nativeAppend 1 j.val (d idx) (w idx) = idx.1 :=
    nativeAppend_split 1 j.val idx.1
  let v (l : ℕ) := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
    S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
    (fun _ => 1) b l q
  let total : ℝ := ∑ l : Fin (k+1), ‖v l.val‖
  let f (idx : I) (ab : List (Fin j.val) × List (Fin j.val)) : ℝ :=
    (η q * Jφ ab.1.length q (fun i => CovariantSobolev.metricFrame S.metricData.metric q
      (nativeAppend 0 ab.1.length (fun t => d idx (ab.1.get t)) Fin.elim0 i))) *
    (v ab.2.length).ofLp (nativeAppend 1 ab.2.length (fun t => d idx (ab.2.get t)) (w idx), idx.2)
  have hRows (idx : I) :
      (η q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
        (fun z => φ z • b z) j.val q) idx = (xs.map (f idx)).sum := by
    change η q * (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      (fun z => φ z • b z) j.val q).ofLp idx = _
    have h := same_original_scalar_multiple_has_its_literal_native_coordinates
      S hGeom φ b hφ hb q j.val (d idx) (w idx) idx.2
    rw [hIdx idx] at h
    rw [h, mul_ordered_list_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ab _
    exact (mul_assoc _ _ _).symm
  have hTerms (idx : I) (ab : List (Fin j.val) × List (Fin j.val)) (hab : ab ∈ xs) :
      ‖f idx ab‖ ≤ C * total := by
    have hn : ab.1.length ≤ k := by
      have h := orderedParts_left_length_le (List.finRange j.val) ab hab
      simp only [List.length_finRange] at h
      exact h.trans (Nat.le_of_lt_succ j.isLt)
    have hl : ab.2.length ≤ k := by
      have h := orderedParts_right_length_le (List.finRange j.val) ab hab
      simp only [List.length_finRange] at h
      exact h.trans (Nat.le_of_lt_succ j.isLt)
    have hSlot : ‖(v ab.2.length).ofLp
        (nativeAppend 1 ab.2.length (fun t => d idx (ab.2.get t)) (w idx), idx.2)‖ ≤
        ‖v ab.2.length‖ := PiLp.norm_apply_le _ _
    have hSum : ‖v ab.2.length‖ ≤ total :=
      Finset.single_le_sum (fun l _ => norm_nonneg (v l.val))
        (Finset.mem_univ (⟨ab.2.length, Nat.lt_succ_of_le hl⟩ : Fin (k+1)))
    change ‖(η q * Jφ ab.1.length q _) * _‖ ≤ C * total
    rw [norm_mul]
    exact mul_le_mul (hCoeff ab.1.length hn q _) (hSlot.trans hSum)
      (norm_nonneg _) hC
  have h := same_real_coordinate_list_formula_controls_the_actual_tuple_norm
    (η q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      (fun z => φ z • b z) j.val q) xs f (C * total) hRows hTerms
  simpa only [mul_assoc] using h

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts

end HigherWeightFragment2

section HigherWeightFragment3

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarCoreExtension

universe u

open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

/-- A uniformly bounded literal scalar action on every existing original core
extends on that same SourceSet at the same order. The zero-slot read remains
the actual scalar multiple, including for completed source vectors. -/
theorem same_literal_scalar_core_action_extends_on_the_original_source
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (k : ℕ),
      let XT := ASDLinearization.SourceSpace S.measure k;
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k;
      ∀ (SX : Submodule ℝ XT)
        (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint k)
        (φ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      ∀ (B C : ℝ), (∀ q, ‖φ q‖ ≤ B) →
        (∀ b : Core, ∃ c : Core,
          c.val.val = (fun q => φ q • b.val.val q) ∧
          ‖actualOriginalCoreInSourceSubmodule S k SX hSX c‖ ≤
            C * ‖actualOriginalCoreInSourceSubmodule S k SX hSX b‖) →
        ∃ M : SX →L[ℝ] SX,
          (∀ b : Core, ∃ c : Core,
            c.val.val = (fun q => φ q • b.val.val q) ∧
            M (actualOriginalCoreInSourceSubmodule S k SX hSX b) =
              actualOriginalCoreInSourceSubmodule S k SX hSX c) ∧
          (∀ x : SX, (fun q => (M x : XT) (0 : Fin (k + 1)) q) =ᵐ[S.measure]
            fun q => φ q • (x : XT) (0 : Fin (k + 1)) q) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro k XT Core SX hSX φ hφ B C hB hCore
  have hClosed : IsClosed (SX : Set XT) := by
    rw [hSX]
    exact isClosed_closure
  letI : CompleteSpace SX := hClosed.completeSpace_coe
  let up := actualOriginalCoreInSourceSubmodule S k SX hSX
  choose cb hcb using hCore
  let addCore := core_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 k
  let smulCore := core_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 k
  have hUpAdd (b c : Core) : up (addCore b c) = up b + up c := by
    apply Subtype.ext
    exact jetMap_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k b c
  have hUpSmul (s : ℝ) (b : Core) : up (smulCore s b) = s • up b := by
    apply Subtype.ext
    exact jetMap_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k s b
  have hCbAdd (b c : Core) : cb (addCore b c) = addCore (cb b) (cb c) := by
    apply Subtype.ext
    apply Subtype.ext
    funext q
    rw [(hcb (addCore b c)).1]
    change φ q • (b.val.val q + c.val.val q) = (cb b).val.val q + (cb c).val.val q
    rw [(hcb b).1, (hcb c).1]
    exact smul_add (φ q) (b.val.val q) (c.val.val q)
  have hCbSmul (s : ℝ) (b : Core) : cb (smulCore s b) = smulCore s (cb b) := by
    apply Subtype.ext
    apply Subtype.ext
    funext q
    rw [(hcb (smulCore s b)).1]
    change φ q • (s • b.val.val q) = s • (cb b).val.val q
    rw [(hcb b).1]
    exact smul_comm (φ q) s (b.val.val q)
  let Rep (z : SX × SX) : Prop := ∃ b : Core, (up b, up (cb b)) = z
  have hZero : Rep (0,0) := by
    obtain ⟨b, hb⟩ := AdjointCoreSubspace.jetRange_zero S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 k
    have hb0 : up b = 0 := Subtype.ext hb
    have hc0 : up (cb b) = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      have h : ‖up (cb b)‖ ≤ C * ‖up b‖ := (hcb b).2
      simpa only [hb0, norm_zero, mul_zero] using h
    exact ⟨b, by rw [hb0, hc0]⟩
  let R : Submodule ℝ (SX × SX) :=
    { carrier := {z | Rep z}
      zero_mem' := hZero
      add_mem' := by
        rintro z w ⟨b, rfl⟩ ⟨c, rfl⟩
        refine ⟨addCore b c, ?_⟩
        rw [hCbAdd, hUpAdd, hUpAdd]
        rfl
      smul_mem' := by
        rintro s z ⟨b, rfl⟩
        refine ⟨smulCore s b, ?_⟩
        rw [hCbSmul, hUpSmul, hUpSmul]
        rfl }
  have hBound (z : R) : ‖z.val.2‖ ≤ C * ‖z.val.1‖ := by
    obtain ⟨b, hb⟩ := z.property
    rw [← hb]
    exact (hcb b).2
  let e : R →ₗ[ℝ] SX := (LinearMap.fst ℝ SX SX).comp R.subtype
  let f : R →ₗ[ℝ] SX := (LinearMap.snd ℝ SX SX).comp R.subtype
  have hDense : DenseRange e := by
    apply (actual_original_core_in_source_submodule_denseRange S k SX hSX).mono
    rintro _ ⟨b,rfl⟩
    exact ⟨⟨(up b,up (cb b)),⟨b,rfl⟩⟩,rfl⟩
  let M : SX →L[ℝ] SX := f.extendOfNorm e
  have hM (z : R) : M z.val.1 = z.val.2 :=
    LinearMap.extendOfNorm_eq hDense ⟨C,hBound⟩ z
  have hMCore (b : Core) : M (up b) = up (cb b) :=
    hM ⟨(up b,up (cb b)),⟨b,rfl⟩⟩
  let U0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let J0 : SX →L[ℝ] Lp U0 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin (k+1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 0).comp SX.subtypeL
  have hLp : MemLp φ ∞ S.measure := memLp_top_of_bound
    hφ.continuous.measurable.aestronglyMeasurable B (Eventually.of_forall hB)
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let SM : ℝ →L[ℝ] U0 →L[ℝ] U0 := ContinuousLinearMap.lsmul ℝ ℝ
  let MC : Lp U0 2 S.measure →L[ℝ] Lp U0 2 S.measure :=
    SM.holderL S.measure ∞ 2 2 (hLp.toLp φ)
  have hMC (v : Lp U0 2 S.measure) :
      (fun q => MC v q) =ᵐ[S.measure] fun q => φ q • v q := by
    filter_upwards [SM.coeFn_holder (r := 2) (hLp.toLp φ) v, hLp.coeFn_toLp] with q hq hc
    change SM.holder 2 (hLp.toLp φ) v q = _
    rw [hq,hc]
    rfl
  have hRead (x : SX) : J0 (M x) = MC (J0 x) := by
    refine (actual_original_core_in_source_submodule_denseRange S k SX hSX).induction_on x
      (isClosed_eq (J0.continuous.comp M.continuous) (MC.continuous.comp J0.continuous)) ?_
    intro b
    rw [hMCore]
    apply Lp.ext
    filter_upwards [((cb b).val.property.2 (0 : Fin (k+1))).coeFn_toLp,
      (b.val.property.2 (0 : Fin (k+1))).coeFn_toLp, hMC (J0 (up b))] with q hc hb hm
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (cb b)) 0 q = MC (J0 (up b)) q
    rw [hm]
    change _ = φ q • (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k b) 0 q
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k (cb b)) 0 q = _ at hc
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k b) 0 q = _ at hb
    erw [hc, hb, (hcb b).1]
    erw [actual_original_native_zero_jet_readout S 1 (fun p => φ p • b.val.val p) q,
      actual_original_native_zero_jet_readout S 1 b.val.val q]
    exact map_smul (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis) (φ q) (b.val.val q)
  refine ⟨M, ?_, ?_⟩
  · intro b
    exact ⟨cb b,(hcb b).1,hMCore b⟩
  · intro x
    change (fun q => J0 (M x) q) =ᵐ[S.measure] _
    rw [hRead]
    exact hMC (J0 x)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarCoreExtension

end HigherWeightFragment3

section HigherWeightFragment4
/- Same-core norm continuation; requires the exact ordered-product norm
fragment and FiniteJetBound, with no replacement native carrier. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherWeightCore

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

/-- The exact ordered formula bounds the original native norm of every actual
scalar-product core image, uniformly in that core vector. -/
theorem same_literal_scalar_core_images_have_a_uniform_native_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (k : ℕ),
      let XT := ASDLinearization.SourceSpace S.measure k;
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k;
      ∀ (SX : Submodule ℝ XT)
        (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint k)
        (φ : P → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ),
      let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
        S.metricData.metric φ hφ;
      ∀ C : ℝ, 0 ≤ C →
        (∀ n, n ≤ k → ∀ (q : P)
          (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4),
          ‖Jφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))‖ ≤ C) →
      ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ b c : Core,
        c.val.val = (fun q => φ q • b.val.val q) →
        ‖actualOriginalCoreInSourceSubmodule S k SX hSX c‖ ≤
          Cb * ‖actualOriginalCoreInSourceSubmodule S k SX hSX b‖ := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro k XT Core SX hSX φ hφ Jφ C hC hCoeff
  let up := actualOriginalCoreInSourceSubmodule S k SX hSX
  let U (j : Fin (k+1)) := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 1 j.val
  let J (j : Fin (k+1)) : SX →L[ℝ] Lp (U j) 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun l : Fin (k+1) => Lp (U l) 2 S.measure) j).comp
      SX.subtypeL
  let D (j : Fin (k+1)) : ℝ :=
    (Fintype.card (CovariantSobolev.JetIndex (n := 4)
      (r := ASDDomains.coefficientDimension) 1 j.val) : ℝ) *
      (orderedParts (List.finRange j.val)).length * C
  have hD (j : Fin (k+1)) : 0 ≤ D j := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC
  have hBounds (j : Fin (k+1)) :=
    same_finite_jet_reads_bound_an_actual_L2_row (V := U j) S.measure J (fun _ => D j)
      (fun _ => hD j)
  choose Cslot hCslot hBound using hBounds
  refine ⟨∑ j, Cslot j, Finset.sum_nonneg (fun j _ => hCslot j), ?_⟩
  intro b c hc
  have hSlot (j : Fin (k+1)) : ‖J j (up c)‖ ≤ Cslot j * ‖up b‖ := by
    apply hBound j (up b) (J j (up c))
    have hbRead : ∀ᵐ q ∂S.measure, ∀ l : Fin (k+1),
        J l (up b) q = CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) b.val.val l q :=
      ae_all_iff.mpr (fun l => (b.val.property.2 l).coeFn_toLp)
    filter_upwards [hbRead, (c.val.property.2 j).coeFn_toLp] with q hbq hcq
    rw [← Finset.mul_sum]
    change ‖(ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k c) j q‖ ≤ D j * ∑ l, ‖J l (up b) q‖
    change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k c) j q = _ at hcq
    erw [hcq, hc]
    have hPoint := same_literal_scalar_product_jets_have_the_actual_uniform_pointwise_bound
      S hGeom φ (fun _ => 1) b.val.val hφ b.val.property.1 k C hC
      (by simpa only [one_mul] using hCoeff) j q
    simp only [one_smul] at hPoint
    refine hPoint.trans_eq ?_
    apply congrArg (D j * ·)
    exact Finset.sum_congr rfl (fun l _ => congrArg norm (hbq l).symm)
  change ‖(up c : XT)‖ ≤ (∑ j, Cslot j) * ‖up b‖
  refine (same_finite_native_tuple_norm_le_sum (up c : XT)).trans ?_
  calc
    ∑ j, ‖(up c : XT) j‖ ≤ ∑ j, Cslot j * ‖up b‖ :=
      Finset.sum_le_sum (fun j _ => hSlot j)
    _ = _ := (Finset.sum_mul _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherWeightCore

end HigherWeightFragment4

section HigherWeightFragment5
/- The exact original native Sobolev sets as submodules, for the unchanged
all-rank bracket parent. No additional coordinates or source space is used. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules

universe u

open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

def originalCoreJetRangeSubmodule
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p k : ℕ) :
    Submodule ℝ (ASDDomains.JetSpace S.measure p k) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let up := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  exact
    { carrier := Set.range up
      zero_mem' := AdjointCoreSubspace.jetRange_zero S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      add_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        refine ⟨core_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a b, ?_⟩
        exact jetMap_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a b
      smul_mem' := by
        rintro t _ ⟨a,rfl⟩
        refine ⟨core_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k t a, ?_⟩
        exact jetMap_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k t a }

def originalNativeSobolevSubmodule
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p k : ℕ) :
    Submodule ℝ (ASDDomains.JetSpace S.measure p k) :=
  (originalCoreJetRangeSubmodule S p k).topologicalClosure

theorem originalNativeSobolevSubmodule_has_exactly_the_original_carrier
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p k : ℕ) :
    (originalNativeSobolevSubmodule S p k : Set (ASDDomains.JetSpace S.measure p k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k := by
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules

end HigherWeightFragment5

section HigherWeightFragment6

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOrderedScalarProducts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherWeightCore

universe u

/-- The same regular weight multiplies each existing original rank-one core
at every order. Both its ordinary jets and its weight-normalized actual jets
are in L2. The original all-order parent and the same original B1486 products
are applied, without a preferred-frame premise. -/
theorem same_regular_weight_multiplies_every_original_rank_one_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (k : ℕ)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k),
      ∃ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 k,
        c.val.val = (fun q => S.weight q • b.val.val q) ∧
        ∀ j : Fin (k + 1), MemLp (fun q => (S.weight q)⁻¹ •
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val j q)
          2 S.measure := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead k b
  obtain ⟨hφ, hiφ, hAll⟩ :=
    same_regular_source_supplies_all_normalized_scalar_products_on_its_actual_higher_core
      S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead
  obtain ⟨hEnd, hPositive, _⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  let cb : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • b.val.val q
  have hCbSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel cb :=
    actual_original_native_smooth_tensor_scalar_mul S 1 S.weight b.val.val hφ b.val.property.1
  have hCbOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 cb :=
    actual_original_orbifold_smooth_tensor_scalar_mul S 1 S.weight
      (same_regular_weight_and_reciprocal_are_original_orbifold_scalars S isR hRegular).1
      b.val.val b.property
  have hNormalized : ∀ j : Fin (k + 1), MemLp (fun q => (S.weight q)⁻¹ •
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) cb j q) 2 S.measure := by
    apply same_literal_scalar_product_jets_have_normalized_memLp
      S hGeom S.weight (fun q => (S.weight q)⁻¹) b.val.val hφ b.val.property.1 k
    intro n l _ hn α idx
    obtain ⟨C, hC, hProducts⟩ := hAll n
    let jl : Fin (k + 1) := ⟨l, Nat.lt_succ_of_le hn⟩
    let L : CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 l →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 l => ℝ) idx
    exact (hProducts k b α jl ℝ L).1
  have hCbLp (j : Fin (k + 1)) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) cb j) 2 S.measure := by
    let v := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) cb j
    have hEq (q : P) : S.weight q • ((S.weight q)⁻¹ • v q) = v q := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hPositive q)), one_smul]
    have hMeas : AEStronglyMeasurable v S.measure :=
      (hφ.continuous.aestronglyMeasurable.smul (hNormalized j).aestronglyMeasurable).congr
        (Eventually.of_forall hEq)
    apply (hNormalized j).mono hMeas
    exact Eventually.of_forall fun q => by
      calc
        ‖v q‖ = ‖S.weight q‖ * ‖(S.weight q)⁻¹ • v q‖ := by
          rw [← norm_smul, hEq]
        _ ≤ 1 * ‖(S.weight q)⁻¹ • v q‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [Real.norm_eq_abs, abs_of_pos (hPositive q)]
          exact (hEnd.1.2.1 q).2
        _ = _ := one_mul _
  exact ⟨⟨⟨cb, hCbSmooth, hCbLp⟩, hCbOrb⟩, rfl, hNormalized⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherWeightCore

end HigherWeightFragment6

section HigherWeightFragment7
/- Actual SOURCE instantiation of the uniform bound and core extension. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherWeightCore

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarCoreExtension

/-- The original regular SOURCE weight acts boundedly at every original native
source order, with the literal unchanged zero-slot action on the completion. -/
theorem same_regular_weight_acts_on_every_original_completed_source
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (k : ℕ)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k),
      ∃ M : SX →L[ℝ] SX,
        (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k,
          ∃ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint k,
            c.val.val = (fun q => S.weight q • b.val.val q) ∧
            M (actualOriginalCoreInSourceSubmodule S k SX hSX b) =
              actualOriginalCoreInSourceSubmodule S k SX hSX c) ∧
        (∀ x : SX, (fun q => (M x : ASDLinearization.SourceSpace S.measure k)
            (0 : Fin (k + 1)) q) =ᵐ[S.measure]
          fun q => S.weight q • (x : ASDLinearization.SourceSpace S.measure k)
            (0 : Fin (k + 1)) q) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead k SX hSX
  obtain ⟨hφ, hiφ, hAll⟩ :=
    same_regular_source_bounds_every_original_normalized_scalar_jet_coordinate
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨hEnd, hPositive, _⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hRegular endRegion hOpen hRegion
  have hWeight (q : P) : ‖S.weight q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hPositive q)]
    exact (hEnd.1.2.1 q).2
  let Jφ := OriginalASDDataToCoulombQuotient.originalRealScalarJet
    S.metricData.metric S.weight hφ
  choose Cn hCn hCoef using hAll
  let C : ℝ := ∑ n : Fin (k+1), Cn n.val
  have hC : 0 ≤ C := Finset.sum_nonneg (fun n _ => (hCn n.val).le)
  have hCnC (n : ℕ) (hn : n ≤ k) : Cn n ≤ C :=
    Finset.single_le_sum (fun l _ => (hCn l.val).le)
      (Finset.mem_univ (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (k+1)))
  have hOrdinary (n : ℕ) (hn : n ≤ k) (q : P)
      (α : Fin (CovariantSobolev.tensorRank 0 n) → Fin 4) :
      ‖Jφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))‖ ≤ C := by
    let a := Jφ n q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))
    have hEq : S.weight q * ((S.weight q)⁻¹ * a) = a := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hPositive q)), one_mul]
    calc
      ‖a‖ = ‖S.weight q‖ * ‖(S.weight q)⁻¹ * a‖ := by rw [← norm_mul, hEq]
      _ ≤ 1 * C := mul_le_mul (hWeight q) ((hCoef n q α).1.trans (hCnC n hn))
        (norm_nonneg _) zero_le_one
      _ = C := one_mul _
  obtain ⟨Cb, hCb, hNorm⟩ := same_literal_scalar_core_images_have_a_uniform_native_bound
    S hGeom k SX hSX S.weight hφ C hC hOrdinary
  apply same_literal_scalar_core_action_extends_on_the_original_source
    S k SX hSX S.weight hφ 1 Cb hWeight
  intro b
  obtain ⟨c, hc, _hNormalized⟩ := same_regular_weight_multiplies_every_original_rank_one_core
    S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead k b
  exact ⟨c,hc,hNorm b c hc⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherWeightCore

end HigherWeightFragment7

section HigherWeightFragment8
/- Exact consumer of the original PhysicalRealization definition inspected in
RegularHigherParentAPI_v005.log. Not yet submitted for a proof gate. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarCoreExtension

universe u

/-- A completed literal weight multiplier returns the very same physical
tensor in the original unweighted native Sobolev carrier. -/
theorem same_completed_weight_map_returns_the_same_unweighted_physical_tensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (k : ℕ),
      let XT := ASDLinearization.SourceSpace S.measure k;
      ∀ (SX : Submodule ℝ XT)
        (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint k)
        (φ : P → ℝ) (M : SX →L[ℝ] SX),
        (∀ x : SX, (fun q => (M x : XT) (0 : Fin (k+1)) q) =ᵐ[S.measure]
          fun q => φ q • (x : XT) (0 : Fin (k+1)) q) →
        ∀ (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 k)
          (a : ASDAdjoint.CovariantTensor S.bundle 1),
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 k φ x a →
          ∃ y : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 k,
            ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 1 k (fun _ => 1) y a := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro k XT SX hSX φ M hM x a hPhys
  let xS : SX := ⟨x.val, by
    change x.val ∈ (SX : Set XT)
    rw [hSX]
    exact x.property⟩
  let y : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k := ⟨(M xS : XT), by
    change (M xS : XT) ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint k
    rw [← hSX]
    exact (M xS).property⟩
  refine ⟨y, ?_⟩
  unfold ASDDomains.PhysicalRealization at hPhys ⊢
  filter_upwards [hPhys, hM xS] with q hp hm
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) a q =
    (1 : ℝ) • (M xS : XT) (0 : Fin (k+1)) q
  rw [one_smul, hm]
  exact hp

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationScalarCoreExtension

end HigherWeightFragment8

section HigherWeightFragment9
/- Exact consumer of the fixed all-rank unweighted bracket parent. This
continuation is source-only until the native submodule helpers are built. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules

universe u

/-- The same physical connection tensor in the original unweighted H^m
carrier supplies a bounded bracket action into the original rank-two H^(m-1)
carrier. The bracket and physical tensor remain the original ones. -/
theorem same_original_unweighted_connection_has_its_native_higher_bracket_action
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    let X := originalNativeSobolevSubmodule S;
    let enc := fun (p k : ℕ) (x : X p k) =>
      (⟨x.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k);
    ∀ (m : ℕ), 0 < m →
      ∀ (aX : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 m)
        (a : Tensor 1),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) aX a →
        ∃ (B : X 1 m →L[ℝ] X 2 (m-1))
          (block : Tensor 1 → Tensor 1 → Tensor 2),
          (∀ (a b : Tensor 1) (q : P)
            (v w : Fin 1 → TangentSpace (𝓡 4) q),
            block a b q (Fin.append v w) =
              OriginalASDDataToCoulombQuotient.originalAdjointCommutator
                (S.bundle.Fiber q) (a q v) (b q w)) ∧
          ∀ (x : X 1 m) (b : Tensor 1),
            ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc 1 m x) b →
            ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 2 (m-1) (fun _ => 1)
              (enc 2 (m-1) (B x)) (block a b) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro Tensor X enc m hm aX a hPhys
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace S.measure p k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  have hm' : m-1 < m := Nat.sub_lt hm (by decide)
  obtain ⟨B, block, hBlock, _hCore, hPhysical⟩ :=
    OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces.the_same_original_unweighted_bracket_has_its_core_and_physical_values
        S hGeom X hX 1 1 m m (m-1) hm' hm'
  let ax : X 1 m := ⟨aX.val, by
    change aX.val ∈ (X 1 m : Set (ASDDomains.JetSpace S.measure 1 m))
    rw [hX 1 m]
    exact aX.property⟩
  refine ⟨B ax, block, hBlock, ?_⟩
  intro x b hx
  exact hPhysical ax x a b hPhys hx

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules

end HigherWeightFragment9

section HigherWeightFragment10
/- Same high core/span continuation. This uses the already constructed low
realization and the original target restriction injectivity, without requiring
a new formula on high graph spans. Source-only until separately checked. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherCoreGraph

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules

/-- Uniform estimates for one actual output of every same high core element
control the entire actual high graph span. Equality after restriction to the
same low realization gives uniqueness in the original high target carrier. -/
theorem same_higher_actual_core_bound_is_a_bound_on_its_entire_span
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let XT := fun k => ASDLinearization.SourceSpace S.measure k;
    let YT := fun k => ASDLinearization.TargetSpace S.measure k;
    ∀ (m : ℕ) (hm : 1 ≤ m) (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
      (Pa : SX₁ →L[ℝ] TY₁),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight a SX₁ TY₁ Pa →
      ∀ (TYm : Submodule ℝ (YT m)),
        (TYm : Set (YT m)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint m →
      ∀ (C : ℝ),
        let Gin := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint m S.weight a;
        let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint m;
        let up := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m;
        (∀ b : Core, ∃ y : YT m, (up b,y) ∈ Gin ∧ ‖y‖ ≤ C * ‖up b‖) →
        ∀ w ∈ Submodule.span ℝ Gin, ‖w.2‖ ≤ C * ‖w.1‖ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro XT YT m hm a SX₁ TY₁ Pa hPa TYm hTYm C Gin Core up hCore
  let RX := actualOriginalJetRestriction S 1 1 m hm
  let RY := actualOriginalTargetJetRestriction S 1 m hm
  let read : XT m × YT m →L[ℝ] XT 1 × YT 1 :=
    (RX.comp (ContinuousLinearMap.fst ℝ (XT m) (YT m))).prod
      (RY.comp (ContinuousLinearMap.snd ℝ (XT m) (YT m)))
  let graphMap : SX₁ →L[ℝ] XT 1 × YT 1 :=
    SX₁.subtypeL.prod (TY₁.subtypeL.comp Pa)
  let lowGraph : Submodule ℝ (XT 1 × YT 1) := graphMap.toLinearMap.range
  let R : Submodule ℝ (XT m × YT m) :=
    lowGraph.comap read.toLinearMap ⊓
      (TYm.comap (LinearMap.snd ℝ (XT m) (YT m)) ⊓
        (originalCoreJetRangeSubmodule S 1 m).comap (LinearMap.fst ℝ (XT m) (YT m)))
  have hGraph : Set.range (fun x : SX₁ => ((x : XT 1), (Pa x : YT 1))) =
      closure (ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight a) := hPa.2.2.2.2
  have hGin : Gin ⊆ R := by
    intro w hw
    change read w ∈ Set.range graphMap ∧ w.2 ∈ TYm ∧ w.1 ∈ Set.range up
    refine ⟨?_, ?_, ?_⟩
    · have hLow :=
        (OriginalASDOrderRestrictionCommutesWithTheActualNativeLinearization.the_same_physical_linearization_core_graph_and_its_closure_restrict_in_order
            S 1 m hm a).1 hw
      change read w ∈ Set.range (fun x : SX₁ => ((x : XT 1), (Pa x : YT 1)))
      rw [hGraph]
      exact subset_closure hLow
    · obtain ⟨b,u0,u2,r0,r2,F,hIn,hOut,hTarget,_⟩ := hw
      change w.2 ∈ (TYm : Set (YT m))
      rw [hTYm]
      exact hTarget
    · obtain ⟨b,u0,u2,r0,r2,F,hIn,_⟩ := hw
      exact ⟨b,hIn.symm⟩
  have hUnique (u v : XT m × YT m) (hu : u ∈ R) (hv : v ∈ R)
      (hInput : u.1 = v.1) : u.2 = v.2 := by
    have huLow : read u ∈ Set.range graphMap := hu.1
    have hvLow : read v ∈ Set.range graphMap := hv.1
    obtain ⟨x,hx⟩ := huLow
    obtain ⟨y,hy⟩ := hvLow
    have hx1 : (x : XT 1) = RX u.1 := congrArg Prod.fst hx
    have hy1 : (y : XT 1) = RX v.1 := congrArg Prod.fst hy
    have hxy : x = y := Subtype.ext (hx1.trans ((congrArg RX hInput).trans hy1.symm))
    have hx2 : (Pa x : YT 1) = RY u.2 := congrArg Prod.snd hx
    have hy2 : (Pa y : YT 1) = RY v.2 := congrArg Prod.snd hy
    apply actual_original_target_jet_restriction_injOn_target_set S 1 m hm hGeom
    · rw [← hTYm]
      exact hu.2.1
    · rw [← hTYm]
      exact hv.2.1
    · exact hx2.symm.trans ((congrArg (fun z : SX₁ => (Pa z : YT 1)) hxy).trans hy2)
  have hSpan : Submodule.span ℝ Gin ≤ R := Submodule.span_le.mpr hGin
  intro w hw
  have hwR := hSpan hw
  have hInput : w.1 ∈ Set.range up := hwR.2.2
  obtain ⟨b,hb⟩ := hInput
  obtain ⟨y,hy,hBound⟩ := hCore b
  have hyR : (up b,y) ∈ R := hGin hy
  have hyEq : w.2 = y := hUnique w (up b,y) hwR hyR hb.symm
  calc
    ‖w.2‖ = ‖y‖ := congrArg norm hyEq
    _ ≤ C * ‖up b‖ := hBound
    _ = C * ‖w.1‖ := congrArg (fun z => C * ‖z‖) hb

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherCoreGraph

end HigherWeightFragment10

section HigherWeightFragment11
/- Literal generalization of the verified low CoreRows to every original order.
Source-only until a separate gate confirms this exact body. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherCoreRows

universe u

/-- Returning the actual normalized physical rows through the unchanged target at every order gives an element of the original CoreGraph, with its very same input
core witness, variation, exterior two-form, and physical representatives. -/
theorem same_higher_physical_rows_and_same_target_read_supply_actual_core_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (k : ℕ) (φ : ASDGeometry.Complement S.completion → ℝ) (hpos : ∀ q, 0 < φ q)
      (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k)
      (r0 : ASDAdjoint.CovariantTensor S.bundle 0)
      (r2 : ASDAdjoint.CovariantTensor S.bundle 2)
      (F : ASDClosedGraph.TwoForm S.bundle)
      (y : ASDLinearization.TargetSpace S.measure k),
      y ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k →
      ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
        S.measure S.reference S.nativeAdjoint a
        (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k φ b) F →
      (∀ᵐ q ∂S.measure, ∀ s : S.bundle.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (r0 q 0) s =
          ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
            S.reference S.nativeAdjoint a
            (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint k φ b) q s) →
      (∀ᵐ q ∂S.measure, r2 q =
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap) →
      ((fun q => WithLp.toLp 2
          ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)) =ᵐ[S.measure]
        fun q => WithLp.toLp 2
          ((φ q)⁻¹ • CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (r0 q),
          (φ q)⁻¹ • CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (r2 q))) →
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b, y) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k φ a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k φ hpos a b r0 r2 F y hy hExterior hDiv hSD hRead
  let u0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 (k-1) :=
    ⟨(WithLp.ofLp y).1, actual_original_target_scalar_jet_mem_sobolev_set S k y hy⟩
  let u2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 (k-1) :=
    ⟨(WithLp.ofLp y).2, actual_original_target_two_form_jet_mem_sobolev_set S k y hy⟩
  refine ⟨b, u0, u2, r0, r2, F, rfl, rfl, hy, ?_, ?_, hExterior, ?_, hSD⟩
  · change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) r0 q) =ᵐ[S.measure]
      fun q => φ q • (WithLp.ofLp y).1 0 q
    filter_upwards [hRead] with q hq
    have h0 := congrArg (fun z => (WithLp.ofLp z).1) hq
    change (WithLp.ofLp y).1 0 q = (φ q)⁻¹ •
      CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (r0 q) at h0
    rw [h0, smul_smul, mul_inv_cancel₀ (ne_of_gt (hpos q)), one_smul]
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]
  · change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) r2 q) =ᵐ[S.measure]
      fun q => φ q • (WithLp.ofLp y).2 0 q
    filter_upwards [hRead] with q hq
    have h2 := congrArg (fun z => (WithLp.ofLp z).2) hq
    change (WithLp.ofLp y).2 0 q = (φ q)⁻¹ •
      CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (r2 q) at h2
    rw [h2, smul_smul, mul_inv_cancel₀ (ne_of_gt (hpos q)), one_smul]
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]
  · filter_upwards [hDiv] with q hq
    intro s
    have he : (fun i : Fin 0 => (Fin.elim0 i : TangentSpace (𝓡 4) q)) = 0 :=
      Subsingleton.elim _ _
    simpa only [he] using hq s

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherCoreRows

end HigherWeightFragment11

section HigherWeightFragment12
/- Same original B1058 actual physical witnesses, at any input order.
Source-only until separately checked. -/
open private preferredOrientationSign modelRows literal_model_rows
  bracketTensor oneSlot oneSlot_read traceRow exteriorRow from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private tracePart antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherConnectionRows
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionRows
universe u

/-- The original B1058 actual witnesses for an arbitrary physical connection
have exactly the normalized reference row plus the same original bracket row.
The connection is not assumed smooth and no preferred-frame premise is added. -/
theorem same_higher_connection_core_has_its_actual_normalized_physical_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let φ := S.weight;
    ∀ (k : ℕ),
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k;
    let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (q : P) =>
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q);
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (b : Core),
      let v := ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k φ b;
      ∃ (T : ASDAdjoint.CovariantTensor S.bundle 2)
        (r0 : ASDAdjoint.CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
        (∀ q w, T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val v 1 q w) ∧
        ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
          S.measure S.reference S.nativeAdjoint a v F ∧
        (∀ q (s : S.bundle.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (r0 q 0) s =
          ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
            S.reference S.nativeAdjoint a v q s) ∧
        ∀ q : P,
          (φ q)⁻¹ • WithLp.toLp 2
            (val 0 r0 q, val 2 (fun z =>
              (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F z).toContinuousMultilinearMap) q) =
          (φ q)⁻¹ • nativeFirstRows (preferredOrientationSign G q) (val 2 T q) +
            modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
              (preferredOrientationSign G q) (val 1 a q) (val 1 b.val.val q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ k Core val hφ hpos a b v
  have hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v :=
    actual_original_native_smooth_tensor_scalar_mul S 1 φ b.val.val hφ b.val.property.1
  let T : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint v hv 1
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint v hv 1
  have hTval (q : P) w : T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val v 1 q w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint v hv 1 q) w
  obtain ⟨C, hC, _hCnorm, hRows⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  obtain ⟨_hAction, r0, F, hTrace, hExteriorValue, hExterior, hDiv⟩ := hRows hφ k a b
  let B : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    T q + bracketTensor (C q) (a q) (φ q • b.val.val q)
  have hB (q : P) (U V : TangentSpace (𝓡 4) q) : B q ![U,V] =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        v 1 q ![U,V] + C q (a q ![U]) (v q ![V]) := by
    change T q ![U,V] + C q (oneSlot (a q) U) (oneSlot (φ q • b.val.val q) V) = _
    rw [hTval, oneSlot_read, oneSlot_read]
    rfl
  have hr0 : r0 = fun q => tracePart (CovariantSobolev.tangentFrame q)
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (B q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = 0 := Subsingleton.elim _ _
    rw [hw]
    change r0 q 0 = ∑ i : Fin 4, ∑ j : Fin 4,
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
        B q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]
    simp only [hB]
    exact hTrace q
  have hF : F = fun q => antisymmetricPart (B q) := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [hw, antisymmetricPart_read, hB, hB]
    exact hExteriorValue q (w 0) (w 1)
  have hBracket (q : P) : bracketTensor (C q) (a q) (φ q • b.val.val q) =
      φ q • bracketTensor (C q) (a q) (b.val.val q) := by
    apply ContinuousMultilinearMap.ext
    intro w
    change C q (oneSlot (a q) (w 0)) (oneSlot (φ q • b.val.val q) (w 1)) =
      φ q • C q (oneSlot (a q) (w 0)) (oneSlot (b.val.val q) (w 1))
    rw [oneSlot_read, oneSlot_read]
    simp only [ContinuousMultilinearMap.smul_apply, map_smul, oneSlot_read]
  refine ⟨T, r0, F, hT, hTval, hExterior, hDiv, ?_⟩
  intro q
  have hPhysical : nativeFirstRows (preferredOrientationSign G q) (val 2 B q) =
      WithLp.toLp 2 (val 0 r0 q, val 2 (fun z =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F z).toContinuousMultilinearMap) q) := by
    rw [hr0, hF]
    exact same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S B q
  have hTotal : nativeFirstRows (preferredOrientationSign G q) (val 2 B q) =
      nativeFirstRows (preferredOrientationSign G q) (val 2 T q) +
        φ q • modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
          (preferredOrientationSign G q) (val 1 a q) (val 1 b.val.val q) := by
    change nativeFirstRows (preferredOrientationSign G q)
      (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis
        (T q + bracketTensor (C q) (a q) (φ q • b.val.val q))) = _
    rw [map_add, map_add, hBracket, map_smul, map_smul]
    exact congrArg (fun z : NativePointRows =>
      nativeFirstRows (preferredOrientationSign G q) (val 2 T q) + φ q • z)
      (same_bracket_tensor_has_the_original_model_rows S C hC a b.val.val q)
  rw [← hPhysical, hTotal, smul_add, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (hpos q)), one_smul]


end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherConnectionRows

end HigherWeightFragment12
