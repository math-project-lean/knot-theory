import KnotHolonomy.ContractRevision20261030.ActualTranslatedCanonicalRestrictedEnergy
import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalBesselNorm

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: no Lean execution or axiom inspection has been performed.

Retain the actual restricted jet energy in the already existing normal
jet-array/cutoff estimate.  The constant belongs to one fixed baseline
patch and precedes every outward shift and every original Sobolev input.
The same original canonical zero jet is represented in H^k; no higher
jet of a low solution is assumed or manufactured.

The last consumer sums these actual estimates over measurable physical
outer patches with their literal overlap bound.  It uses the same finite
jet density once globally, not a repeated global norm for every shift.
The geometric cover/overlap is still to be supplied by the actual end
patch selection.  The input used for high forcing is an already genuine
original scalar or self-dual target component.  Admitting the translated
low solution to the actual PDE and reconstructing its higher physical
jets remain separate obligations, not new final Input fields.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedRestrictedBesselEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelScalarCoordinates NativeFourierRegularity
open NativeEndPhysicalInverse NativeTranslatedCoverPatch NativeCountableSobolevGluing
open PositiveWeightSupply NativeEndReferenceCalculus NativeTranslatedCoverGradient
open NativeTranslatedNormalMeasure
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalTensorJet ActualTranslatedNormalWeakJets
open ActualTranslatedNormalWeakPartials ActualNormalJetGraphEstimate
open ActualTranslatedNormalJetArray ActualTranslatedNormalJetAdmission
open KnotHolonomy.ContractRevision20261030.ActualTranslatedCanonicalRestrictedEnergy

private theorem finitePi_enorm_sq_le
    {I : Type*} [Fintype I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    (x : ∀ i, E i) (A : ℝ≥0∞)
    (h : ∀ i, ‖x i‖ₑ ^ (2 : ℕ) ≤ A) : ‖x‖ₑ ^ (2 : ℕ) ≤ A := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · letI := hI
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  · letI := hI
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => ‖x i‖₊)
    have hn : ‖x‖₊ = ‖x i‖₊ := by
      rw [Pi.nnnorm_def]
      exact he
    simpa only [enorm,hn] using h i

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- Literal finite sum of the original E21 unweighted completed jet
energies.  All patch and global integrals below use this SAME density. -/
def actualOriginalFiniteJetEnergy (p k : ℕ)
    (v : OriginalTensorSobolevModule S p k)
    (q : ASDGeometry.Complement S.completion) : ℝ≥0∞ :=
  ∑ j : Fin (k+1), ‖v.val j q‖ₑ ^ (2 : ℕ)

private theorem originalJetEnergy_measurable (p k : ℕ)
    (v : OriginalTensorSobolevModule S p k) (j : Fin (k+1)) :
    Measurable (fun q => ‖v.val j q‖ₑ ^ (2 : ℕ)) := by
  simpa only [Function.comp_apply,ofReal_norm] using
    (ENNReal.measurable_ofReal.comp
      (Lp.stronglyMeasurable (v.val j)).norm.measurable).pow_const (2 : ℕ)

private theorem finiteJetEnergy_measurable (p k : ℕ)
    (v : OriginalTensorSobolevModule S p k) :
    Measurable (actualOriginalFiniteJetEnergy S p k v) :=
  Finset.measurable_sum Finset.univ (fun j _ => originalJetEnergy_measurable S p k v j)

private theorem finiteJetEnergy_integral_lt_top (p k : ℕ)
    (v : OriginalTensorSobolevModule S p k) :
    (∫⁻ q, actualOriginalFiniteJetEnergy S p k v q ∂S.measure) < ⊤ := by
  change (∫⁻ q, ∑ j : Fin (k+1), ‖v.val j q‖ₑ ^ (2 : ℕ) ∂S.measure) < ⊤
  rw [lintegral_finsetSum Finset.univ
    (fun j _ => originalJetEnergy_measurable S p k v j)]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  have he : eLpNorm (v.val j) 2 S.measure ^ (2 : ℕ) =
      ∫⁻ q, ‖v.val j q‖ₑ ^ (2 : ℕ) ∂S.measure := by
    simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
        (Lp.memLp (v.val j)).aestronglyMeasurable)
  rw [← he]
  exact ENNReal.pow_lt_top (Lp.memLp (v.val j)).eLpNorm_lt_top

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hQ hsub hend ht in
/-- The finite scalar array retains a single actual translated-patch
energy.  Only bounded finite-dimensional readouts are applied to the
same original canonical jets; no global norm replaces the integral. -/
theorem actualTranslatedNormalJetArray_restricted_energy_uniform (p k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : OriginalTensorSobolevModule S p k),
      ‖actualTranslatedNormalJetArray S hS side anchor q0 s Q hQ hsub hend ht
        c hc p k v‖ₑ ^ (2 : ℕ) ≤
      C * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
        nativeTranslatedCoverPatchSource S q0 s Q,
        actualOriginalFiniteJetEnergy S p k v q ∂S.measure := by
  classical
  obtain ⟨B,hB,L,hL,henergy⟩ := actualTranslatedCanonicalWeakJet_restricted_energy_uniform
    S hS side anchor q0 s Q hQ hsub hend ht
  obtain ⟨A,hA,hLp⟩ := actualTranslatedCanonicalWeakJet_L2_uniform
    S hS side anchor q0 s Q hQ hsub hend ht p k
  let W (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) : ℝ≥0∞ :=
    ‖nativeModelScalarTensorProjection coefficientBasis index out‖ₑ ^ (2 : ℕ) *
      ((ENNReal.ofReal (B ^ tensorRank p j.val)) ^ (2 : ℕ) * L)
  let C : ℝ≥0∞ := ∑ j, ∑ index, ∑ out, W j index out
  have hC : C < ⊤ := by
    apply ENNReal.sum_lt_top.mpr
    intro j _
    apply ENNReal.sum_lt_top.mpr
    intro index _
    apply ENNReal.sum_lt_top.mpr
    intro out _
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp))
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hL)
  have hWC (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) : W j index out ≤ C := by
    calc
      _ ≤ ∑ o : Fin coefficientDimension, W j index o :=
        Finset.single_le_sum
          (fun (oo : Fin coefficientDimension) _ => (show 0 ≤ W j index oo from bot_le))
          (Finset.mem_univ out)
      _ ≤ ∑ i : Fin (tensorRank p j.val) → Fin 4, ∑ o : Fin coefficientDimension, W j i o :=
        Finset.single_le_sum
          (fun (ii : Fin (tensorRank p j.val) → Fin 4) _ =>
            (show 0 ≤ ∑ oo : Fin coefficientDimension, W j ii oo from bot_le))
          (Finset.mem_univ index)
      _ ≤ C := by
        change (∑ i, ∑ o, W j i o) ≤ ∑ jj : Fin (k+1), ∑ ii, ∑ oo, W jj ii oo
        exact Finset.single_le_sum
          (fun (jj : Fin (k+1)) _ => (show 0 ≤ ∑ ii, ∑ oo, W jj ii oo from bot_le))
          (Finset.mem_univ j)
  refine ⟨C,hC,?_⟩
  intro c hc v
  apply finitePi_enorm_sq_le
  intro j
  apply finitePi_enorm_sq_le
  intro index
  apply finitePi_enorm_sq_le
  intro out
  let T := actualTranslatedCanonicalWeakJet S hS side anchor c hc q0 s p k v j
  let f := fun z => (actualTranslatedScalarJet S hS side anchor c hc q0 s p k v j index out z : ℂ)
  let P := nativeModelScalarTensorProjection coefficientBasis index out
  let V := nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
    nativeTranslatedCoverPatchSource S q0 s Q
  have hf : MemLp f 2 (volume.restrict Q) :=
    (nativeModelScalarTensorCoefficient_memLp coefficientBasis (volume.restrict Q)
      T (hLp c hc v j).1 index out).ofReal
  have hp : eLpNorm f 2 (volume.restrict Q) ≤
      ‖P‖ₑ * eLpNorm T 2 (volume.restrict Q) := by
    have hpoint (z : Model 4) : ‖f z‖ ≤ ‖P‖ * ‖T z‖ := by
      change ‖(P (T z) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact P.le_opNorm (T z)
    simpa only [ofReal_norm] using
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable
        (Eventually.of_forall hpoint) 2
  have htensor : eLpNorm T 2 (volume.restrict Q) ^ (2 : ℕ) =
      ∫⁻ z in Q, ‖T z‖ₑ ^ (2 : ℕ) := by
    simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
        (hLp c hc v j).1.aestronglyMeasurable)
  have hrow : eLpNorm f 2 (volume.restrict Q) ^ (2 : ℕ) ≤
      W j index out * ∫⁻ q in V, ‖v.val j q‖ₑ ^ (2 : ℕ) ∂S.measure := by
    calc
      _ ≤ (‖P‖ₑ * eLpNorm T 2 (volume.restrict Q)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ bot_le hp 2
      _ = ‖P‖ₑ ^ (2 : ℕ) * ∫⁻ z in Q, ‖T z‖ₑ ^ (2 : ℕ) := by
        rw [mul_pow,htensor]
      _ ≤ ‖P‖ₑ ^ (2 : ℕ) *
          (((ENNReal.ofReal (B ^ tensorRank p j.val)) ^ (2 : ℕ) * L) *
            ∫⁻ q in V, ‖v.val j q‖ₑ ^ (2 : ℕ) ∂S.measure) :=
        mul_le_mul le_rfl (henergy p k c hc v j) bot_le bot_le
      _ = _ := by dsimp only [W,P]; simp only [mul_assoc]
  have he : (∫⁻ q in V, ‖v.val j q‖ₑ ^ (2 : ℕ) ∂S.measure) ≤
      ∫⁻ q in V, actualOriginalFiniteJetEnergy S p k v q ∂S.measure := by
    apply lintegral_mono
    intro q
    change ‖v.val j q‖ₑ ^ (2 : ℕ) ≤ ∑ jj : Fin (k+1), ‖v.val jj q‖ₑ ^ (2 : ℕ)
    exact Finset.single_le_sum
      (fun (jj : Fin (k+1)) _ => (show 0 ≤ ‖v.val jj q‖ₑ ^ (2 : ℕ) from bot_le))
      (Finset.mem_univ j)
  have hnorm :
      ‖actualTranslatedNormalJetArray S hS side anchor q0 s Q hQ hsub hend ht
        c hc p k v j index out‖ₑ = eLpNorm f 2 (volume.restrict Q) := by
    simp only [actualTranslatedNormalJetArray,Lp.enorm_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict hQ.measurableSet,f]
  rw [hnorm]
  exact hrow.trans (mul_le_mul (hWC j index out) he bot_le bot_le)

variable (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)

include hQ hsub hend ht hU hUQ in
/-- The existing same-distribution cutoff map, with its actual local
input energy retained.  C is selected before c and the genuine input. -/
theorem actualTranslatedCanonical_cutoff_Bessel_restricted_energy_uniform
    (p k : ℕ) (chi : ActualNormalCompactTest U) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : OriginalTensorSobolevModule S p k),
      ∃ b : (Fin p → Fin 4) → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ),
        ‖b‖ₑ ^ (2 : ℕ) ≤
          C * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
            nativeTranslatedCoverPatchSource S q0 s Q,
            actualOriginalFiniteJetEnergy S p k v q ∂S.measure ∧
        ∀ index out, ∃ hLp : MemLp (fun z => chi.fn z * actualTranslatedScalarJet S hS
            side anchor c hc q0 s p k v 0 index out z) 2 volume,
          (b index out).toDistr = nativeRealL2Distribution
            (fun z => chi.fn z * actualTranslatedScalarJet S hS
              side anchor c hc q0 s p k v 0 index out z) hLp := by
  obtain ⟨B,hB,hgraph⟩ := actualNormalJetDomain_cutoff_norm_bound S hS s U hU
    (hUQ.trans hsub) p k chi
  obtain ⟨A,hA,harray⟩ := actualTranslatedNormalJetArray_restricted_energy_uniform
    S hS side anchor q0 s Q hQ hsub hend ht p k
  refine ⟨(ENNReal.ofReal B)^2*A,
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hA,?_⟩
  intro c hc v
  let x : ActualNormalJetDomain S hS s U p k :=
    ⟨actualTranslatedNormalJetArray S hS side anchor q0 s Q hQ hsub hend ht c hc p k v,
      actualTranslatedNormalJetArray_mem_domain S hS side anchor q0 s Q hQ hsub hend ht
        U hU hUQ c hc p k v⟩
  obtain ⟨b,hb,hn⟩ := hgraph x
  refine ⟨b,?_,?_⟩
  · have he : ‖b‖ₑ ≤ ENNReal.ofReal B * ‖x.val‖ₑ := by
      simpa only [ENNReal.ofReal_mul hB,ofReal_norm] using ENNReal.ofReal_le_ofReal hn
    calc
      _ ≤ (ENNReal.ofReal B * ‖x.val‖ₑ)^2 := pow_le_pow_left₀ bot_le he 2
      _ = (ENNReal.ofReal B)^2 * ‖x.val‖ₑ^2 := mul_pow _ _ _
      _ ≤ (ENNReal.ofReal B)^2 *
          (A * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
            nativeTranslatedCoverPatchSource S q0 s Q,
            actualOriginalFiniteJetEnergy S p k v q ∂S.measure) :=
        mul_le_mul le_rfl (harray c hc v) bot_le bot_le
      _ = _ := by rw [mul_assoc]
  · intro index out
    let hLp := actualTranslatedScalarJet_cutoff_memLp S hS side anchor q0 s Q hsub hend ht
      U hUQ c hc p k v 0 index out chi
    exact ⟨hLp,(hb index out).trans
      (actualTranslatedNormalJetArray_cutoff_distribution S hS side anchor q0 s Q hQ
        hsub hend ht U hUQ c hc p k v 0 index out chi hLp)⟩

include hQ hsub hend ht hU hUQ in
/-- Sum the same restricted estimates through the actual physical
patch overlap.  Geometric outer patches may contain the literal images;
the finite overlap is applied to one original jet density.  No high jet
of a low solution or global PDE assertion is an input or conclusion. -/
theorem actualTranslatedCanonical_cutoff_Bessel_energy_sum_of_overlap
    (p k : ℕ) (chi : ActualNormalCompactTest U) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
        (V : ℕ → Set (ASDGeometry.Complement S.completion))
        (hV : ∀ n, MeasurableSet (V n)) (M : ℝ≥0∞),
        M < ⊤ →
        (∀ᵐ q ∂S.measure, (∑' n, (V n).indicator (fun _ => (1 : ℝ≥0∞)) q) ≤ M) →
        (∀ n, nativeTranslatedNormalChart S.completion S.metricData side anchor (c n) (hc n) q0 s ''
          nativeTranslatedCoverPatchSource S q0 s Q ⊆ V n) →
        ∀ v : OriginalTensorSobolevModule S p k,
        ∃ b : ℕ → (Fin p → Fin 4) → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ),
          (∀ n index out, ∃ hLp : MemLp
              (fun z => chi.fn z * actualTranslatedScalarJet S hS
                side anchor (c n) (hc n) q0 s p k v 0 index out z) 2 volume,
            (b n index out).toDistr = nativeRealL2Distribution
              (fun z => chi.fn z * actualTranslatedScalarJet S hS
                side anchor (c n) (hc n) q0 s p k v 0 index out z) hLp) ∧
          (∑' n, ‖b n‖ₑ ^ (2 : ℕ)) ≤
            C * M * ∫⁻ q, actualOriginalFiniteJetEnergy S p k v q ∂S.measure ∧
          (∑' n, ‖b n‖ₑ ^ (2 : ℕ)) < ⊤ := by
  classical
  obtain ⟨C,hC,hbound⟩ := actualTranslatedCanonical_cutoff_Bessel_restricted_energy_uniform
    S hS side anchor q0 s Q hQ hsub hend ht U hU hUQ p k chi
  refine ⟨C,hC,?_⟩
  intro c hc V hV M hM hoverlap hsubV v
  choose b hb hdist using fun n => hbound (c n) (hc n) v
  let e := actualOriginalFiniteJetEnergy S p k v
  have hlocal (n : ℕ) : ‖b n‖ₑ ^ (2 : ℕ) ≤ C * ∫⁻ q in V n, e q ∂S.measure := by
    apply (hb n).trans
    exact mul_le_mul le_rfl
      (lintegral_mono_set (hsubV n)) bot_le bot_le
  have hsum : (∑' n, ‖b n‖ₑ ^ (2 : ℕ)) ≤ C * M * ∫⁻ q, e q ∂S.measure := by
    calc
      _ ≤ ∑' n, C * ∫⁻ q in V n, e q ∂S.measure := ENNReal.tsum_le_tsum hlocal
      _ = C * ∑' n, ∫⁻ q in V n, e q ∂S.measure := ENNReal.tsum_mul_left
      _ ≤ C * (M * ∫⁻ q, e q ∂S.measure) :=
        mul_le_mul le_rfl
          (nativePatchEnergy_tsum_le_of_overlap S.measure V hV e
            (finiteJetEnergy_measurable S p k v).aemeasurable M hoverlap) bot_le bot_le
      _ = _ := by rw [mul_assoc]
  refine ⟨b,hdist,hsum,?_⟩
  exact hsum.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hM)
    (finiteJetEnergy_integral_lt_top S p k v))

#print axioms actualTranslatedNormalJetArray_restricted_energy_uniform
#print axioms actualTranslatedCanonical_cutoff_Bessel_restricted_energy_uniform
#print axioms actualTranslatedCanonical_cutoff_Bessel_energy_sum_of_overlap
end KnotHolonomy.ContractRevision20261030.ActualTranslatedRestrictedBesselEnergy
end
