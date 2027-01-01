import KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketInterior

/-!
SOURCE ONLY, not kernel checked in this session.

The actual compact-interior estimate and the literal tail envelope are
combined on the original core, then passed along the prescribed whole-jet
core sequence. The resulting small-remainder bound is in the ORIGINAL
completed source and target. The only map-identification premise is the
physical action already supplied by the original completed bracket; no
analytic decay or compactness conclusion is made an input assumption.

This does not establish the first reference Fredholm theorem, the
Sobolev/L2 adjoint identification, or a numerical index formula.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketSmallRemainder
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261021.CoreBracket
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029.ActualLowerJetCompactRestriction
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketContinuity
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketTail
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketInterior

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

private theorem actualL2_split {Y : Type*} [NormedAddCommGroup Y]
    (f : ASDGeometry.Complement S.completion → Y)
    (V : Set (ASDGeometry.Complement S.completion)) (hV : MeasurableSet V) :
    eLpNorm f 2 S.measure ≤ eLpNorm f 2 (S.measure.restrict V) +
      eLpNorm f 2 (S.measure.restrict Vᶜ) := by
  have heq : V.indicator f + Vᶜ.indicator f = f := by
    funext q
    by_cases hq : q ∈ V <;> simp [hq]
  have h := eLpNorm_add_le (f := V.indicator f) (g := Vᶜ.indicator f)
    (μ := S.measure) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simpa only [heq,eLpNorm_indicator_eq_eLpNorm_restrict hV,
    eLpNorm_indicator_eq_eLpNorm_restrict hV.compl] using h

include hS in
/-- Every original core output for this fixed background admits the
compact-middle/small-tail bound, with N and C before the source core. -/
theorem actualBackgroundCoreBracket_core_small_remainder
    (k : ℕ) (hk : 2 ≤ k) (a : backgroundCore S k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ eta : ℝ, 0 < eta → ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ b : backgroundCore S (k+1),
        ‖actualBracketCoreElement S 2 k
          (originalCoreTensorCommutator S hS 1 1 k hk a b)‖ ≤
          C * ‖actualLowerJetRestrict S 1 k (actualBracketInterior S N)
            (actualBracketCoreElement S 1 (k+1) b)‖ +
          eta * ‖actualBracketCoreElement S 1 (k+1) b‖ := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  choose e he ht htail using fun j : Fin (k+1) =>
    actualBackgroundCore_bracket_jet_tail_envelope S hS k hk j.val (by omega) a
  let E (N : ℕ) : ℝ≥0∞ := ∑ j : Fin (k+1), e j N
  have hEt : Tendsto E atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun j _ => ht j)
  intro eta heta
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ENNReal.tendsto_nhds_zero.mp hEt (ENNReal.ofReal eta) (ENNReal.ofReal_pos.mpr heta))
  have hEN : E N ≤ ENNReal.ofReal eta := hN N le_rfl
  let Cset : Set (Completion.Ambient d) := {p | actualAttachedTime d p ≤ (N : ℝ)}
  obtain ⟨B,hB,hlocal⟩ := actualBackgroundCore_bracket_jet_interior_bound S hS k a
    Cset (nativeAttachedTime_sublevel_isCompact d (N : ℝ))
  let C : ℝ≥0∞ := ∑ j : Fin (k+1), (2 : ℝ≥0∞)^(j.val+1)*ENNReal.ofReal B
  have hC : C < ⊤ := ENNReal.sum_lt_top.mpr (fun j _ => by finiteness)
  refine ⟨N,C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro b
  let x := actualBracketCoreElement S 1 (k+1) b
  let c := originalCoreTensorCommutator S hS 1 1 k hk a b
  let y := actualBracketCoreElement S 2 k c
  let M := ‖actualLowerJetRestrict S 1 k (actualBracketInterior S N) x‖ₑ
  have hjbound (j : Fin (k+1)) :
      ‖y.val j‖ₑ ≤ ((2 : ℝ≥0∞)^(j.val+1)*ENNReal.ofReal B)*M +
        e j N * ‖x‖ₑ := by
    have hcoord : ‖y.val j‖ₑ =
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (nativeTensorCommutator S.bundle a.val.val b.val.val) j.val) 2
          S.measure := Lp.enorm_toLp (c.val.property.2 j)
    rw [hcoord]
    have hsplit := actualL2_split S
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (nativeTensorCommutator S.bundle a.val.val b.val.val) j.val)
      (actualBracketInterior S N) (actualBracketInterior_measurable S N)
    rw [actualBracketInterior_compl] at hsplit
    exact hsplit.trans (add_le_add (hlocal j b) (htail j N b))
  have hglobal : ‖y‖ₑ ≤ C*M + ENNReal.ofReal eta*‖x‖ₑ := by
    calc
      _ ≤ ∑ j : Fin (k+1), ‖y.val j‖ₑ := nativeFiniteJet_enorm_le_sum y.val
      _ ≤ ∑ j : Fin (k+1),
          (((2 : ℝ≥0∞)^(j.val+1)*ENNReal.ofReal B)*M + e j N*‖x‖ₑ) :=
        Finset.sum_le_sum (fun j _ => hjbound j)
      _ = C*M + E N*‖x‖ₑ := by simp only [C,E,Finset.sum_add_distrib,Finset.sum_mul]
      _ ≤ C*M + ENNReal.ofReal eta*‖x‖ₑ :=
        add_le_add le_rfl (_root_.mul_le_mul_left hEN _)
  have hCM : C*M ≠ ⊤ := ENNReal.mul_ne_top hC.ne (by dsimp only [M]; finiteness)
  have hetaX : ENNReal.ofReal eta*‖x‖ₑ ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono
    (show C*M + ENNReal.ofReal eta*‖x‖ₑ ≠ ⊤ by
      apply ENNReal.add_ne_top.mpr
      exact ⟨hCM,hetaX⟩) hglobal
  rw [ENNReal.toReal_add hCM hetaX, ENNReal.toReal_mul, ENNReal.toReal_mul] at hr
  simpa only [M,ENNReal.toReal_ofReal heta.le,toReal_enorm] using hr

include hS in
/-- The same original dense core transports the actual estimate to the
whole original completed domain. The physical-action premise is exactly
the conclusion of originalCompletedBracket_boundedLinear_right. -/
theorem actualBackgroundCoreBracket_small_remainder
    (k : ℕ) (hk : 2 ≤ k) (a : backgroundCore S k)
    (L : OriginalTensorSobolevModule S 1 (k+1) →L[ℝ]
      OriginalTensorSobolevModule S 2 k)
    (hL : ∀ b : backgroundCore S (k+1),
      backgroundBracketPhysical S 2 k (L (actualBracketCoreElement S 1 (k+1) b))
        (nativeTensorCommutator S.bundle a.val.val b.val.val)) :
    ∀ eta : ℝ, 0 < eta → ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ x : OriginalTensorSobolevModule S 1 (k+1),
        ‖L x‖ ≤ C * ‖actualLowerJetRestrict S 1 k (actualBracketInterior S N) x‖ +
          eta * ‖x‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro eta heta
  obtain ⟨N,C,hC,hbound⟩ := actualBackgroundCoreBracket_core_small_remainder S hS k hk a eta heta
  refine ⟨N,C,hC,?_⟩
  have hcore (b : backgroundCore S (k+1)) :
      ‖L (actualBracketCoreElement S 1 (k+1) b)‖ ≤
        C * ‖actualLowerJetRestrict S 1 k (actualBracketInterior S N)
          (actualBracketCoreElement S 1 (k+1) b)‖ +
        eta * ‖actualBracketCoreElement S 1 (k+1) b‖ := by
    have heq : L (actualBracketCoreElement S 1 (k+1) b) =
        actualBracketCoreElement S 2 k (originalCoreTensorCommutator S hS 1 1 k hk a b) :=
      originalUnweightedPhysical_injective S hS 2 k _ _
        (nativeTensorCommutator S.bundle a.val.val b.val.val) (hL b)
        (originalCore_physical_self S 2 k (originalCoreTensorCommutator S hS 1 1 k hk a b))
    rw [heq]
    exact hbound b
  intro x
  obtain ⟨b,hb⟩ := sobolev_core_sequence S 1 (k+1) x
  have hx : Tendsto (fun n => actualBracketCoreElement S 1 (k+1) (b n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hb
  exact le_of_tendsto_of_tendsto
    (((L.continuous.tendsto x).comp hx).norm)
    (((((actualLowerJetRestrict S 1 k (actualBracketInterior S N)).continuous.tendsto x).comp hx).norm.const_mul C).add
      (hx.norm.const_mul eta))
    (Eventually.of_forall fun n => hcore (b n))

#print axioms actualBackgroundCoreBracket_core_small_remainder
#print axioms actualBackgroundCoreBracket_small_remainder
end KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketSmallRemainder
end
